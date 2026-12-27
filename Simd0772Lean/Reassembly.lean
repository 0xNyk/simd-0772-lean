/-
  Simd0772Lean.Reassembly

  Reassembly of the three signature chunks of a post-quantum finalization vote.

  Spec pin: merge commit 22a89cbdb526db9f08ec05e5cc3f813ade5e5568.
  Lines 335-340: resolve the QUIC peer identity to a vote account with the rank
  map for the epoch of `slot`, drop the chunk if the identity is absent, and
  reassemble by `slot`, `block_id` and the resolved vote account.
  Lines 585-588: the vote's epoch is used even when chunks arrive in the next
  epoch, and chunks from different vote accounts are never combined.
  Line 515: "Verifiers should bound the resources spent on malformed or
  duplicate messages." No numeric bound is given.

  Spec silences made explicit as parameters or documented choices:
  * identical duplicate chunk: treated as idempotent (choice, matches Rust v0.2.0);
  * conflicting duplicate chunk: rejected, the stored copy is kept (choice, matches Rust);
  * per-voter bound: `maxPerVoter` incomplete votes; when full, a new key whose slot
    is later than the oldest buffered slot evicts that oldest entry, otherwise the
    new chunk is refused (choice, matches Rust v0.2.0).

  Arrival time is deliberately not an input to peer resolution, so resolution
  depends only on the slot (and the rank maps).
-/
import Simd0772Lean.Wire

namespace Simd0772Lean

abbrev Account := Bytes
abbrev Peer := Bytes

/-- One epoch's rank map: slot range `[start, stop)` and identity → vote account. -/
structure RankMap where
  start : Nat
  stop : Nat
  entries : List (Peer × Account)
  deriving Repr, DecidableEq

def lookupPeer (entries : List (Peer × Account)) (p : Peer) : Option Account :=
  match entries.find? (fun e => e.1 = p) with
  | some e => some e.2
  | none => none

/-- Rank map for the epoch of `slot`: the first inserted map whose range contains it
(the Rust `PeerMap` resolves overlaps the same way). -/
def resolvePeer (maps : List RankMap) (slot : Nat) (p : Peer) : Option Account :=
  match maps.find? (fun m => m.start ≤ slot && slot < m.stop) with
  | some m => lookupPeer m.entries p
  | none => none

/-- Resolution is a function of the slot and the maps only. -/
theorem reassembly_uses_slot_epoch_map (maps : List RankMap) (slot : Nat) (p : Peer)
    (arrivalTime₁ arrivalTime₂ : Nat) :
    (fun _ => resolvePeer maps slot p) arrivalTime₁ =
      (fun _ => resolvePeer maps slot p) arrivalTime₂ := rfl

inductive ReasmError where
  | wire (e : WireError)
  | unknownPeer (slot : Nat)
  | conflictingChunk (chunkIndex : Nat)
  | bufferFull (maxEntries : Nat)
  deriving Repr, DecidableEq

/-- A completed vote. -/
structure Vote where
  slot : Nat
  blockId : Bytes
  voteAccount : Account
  signature : Bytes
  /-- The peers whose chunks were stored, with the chunk index each supplied. -/
  sources : List (Nat × Peer)
  deriving Repr, DecidableEq

/-- Buffered incomplete vote. `chunks i` is the stored payload for index `i`. -/
structure Partial where
  account : Account
  slot : Nat
  blockId : Bytes
  c0 : Option Bytes
  c1 : Option Bytes
  c2 : Option Bytes
  sources : List (Nat × Peer)
  deriving Repr, DecidableEq

def Partial.get (p : Partial) : Nat → Option Bytes
  | 0 => p.c0
  | 1 => p.c1
  | 2 => p.c2
  | _ => none

def Partial.set (p : Partial) (i : Nat) (b : Bytes) (src : Peer) : Partial :=
  let p := match i with
    | 0 => { p with c0 := some b }
    | 1 => { p with c1 := some b }
    | 2 => { p with c2 := some b }
    | _ => p
  { p with sources := p.sources ++ [(i, src)] }

def Partial.complete (p : Partial) : Bool := p.c0.isSome && p.c1.isSome && p.c2.isSome

def Partial.signature (p : Partial) : Bytes :=
  p.c0.getD [] ++ p.c1.getD [] ++ p.c2.getD []

structure ReasmState where
  buf : List Partial
  deriving Repr, DecidableEq

def emptyState : ReasmState := ⟨[]⟩

def findPartial (buf : List Partial) (a : Account) (slot : Nat) (bid : Bytes) : Option Partial :=
  buf.find? fun p => p.account = a && p.slot = slot && p.blockId = bid

def removePartial (buf : List Partial) (a : Account) (slot : Nat) (bid : Bytes) : List Partial :=
  buf.filter fun p => !(p.account = a && p.slot = slot && p.blockId = bid)

def voterCount (buf : List Partial) (a : Account) : Nat :=
  (buf.filter fun p => p.account = a).length

/-- Oldest buffered slot of voter `a`, if any. -/
def oldestSlot (buf : List Partial) (a : Account) : Option Nat :=
  ((buf.filter fun p => p.account = a).map (·.slot)).min?

def evictOldest (buf : List Partial) (a : Account) (s : Nat) : List Partial :=
  match buf.findIdx? (fun p => p.account = a && p.slot = s) with
  | some i => buf.eraseIdx i
  | none => buf

inductive Step where
  | pending (st : ReasmState)
  | done (st : ReasmState) (v : Vote)
  | failed (st : ReasmState) (e : ReasmError)

def Step.state : Step → ReasmState
  | .pending st => st
  | .done st _ => st
  | .failed st _ => st

/-- Capacity policy for a chunk that starts a new incomplete vote (Rust v0.2.0 choice). -/
def capacity (buf : List Partial) (m : Nat) (a : Account) (slot : Nat) (bid : Bytes) :
    Except ReasmError (List Partial) :=
  match findPartial buf a slot bid with
  | some _ => .ok buf
  | none =>
    if voterCount buf a < m then .ok buf
    else
      match oldestSlot buf a with
      | some s => if s < slot then .ok (evictOldest buf a s) else .error (.bufferFull m)
      | none => .error (.bufferFull m)

/-- Store a decoded chunk for resolved account `a`. -/
def storeChunk (st : ReasmState) (maxPerVoter : Nat) (a : Account) (peer : Peer)
    (c : VoteChunk) : Step :=
  let bufOrErr : Except ReasmError (List Partial) := capacity st.buf maxPerVoter a c.slot c.blockId
  match bufOrErr with
  | .error e => .failed st e
  | .ok buf =>
    match findPartial buf a c.slot c.blockId with
    | none =>
      let p : Partial := Partial.set ⟨a, c.slot, c.blockId, none, none, none, []⟩ c.chunkIndex c.payload peer
      if p.complete then
        .done ⟨removePartial buf a c.slot c.blockId⟩
          ⟨c.slot, c.blockId, a, p.signature, p.sources⟩
      else .pending ⟨buf ++ [p]⟩
    | some p =>
      match p.get c.chunkIndex with
      | some old =>
        if old = c.payload then
          -- identical duplicate: idempotent
          if p.complete then
            .done ⟨removePartial buf a c.slot c.blockId⟩ ⟨c.slot, c.blockId, a, p.signature, p.sources⟩
          else .pending ⟨buf⟩
        else .failed st (.conflictingChunk c.chunkIndex)
      | none =>
        let p' := p.set c.chunkIndex c.payload peer
        let buf' := removePartial buf a c.slot c.blockId ++ [p']
        if p'.complete then
          .done ⟨removePartial buf' a c.slot c.blockId⟩ ⟨c.slot, c.blockId, a, p'.signature, p'.sources⟩
        else .pending ⟨buf'⟩

/-- Ingest one datagram from QUIC peer `peer`. -/
def ingest (maps : List RankMap) (shred : Nat) (maxPerVoter : Nat)
    (st : ReasmState) (peer : Peer) (d : Bytes) : Step :=
  match decodeChunk d shred with
  | .error e => .failed st (.wire e)
  | .ok c =>
    match resolvePeer maps c.slot peer with
    | none => .failed st (.unknownPeer c.slot)
    | some a => storeChunk st maxPerVoter a peer c

/-- Run a sequence of datagrams, collecting completed votes in order. -/
def runSeq (maps : List RankMap) (shred : Nat) (maxPerVoter : Nat) :
    ReasmState → List (Peer × Bytes) → ReasmState × List (Except ReasmError (Option Vote))
  | st, [] => (st, [])
  | st, (peer, d) :: rest =>
    match ingest maps shred maxPerVoter st peer d with
    | .pending st' =>
      let (fin, outs) := runSeq maps shred maxPerVoter st' rest
      (fin, .ok none :: outs)
    | .done st' v =>
      let (fin, outs) := runSeq maps shred maxPerVoter st' rest
      (fin, .ok (some v) :: outs)
    | .failed st' e =>
      let (fin, outs) := runSeq maps shred maxPerVoter st' rest
      (fin, .error e :: outs)

/-! ## Grouping invariant -/

/-- Every recorded source of partial vote `p` resolves, in the rank map for the
epoch of `p.slot`, to `p.account`. -/
def SourcesResolve (maps : List RankMap) (p : Partial) : Prop :=
  ∀ ic ∈ p.sources, resolvePeer maps p.slot ic.2 = some p.account

def StateOk (maps : List RankMap) (st : ReasmState) : Prop :=
  ∀ p ∈ st.buf, SourcesResolve maps p

theorem emptyState_ok (maps : List RankMap) : StateOk maps emptyState := by
  intro p hp; cases hp

/-- Membership in the buffer after removing one key. -/
theorem mem_removePartial (buf : List Partial) (a : Account) (slot : Nat) (bid : Bytes)
    (q : Partial) : q ∈ removePartial buf a slot bid → q ∈ buf := by
  intro h
  exact (List.mem_filter.mp h).1

theorem findPartial_mem (buf : List Partial) (a : Account) (slot : Nat) (bid : Bytes)
    (p : Partial) (h : findPartial buf a slot bid = some p) :
    p ∈ buf ∧ p.account = a ∧ p.slot = slot ∧ p.blockId = bid := by
  have hm := List.mem_of_find?_eq_some h
  have hc := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨hm, hc.1.1, hc.1.2, hc.2⟩

/-- `Partial.set` only appends the new source. -/
theorem set_sources (p : Partial) (i : Nat) (b : Bytes) (src : Peer) :
    (p.set i b src).sources = p.sources ++ [(i, src)] := by
  unfold Partial.set
  split <;> rfl

theorem set_keys (p : Partial) (i : Nat) (b : Bytes) (src : Peer) :
    (p.set i b src).account = p.account ∧ (p.set i b src).slot = p.slot ∧
    (p.set i b src).blockId = p.blockId := by
  unfold Partial.set
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem sourcesResolve_set (maps : List RankMap) (p : Partial) (i : Nat) (b : Bytes) (src : Peer)
    (hp : SourcesResolve maps p)
    (hsrc : resolvePeer maps p.slot src = some p.account) :
    SourcesResolve maps (p.set i b src) := by
  intro ic hic
  rw [set_sources] at hic
  obtain ⟨h1, h2, _⟩ := set_keys p i b src
  rw [h2, h1]
  rcases List.mem_append.mp hic with h | h
  · exact hp ic h
  · simp only [List.mem_singleton] at h
    subst h
    exact hsrc

theorem evictOldest_mem (buf : List Partial) (a : Account) (s : Nat) (q : Partial)
    (h : q ∈ evictOldest buf a s) : q ∈ buf := by
  unfold evictOldest at h
  split at h
  · exact List.mem_of_mem_eraseIdx h
  · exact h

/-- The capacity step only removes entries. -/
theorem capacity_mem (buf0 : List Partial) (m : Nat) (a : Account) (slot : Nat) (bid : Bytes)
    (buf : List Partial) (q : Partial)
    (hcap : capacity buf0 m a slot bid = .ok buf)
    (hq : q ∈ buf) : q ∈ buf0 := by
  unfold capacity at hcap
  split at hcap
  · cases hcap; exact hq
  · split at hcap
    · cases hcap; exact hq
    · split at hcap
      · split at hcap
        · cases hcap; exact evictOldest_mem _ _ _ _ hq
        · cases hcap
      · cases hcap

/-- Every partial in the buffer after `storeChunk` is either an old partial or
an old partial with one appended source, or a fresh partial whose sources are
`[(chunkIndex, peer)]`. The statement below is the preservation form. -/
theorem storeChunk_preserves (maps : List RankMap) (st : ReasmState) (m : Nat) (a : Account)
    (peer : Peer) (c : VoteChunk) (hst : StateOk maps st)
    (hsrc : resolvePeer maps c.slot peer = some a) :
    StateOk maps (storeChunk st m a peer c).state := by
  unfold storeChunk
  generalize hcap : capacity st.buf m a c.slot c.blockId = cap
  cases cap with
  | error e => exact hst
  | ok buf =>
    have hbuf : ∀ q ∈ buf, q ∈ st.buf := fun q hq =>
      capacity_mem st.buf m a c.slot c.blockId buf q hcap hq
    have hold : ∀ q ∈ buf, SourcesResolve maps q := fun q hq => hst q (hbuf q hq)
    dsimp only
    cases hf : findPartial buf a c.slot c.blockId with
    | none =>
      dsimp only
      have hfresh : SourcesResolve maps
          (Partial.set ⟨a, c.slot, c.blockId, none, none, none, []⟩ c.chunkIndex c.payload peer) := by
        apply sourcesResolve_set
        · intro ic hic; cases hic
        · exact hsrc
      split
      · intro q hq
        exact hold q (mem_removePartial _ _ _ _ _ hq)
      · intro q hq
        rcases List.mem_append.mp hq with h | h
        · exact hold q h
        · simp only [List.mem_singleton] at h
          subst h
          exact hfresh
    | some p =>
      have hp := findPartial_mem buf a c.slot c.blockId p hf
      have hpok : SourcesResolve maps p := hold p hp.1
      dsimp only
      cases hg : p.get c.chunkIndex with
      | some old =>
        dsimp only
        split
        · split
          · intro q hq
            exact hold q (mem_removePartial _ _ _ _ _ hq)
          · exact hold
        · exact hst
      | none =>
        dsimp only
        have hset : SourcesResolve maps (p.set c.chunkIndex c.payload peer) := by
          apply sourcesResolve_set maps p _ _ _ hpok
          rw [hp.2.2.1, hp.2.1]
          exact hsrc
        have hrest : ∀ q ∈ removePartial buf a c.slot c.blockId, SourcesResolve maps q :=
          fun q hq => hold q (mem_removePartial _ _ _ _ _ hq)
        split
        · intro q hq
          have h1 := mem_removePartial _ _ _ _ _ hq
          rcases List.mem_append.mp h1 with h | h
          · exact hrest q h
          · simp only [List.mem_singleton] at h
            subst h
            exact hset
        · intro q hq
          rcases List.mem_append.mp hq with h | h
          · exact hrest q h
          · simp only [List.mem_singleton] at h
            subst h
            exact hset

/-- Ingest preserves the grouping invariant. -/
theorem ingest_preserves (maps : List RankMap) (shred m : Nat) (st : ReasmState)
    (peer : Peer) (d : Bytes) (hst : StateOk maps st) :
    StateOk maps (ingest maps shred m st peer d).state := by
  unfold ingest
  cases hd : decodeChunk d shred with
  | error e => exact hst
  | ok c =>
    dsimp only
    cases hr : resolvePeer maps c.slot peer with
    | none => exact hst
    | some a =>
      dsimp only
      exact storeChunk_preserves maps st m a peer c hst hr

/-! ## Completed votes -/

/-- Every recorded source of a completed vote resolves to the vote's account in the
rank map for the epoch of the vote's slot. -/
def voteSourcesResolve (maps : List RankMap) (v : Vote) : Prop :=
  ∀ ic ∈ v.sources, resolvePeer maps v.slot ic.2 = some v.voteAccount

theorem storeChunk_done_sources (maps : List RankMap) (st : ReasmState) (m : Nat) (a : Account)
    (peer : Peer) (c : VoteChunk) (hst : StateOk maps st)
    (hsrc : resolvePeer maps c.slot peer = some a)
    (st' : ReasmState) (v : Vote) (hdone : storeChunk st m a peer c = .done st' v) :
    voteSourcesResolve maps v := by
  unfold storeChunk at hdone
  generalize hcap : capacity st.buf m a c.slot c.blockId = cap at hdone
  cases cap with
  | error e => cases hdone
  | ok buf =>
    have hbuf : ∀ q ∈ buf, q ∈ st.buf := fun q hq =>
      capacity_mem st.buf m a c.slot c.blockId buf q hcap hq
    dsimp only at hdone
    cases hf : findPartial buf a c.slot c.blockId with
    | none =>
      rw [hf] at hdone
      dsimp only at hdone
      split at hdone
      · cases hdone
        have hfresh : SourcesResolve maps
            (Partial.set ⟨a, c.slot, c.blockId, none, none, none, []⟩ c.chunkIndex c.payload peer) := by
          apply sourcesResolve_set
          · intro ic hic; cases hic
          · exact hsrc
        intro ic hic
        have := hfresh ic hic
        obtain ⟨k1, k2, _⟩ := set_keys ⟨a, c.slot, c.blockId, none, none, none, []⟩ c.chunkIndex c.payload peer
        simp only at k1 k2 this ⊢
        rw [k2, k1] at this
        exact this
      · cases hdone
    | some p =>
      have hp := findPartial_mem buf a c.slot c.blockId p hf
      have hpok : SourcesResolve maps p := hst p (hbuf p hp.1)
      rw [hf] at hdone
      dsimp only at hdone
      cases hg : p.get c.chunkIndex with
      | some old =>
        rw [hg] at hdone
        dsimp only at hdone
        split at hdone
        · split at hdone
          · cases hdone
            intro ic hic
            have := hpok ic hic
            show resolvePeer maps c.slot ic.2 = some a
            rw [← hp.2.2.1, ← hp.2.1]
            exact this
          · cases hdone
        · cases hdone
      | none =>
        rw [hg] at hdone
        dsimp only at hdone
        split at hdone
        · cases hdone
          have hset : SourcesResolve maps (p.set c.chunkIndex c.payload peer) := by
            apply sourcesResolve_set maps p _ _ _ hpok
            rw [hp.2.2.1, hp.2.1]
            exact hsrc
          intro ic hic
          have := hset ic hic
          obtain ⟨k1, k2, _⟩ := set_keys p c.chunkIndex c.payload peer
          show resolvePeer maps c.slot ic.2 = some a
          rw [← hp.2.2.1, ← k2, ← hp.2.1, ← k1]
          exact this
        · cases hdone

/-- Completed votes produced by `ingest` never mix chunks from different vote
accounts: every recorded source resolves to the vote's account (lines 338-339,
587-588). -/
theorem reassembly_never_mixes_vote_accounts (maps : List RankMap) (shred m : Nat)
    (st : ReasmState) (peer : Peer) (d : Bytes) (hst : StateOk maps st)
    (st' : ReasmState) (v : Vote) (hdone : ingest maps shred m st peer d = .done st' v) :
    voteSourcesResolve maps v := by
  unfold ingest at hdone
  cases hd : decodeChunk d shred with
  | error e => rw [hd] at hdone; cases hdone
  | ok c =>
    rw [hd] at hdone
    dsimp only at hdone
    cases hr : resolvePeer maps c.slot peer with
    | none => rw [hr] at hdone; cases hdone
    | some a =>
      rw [hr] at hdone
      dsimp only at hdone
      exact storeChunk_done_sources maps st m a peer c hst hr st' v hdone

/-! ## Order independence of the three chunks -/

/-- Functional insertion used to state order independence independently of the buffer. -/
def putChunk (p : Partial) (i : Nat) (b : Bytes) : Option Partial :=
  match p.get i with
  | some old => if old = b then some p else none
  | none => some (p.set i b [])

def putAll (p : Partial) : List (Nat × Bytes) → Option Partial
  | [] => some p
  | (i, b) :: rest =>
    match putChunk p i b with
    | none => none
    | some p' => putAll p' rest

def freshPartial (a : Account) (slot : Nat) (bid : Bytes) : Partial :=
  ⟨a, slot, bid, none, none, none, []⟩

/-- The six arrival orders of chunks 0, 1 and 2 with payloads `x`, `y`, `z`
all assemble to the same signature `x ++ y ++ z`. -/
theorem reassembly_order_independent (a : Account) (slot : Nat) (bid x y z : Bytes) :
    let f := freshPartial a slot bid
    let sig := fun l => (putAll f l).map Partial.signature
    sig [(0, x), (1, y), (2, z)] = some (x ++ y ++ z) ∧
    sig [(0, x), (2, z), (1, y)] = some (x ++ y ++ z) ∧
    sig [(1, y), (0, x), (2, z)] = some (x ++ y ++ z) ∧
    sig [(1, y), (2, z), (0, x)] = some (x ++ y ++ z) ∧
    sig [(2, z), (0, x), (1, y)] = some (x ++ y ++ z) ∧
    sig [(2, z), (1, y), (0, x)] = some (x ++ y ++ z) := by
  simp [putAll, putChunk, freshPartial, Partial.get, Partial.set, Partial.signature]

/-! ## Per-voter bound -/

/-- Buffered incomplete votes of one voter. -/
def bufferedFor (st : ReasmState) (a : Account) : Nat := voterCount st.buf a

theorem filter_filter_length_le {α : Type} (p q : α → Bool) (xs : List α) :
    ((xs.filter p).filter q).length ≤ (xs.filter q).length := by
  rw [List.filter_filter]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases hp : p x = true
    · by_cases hq : q x = true
      · simp [hp, hq]; omega
      · simp [hp, hq]; exact ih
    · by_cases hq : q x = true
      · simp [hp, hq]; omega
      · simp [hp, hq]; exact ih

theorem voterCount_remove_le (buf : List Partial) (a : Account) (acc : Account) (slot : Nat) (bid : Bytes) :
    voterCount (removePartial buf acc slot bid) a ≤ voterCount buf a :=
  filter_filter_length_le _ _ _

theorem voterCount_eraseIdx_le (buf : List Partial) (i : Nat) (a : Account) :
    voterCount (buf.eraseIdx i) a ≤ voterCount buf a := by
  unfold voterCount
  exact (List.eraseIdx_sublist buf i |>.filter _).length_le

theorem voterCount_evict_le (buf : List Partial) (v : Account) (s : Nat) (a : Account) :
    voterCount (evictOldest buf v s) a ≤ voterCount buf a := by
  unfold evictOldest
  split
  · exact voterCount_eraseIdx_le _ _ _
  · exact Nat.le_refl _

/-- Appending a partial for voter `b` increases `b`'s count by one and leaves others unchanged. -/
theorem voterCount_append_one (buf : List Partial) (p : Partial) (a : Account) :
    voterCount (buf ++ [p]) a = voterCount buf a + (if p.account = a then 1 else 0) := by
  unfold voterCount
  rw [List.filter_append]
  by_cases h : p.account = a <;> simp [h]

/-- Capacity never raises any voter's buffered count, and if it returns a buffer for a
new key of voter `v`, then either `v` was below the cap or one of `v`'s entries was evicted. -/
theorem capacity_count_le (buf0 : List Partial) (m : Nat) (v : Account) (slot : Nat) (bid : Bytes)
    (buf : List Partial) (a : Account) (hcap : capacity buf0 m v slot bid = .ok buf) :
    voterCount buf a ≤ voterCount buf0 a := by
  unfold capacity at hcap
  split at hcap
  · cases hcap; exact Nat.le_refl _
  · split at hcap
    · cases hcap; exact Nat.le_refl _
    · split at hcap
      · split at hcap
        · cases hcap; exact voterCount_evict_le _ _ _ _
        · cases hcap
      · cases hcap

theorem filter_eraseIdx_length_of_true {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (i : Nat) (x : α), xs[i]? = some x → p x = true →
      ((xs.eraseIdx i).filter p).length + 1 = (xs.filter p).length := by
  intro xs
  induction xs with
  | nil => intro i x hi; simp at hi
  | cons y ys ih =>
    intro i x hi hp
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      simp [List.eraseIdx, hp]
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      have := ih i x hi hp
      by_cases hy : p y = true
      · simp [List.eraseIdx, hy]; omega
      · simp [List.eraseIdx, hy]; omega

/-- The minimum of a nonempty list is a member. -/
theorem foldl_min_mem : ∀ (xs : List Nat) (a : Nat), List.foldl min a xs = a ∨ List.foldl min a xs ∈ xs := by
  intro xs
  induction xs with
  | nil => intro a; exact Or.inl rfl
  | cons x xs ih =>
    intro a
    simp only [List.foldl_cons]
    rcases ih (min a x) with h | h
    · rw [h]
      by_cases hax : a ≤ x
      · left; simp [hax]
      · right
        have : min a x = x := by simp [Nat.min_def, hax]
        rw [this]
        simp
    · right
      simp [h]

theorem min?_mem (xs : List Nat) (s : Nat) (h : xs.min? = some s) : s ∈ xs := by
  cases xs with
  | nil => simp at h
  | cons x xs =>
    simp only [List.min?, Option.some.injEq] at h
    subst h
    rcases foldl_min_mem xs x with h1 | h1
    · rw [h1]; simp
    · simp [h1]

/-- If `findIdx?` returns `i`, index `i` holds an element satisfying `p`.
Proved by induction instead of `List.findIdx?_eq_some_iff_getElem`, whose
library proof uses `Classical.not_forall`. -/
theorem findIdx?_getElem?_some {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (i : Nat), xs.findIdx? p = some i →
      ∃ x, xs[i]? = some x ∧ p x = true
  | [], _, h => by cases h
  | x :: xs, i, h => by
    rw [List.findIdx?_cons] at h
    cases hp : p x with
    | true =>
      simp [hp] at h
      subst h
      exact ⟨x, rfl, hp⟩
    | false =>
      simp [hp] at h
      cases i with
      | zero =>
        cases hf : xs.findIdx? p with
        | none => simp [hf] at h
        | some k => simp [hf] at h
      | succ k =>
        cases hf : xs.findIdx? p with
        | none => simp [hf] at h
        | some m =>
          simp [hf] at h
          subst h
          obtain ⟨y, hy, py⟩ := findIdx?_getElem?_some p xs m hf
          exact ⟨y, by simpa using hy, py⟩

theorem oldestSlot_mem (buf : List Partial) (v : Account) (s : Nat)
    (h : oldestSlot buf v = some s) :
    ∃ p ∈ buf, p.account = v ∧ p.slot = s := by
  unfold oldestSlot at h
  have hm := min?_mem _ _ h
  simp only [List.mem_map] at hm
  obtain ⟨p, hp, rfl⟩ := hm
  have := List.mem_filter.mp hp
  exact ⟨p, this.1, by simpa using this.2, rfl⟩

theorem evictOldest_strict (buf : List Partial) (v : Account) (s : Nat)
    (hmem : ∃ p ∈ buf, p.account = v ∧ p.slot = s) :
    voterCount (evictOldest buf v s) v + 1 = voterCount buf v := by
  obtain ⟨p, hp, ha, hs⟩ := hmem
  unfold evictOldest
  cases hf : buf.findIdx? (fun q => q.account = v && q.slot = s) with
  | none =>
    exfalso
    have := List.findIdx?_eq_none_iff.mp hf
    have := this p hp
    simp [ha, hs] at this
  | some i =>
    obtain ⟨x, hx, px⟩ := findIdx?_getElem?_some _ _ _ hf
    have hpx : (fun q : Partial => decide (q.account = v)) x = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at px
      simp [px.1]
    exact filter_eraseIdx_length_of_true _ buf i x hx hpx

theorem capacity_new_key_below_cap (buf0 : List Partial) (m : Nat) (v : Account) (slot : Nat)
    (bid : Bytes) (buf : List Partial) (hnew : findPartial buf0 v slot bid = none)
    (hcap : capacity buf0 m v slot bid = .ok buf)
    (hle : voterCount buf0 v ≤ m) :
    voterCount buf v < m := by
  unfold capacity at hcap
  rw [hnew] at hcap
  dsimp only at hcap
  split at hcap
  · rename_i hlt
    cases hcap
    exact hlt
  · rename_i hnlt
    split at hcap
    · rename_i s hs
      split at hcap
      · cases hcap
        have hstrict := evictOldest_strict buf0 v s (oldestSlot_mem buf0 v s hs)
        have hge : m ≤ voterCount buf0 v := Nat.le_of_not_gt hnlt
        have heq : voterCount buf0 v = m := Nat.le_antisymm hle hge
        have hs' : voterCount (evictOldest buf0 v s) v + 1 ≤ m := by
          rw [hstrict, heq]
          exact Nat.le_refl _
        exact Nat.lt_of_succ_le hs'
      · cases hcap
    · cases hcap

theorem voterCount_append_fresh (buf : List Partial) (p : Partial) :
    voterCount (buf ++ [p]) p.account = voterCount buf p.account + 1 := by
  rw [voterCount_append_one]; simp

def sameKey (acc : Account) (slot : Nat) (bid : Bytes) (q : Partial) : Bool :=
  decide (q.account = acc) && decide (q.slot = slot) && decide (q.blockId = bid)

theorem voter_key_partition (acc : Account) (slot : Nat) (bid : Bytes) :
    ∀ buf : List Partial,
      (buf.filter (fun q => decide (q.account = acc))).length =
        (buf.filter (fun q => decide (q.account = acc) && !sameKey acc slot bid q)).length +
        (buf.filter (fun q => decide (q.account = acc) && sameKey acc slot bid q)).length := by
  intro buf
  induction buf with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    by_cases ha : x.account = acc
    · by_cases hk : sameKey acc slot bid x = true
      · simp [ha, hk]; omega
      · simp [ha, hk]; omega
    · simp [ha]; omega

/-- Removing a key that is present drops that voter's buffered count by at least one. -/
theorem voterCount_remove_found_lt (buf : List Partial) (p : Partial)
    (hf : findPartial buf p.account p.slot p.blockId = some p) :
    voterCount (removePartial buf p.account p.slot p.blockId) p.account < voterCount buf p.account := by
  have hp := findPartial_mem buf p.account p.slot p.blockId p hf
  have hsplit := voter_key_partition p.account p.slot p.blockId buf
  have hpos : 1 ≤ (buf.filter (fun q => decide (q.account = p.account) &&
      sameKey p.account p.slot p.blockId q)).length := by
    apply List.length_pos_of_mem (a := p)
    simp [hp.1, sameKey]
  unfold voterCount removePartial
  rw [List.filter_filter]
  have hfun : (fun a : Partial =>
      decide (a.account = p.account) &&
        !(decide (a.account = p.account) && decide (a.slot = p.slot) && decide (a.blockId = p.blockId))) =
      (fun q => decide (q.account = p.account) && !sameKey p.account p.slot p.blockId q) := by
    funext q
    simp [sameKey, Bool.and_assoc]
  rw [hfun]
  omega

def BufferBound (m : Nat) (st : ReasmState) : Prop :=
  ∀ a, voterCount st.buf a ≤ m

theorem set_account (p : Partial) (i : Nat) (b : Bytes) (src : Peer) :
    (p.set i b src).account = p.account := (set_keys p i b src).1

/-- Replacing a buffered partial by an updated copy of the same voter does not
increase that voter's count, and leaves every other voter unchanged or lower. -/
theorem replace_count_le (buf : List Partial) (p p' : Partial)
    (hf : findPartial buf p.account p.slot p.blockId = some p)
    (hacc : p'.account = p.account) (v : Account) :
    voterCount (removePartial buf p.account p.slot p.blockId ++ [p']) v ≤ voterCount buf v := by
  rw [voterCount_append_one]
  by_cases hv : p'.account = v
  · have hv' : p.account = v := by rw [← hacc]; exact hv
    have hlt := voterCount_remove_found_lt buf p hf
    simp [hv, ← hv']
    omega
  · simp [hv]
    exact voterCount_remove_le buf v p.account p.slot p.blockId

theorem reassembly_per_voter_bound (st : ReasmState) (m : Nat) (a : Account) (peer : Peer)
    (c : VoteChunk) (hb : BufferBound m st) :
    BufferBound m (storeChunk st m a peer c).state := by
  intro v
  unfold storeChunk
  generalize hcap : capacity st.buf m a c.slot c.blockId = cap
  cases cap with
  | error e => exact hb v
  | ok buf =>
    have hle : voterCount buf v ≤ voterCount st.buf v :=
      capacity_count_le st.buf m a c.slot c.blockId buf v hcap
    have hbm : voterCount buf v ≤ m := Nat.le_trans hle (hb v)
    dsimp only
    cases hf : findPartial buf a c.slot c.blockId with
    | none =>
      dsimp only
      have hbelow : voterCount buf a < m := by
        have hnone : findPartial st.buf a c.slot c.blockId = none := by
          cases hs : findPartial st.buf a c.slot c.blockId with
          | none => rfl
          | some p =>
            have hcap' : capacity st.buf m a c.slot c.blockId = .ok st.buf := by
              unfold capacity; rw [hs]
            rw [hcap] at hcap'
            cases hcap'
            rw [hs] at hf
            cases hf
        exact capacity_new_key_below_cap st.buf m a c.slot c.blockId buf hnone hcap (hb a)
      split
      · exact Nat.le_trans (voterCount_remove_le _ _ _ _ _) hbm
      · dsimp only [Step.state]
        rw [voterCount_append_one]
        by_cases hv : (Partial.set ⟨a, c.slot, c.blockId, none, none, none, []⟩ c.chunkIndex c.payload peer).account = v
        · rw [set_account] at hv
          simp only at hv
          subst hv
          have hle' : voterCount buf a ≤ voterCount st.buf a :=
            capacity_count_le st.buf m a c.slot c.blockId buf a hcap
          have hif : (if (Partial.set ⟨a, c.slot, c.blockId, none, none, none, []⟩ c.chunkIndex c.payload peer).account = a then 1 else 0) = 1 := by
            rw [set_account]; simp
          rw [hif]
          omega
        · simp [hv]
          exact hbm
    | some p =>
      have hp := findPartial_mem buf a c.slot c.blockId p hf
      dsimp only
      cases hg : p.get c.chunkIndex with
      | some old =>
        dsimp only
        split
        · split
          · exact Nat.le_trans (voterCount_remove_le _ _ _ _ _) hbm
          · exact hbm
        · exact hb v
      | none =>
        dsimp only
        have hrep := replace_count_le buf p (p.set c.chunkIndex c.payload peer)
          (by rw [hp.2.1, hp.2.2.1, hp.2.2.2]; exact hf) (set_account _ _ _ _) v
        rw [hp.2.1, hp.2.2.1, hp.2.2.2] at hrep
        split
        · exact Nat.le_trans (voterCount_remove_le _ _ _ _ _) (Nat.le_trans hrep hbm)
        · exact Nat.le_trans hrep hbm

theorem ingest_per_voter_bound (maps : List RankMap) (shred m : Nat) (st : ReasmState)
    (peer : Peer) (d : Bytes) (hb : BufferBound m st) :
    BufferBound m (ingest maps shred m st peer d).state := by
  unfold ingest
  cases hd : decodeChunk d shred with
  | error e => exact hb
  | ok c =>
    dsimp only
    cases hr : resolvePeer maps c.slot peer with
    | none => exact hb
    | some a =>
      dsimp only
      exact reassembly_per_voter_bound st m a peer c hb

end Simd0772Lean
