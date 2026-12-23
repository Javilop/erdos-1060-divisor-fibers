import Init

/-!
Finite decoding for the valuation equations of Erdős 1060.

A public rank orders the variable primes. The cost of the messages and the
arithmetic facts about the divisor sum are separate from this decoder.
The three slots are indexed by 1, 2 and 4. A missing slot is distinct from a
transmitted false bit. Whether a slot is present depends only on public data.
-/

namespace Decoding

/-- The entry value p e q is the contribution from source p in state e
to the valuation at q. In the application it is v_q(σ(p^e)).
The base selector records the real members of each group. The dummy flag
records whether at least one of its padding vertices is earlier. Neither
group size nor disjointness is needed to decode. -/
structure Scheme (α : Type) where
  vertices : List α
  rank : α → Nat
  ordered : ∀ p ∈ vertices, ∀ q ∈ vertices, rank p = rank q → p = q
  target : α → Nat
  value : α → Nat → α → Nat
  inactive : ∀ p q, value p 0 q = 0
  diagonal : ∀ p e, value p e p = 0
  base : α → Nat → α → Bool
  earlyDummy : α → Nat → Bool

structure Packet where
  main : Nat
  one : Option Bool
  two : Option Bool
  four : Option Bool
  deriving DecidableEq

variable {α : Type}

def earlierBase (d : Scheme α) (p : α) (i : Nat) : Bool :=
  d.earlyDummy p i || d.vertices.any fun q =>
    decide (d.rank q < d.rank p) && d.base p i q

def earlierExtra (d : Scheme α) (p : α) (i : Nat) : Bool :=
  d.vertices.any fun q =>
    decide (d.rank q < d.rank p) && !d.base p i q && decide (d.value p i q ≠ 0)

/-- Only grouped states at targets at most six can be hidden. -/
def hidden (d : Scheme α) (p : α) (i : Nat) : Bool :=
  decide (d.target p ≤ 6 ∧ i ≤ d.target p ∧ (i = 1 ∨ i = 2 ∨ i = 4)) &&
    !earlierBase d p i

def mainLetter (d : Scheme α) (p : α) (e : Nat) : Nat :=
  if hidden d p e then 0 else e

def slot (d : Scheme α) (p : α) (e i : Nat) : Option Bool :=
  if hidden d p i && earlierExtra d p i then some (decide (e = i)) else none

def message (d : Scheme α) (p : α) (e : Nat) : Packet :=
  ⟨mainLetter d p e, slot d p e 1, slot d p e 2, slot d p e 4⟩

/-- A representative state for computing contributions to earlier vertices.
It need not be the source's true state when all its earlier contributions vanish. -/
def Packet.read (m : Packet) : Nat :=
  if m.one = some true then 1 else
  if m.two = some true then 2 else
  if m.four = some true then 4 else m.main

/-- The extra slot is absent or present before the state is known. -/
theorem slotPresent (d : Scheme α) (p : α) (e i : Nat) :
    (slot d p e i).isSome = (hidden d p i && earlierExtra d p i) := by
  cases h : hidden d p i && earlierExtra d p i <;> simp [slot, h]

theorem fullPacket (d : Scheme α) (p : α) (e : Nat) (large : 7 ≤ d.target p) :
    message d p e = ⟨e, none, none, none⟩ := by
  have off : ¬d.target p ≤ 6 := by omega
  simp [message, mainLetter, slot, hidden, off]

theorem slotTrue (d : Scheme α) (p : α) (e i : Nat) :
    slot d p e i = some true ↔ hidden d p i = true ∧
      earlierExtra d p i = true ∧ e = i := by
  by_cases h : (hidden d p i && earlierExtra d p i) = true
  · rw [slot, ite_eq_left h]
    simp only [Bool.and_eq_true] at h
    simp [h.1, h.2]
  · rw [slot, ite_eq_right h]
    simp only [Bool.and_eq_true] at h
    exact iff_of_false (by decide) (fun t => h ⟨t.1, t.2.1⟩)

theorem hiddenHit (d : Scheme α) (p q : α) (e : Nat)
    (hq : q ∈ d.vertices) (lt : d.rank q < d.rank p)
    (hide : hidden d p e = true) (hit : d.value p e q ≠ 0) :
    slot d p e e = some true := by
  have off : earlierBase d p e = false := by
    simp [hidden] at hide
    exact hide.2
  have outside : d.base p e q = false := by
    cases hb : d.base p e q with
    | false => rfl
    | true =>
      have on : earlierBase d p e = true := by
        rw [earlierBase, Bool.or_eq_true]
        exact Or.inr (List.any_eq_true.mpr ⟨q, hq, by simp [lt, hb]⟩)
      simp [off] at on
  exact (slotTrue d p e e).mpr
    ⟨hide, List.any_eq_true.mpr ⟨q, hq, by simp [lt, outside, hit]⟩, rfl⟩

/-- Read every earlier contribution using just the packet and the public tables. -/
theorem readEarlier (d : Scheme α) (p q : α) (e : Nat)
    (hq : q ∈ d.vertices) (lt : d.rank q < d.rank p) :
    d.value p (message d p e).read q = d.value p e q := by
  change d.value p (if slot d p e 1 = some true then 1 else
    if slot d p e 2 = some true then 2 else
    if slot d p e 4 = some true then 4 else mainLetter d p e) q = d.value p e q
  by_cases h₁ : slot d p e 1 = some true
  · rw [ite_eq_left h₁, ((slotTrue d p e 1).mp h₁).2.2]
  rw [ite_eq_right h₁]
  by_cases h₂ : slot d p e 2 = some true
  · rw [ite_eq_left h₂, ((slotTrue d p e 2).mp h₂).2.2]
  rw [ite_eq_right h₂]
  by_cases h₄ : slot d p e 4 = some true
  · rw [ite_eq_left h₄, ((slotTrue d p e 4).mp h₄).2.2]
  rw [ite_eq_right h₄, mainLetter]
  by_cases hide : hidden d p e = true
  · rw [ite_eq_left hide, d.inactive]
    by_cases hit : d.value p e q = 0
    · exact hit.symm
    have mark := hiddenHit d p q e hq lt hide hit
    simp [hidden] at hide
    rcases hide.1.2.2 with rfl | rfl | rfl
    · exact False.elim (h₁ mark)
    · exact False.elim (h₂ mark)
    · exact False.elim (h₄ mark)
  · rw [ite_eq_right hide]

theorem equalEarlier (d : Scheme α) (p q : α) (e f : Nat)
    (hq : q ∈ d.vertices) (lt : d.rank q < d.rank p)
    (same : message d p e = message d p f) :
    d.value p e q = d.value p f q := by
  rw [← readEarlier d p q e hq lt, ← readEarlier d p q f hq lt, same]

/-- At p the known external term here counts only fixed vertices after p. -/
def context (d : Scheme α) (p : α) (fixedLater : Nat) (m : α → Packet) : Nat :=
  fixedLater + (d.vertices.map fun q =>
    if d.rank p < d.rank q then d.value q (m q).read p else 0).sum

/-- The later packets alone give the exact conditioning statistic at p. -/
theorem contextExact (d : Scheme α) (p : α) (fixedLater : Nat)
    (x : α → Nat) (m : α → Packet) (hp : p ∈ d.vertices)
    (received : ∀ q ∈ d.vertices, d.rank p < d.rank q → m q = message d q (x q)) :
    context d p fixedLater m =
      fixedLater + (d.vertices.map fun q =>
        if d.rank p < d.rank q then d.value q (x q) p else 0).sum := by
  unfold context
  apply congrArg (Nat.add fixedLater)
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  by_cases lt : d.rank p < d.rank q
  · simp only [ite_eq_left lt, received q hq lt, readEarlier d q p (x q) hp lt]
  · simp [lt]

/-- The external term in the full valuation equation includes all fixed vertices. -/
def Solves (d : Scheme α) (fixed x : α → Nat) : Prop :=
  ∀ p ∈ d.vertices, d.target p =
    x p + (fixed p + (d.vertices.map fun q => d.value q (x q) p).sum)

/-- Each step uses the previous stage at earlier ranks and the packet at
later ranks. The diagonal vanishes. Ranks need not be consecutive. -/
def decode (d : Scheme α) (fixed : α → Nat) (m : α → Packet) : Nat → α → Nat
  | 0, _ => 0
  | t + 1, p =>
    d.target p - (fixed p + (d.vertices.map fun q =>
      d.value q (if d.rank q < d.rank p then decode d fixed m t q
        else (m q).read) p).sum)

theorem decodeCorrect (d : Scheme α) (fixed x : α → Nat) (m : α → Packet)
    (sol : Solves d fixed x)
    (received : ∀ q ∈ d.vertices, m q = message d q (x q)) :
    ∀ t p, p ∈ d.vertices → d.rank p < t → decode d fixed m t p = x p := by
  intro t
  induction t with
  | zero =>
    intro p _ lt
    exact False.elim (Nat.not_lt_zero _ lt)
  | succ t ih =>
    intro p hp lt
    have same :
        (d.vertices.map fun q =>
          d.value q (if d.rank q < d.rank p then decode d fixed m t q
            else (m q).read) p) =
        (d.vertices.map fun q => d.value q (x q) p) := by
      apply List.map_congr_left
      intro q hq
      by_cases before : d.rank q < d.rank p
      · rw [ite_eq_left before, ih q hq (by omega)]
      rw [ite_eq_right before]
      by_cases after : d.rank p < d.rank q
      · rw [received q hq, readEarlier d q p (x q) hp after]
      have eq := d.ordered q hq p hp (by omega)
      subst q
      rw [d.diagonal, d.diagonal]
    rw [decode, same, sol p hp, Nat.add_sub_cancel]

/-- Pointwise equality of the packets on this finite order determines every
variable state whenever both assignments have the prescribed targets and
the same external contributions. -/
theorem unique (d : Scheme α) (fixed x y : α → Nat)
    (sx : Solves d fixed x) (sy : Solves d fixed y)
    (same : ∀ q ∈ d.vertices, message d q (x q) = message d q (y q)) :
    ∀ p ∈ d.vertices, x p = y p := by
  intro p hp
  let m := fun q => message d q (x q)
  have ex := decodeCorrect d fixed x m sx (fun _ _ => rfl) (d.rank p + 1) p hp
    (Nat.lt_succ_self _)
  have ey := decodeCorrect d fixed y m sy same (d.rank p + 1) p hp
    (Nat.lt_succ_self _)
  exact ex.symm.trans ey

/-!
A finite instance of the abstract protocol, with no arithmetic realisability
assumption. At source 1 the later vertex 2 is the real base neighbour.
The earlier vertex 0 is an overflow neighbour. Source 0 has base neighbour 1.
Source 2 has a later dummy. All three target valuations are one.
-/
def sample : Scheme Nat where
  vertices := [0, 1, 2]
  rank := id
  ordered := fun _ _ _ _ h => h
  target := fun _ => 1
  value := fun p e q =>
    if e = 1 ∧ ((p = 1 ∧ (q = 0 ∨ q = 2)) ∨ (p = 0 ∧ q = 1)) then 1 else 0
  inactive := by intros; simp
  diagonal := by
    intro p e
    split <;> omega
  base := fun p i q => decide (i = 1 ∧ ((p = 1 ∧ q = 2) ∨ (p = 0 ∧ q = 1)))
  earlyDummy := fun _ _ => false

def middle (p : Nat) : Nat := if p = 1 then 1 else 0
def ends (p : Nat) : Nat := if p = 1 then 0 else 1

/-- Without the slot at 1 the two different solutions give identical main letters. -/
theorem overflowNecessary :
    Solves sample (fun _ => 0) middle ∧ Solves sample (fun _ => 0) ends ∧
    (∀ p ∈ sample.vertices, (message sample p (middle p)).main =
      (message sample p (ends p)).main) ∧
    (message sample 1 (middle 1)).one = some true ∧
    (message sample 1 (ends 1)).one = some false ∧ middle 1 ≠ ends 1 := by
  simp only [Solves, show sample.vertices = [0, 1, 2] from rfl, List.forall_mem_cons]
  decide

end Decoding
