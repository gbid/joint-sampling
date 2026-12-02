import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace FairEdges
open Finset

/-- A fixed public seed orders the endpoints of every possible pair, giving a
tournament. A closed neighbourhood can contain at most one possible centre
which loses to every other label in that neighbourhood. -/
theorem one_loser {V : Type*} [DecidableEq V] (S : Finset V)
    (wins : V → V → Prop) [DecidableRel wins]
    (asymm : ∀ a b, wins a b → ¬ wins b a) :
    (S.filter (fun v => ∀ u ∈ S, u ≠ v → wins u v)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨haS, ha⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbS, hb⟩ := Finset.mem_filter.mp hb
  by_contra hne
  exact asymm a b (hb a haS hne) (ha b hbS (Ne.symm hne))

/-- The adversary reveals (0,1), (2,3) and chooses one of the two matchings
between them. Bits c,d describe *arbitrary* continuation outputs. -/
def fourCost (a b crossed c d : Bool) : Nat :=
  let p : Nat := if a then 0 else 1
  let q : Nat := if b then 2 else 3
  let r : Nat := if c then 0 else if crossed then 3 else 2
  let s : Nat := if d then 1 else if crossed then 2 else 3
  ([p,q,r,s].toFinset).card

theorem two_completions (a b c d e f : Bool) :
    5 ≤ fourCost a b false c d + fourCost a b true e f := by
  decide +revert

variable {V E Ω : Type*} [Fintype V] [Fintype E] [Fintype Ω] [DecidableEq V]
variable (left right : E → V) (hot : Ω → V → Bool)

def chosen (ω : Ω) (e : E) : V := if hot ω (left e) then left e else right e

def cost (ω : Ω) : ℕ := (univ.image (chosen left right hot ω)).card
def preferred (ω : Ω) : ℕ := (univ.filter (fun v => hot ω v = true)).card
def misses (ω : Ω) : ℕ :=
  (univ.filter (fun e => hot ω (left e) = false ∧ hot ω (right e) = false)).card

omit [Fintype Ω] in
/-- A pathwise inequality on the actual image of the choices, allowing
arbitrarily many requests for the same key. -/
theorem charge (ω : Ω) :
    cost left right hot ω ≤ preferred hot ω + misses left right hot ω := by
  classical
  let base : Finset V := univ.filter (fun v => hot ω v = true)
  let bad : Finset E := univ.filter (fun e => hot ω (left e) = false ∧ hot ω (right e) = false)
  have sub : univ.image (chosen left right hot ω) ⊆ base ∪ bad.image right := by
    intro v hv
    obtain ⟨e, _, rfl⟩ := mem_image.mp hv
    cases hl : hot ω (left e) <;> cases hr : hot ω (right e) <;>
      simp [base, bad, chosen, hl, hr]
    exact ⟨e, ⟨hl, hr⟩, rfl⟩
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))

private theorem swap_count {A B : Type*} [Fintype A] [Fintype B]
    (P : A → B → Prop) [DecidableRel P] :
    ∑ a, (univ.filter (P a)).card = ∑ b, (univ.filter (fun a => P a b)).card := by
  simp only [card_filter]
  exact sum_comm

/-- Finite-tape averaging in integers. Every vertex is preferred on half the
tapes. On designated boundary edges a double miss costs at most one quarter,
and internal edges never double miss. -/
theorem mean_cost [DecidableEq E] (boundary : Finset E)
    (balanced : ∀ v, 2 * (univ.filter (fun ω => hot ω v = true)).card = Fintype.card Ω)
    (collisions : ∀ e, 4 * (univ.filter (fun ω => hot ω (left e) = false ∧
        hot ω (right e) = false)).card ≤ if e ∈ boundary then Fintype.card Ω else 0) :
    4 * (∑ ω, cost left right hot ω) ≤
      (2 * Fintype.card V + boundary.card) * Fintype.card Ω := by
  classical
  have hp : 2 * (∑ ω, preferred hot ω) = Fintype.card V * Fintype.card Ω := by
    unfold preferred
    rw [swap_count, Finset.mul_sum]
    simp [balanced]
  have hm : 4 * (∑ ω, misses left right hot ω) ≤ boundary.card * Fintype.card Ω := by
    unfold misses
    rw [swap_count, Finset.mul_sum]
    apply (Finset.sum_le_sum (fun e _ => collisions e)).trans
    simp
  have hs := Finset.sum_le_sum (s := (univ : Finset Ω))
    (fun ω _ => charge left right hot ω)
  rw [Finset.sum_add_distrib] at hs
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

/-- Each assignment on independent fair bits has equally many extensions. -/
theorem fixed_bits {I : Type*} [Fintype I] [DecidableEq I]
    (S : Finset I) (pattern : I → Bool) :
    2 ^ S.card * (univ.filter (fun ω : I → Bool => ∀ i ∈ S, ω i = pattern i)).card =
      Fintype.card (I → Bool) := by
  classical
  have hset : univ.filter (fun ω : I → Bool => ∀ i ∈ S, ω i = pattern i) =
      Fintype.piFinset (fun i => if i ∈ S then {pattern i} else univ) := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i ∈ S <;> simp [hi, h]
    · intro h i hi
      simpa [hi] using h i
  rw [hset, Fintype.card_piFinset]
  have weights (i : I) : (if i ∈ S then {pattern i} else (univ : Finset Bool)).card =
      if i ∈ S then 1 else 2 := by
    split <;> simp
  simp_rw [weights]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const_one, one_mul, Finset.prod_const]
  rw [← pow_add]
  have hc : S.card + (univ.filter (fun a => a ∉ S)).card = Fintype.card I := by
    simpa using (Finset.card_filter_add_card_filter_not (s := (univ : Finset I))
      (fun a => a ∈ S))
  simp [hc, Fintype.card_pi]

private theorem unequal_bit (a b : Bool) : (a ≠ b) ↔ a = !b := by decide +revert

/-- Each region's fair bit gives the favored side of its local bipartition. -/
def seedHot {I : Type*} (region : V → I) (color : V → Bool) (ω : I → Bool) (v : V) :
    Bool := decide (ω (region v) ≠ color v)

theorem bipartite_cost {I : Type*} [Fintype I] [DecidableEq I] [DecidableEq E]
    (region : V → I) (color : V → Bool) (proper : ∀ e, color (left e) ≠ color (right e)) :
    4 * (∑ ω, cost left right (seedHot region color) ω) ≤
      (2 * Fintype.card V +
        (univ.filter (fun e => region (left e) ≠ region (right e))).card) *
        Fintype.card (I → Bool) := by
  classical
  apply mean_cost
  · intro v
    simpa [seedHot, unequal_bit] using
      (fixed_bits {region v} (fun _ => !(color v)))
  · intro e
    let i := region (left e)
    let j := region (right e)
    by_cases hij : i = j
    · have hnot : ∀ ω : I → Bool, ¬ (seedHot region color ω (left e) = false ∧
          seedHot region color ω (right e) = false) := by
        intro ω h
        simp [seedHot] at h
        change ω i = color (left e) ∧ ω j = color (right e) at h
        exact proper e (h.1.symm.trans ((congrArg ω hij).trans h.2))
      simp [hnot]
    · have hne : region (left e) ≠ region (right e) := hij
      let pat (k : I) := if k = i then color (left e) else color (right e)
      have h := fixed_bits {i,j} pat
      simpa [seedHot, i, j, pat, hne, Ne.symm hne] using h.le

/-- For the online partition each vertex has an internal first-incident edge.
The sparse edge count then bounds the number of boundary edges. -/
theorem sparse_boundary {I : Type*} [DecidableEq I] [DecidableEq E] (region : V → I)
    (firstIncident : ∀ v, ∃ e, region (left e) = region (right e) ∧
        (left e = v ∨ right e = v))
    (sparse : Fintype.card E ≤ Fintype.card V) :
    2 * (univ.filter (fun e => region (left e) ≠ region (right e))).card ≤ Fintype.card V := by
  classical
  let inner := univ.filter (fun e => region (left e) = region (right e))
  have sub : (univ : Finset V) ⊆ inner.image left ∪ inner.image right := by
    intro v _
    obtain ⟨e, he, hv⟩ := firstIncident v
    have mem : e ∈ inner := mem_filter.mpr ⟨mem_univ _, he⟩
    exact hv.elim (fun h => mem_union_left _ (mem_image.mpr ⟨e,mem,h⟩))
      (fun h => mem_union_right _ (mem_image.mpr ⟨e,mem,h⟩))
  have hcov := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))
  rw [card_univ] at hcov
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset E))
    (fun e => region (left e) = region (right e))
  rw [card_univ] at hsplit
  dsimp [inner] at hcov
  have hh : univ.filter (fun a : E => ¬ region (left a) = region (right a)) =
      univ.filter (fun e => region (left e) ≠ region (right e)) := by ext; simp
  rw [hh] at hsplit
  omega

theorem sparse_cost {I : Type*} [Fintype I] [DecidableEq I] [DecidableEq E]
    (region : V → I) (color : V → Bool) (proper : ∀ e, color (left e) ≠ color (right e))
    (firstIncident : ∀ v, ∃ e, region (left e) = region (right e) ∧
        (left e = v ∨ right e = v))
    (sparse : Fintype.card E ≤ Fintype.card V) :
    8 * (∑ ω, cost left right (seedHot region color) ω) ≤
        5 * Fintype.card V * Fintype.card (I → Bool) := by
  have h := bipartite_cost left right region color proper
  have k := sparse_boundary left right region firstIncident sparse
  have h' := Nat.mul_le_mul_right (Fintype.card (I → Bool)) k
  rw [Nat.add_mul, Nat.mul_assoc] at h
  rw [Nat.mul_assoc] at h' ⊢
  omega

/-- Twice the conditional second moment when the two hidden sides align or
conflict, with probability 1/2 each. -/
theorem merge_second_moment (a b : ℝ) :
    3 * ((a+b)^2 + (max a b)^2) ≤ 8 * (a^2 + b^2) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    nlinarith [sq_nonneg (2*b-3*a), sq_nonneg a]
  · rw [max_eq_left h]
    nlinarith [sq_nonneg (2*a-3*b), sq_nonneg b]

/-- The matching-merge induction with arbitrary dependence of the second
child's law on the whole outcome of the first child. The fractions X and Y
are in child units, so the parent fraction divides their survivors by two. -/
theorem conditional_merge {A B : Type*} [Fintype A] [Fintype B]
    (p : A → ℝ) (r : A → B → ℝ) (X : A → ℝ) (Y Z : A → B → ℝ) (q : ℝ)
    (p_nonneg : ∀ a, 0 ≤ p a) (r_nonneg : ∀ a b, 0 ≤ r a b)
    (p_total : ∑ a, p a = 1) (r_total : ∀ a, ∑ b, r a b = 1)
    (hq : q ≤ 1) (hX : ∀ a, X a ≤ 1)
    (firstMean : ∑ a, p a * X a ≤ q) (nextMean : ∀ a, ∑ b, r a b * Y a b ≤ q)
    (matching : ∀ a b, 2 * Z a b ≤ X a + (1-X a) * Y a b) :
    2 * (∑ a, p a * ∑ b, r a b * Z a b) ≤ q + (1-q)*q := by
  have step (a : A) : 2 * (∑ b, r a b * Z a b) ≤ X a + (1-X a)*q := by
    calc
      _ = ∑ b, r a b * (2 * Z a b) := by rw [Finset.mul_sum]; congr 1; ext b; ring
      _ ≤ ∑ b, r a b * (X a + (1-X a) * Y a b) :=
        sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (matching a b) (r_nonneg a b))
      _ = X a + (1-X a) * ∑ b, r a b * Y a b := by
        simp_rw [mul_add]
        rw [sum_add_distrib, ← sum_mul, r_total, one_mul, Finset.mul_sum]
        congr 1; apply sum_congr rfl; intro b _; ring
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left (nextMean a) (sub_nonneg.mpr (hX a))) _
  calc
    _ = ∑ a, p a * (2 * ∑ b, r a b * Z a b) := by rw [Finset.mul_sum]; congr 1; ext a; ring
    _ ≤ ∑ a, p a * (X a + (1-X a)*q) :=
      sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (step a) (p_nonneg a))
    _ = ∑ a, (p a*q + (1-q)*(p a*X a)) := by
      apply sum_congr rfl; intro a _; ring
    _ = q + (1-q) * ∑ a, p a * X a := by
      rw [sum_add_distrib, ← sum_mul, p_total, one_mul, ← Finset.mul_sum]
    _ ≤ _ := by gcongr

def unusedBound : ℕ → ℚ
  | 0 => 1 / 2
  | k+1 => unusedBound k - (unusedBound k)^2 / 2

theorem cubic_ratio : 2 * (1 - unusedBound 2) = 89 / 64 := by norm_num [unusedBound]

#print axioms conditional_merge
#print axioms cubic_ratio
#print axioms one_loser
#print axioms two_completions
#print axioms sparse_cost
#print axioms merge_second_moment

end FairEdges
