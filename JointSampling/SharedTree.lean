import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

namespace SharedTree
open Finset

/-- The master label pays for exactly one leaf on that tape whenever
the requested supports cover that label.  'none' is the bypass. -/
def master {V : Type*} [DecidableEq V] (K : Finset V) (x : V) : Option V :=
  if x ∈ K then some x else none

theorem master_hit {V : Type*} [DecidableEq V] (K : Finset V) (x y : V) :
    master K x = some y ↔ x = y ∧ y ∈ K := by
  by_cases h : x ∈ K <;> simp [master, h] <;> aesop

theorem master_union {V J : Type*} [DecidableEq V] (K : J → Finset V) (x y : V) :
    (∃ i, master (K i) x = some y) ↔ x = y ∧ ∃ i, y ∈ K i := by
  simp only [master_hit]
  aesop

theorem master_output_count {V : Type*} [DecidableEq V] [Fintype V]
    (K : Finset V) (y : V) :
    (univ.filter (fun x => master K x = some y)).card = if y ∈ K then 1 else 0 := by
  simp_rw [master_hit]
  by_cases h : y ∈ K <;> simp [h, Finset.filter_eq']

/-- Every cover of the complete k-uniform hypergraph on 2k points has
at least k+1 members. -/
theorem full_transversal {V : Type*} [DecidableEq V] [Fintype V]
    (k : ℕ) (size : Fintype.card V = 2 * k) (picked : Finset V)
    (covers : ∀ K : Finset V, K.card = k → ∃ x ∈ K, x ∈ picked) :
    k + 1 ≤ picked.card := by
  by_contra! h
  have large : k ≤ pickedᶜ.card := by rw [card_compl, size]; omega
  obtain ⟨K, hK, hcard⟩ := exists_subset_card_eq large
  obtain ⟨x, hx, hp⟩ := covers K hcard
  exact (mem_compl.mp (hK hx)) hp

/-- One omitted coupon on a finite uniform tape. -/
theorem missing_one {A : Type*} [DecidableEq A] [Fintype A] (a : A) (L : ℕ) :
    (univ.filter (fun f : Fin L → A => ∀ j, f j ≠ a)).card =
      (Fintype.card A - 1) ^ L := by
  classical
  let e : {f : Fin L → A // ∀ j, f j ≠ a} ≃ (Fin L → {x : A // x ≠ a}) :=
    { toFun := fun f j => ⟨f.val j, f.property j⟩
      invFun := fun g => ⟨fun j => (g j).val, fun j => (g j).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi_const]
  congr 1
  apply Fintype.card_subtype_compl

/-- A union bound counts all incomplete tapes without an independence
assumption about the algorithm's eventual number of admissions. -/
theorem missing_any {A : Type*} [DecidableEq A] [Fintype A] (L : ℕ) :
    (univ.filter (fun f : Fin L → A => ∃ a : A, ∀ j, f j ≠ a)).card ≤
      Fintype.card A * (Fintype.card A - 1) ^ L := by
  classical
  let miss := fun a : A => univ.filter (fun f : Fin L → A => ∀ j, f j ≠ a)
  have eqn : univ.filter (fun f : Fin L → A => ∃ a : A, ∀ j, f j ≠ a) =
      univ.biUnion miss := by ext f; simp [miss]
  rw [eqn]
  calc
    _ ≤ ∑ a : A, (miss a).card := card_biUnion_le
    _ = _ := by simp [miss, missing_one]

/-- If all coupon types occur among admissions, feasible outputs hit the
whole family, even when each selection can depend on all later rows. -/
theorem admitted_cover {V A I : Type*} [DecidableEq V] [Fintype I]
    (K : A → Finset V) (label : I → A) (output : I → V)
    (complete : Function.Surjective label) (feasible : ∀ i, output i ∈ K (label i))
    (tau : ℕ) (bound : ∀ H : Finset V, (∀ a, ∃ x ∈ K a, x ∈ H) → tau ≤ H.card) :
    tau ≤ (univ.image output).card := by
  apply bound
  intro a
  obtain ⟨i, rfl⟩ := complete a
  exact ⟨output i, feasible i, mem_image_of_mem output (mem_univ i)⟩

/-- Weighted finite averaging of the inspection / output tradeoff.
The input law and sampler coins can both be included in the world. -/
theorem inspection_tradeoff {W : Type*} [Fintype W] (mass act peek cost bad : W → ℝ)
    (r tau L : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ tau) (hL : 0 ≤ L)
    (hm : ∀ w, 0 ≤ mass w) (norm : ∑ w, mass w = 1)
    (ha : ∀ w, act w ≤ r) (hp : ∀ w, 0 ≤ peek w)
    (hc : ∀ w, 0 ≤ cost w) (hb : ∀ w, 0 ≤ bad w)
    (hit : ∀ w, act w > peek w + L → tau ≤ cost w ∨ 1 ≤ bad w) :
    tau * (∑ w, mass w * act w) ≤ tau * (∑ w, mass w * peek w) + tau * L +
      r * (∑ w, mass w * cost w) + (tau*r) * (∑ w, mass w * bad w) := by
  have point (w : W) : tau * act w ≤ tau * peek w + tau * L +
      r * cost w + tau*r * bad w := by
    by_cases small : act w ≤ peek w + L
    · have h := mul_le_mul_of_nonneg_left small ht
      nlinarith [mul_nonneg hr (hc w), mul_nonneg (mul_nonneg ht hr) (hb w)]
    · have h := mul_le_mul_of_nonneg_left (ha w) ht
      rcases hit w (lt_of_not_ge small) with enough | fail
      · nlinarith [mul_nonneg ht (hp w), mul_nonneg ht hL,
          mul_le_mul_of_nonneg_left enough hr, mul_nonneg (mul_nonneg ht hr) (hb w)]
      · nlinarith [mul_nonneg ht (hp w), mul_nonneg ht hL, mul_nonneg hr (hc w),
          mul_le_mul_of_nonneg_left fail (mul_nonneg ht hr)]
  have sum := Finset.sum_le_sum (s := (univ : Finset W))
    (fun w _ => mul_le_mul_of_nonneg_left (point w) (hm w))
  simp only [mul_add, sum_add_distrib] at sum
  simp only [mul_left_comm (mass _) tau, mul_left_comm (mass _) r,
    mul_left_comm (mass _) (tau*r), ← mul_sum, ← sum_mul, norm, one_mul] at sum
  exact sum

/-- The expected reduction when one proposal resolves several unfinished jobs. -/
noncomputable def harm : ℕ → ℝ
  | 0 => 0
  | n+1 => harm n + 1 / (n+1 : ℝ)

theorem harm_drop (m n : ℕ) (hmn : m ≤ n) :
    (n : ℝ) - m ≤ n * (harm n - harm m) := by
  have aux (j : ℕ) (hmj : m ≤ j) (hjn : j ≤ n) :
      (j : ℝ) - m ≤ n * (harm j - harm m) := by
    induction j, hmj using Nat.le_induction with
    | base => simp
    | succ j _ ih =>
      have h := ih (by omega)
      have hd : (0 : ℝ) < j+1 := by positivity
      have hnj : (j : ℝ) + 1 ≤ n := by exact_mod_cast hjn
      have div : 1 ≤ (n : ℝ) * (1 / (j+1 : ℝ)) := by
        rw [← mul_div_assoc, mul_one, le_div_iff₀ hd]
        linarith
      rw [harm, Nat.cast_succ]
      nlinarith
  exact aux n hmn (le_refl n)

theorem harmonic_drift {W : Type*} [Fintype W] (mass : W → ℝ) (left : W → ℕ)
    (n : ℕ) (hn : 0 < n) (beta : ℝ) (hm : ∀ w, 0 ≤ mass w)
    (norm : ∑ w, mass w = 1) (le_n : ∀ w, left w ≤ n)
    (removed : beta * n ≤ ∑ w, mass w * ((n : ℝ) - left w)) :
    beta + (∑ w, mass w * harm (left w)) ≤ harm n := by
  have pt := Finset.sum_le_sum (s := (univ : Finset W))
    (fun w _ => mul_le_mul_of_nonneg_left (harm_drop (left w) n (le_n w)) (hm w))
  have h := le_trans removed pt
  simp only [mul_left_comm (mass _) (n : ℝ), ← mul_sum, mul_sub,
    sum_sub_distrib, ← sum_mul, norm, one_mul] at h
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ hpos
  nlinarith only [h]

/-- Expected cumulative proposal cost through a bounded number of steps. -/
def work {S W : Type*} [Fintype W] (P : S → W → ℝ) (next : S → W → S)
    (fee : S → ℝ) : ℕ → S → ℝ
  | 0, _ => 0
  | t+1, s => fee s + ∑ w, P s w * work P next fee t (next s w)

/-- A proposal-fee upper bound from the potential at the initial state.
This handles self-loops and transitions resolving any number of jobs. -/
theorem finite_work_bound {S W : Type*} [Fintype W] (P : S → W → ℝ)
    (next : S → W → S) (fee V : S → ℝ) (hP : ∀ s w, 0 ≤ P s w)
    (hV : ∀ s, 0 ≤ V s) (drift : ∀ s, fee s + (∑ w, P s w * V (next s w)) ≤ V s)
    (t : ℕ) (s : S) : work P next fee t s ≤ V s := by
  induction t generalizing s with
  | zero => exact hV s
  | succ t ih =>
    apply le_trans _ (drift s)
    rw [work]
    apply add_le_add_right
    exact Finset.sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (ih _) (hP s w))

/-- Unconditional acceptance at a particular label of an envelope proposal,
including the zero-envelope case. -/
theorem acceptance_mass (q e total : ℝ) (hq : 0 ≤ q) (he : q ≤ e) :
    (e / total) * (q / e) = q / total := by
  by_cases zero : e = 0
  · have : q = 0 := by linarith
    simp [this]
  · field_simp

/-- Two-law splitting at a vertex. 'z' is the sum of child overlaps
and 'a', 'b' are the two excess totals. -/
theorem pair_flow (z a b : ℝ) :
    min (z + a) (z + b) = z + min a b ∧
    min a b + max ((z + a) - (z + b)) 0 = a ∧
    min a b + max ((z + b) - (z + a)) 0 = b := by
  rcases le_total a b with h | h <;> simp [min_def, max_def] <;> split_ifs <;> constructor <;> try constructor <;> linarith

/-- The area under a finite set of monotone lower-tail estimates charges
each realization of the union cost at most once. -/
theorem sum_tail_widths (cut : ℕ → ℝ)
    (start : cut 0 = 0) (c : ℝ) (hc : 0 ≤ c) (k : ℕ) :
    (∑ j ∈ range k, if cut (j+1) ≤ c then cut (j+1) - cut j else 0) ≤ min c (cut k) := by
  induction k with
  | zero => simp [start, hc]
  | succ k ih =>
    rw [sum_range_succ]
    have prev := le_trans ih (min_le_right _ _)
    by_cases h : cut (k+1) ≤ c
    · simp only [h, ↓reduceIte, min_eq_right h]
      linarith
    · simp only [h, ↓reduceIte, add_zero, min_eq_left (le_of_not_ge h)]
      exact le_trans ih (min_le_left _ _)

/-- Average tail widths under any finite weighted law. -/
theorem mean_cost_of_tails {W : Type*} [Fintype W] (mass cost : W → ℝ)
    (hm : ∀ w, 0 ≤ mass w) (hc : ∀ w, 0 ≤ cost w) (k : ℕ)
    (cut : ℕ → ℝ) (start : cut 0 = 0) :
    (∑ j ∈ range k, (cut (j+1) - cut j) *
      ∑ w, (if cut (j+1) ≤ cost w then mass w else 0)) ≤
      ∑ w, mass w * cost w := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro w _
  calc
    _ = mass w * (∑ j ∈ range k,
          if cut (j+1) ≤ cost w then cut (j+1) - cut j else 0) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        split_ifs <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((sum_tail_widths cut start (cost w) (hc w) k).trans (min_le_left _ _)) (hm w)

/-- The jobs of each realized support must all fit in that support's
children. If every k-subset carries k*n such jobs, at least k+1 children
receive n or more jobs. -/
theorem heavy_children {V : Type*} [DecidableEq V] [Fintype V]
    (k n : ℕ) (hk : 0 < k) (size : Fintype.card V = 2*k) (load : V → ℕ)
    (enough : ∀ K : Finset V, K.card = k → k*n ≤ ∑ v ∈ K, load v) :
    k+1 ≤ (univ.filter (fun v => n ≤ load v)).card := by
  apply full_transversal k size
  intro K hK
  by_contra! h
  have small (v) (hv : v ∈ K) : load v < n := by simpa using h v hv
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (hK ▸ hk)
  have strict : (∑ x ∈ K, load x) < ∑ _x ∈ K, n :=
    Finset.sum_lt_sum (fun x hx => (small x hx).le) ⟨v, hv, small v hv⟩
  simp [hK] at strict
  exact (not_lt_of_ge (enough K hK)) strict

/-- Count terminal words by summing disjoint next-letter cylinders.
Prefixes are stored in reverse order. -/
def leafCount {V : Type*} [Fintype V] (hit : List V → ℕ) : ℕ → List V → ℕ
  | 0, u => hit u
  | t+1, u => ∑ v : V, leafCount hit t (v::u)

theorem forced_leaves {V : Type*} [Fintype V] (b : ℕ)
    (heavy : ℕ → List V → Prop) [∀ t, DecidablePred (heavy t)]
    (hit : List V → ℕ) (base : ∀ u, heavy 0 u → 1 ≤ hit u)
    (split : ∀ t u, heavy (t+1) u →
      b ≤ (univ.filter (fun v : V => heavy t (v::u))).card)
    (t : ℕ) (u : List V) (hu : heavy t u) : b^t ≤ leafCount hit t u := by
  induction t generalizing u with
  | zero => simpa [leafCount] using base u hu
  | succ t ih =>
    let S := univ.filter (fun v : V => heavy t (v::u))
    have cap : b ≤ S.card := split t u hu
    calc
      b^(t+1) = b * b^t := pow_succ' _ _
      _ ≤ S.card * b^t := Nat.mul_le_mul_right _ cap
      _ = ∑ _v ∈ S, b^t := by simp
      _ ≤ ∑ v ∈ S, leafCount hit t (v::u) := by
        apply Finset.sum_le_sum
        intro v hv
        exact ih _ (mem_filter.mp hv).2
      _ ≤ leafCount hit (t+1) u := by
        rw [leafCount]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ S)

def allowedWords {V : Type*} (row : List V → Finset V) : ℕ → List V → ℕ
  | 0, _ => 1
  | t+1, u => ∑ v ∈ row u, allowedWords row t (v::u)

theorem regular_word_count {V : Type*} (row : List V → Finset V)
    (k : ℕ) (size : ∀ u, (row u).card = k) (h : ℕ) (u : List V) :
    allowedWords row h u = k^h := by
  induction h generalizing u with
  | zero => simp [allowedWords]
  | succ h ih => simp [allowedWords, ih, size, pow_succ']

#print axioms regular_word_count
#print axioms heavy_children
#print axioms forced_leaves
#print axioms mean_cost_of_tails
#print axioms acceptance_mass
#print axioms pair_flow
#print axioms harmonic_drift
#print axioms finite_work_bound
#print axioms master_output_count
#print axioms master_union
#print axioms full_transversal
#print axioms missing_any
#print axioms admitted_cover
#print axioms inspection_tradeoff
end SharedTree
