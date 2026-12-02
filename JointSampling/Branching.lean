import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace SharedBranching
open Finset

/-- Each job's equipartition classifies each group/label tape by a slot. -/
def offline {I G S Y : Type*} (cell : I → G → Y → S) (i : I) (z : G × Y) :
    (G × S) × Y := ((z.1, cell i z.1 z.2), z.2)

theorem offline_hit {I G S Y : Type*} (cell : I → G → Y → S) (i : I)
    (z : G × Y) (h : G) (s : S) (x : Y) :
    offline cell i z = ((h,s),x) ↔ z = (h,x) ∧ cell i h x = s := by
  rcases z with ⟨h',x'⟩
  simp only [offline, Prod.mk.injEq]
  aesop

theorem offline_marginal {I G S Y : Type*} [Fintype G] [Fintype Y]
    [DecidableEq G] [DecidableEq S] [DecidableEq Y] (cell : I → G → Y → S) (i : I)
    (h : G) (s : S) (x : Y) :
    (univ.filter (fun z => offline cell i z = ((h,s),x))).card =
      if cell i h x = s then 1 else 0 := by
  simp_rw [offline_hit]
  by_cases e : cell i h x = s <;> simp [e, filter_eq']

theorem offline_cost {I G S Y : Type*} [Fintype I] [Fintype S]
    [DecidableEq G] [DecidableEq S] [DecidableEq Y] (cell : I → G → Y → S) (z : G × Y) :
    (univ.image (fun i => offline cell i z)).card ≤ Fintype.card S := by
  have sub : (univ.image (fun i => offline cell i z)) ⊆
      (univ.image (fun s : S => ((z.1,s),z.2))) := by
    intro w hw
    obtain ⟨i, -, rfl⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨cell i z.1 z.2, mem_univ _, rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans (by simp))

noncomputable def harm : ℕ → ℝ
  | 0 => 0
  | k+1 => harm k + 1/((k:ℝ)+1)

/-- If b of a+b unresolved jobs finish, the harmonic potential pays at least
b/k provided the initial count is at most k. -/
theorem harm_drop (a b k : ℕ) (bound : a+b ≤ k) :
    (b:ℝ)/k ≤ harm (a+b) - harm a := by
  induction b with
  | zero => simp
  | succ b ih =>
    have prev := ih (by omega)
    have hden : 0 < (a:ℝ) + b + 1 := by positivity
    have hbound : (a:ℝ) + b + 1 ≤ k := by exact_mod_cast bound
    have hinv := one_div_le_one_div_of_le hden hbound
    rw [Nat.add_succ]
    change ((b+1:ℕ):ℝ)/k ≤ harm (a+b) + 1/(((a+b:ℕ):ℝ)+1) - harm a
    push_cast
    rw [add_div]
    linarith

/-- Pairing hidden bijections proves exact exchangeability of two unused
slot IDs after an inspected name-to-slot history, even if the next name is
a function of that history. -/
def freshSlotEquiv {N S K : Type*} [DecidableEq S]
    (seenName : K → N) (seenSlot : K → S) (next : N) (u v : S)
    (hu : ∀ k, seenSlot k ≠ u) (hv : ∀ k, seenSlot k ≠ v) :
    {f : N ≃ S // (∀ k, f (seenName k) = seenSlot k) ∧ f next = u} ≃
    {f : N ≃ S // (∀ k, f (seenName k) = seenSlot k) ∧ f next = v} where
  toFun f := ⟨f.val.trans (Equiv.swap u v), by
    constructor
    · intro k
      simp [f.property.1 k, Equiv.swap_apply_of_ne_of_ne (hu k) (hv k)]
    · simp [f.property.2]⟩
  invFun f := ⟨f.val.trans (Equiv.swap u v), by
    constructor
    · intro k
      simp [f.property.1 k, Equiv.swap_apply_of_ne_of_ne (hu k) (hv k)]
    · simp [f.property.2]⟩
  left_inv f := by
    apply Subtype.ext
    ext x
    simp
  right_inv f := by
    apply Subtype.ext
    ext x
    simp

theorem freshSlotCount {N S K : Type*} [Fintype N] [Fintype S] [Fintype K]
    [DecidableEq N] [DecidableEq S]
    (seenName : K → N) (seenSlot : K → S) (next : N) (u v : S)
    (hu : ∀ k, seenSlot k ≠ u) (hv : ∀ k, seenSlot k ≠ v) :
    Fintype.card {f : N ≃ S // (∀ k, f (seenName k) = seenSlot k) ∧ f next = u} =
    Fintype.card {f : N ≃ S // (∀ k, f (seenName k) = seenSlot k) ∧ f next = v} :=
  Fintype.card_congr (freshSlotEquiv seenName seenSlot next u v hu hv)

/-- The factor cost of exposing one more forbidden label without replacement. -/
theorem avoid_step (g d j u : ℝ) (hg : 1 < g) (hd : j < d)
    (bound : j ≤ u * ((g-1)*(d-j))) :
    (1-1/g)*(1-u) ≤ (d-d/g-j)/(d-j) := by
  have hg0 : 0 < g := by linarith
  have hden : 0 < d-j := by linarith
  apply (le_div_iff₀ hden).mpr
  apply (mul_le_mul_iff_right₀ hg0).mp
  field_simp
  nlinarith

/-- Every length-t configuration with no repeated group misses an independent
job with at least the indicated probability, given the per-step lower bounds. -/
theorem avoid_product {T : Type*} [Fintype T] (w : T → ℝ) (b e : ℝ)
    (hb : 0 ≤ b) (he : 0 ≤ 1-e) (hw : ∀ i, b*(1-e) ≤ w i) :
    b^(Fintype.card T)*(1-e)^(Fintype.card T) ≤ ∏ i, w i := by
  rw [← mul_pow]
  simpa using (prod_le_prod₀ (s := (univ : Finset T))
    (fun _ _ => mul_nonneg hb he) (fun i _ => hw i))

/-- If every job independently misses a fixed configuration with probability
at least a, then the all-covered probability has this exponential bound. -/
theorem all_hit (a : ℝ) (ha : a ≤ 1) (r : ℕ) :
    (1-a)^r ≤ Real.exp (-(r:ℝ)*a) := by
  have h : 1-a ≤ Real.exp (-a) := by linarith [Real.add_one_le_exp (-a)]
  have p := pow_le_pow_left₀ (sub_nonneg.mpr ha) h r
  rw [← Real.exp_nat_mul] at p
  convert p using 2
  ring

/-- Each inspected branch either emitted a paid path or needed a preview. -/
theorem inspection_count {B Y : Type*} [DecidableEq B] [DecidableEq Y]
    (inspected previews : Finset B) (paths : Finset (B × Y))
    (accounted : inspected ⊆ previews ∪ paths.image Prod.fst) :
    inspected.card ≤ previews.card + paths.card := by
  calc
    inspected.card ≤ (previews ∪ paths.image Prod.fst).card := card_le_card accounted
    _ ≤ previews.card + (paths.image Prod.fst).card := card_union_le _ _
    _ ≤ previews.card + paths.card := Nat.add_le_add_left card_image_le _

/-- On a cheap feasible run whose padded inspection prefix has no repeated
group, the emitted paths themselves give a small cover using at most one
branch from each group. Multiple labels in that branch are permitted. -/
theorem cheap_cover {I B G Y : Type*} [DecidableEq B] [DecidableEq Y]
    (group : B → G) (supported : I → B × Y → Prop)
    (inspectedNames : Finset B) (paths : Finset (B × Y)) (t : ℕ)
    (budget : paths.card ≤ t)
    (entered : ∀ p ∈ paths, p.1 ∈ inspectedNames)
    (noRepeat : ∀ b ∈ inspectedNames, ∀ c ∈ inspectedNames, group b = group c → b = c)
    (feasible : ∀ i, ∃ p ∈ paths, supported i p) :
    ∃ H : Finset (B × Y), H.card ≤ t ∧ (∀ i, ∃ p ∈ H, supported i p) ∧
      ∀ p ∈ H, ∀ q ∈ H, group p.1 = group q.1 → p.1 = q.1 := by
  refine ⟨paths, budget, feasible, ?_⟩
  intro p hp q hq h
  exact noRepeat p.1 (entered p hp) q.1 (entered q hq) h

/-- Weighted aggregation of the two bad events does not assume independence. -/
theorem cost_from_events {W : Type*} [Fintype W] (mass cost collision cover : W → ℝ)
    (t : ℝ) (ht : 0 ≤ t) (hm : ∀ w, 0 ≤ mass w) (norm : ∑ w, mass w = 1)
    (hc : ∀ w, 0 ≤ cost w) (hr : ∀ w, 0 ≤ collision w) (hv : ∀ w, 0 ≤ cover w)
    (cheap : ∀ w, cost w ≤ t → 1 ≤ collision w + cover w) :
    t*(1-(∑ w, mass w*collision w)-(∑ w, mass w*cover w)) ≤ ∑ w, mass w*cost w := by
  have h (w : W) : t ≤ cost w + t*collision w + t*cover w := by
    by_cases small : cost w ≤ t
    · nlinarith [mul_le_mul_of_nonneg_left (cheap w small) ht, hc w]
    · nlinarith [mul_nonneg ht (hr w), mul_nonneg ht (hv w)]
  have hsum := sum_le_sum (s := (univ : Finset W))
    (fun w _ => mul_le_mul_of_nonneg_left (h w) (hm w))
  simp only [mul_add, sum_add_distrib, mul_left_comm (mass _) t, ← mul_sum,
    ← sum_mul, norm, one_mul] at hsum
  linarith

#print axioms inspection_count
#print axioms cheap_cover
#print axioms harm_drop
#print axioms freshSlotCount
#print axioms offline_marginal
#print axioms offline_cost
#print axioms avoid_step
#print axioms avoid_product
#print axioms all_hit
#print axioms cost_from_events
end SharedBranching
