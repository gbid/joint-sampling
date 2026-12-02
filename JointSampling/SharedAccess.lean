import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

namespace SharedAccess
open Finset

abbrev J := Fin 3
abbrev Out := J → Option J
abbrev Tape := Fin 5 × J × Bool

def active (o : Out) := (univ.filter (fun i => (o i).isSome)).card
def cost (o : Out) := (univ.filter (fun y => ∃ i, o i = some y)).card
def visit (o : Out) : ℕ := if active o = 0 then 0 else 1

/-- Job i in the triangle is allowed both labels other than i. -/
theorem triangle_capacity : ∀ o : Out, (∀ i, o i ≠ some i) →
    active o ≤ cost o + visit o ∧ active o ≤ 2 * cost o := by decide

/-- Averaging capacity gives C_T ≥ 2-q; on the identical instance C_I ≥ q. -/
theorem sharp_lower (q cI cT : ℝ) (hI : q ≤ cI) (hT : 2 ≤ cT + q) :
    (6/5 : ℝ) ≤ max (cI / (2/3)) cT := by
  by_cases h : q ≥ 4/5
  · exact le_max_of_le_left (by linarith)
  · exact le_max_of_le_right (by linarith)

def choose (t : Tape) (i : J) : Bool :=
  t.1 != 0 && (t.1.val ≥ 3 || i != t.2.1)

def identical (t : Tape) (i : J) : Option J :=
  if choose t i then some (if t.2.2 then 1 else 0) else none

def triangle (t : Tape) (i : J) : Option J :=
  if choose t i then
    some (if i = t.2.1 then i + (if t.2.2 then 1 else 2) else t.2.1)
  else none

def countOutput (f : Tape → Out) (i : J) (y : Option J) :=
  (univ.filter (fun t => f t i = y)).card

theorem tape_card : Fintype.card Tape = 30 := by decide

theorem identical_exact : ∀ i y, countOutput identical i y =
    (if y = some 2 then 0 else 10) := by decide

theorem triangle_exact : ∀ i y, countOutput triangle i y =
    (if y = some i then 0 else 10) := by decide

theorem same_admissions : ∀ t i, (identical t i).isSome = (triangle t i).isSome := by decide

theorem identical_cost : ∑ t : Tape, cost (identical t) = 24 := by decide
theorem triangle_cost : ∑ t : Tape, cost (triangle t) = 36 := by decide

def fullIdentical (z : J) (_i : J) : Option J := if z = 2 then none else some z
def fullTriangle (z i : J) : Option J := if z = i then none else some z
theorem offline_identical_cost : ∑ z : J, cost (fullIdentical z) = 2 := by decide
theorem offline_triangle_cost : ∑ z : J, cost (fullTriangle z) = 3 := by decide
theorem offline_identical_exact : ∀ (i : J) (y : Option J),
    (univ.filter (fun z => fullIdentical z i = y)).card = (if y = some 2 then 0 else 1) := by decide
theorem offline_triangle_exact : ∀ (i : J) (y : Option J),
    (univ.filter (fun z => fullTriangle z i = y)).card = (if y = some i then 0 else 1) := by decide

theorem exp_hit (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t * (1 - Real.exp (-1)) ≤ 1 - Real.exp (-t) := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (sub_nonneg.mpr ht') ht (show (1-t) + t = 1 by ring)
  simp [smul_eq_mul] at h
  linarith

theorem finite_miss (m : ℕ) (a x : ℝ) (ha' : a ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (1-x)^m * (1-a*x) ≤ Real.exp (-((m:ℝ)+a)*x) := by
  have hxExp : 1-x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have haExp : 1-a*x ≤ Real.exp (-(a*x)) := by linarith [Real.add_one_le_exp (-(a*x))]
  have h := mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr hx') hxExp m) haExp
    (by nlinarith [mul_le_mul ha' hx' hx (by norm_num : (0:ℝ) ≤ 1)] : 0 ≤ 1 - a*x)
    (by positivity)
  rw [← Real.exp_nat_mul, ← Real.exp_add] at h
  convert h using 2
  ring

/-- The gate proof only needs nonnegative query cost, the pilot charge, and OPT ≥ p. -/
theorem gate_cost (p opt q m e c : ℝ) (hp : 0 < p) (hopt : p ≤ opt)
    (he : 0 < e) (hq : q = p / e) (hm : m = 1 / p)
    (hc : c ≤ q + q * m * opt) : c ≤ (2 / e) * opt := by
  subst q m
  have eqn : p / e * (1 / p) = 1 / e := by field_simp
  rw [eqn] at hc
  have h := div_le_div_of_nonneg_right hopt he.le
  simp only [div_eq_mul_inv] at *
  nlinarith

#print axioms exp_hit
#print axioms finite_miss
#print axioms triangle_capacity
#print axioms sharp_lower
#print axioms identical_exact
#print axioms triangle_exact
#print axioms identical_cost
#print axioms triangle_cost
#print axioms gate_cost
end SharedAccess
