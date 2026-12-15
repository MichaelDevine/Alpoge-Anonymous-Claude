module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs3200MatrixEq1500

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs3200
open MatrixLinearNs110

variable {A : MatrixLinearNs110}

def CoreArithmeticNs822 (u : MatrixLinearNs62 A) (h : ℝ) : Prop :=
  ∃ (μ : Type) (_ : Fintype μ) (U : μ → A.M.Sub Unit) (hU : ∀ j, U j ∈ A.IsAbsExistsPred4),
    IsSubmoduleIffPred (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) (matrix_linear_prop_lem_1896 fun j => convex_measure_eq_lem_6330 (hU j)) = u ∧ ∑ j, Real.binEntropy (ConvexMeasureNs826.matrixLinearDef_900 (U j)) = h

theorem CoreArithmeticNs822.mvpoly_poly_eq_lem_20 : CoreArithmeticNs822 (0 : MatrixLinearNs62 A) 0 :=
  ⟨Empty, inferInstance, Empty.elim, fun j => j.elim, core_arithmetic_eq_zero_lem_534 _, by simp⟩

theorem CoreArithmeticNs822.matrix_linear_eq_lem_192 {U : A.M.Sub Unit} (hU : U ∈ A.IsAbsExistsPred4) :
    CoreArithmeticNs822 (IsSubmoduleIffPred U (convex_measure_eq_lem_6330 hU)) (Real.binEntropy (ConvexMeasureNs826.matrixLinearDef_900 U)) :=
  ⟨Unit, inferInstance, fun _ => U, fun _ => hU, core_arithmetic_eq_lem_25524 (matrix_linear_eq_lem_11104 U) _ _, by simp⟩

theorem CoreArithmeticNs822.add {u u' : MatrixLinearNs62 A} {h h' : ℝ} (hu : CoreArithmeticNs822 u h) (hu' : CoreArithmeticNs822 u' h') : CoreArithmeticNs822 (u + u') (h + h') := by
  obtain ⟨μ, _, U, hU, rfl, rfl⟩ := hu
  obtain ⟨μ', _, U', hU', rfl, rfl⟩ := hu'
  exact ⟨μ ⊕ μ', inferInstance, Sum.elim U U', Sum.rec hU hU', core_arithmetic_eq_lem_25524 (matrix_linear_eq_lem_8098 U U') _ _,
    Fintype.sum_sum_type _⟩

theorem CoreArithmeticNs822.polynomial_rings_eq_zero_lem_4 {u : MatrixLinearNs62 A} {h : ℝ} (hu : CoreArithmeticNs822 u h) (n : ℕ) : CoreArithmeticNs822 (n • u) (n * h) := by
  induction n with
  | zero => simpa using CoreArithmeticNs822.mvpoly_poly_eq_lem_20
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add hu

theorem CoreArithmeticNs112.core_arithmetic_le_lem_92 {a b u t : MatrixLinearNs62 A} {v h : ℝ} (complex_analytic_eq_lem_858 : CoreArithmeticNs112 a b v) (hu : CoreArithmeticNs822 u h) (e : b + u = a + t) : v ≤ h := by
  obtain ⟨p, rfl, rfl, core_arithmetic_eq_lem_15176⟩ := complex_analytic_eq_lem_858
  obtain ⟨μ, _, U, hU, rfl, rfl⟩ := hu
  induction t using MatrixLinearNs62.propIndicator with | _ θ T hT
  obtain ⟨f, hf⟩ := core_arithmetic_eq_lem_344.1 e
  have hb (k i) (h : p.g k i ≠ 0) : Real.log |(p.g k i : ℝ)| ≤ Real.log p.R := by
    refine Real.log_le_log (abs_pos.2 (by exact_mod_cast h)) ?_
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast p.bound k i
  have h := ConvexMeasureNs8.convex_measure_le_lem_3544 ⟨p.S, p.word, p.g, p.inj, Real.log p.R, hb, U, hU, T, f, hf⟩
  change p.val - _ ≤ 0 at h
  linarith

theorem core_arithmetic_eq_lem_880 {M : Type*} [AddCommMonoid M] {x y c : M} (e : x + c = y + c) (n : ℕ) :
    n • x + c = n • y + c := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul, add_assoc, e, add_left_comm, ih, add_left_comm, add_assoc]

theorem CoreArithmeticNs112.core_arithmetic_le_lem_5142 {a b u t c : MatrixLinearNs62 A} {v h : ℝ} (complex_analytic_eq_lem_858 : CoreArithmeticNs112 a b v) (hu : CoreArithmeticNs822 u h)
    (e : b + u + c = a + t + c) : v ≤ h := by
  obtain ⟨w, hw⟩ := CoreArithmeticNs112.core_arithmetic_eq_lem_114 c
  have key (n : ℕ) : n * v + w ≤ n * h := by
    refine ((complex_analytic_eq_lem_858.polynomial_rings_eq_zero_lem_4 n).add hw).core_arithmetic_le_lem_92 (t := n • t) (hu.polynomial_rings_eq_zero_lem_4 n) ?_
    have h₁ := core_arithmetic_eq_lem_880 e n
    rw [nsmul_add, nsmul_add] at h₁
    rw [add_right_comm, h₁, add_right_comm]
  by_contra hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (-w / (v - h))
  rw [div_lt_iff₀ (by linarith)] at hn
  linarith [key n]

abbrev PolynomialRingsNs712 (A : MatrixLinearNs110) : Type 1 := Algebra.GrothendieckAddGroup (MatrixLinearNs62 A)
abbrev matrixLinearDef_1292 : MatrixLinearNs62 A →+ PolynomialRingsNs712 A := Algebra.GrothendieckAddGroup.of

theorem core_arithmetic_iff_lem_146 {a b : MatrixLinearNs62 A} : matrixLinearDef_1292 a = matrixLinearDef_1292 b ↔ ∃ c, a + c = b + c := by
  have h := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (MatrixLinearNs62 A))).eq_iff_exists (x := a) (y := b)
  refine h.trans ⟨fun ⟨c, e⟩ => ⟨c, ?_⟩, fun ⟨c, e⟩ => ⟨⟨c, trivial⟩, ?_⟩⟩
  · rwa [add_comm a, add_comm b]
  · rwa [add_comm a, add_comm b] at e

def CoreArithmeticNs374 (x : PolynomialRingsNs712 A) (γ : ℝ) : Prop :=
  ∃ a b u t v h, CoreArithmeticNs112 a b v ∧ CoreArithmeticNs822 u h ∧ x = matrixLinearDef_1292 b + matrixLinearDef_1292 u - (matrixLinearDef_1292 a + matrixLinearDef_1292 t) ∧ γ ≤ v - h

theorem CoreArithmeticNs374.mvpoly_poly_eq_lem_20 : CoreArithmeticNs374 (0 : PolynomialRingsNs712 A) 0 := ⟨0, 0, 0, 0, 0, 0, .mvpoly_poly_eq_lem_20, .mvpoly_poly_eq_lem_20, by simp, by simp⟩

theorem CoreArithmeticNs374.add {x y : PolynomialRingsNs712 A} {γ δ : ℝ} (hx : CoreArithmeticNs374 x γ) (hy : CoreArithmeticNs374 y δ) : CoreArithmeticNs374 (x + y) (γ + δ) := by
  obtain ⟨a, b, u, t, v, h, h₁, h₂, rfl, h₃⟩ := hx
  obtain ⟨a', b', u', t', v', h', h₁', h₂', rfl, h₃'⟩ := hy
  refine ⟨_, _, _, t + t', _, _, h₁.add h₁', h₂.add h₂', ?_, by linarith⟩
  simp only [map_add]
  abel

theorem CoreArithmeticNs374.polynomial_rings_eq_zero_lem_4 {x : PolynomialRingsNs712 A} {γ : ℝ} (hx : CoreArithmeticNs374 x γ) (n : ℕ) : CoreArithmeticNs374 (n • x) (n * γ) := by
  induction n with
  | zero => simpa using CoreArithmeticNs374.mvpoly_poly_eq_lem_20
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add hx

theorem CoreArithmeticNs374.polynomial_rings_le_of_nat_deg_lem {a b : MatrixLinearNs62 A} {v : ℝ} (h : CoreArithmeticNs112 a b v) : CoreArithmeticNs374 (matrixLinearDef_1292 b - matrixLinearDef_1292 a) v :=
  ⟨a, b, 0, 0, v, 0, h, .mvpoly_poly_eq_lem_20, by simp, by simp⟩

theorem CoreArithmeticNs374.core_arithmetic_eq_lem_5888 {u : MatrixLinearNs62 A} {h : ℝ} (hu : CoreArithmeticNs822 u h) : CoreArithmeticNs374 (matrixLinearDef_1292 u) (-h) :=
  ⟨0, 0, u, 0, 0, h, .mvpoly_poly_eq_lem_20, hu, by simp, by simp⟩

theorem CoreArithmeticNs374.mvpoly_poly_eq_lem_14 (t : MatrixLinearNs62 A) : CoreArithmeticNs374 (-matrixLinearDef_1292 t) 0 := ⟨0, 0, 0, t, 0, 0, .mvpoly_poly_eq_lem_20, .mvpoly_poly_eq_lem_20, by simp, by simp⟩

theorem CoreArithmeticNs374.convex_measure_le_lem_44 {γ : ℝ} (h : CoreArithmeticNs374 (0 : PolynomialRingsNs712 A) γ) : γ ≤ 0 := by
  obtain ⟨a, b, u, t, v, h, h₁, h₂, e, h₃⟩ := h
  rw [eq_comm, sub_eq_zero, ← map_add, ← map_add, core_arithmetic_iff_lem_146] at e
  obtain ⟨c, e⟩ := e
  linarith [h₁.core_arithmetic_le_lem_5142 h₂ e]

end PlacedTensorLiouville.CoreArithmeticNs3200
