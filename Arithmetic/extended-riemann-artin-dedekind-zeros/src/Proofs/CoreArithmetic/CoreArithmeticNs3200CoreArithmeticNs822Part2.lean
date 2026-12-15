module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs3200MatrixEq1500Part2

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs3200
open MatrixLinearNs110

variable {A : MatrixLinearNs110}

def CoreArithmeticNs822 (u : MatrixLinearNs62 A) (h : ℝ) : Prop :=
  ∃ (μ : Type) (_ : Fintype μ) (U : μ → A.M.Sub Unit) (hU : ∀ j, U j ∈ A.IsAbsExistsPred4),
    IsSubmoduleIffPred (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) (matrix_linear_prop_lem_1896 fun j => convex_measure_eq_lem_6330 (hU j)) = u ∧
      ∑ j, Real.binEntropy (ConvexMeasureNs826.matrixLinearDef_900 (U j)) = h

theorem CoreArithmeticNs822.mvpoly_poly_eq_lem_20 : CoreArithmeticNs822 (0 : MatrixLinearNs62 A) 0 :=
  ⟨Empty, inferInstance, Empty.elim, (·.elim), core_arithmetic_eq_zero_lem_534 _, by simp⟩

theorem CoreArithmeticNs822.matrix_linear_eq_lem_192 {U : A.M.Sub Unit} (hU : U ∈ A.IsAbsExistsPred4) :
    CoreArithmeticNs822 (IsSubmoduleIffPred U (convex_measure_eq_lem_6330 hU)) (Real.binEntropy (ConvexMeasureNs826.matrixLinearDef_900 U)) :=
  ⟨Unit, inferInstance, fun _ => U, fun _ => hU,
    core_arithmetic_eq_lem_25524 (CoreArithmeticNs170.Sub.ext fun _ => by rw [ConvexMeasureNs2026.matrix_linear_iff_lem_502, Unique.forall_iff]) _ _, by simp⟩

theorem CoreArithmeticNs822.add {u u' : MatrixLinearNs62 A} {h h' : ℝ} (hu : CoreArithmeticNs822 u h) (hu' : CoreArithmeticNs822 u' h') :
    CoreArithmeticNs822 (u + u') (h + h') := by
  obtain ⟨μ, _, U, hU, rfl, rfl⟩ := hu
  obtain ⟨μ', _, U', hU', rfl, rfl⟩ := hu'
  exact ⟨μ ⊕ μ', inferInstance, Sum.elim U U', Sum.forall.2 ⟨hU, hU'⟩,
    core_arithmetic_eq_lem_25524 (CoreArithmeticNs3200.matrix_linear_eq_lem_8098 U U') _ _, Fintype.sum_sum_type _⟩

theorem CoreArithmeticNs822.polynomial_rings_eq_zero_lem_4 {u : MatrixLinearNs62 A} {h : ℝ} (hu : CoreArithmeticNs822 u h) (n : ℕ) : CoreArithmeticNs822 (n • u) (n * h) := by
  induction n with
  | zero => simpa using CoreArithmeticNs822.mvpoly_poly_eq_lem_20
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add hu

theorem CoreArithmeticNs112.core_arithmetic_le_lem_92 {a b u t : MatrixLinearNs62 A} {v h : ℝ} (complex_analytic_eq_lem_858 : CoreArithmeticNs112 a b v) (hu : CoreArithmeticNs822 u h)
    (e : b + u = a + t) : v ≤ h := by
  obtain ⟨p, rfl, rfl, core_arithmetic_eq_lem_15176⟩ := complex_analytic_eq_lem_858
  obtain ⟨μ, _, U, hU, rfl, rfl⟩ := hu
  induction t using MatrixLinearNs62.propIndicator with | _ θ T hT
  obtain ⟨f, hf⟩ := core_arithmetic_eq_lem_344.1 e
  have hc := (⟨p.S, p.word, p.g, p.inj, Real.log p.R, fun k i hk => by
    refine Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 hk)) ?_
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast p.bound k i, U, hU, T, f, hf⟩ : ConvexMeasureNs8 A _ _ _ _ _).convex_measure_le_lem_3544
  simp only [ConvexMeasureNs8.wittSubspaceDef_534] at hc
  simp only [PolynomialRingsNs52.val] at core_arithmetic_eq_lem_15176
  linarith

theorem core_arithmetic_eq_lem_880 {M : Type*} [AddCommMonoid M] {x y c : M} (e : x + c = y + c)
    (n : ℕ) : n • x + c = n • y + c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, add_right_comm, ih, add_assoc, add_comm c x, e, ← add_assoc]

theorem CoreArithmeticNs112.core_arithmetic_le_lem_5142 {a b u t c : MatrixLinearNs62 A} {v h : ℝ} (complex_analytic_eq_lem_858 : CoreArithmeticNs112 a b v) (hu : CoreArithmeticNs822 u h)
    (e : b + u + c = a + t + c) : v ≤ h := by
  obtain ⟨w, hw⟩ := CoreArithmeticNs112.core_arithmetic_eq_lem_114 c
  have key (n : ℕ) : n * v + w ≤ n * h := by
    refine ((complex_analytic_eq_lem_858.polynomial_rings_eq_zero_lem_4 n).add hw).core_arithmetic_le_lem_92 (hu.polynomial_rings_eq_zero_lem_4 n) (t := n • t) ?_
    have := core_arithmetic_eq_lem_880 e n
    rw [nsmul_add, nsmul_add] at this
    convert this using 1 <;> abel
  by_contra hlt
  push_neg at hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (-w / (v - h))
  rw [div_lt_iff₀ (sub_pos.2 hlt), mul_sub] at hn
  linarith [key n]

abbrev PolynomialRingsNs712 (A : MatrixLinearNs110) : Type 1 := Algebra.GrothendieckAddGroup (MatrixLinearNs62 A)
abbrev matrixLinearDef_1292 : MatrixLinearNs62 A →+ PolynomialRingsNs712 A := Algebra.GrothendieckAddGroup.of

theorem core_arithmetic_iff_lem_146 {a b : MatrixLinearNs62 A} : matrixLinearDef_1292 a = matrixLinearDef_1292 b ↔ ∃ c, a + c = b + c :=
  (AddLocalization.addMonoidOf ⊤).eq_iff_exists.trans
    ⟨fun ⟨c, h⟩ => ⟨c, by rwa [add_comm, add_comm b]⟩,
      fun ⟨c, h⟩ => ⟨⟨c, AddSubmonoid.mem_top c⟩, by rwa [add_comm, add_comm _ b]⟩⟩

def CoreArithmeticNs374 (x : PolynomialRingsNs712 A) (γ : ℝ) : Prop :=
  ∃ a b u t v h, CoreArithmeticNs112 a b v ∧ CoreArithmeticNs822 u h ∧ x = matrixLinearDef_1292 b + matrixLinearDef_1292 u - (matrixLinearDef_1292 a + matrixLinearDef_1292 t) ∧ γ ≤ v - h

theorem CoreArithmeticNs374.mvpoly_poly_eq_lem_20 : CoreArithmeticNs374 (0 : PolynomialRingsNs712 A) 0 :=
  ⟨0, 0, 0, 0, 0, 0, CoreArithmeticNs112.mvpoly_poly_eq_lem_20, CoreArithmeticNs822.mvpoly_poly_eq_lem_20, by simp, by simp⟩

theorem CoreArithmeticNs374.add {x y : PolynomialRingsNs712 A} {γ δ : ℝ} (hx : CoreArithmeticNs374 x γ) (hy : CoreArithmeticNs374 y δ) :
    CoreArithmeticNs374 (x + y) (γ + δ) := by
  obtain ⟨a, b, u, t, v, h, complex_analytic_eq_lem_858, hu, rfl, hγ⟩ := hx
  obtain ⟨a', b', u', t', v', h', h_step_hyp_44972, hu', rfl, hδ⟩ := hy
  exact ⟨a + a', b + b', u + u', t + t', v + v', h + h', complex_analytic_eq_lem_858.add h_step_hyp_44972, hu.add hu',
    by simp only [map_add]; abel, by linarith⟩

theorem CoreArithmeticNs374.polynomial_rings_eq_zero_lem_4 {x : PolynomialRingsNs712 A} {γ : ℝ} (hx : CoreArithmeticNs374 x γ) (n : ℕ) : CoreArithmeticNs374 (n • x) (n * γ) := by
  induction n with
  | zero => simpa using CoreArithmeticNs374.mvpoly_poly_eq_lem_20
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add hx

theorem CoreArithmeticNs374.polynomial_rings_le_of_nat_deg_lem {a b : MatrixLinearNs62 A} {v : ℝ} (h : CoreArithmeticNs112 a b v) : CoreArithmeticNs374 (matrixLinearDef_1292 b - matrixLinearDef_1292 a) v :=
  ⟨a, b, 0, 0, v, 0, h, CoreArithmeticNs822.mvpoly_poly_eq_lem_20, by simp, by simp⟩

theorem CoreArithmeticNs374.core_arithmetic_eq_lem_5888 {u : MatrixLinearNs62 A} {h : ℝ} (hu : CoreArithmeticNs822 u h) : CoreArithmeticNs374 (matrixLinearDef_1292 u) (-h) :=
  ⟨0, 0, u, 0, 0, h, CoreArithmeticNs112.mvpoly_poly_eq_lem_20, hu, by simp, by simp⟩

theorem CoreArithmeticNs374.mvpoly_poly_eq_lem_14 (t : MatrixLinearNs62 A) : CoreArithmeticNs374 (-matrixLinearDef_1292 t) 0 :=
  ⟨0, 0, 0, t, 0, 0, CoreArithmeticNs112.mvpoly_poly_eq_lem_20, CoreArithmeticNs822.mvpoly_poly_eq_lem_20, by simp, by simp⟩

theorem CoreArithmeticNs374.convex_measure_le_lem_44 {γ : ℝ} (h : CoreArithmeticNs374 (0 : PolynomialRingsNs712 A) γ) : γ ≤ 0 := by
  obtain ⟨a, b, u, t, v, h', complex_analytic_eq_lem_858, hu, e, hγ⟩ := h
  rw [eq_comm, sub_eq_zero, ← map_add, ← map_add, core_arithmetic_iff_lem_146] at e
  obtain ⟨c, hc⟩ := e
  linarith [complex_analytic_eq_lem_858.core_arithmetic_le_lem_5142 hu hc]

end PlacedTensorLiouville.CoreArithmeticNs3200
