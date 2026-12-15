import Proofs.CoreArithmetic.CoreArithmeticNs2360LinearRecurrenceLe
import Proofs.MatrixLinear.MatrixLinearNs766CoreArithmeticEq
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties.CoreArithmeticNs3214.CoreArithmeticNs2360
open MatrixLinearNs766
variable {n N : ℕ} {p p' : E n → E N} {y : E n}

theorem polynomial_rings_eq_lem_2 {x : E N} (x0 : x ≠ 0) (u : E N) : 0 ≤ tensorLiouvilleDef_162 x u u := by
  by_cases h : ∀ a : ℂ, a • x + u ≠ 0
  · exact (MatrixLinearNs766.nat_deg_exists_lem_2 x0 h).le
  · obtain ⟨a, z⟩ := not_forall.1 h
    have e := MatrixLinearNs766.core_arithmetic_eq_lem_90 one_ne_zero x0 u u a a
    rw [one_smul, one_smul, add_comm, not_not.1 z] at e
    rw [← e]
    simp [tensorLiouvilleDef_162, tensorLiouvilleDef_126]

theorem matrix_linear_eq_lem_1060 (h : p y ≠ 0) : (norm_ne_zero_of_deriv_inj_lem p y).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.2 ⟨Matrix.ext fun i j => sum_eq_lem_1486 _ _ _, fun w => ?_⟩
  have := polynomial_rings_eq_lem_2 h (fderiv ℂ p y (star w))
  rwa [sum_eq_lem_20, star_star] at this

theorem artin_galois_eq_lem_6736 {τ : E n → E n} {s : E n → ℂ} {y' : E n} (h : AnalyticAt ℂ p y ∧ p y ≠ 0) (h' : AnalyticAt ℂ p' y') (t : τ y = y')
    (hτ : AnalyticAt ℂ τ y) (hs : AnalyticAt ℂ s y) (e : ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ p' (τ z) = s z • p z) :
    pull (fderiv ℝ τ y) (norm_ne_zero_of_deriv_inj_lem p' y') = norm_ne_zero_of_deriv_inj_lem p y := by
  subst t
  obtain ⟨s0, e0⟩ := e.self_of_nhds
  have d1 := h'.differentiableAt.hasFDerivAt.comp y hτ.differentiableAt.hasFDerivAt
  have d2 := hs.differentiableAt.hasFDerivAt.fun_smul h.1.differentiableAt.hasFDerivAt
  have d : ∀ w, fderiv ℂ p' (τ y) (fderiv ℂ τ y w) = s y • fderiv ℂ p y w + fderiv ℂ s y w • p y := fun w =>
    congrArg (· w) (d1.unique (d2.congr_of_eventuallyEq (e.mono fun _ a => a.2)))
  rw [(hτ.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  refine Matrix.ext fun j l => ?_
  have := sum_eq_lem_20 p' (τ y) (fderiv ℂ τ y (Pi.single j 1)) (fderiv ℂ τ y (Pi.single l 1))
  rw [d, d, e0, MatrixLinearNs766.core_arithmetic_eq_lem_90 s0 h.2] at this
  rw [pull, Matrix.mul_assoc]
  exact this.symm

theorem IsConvexMeasureExistsPred2 (a : AnalyticAt ℂ p y) (b : p y ≠ 0) : ContDiffAt ℝ ∞ (tensorLiouvilleDef_76 p) y ∧
    ∀ j k, polynomialRingsDef_2 k (fun z => tensorLiouvilleDef_76 p z j) y = norm_ne_zero_of_deriv_inj_lem p y j k ∧ core_arithmetic_eq_zero_lem_70 k (fun z => tensorLiouvilleDef_76 p z j) y = core_arithmetic_eq_zero_lem_70 j (fun z => tensorLiouvilleDef_76 p z k) y := by
  refine ⟨contDiffAt_pi.2 fun j => ?_, fun j k => ⟨(matrix_linear_eq_lem_7394 a b (cont_deriv_ne_zero_lem a j) k).1, ?_⟩⟩
  · simp only [tensorLiouvilleDef_76, div_eq_mul_inv]
    exact (matrix_linear_eq_lem_10260 (matrix_linear_eq_lem_5168 a) (matrix_linear_eq_lem_5168 (cont_deriv_ne_zero_lem a j))).mul ((matrix_linear_eq_lem_10260 (matrix_linear_eq_lem_5168 a) (matrix_linear_eq_lem_5168 a)).inv (matrix_linear_lt_lem_110 b).ne')
  · refine (matrix_linear_eq_lem_7394 a b (cont_deriv_ne_zero_lem a j) k).2.trans (Eq.trans ?_ (matrix_linear_eq_lem_7394 a b (cont_deriv_ne_zero_lem a k) j).2.symm)
    rw [mvpoly_poly_det_exists_lem_2 a j k, mul_comm]
end ProjectiveVarieties.CoreArithmeticNs3214.CoreArithmeticNs2360

namespace ProjectiveVarieties.CoreArithmeticNs3214
open CoreArithmeticNs2360 in
theorem core_arithmetic_exists_lem_1092 : TensorLiouvilleStruct18 → IsMvpolyPolyCompactIffPred → IsMatrixLinearExistsPred596 := fun o cl n N Z e h => by
  have k : ∀ x (c : ComplexAnalyticNs64 n Z.M), IsDiffMemPred c → x ∈ c.source → ∃ q, IsMatrixLinearEventuallyPred e c q x := fun x c a b =>
    let ⟨_, _, l⟩ := h x
    ⟨_, matrix_linear_eq_lem_120 o l a b⟩
  choose P Q using fun x => k x _ (Z.artin_galois_prop_lem_1672 x) (mem_chart_source _ x)
  refine ⟨fun x => norm_ne_zero_of_deriv_inj_lem (P x) (chartAt (E n) x x), fun x => ⟨matrix_linear_eq_lem_1060 (val (Q x)).1.2, k x⟩, fun c q x l => ?_⟩
  have r : convexMeasureDef_610 (fun x => norm_ne_zero_of_deriv_inj_lem (P x) (chartAt (E n) x x)) c =ᶠ[𝓝 (c x)] norm_ne_zero_of_deriv_inj_lem q := ArtinGaloisNs94.matrix_linear_mem_lem_1368 l.2.1 ((CoreArithmeticNs2360.ev l).mono fun z a => by
    obtain ⟨s, s1, s2⟩ := IsCoreArithmeticEqPred2 o cl a (Q z)
    unfold convexMeasureDef_610
    rw [ArtinGaloisNs94.deriv_eq_lem_220 a.2.1, c.left_inv a.2.1]
    exact artin_galois_eq_lem_6736 (val a).1 (val (Q z)).1.1 (congrArg (chartAt (E n) z) (c.left_inv a.2.1)) (matrix_linear_eq_lem_6810 o a.1 (Z.artin_galois_prop_lem_1672 z) a.2.1 (Q z).2.1) s1 s2)
  refine ⟨r, (Eventually.and r l.2.2).mono fun y a => ?_⟩
  rw [a.1]
  exact CoreArithmeticNs2360.IsConvexMeasureExistsPred2 a.2.1 a.2.2.1
end ProjectiveVarieties.CoreArithmeticNs3214
