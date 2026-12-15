import Proofs.CoreArithmetic.JCoreArithmetic770
import Proofs.PolynomialRings.PolynomialRingsNs1818MatrixLinearEqPart2

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.C.J
open Matrix PureShimura PureShimura.MatrixLinearNs2048
open K (coreArithmeticDef_1832)
open ArtinGaloisNs1350 (CombinatoricsGraphNs618 ArtinGaloisNs300 Is)
open M (polynomial_rings_eq_lem_4492 IsMultiplicativeSpectrumPoint)
theorem core_arithmetic_prop_lem_1430 (lv : PureShimura.F.CanonicalHeights) {T : CombinatoricsGraphNs618} {D : PolynomialRingsNs280} {o : ArtinGaloisNs300 T D} {C : D.LinearRecurrenceNs6} {m : T.MatrixLinearNs1644} (is : Is o 1 C 3 m) {K : MatrixLinearNs826.CoreArithmeticNs812 D} {μ : MatrixLinearNs186 K}
    {ψ : T.F →+* μ.M} (abs_exists_lem_148 : IsMatrixLinearExistsPred478 μ o m ψ) {x : T.X} (f : T.F) (z : ℂ) (h : Val m.Γ x f z) : IsSchemesCurvesMemPred16 (ψ f) := fun γ hγ π p => by
  have k : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, D.Hom D (submoduleDef_162 γ) := fun γ h => ((lv D 3).2 γ (((lv D 3).1 γ).1 h).1).2.2
  obtain ⟨g, e⟩ := (o.inj.2 (submoduleDef_162 γ)).2 ⟨1, one_pos, k γ hγ, submoduleDef_162 γ⁻¹, k _ (inv_mem hγ), (L.matrix_linear_eq_lem_8980 γ).2, (L.matrix_linear_eq_lem_8980 γ).1,
    fun i j => ⟨by simp [submoduleDef_162], by simp [submoduleDef_162]⟩⟩
  exact P.matrix_linear_eq_lem_2766 abs_exists_lem_148 core_arithmetic_eq_lem_16654 ((is.core_arithmetic_eq_of_matrix_lem_476 g).2 ⟨γ, hγ, by rw [Matrix.one_mul, Matrix.mul_one, e]; rfl⟩) (e ▸ p) h
theorem ideal_deg_exists_of_mvpoly_poly_lem {F : ℕ → ℕ} (H : PolynomialRingsNs2228 F) (lv : PureShimura.F.CanonicalHeights) (core_arithmetic_eq_lem_22208 : M.IsPolynomialRingsExistsPred142 F) (en : M.IsMatrixLinearExistsPred330 F) (matrix_linear_eq_of_deriv_inj_lem : IsDetExistsPred12 F) (ackermannBound : IsValNeZeroPred12 F) (schemes_curves_eq_lem_2204 : IsTendstoEventuallyPred2) (gb : IsSchemesCurvesExistsPred132)
    (kl : IsSumEqPred50) : IsSchemesCurvesEqPred46 (IsCombinatoricsGraphLePred60 F) := by
  rintro T D o C m is R s E₀ K μ ψ a c matrix_linear_le_lem_2338 matrixMatrixDef_114 abs_exists_lem_148 ⟨x₁, hx₁⟩ hc polynomial_rings_eq_lem_3886 v e v' e' l₁ l₂
  obtain ⟨deriv_norm_integral_le_lem_2, ms, x, g, norm_sum_eq_lem_28, xs, subsetLogPrice⟩ := id matrix_linear_le_lem_2338
  obtain ⟨f, hf, matrix_linear_eventually_lem_124⟩ := matrix_linear_eq_of_deriv_inj_lem.1 T D o C m is R s E₀ K μ ψ a c matrix_linear_le_lem_2338 matrixMatrixDef_114 abs_exists_lem_148 ⟨x₁, hx₁⟩ hc polynomial_rings_eq_lem_3886 v e v' e' l₁ l₂
  obtain ⟨a₀, hx⟩ := ((core_arithmetic_eq_lem_16654 T).2.2 m s.m).1 a.hn x
  obtain ⟨c₀, hc₀, h_step_hyp_49670⟩ := abs_exists_lem_148.co _ a₀
  obtain ⟨Q, w, b, ok, convex_measure_prop_lem_1812, re, -, hw⟩ := gb T D o m K μ ψ _ a₀ c₀ x (linearRecurrenceDef_30 T m.Γ x) abs_exists_lem_148 hc₀ h_step_hyp_49670 hx (fun _ => linear_recurrence_iff_lem_84) s E₀ matrixMatrixDef_114
  obtain ⟨ξ, hξ⟩ := (core_arithmetic_eq_lem_22208 T m R ms.1).2.1
  obtain ⟨ε, gp⟩ := polynomial_rings_exists_lem_714 hξ
  obtain ⟨π, pb, coreArithmeticDef_584⟩ := linear_recurrence_iff_lem_26 T g
  obtain ⟨π', pl, h_step_hyp_8034⟩ := abs_exists_lem_148.pull g π pb
  have h_step_hyp_54526 : a₀.ArtinGaloisNs846 ξ := one_smul T.G ξ ▸ polynomial_rings_eq_lem_3570 a₀ hξ hx 1
  obtain ⟨κ, h_step_hyp_9364, h_exists_hyp_320, hκ⟩ := ackermannBound T m R ms.1 ξ ε gp D o K μ ψ _ a₀ a₀ c₀ c₀ g π' abs_exists_lem_148
    (fun b => ⟨(hc₀ b).1, (hc₀ b).1, fun f => ⟨(hc₀ b).2 f, (hc₀ b).2 f⟩⟩) pl subsetLogPrice h_step_hyp_54526 h_step_hyp_54526
  choose j hj using fun (u : ArtinGaloisJoinNs s.m) k => matrix_linear_eq_of_deriv_inj_lem.1 T D o C m is R s E₀ K μ ψ a₀ c₀ matrix_linear_le_lem_2338 matrixMatrixDef_114 abs_exists_lem_148 ⟨x, hx⟩ hc₀ h_step_hyp_49670 (absDef_16 u) u.2 (w k) (b k)
    ((List.length_filterMap_le _ _).trans_eq List.length_ofFn) (Nat.le_succ_of_le (hw k).1)
  obtain ⟨p, hp, h_step_hyp_44194⟩ := polynomial_rings_eq_lem_6688 (ms.2 a₀.I)
  have l : R ≤ F R := (PolynomialRingsNs274.matrix_linear_le_lem_576 9 R).trans (H.g.le R)
  have idealNormIdealDiscrDef_2 : s.N ≤ R := (matrixMatrixDef_114.2.1.1.ge.trans (rank_le_width E₀)).trans deriv_norm_integral_le_lem_2
  have convexMeasureDef_464 : a₀.ArtinGaloisNs846 (g • x) := by
    obtain ⟨t, e⟩ := (o.im.2 x (g • x)).1 ((o.eqv g x).trans norm_sum_eq_lem_28.1).symm
    rw [MatrixLinearNs1998.ArtinGaloisNs846, e, linear_recurrence_iff_lem_20.1 (polynomial_rings_eq_lem_3696 a₀)]
    exact mul_ne_zero (pow_ne_zero _ t.ne_zero) hx
  have iso : D.MatrixLinearNs62 D (o.mat g) := by
    obtain ⟨d, -, hom, β, -, -, e1, -⟩ := (o.inj.2 (o.mat g)).1 ⟨g, rfl⟩
    exact ⟨P.card_exists_of_matrix_lem_2 e1, rfl, hom⟩
  have hw' := fun i => And.intro (hw i).1 (hw i).2.1
  have r := small H abs_exists_lem_148 hc₀ pl h_step_hyp_8034 (j := of j) schemes_curves_eq_lem_2204 (polynomial_rings_le_lem_500 ms.1 l) (idealNormIdealDiscrDef_2.trans l) gp iso norm_sum_eq_lem_28 (h_step_hyp_49670 x hx) hx (core_arithmetic_prop_lem_1430 lv is abs_exists_lem_148) pb coreArithmeticDef_584
    (fun j => (hp j).imp fun _ h => ⟨PolynomialRingsNs274.polynomial_rings_eq_lem_1320 h.1 l, h.2⟩) h_step_hyp_44194 (fun j => PolynomialRingsNs274.polynomial_rings_le_lem_1476 (xs j) l)
    (polynomial_rings_eq_lem_1738.2 fun i => ((en T m R ms.1 _).2 (mvpoly_poly_nat_deg_eq_lem_22 (PureShimuraBounds.K.P.IsCoreArithmeticEqPred2 ms.1.1) i)).1 ξ)
    (polynomial_rings_eq_lem_1738.2 fun i => (congrArg _ ((linear_recurrence_eq_lem_196 g⁻¹ (m.z i) ξ).trans (by rw [inv_inv]; rfl))).mp (((en T m R ms.1 _).2 (subsetLogPrice i)).1 ξ))
    ok re hw' (Y := of fun i j => (Q.c i * Q.c j).trace) (kl D K μ _ c₀ _ _ Q _ _ re).1 hj h_step_hyp_9364 (h_exists_hyp_320 x hx convexMeasureDef_464) hκ
  have u := (coreArithmeticDef_1832 H.g (polynomial_rings_le_lem_500 ms.1 l).1).up (Nat.zero_le 28)
  have t := PolynomialRingsNs1818.computable_eq_lem_18 H.g H.r1 en H.matrix_linear_exists_lem_470 ackermannBound kl ⟨polynomial_rings_le_lem_500 ms.1 (l.trans u), fun I => (ms.2 I).imp fun _ h =>
    ⟨PolynomialRingsNs274.polynomial_rings_eq_lem_1320 h.1 (l.trans u), h.2⟩⟩ abs_exists_lem_148 gp hc₀ hc h_step_hyp_54526 (one_smul T.G ξ ▸ polynomial_rings_eq_lem_3570 a hξ hx₁ 1) ((idealNormIdealDiscrDef_2.trans l).trans u) ok convex_measure_prop_lem_1812 re hw' r l₁ l₂ hf
    (matrix_linear_eventually_lem_124.imp fun _ h => ⟨h.1.trans u, h.2⟩)
  have z : F^[50] ((coreArithmeticDef_1832 H.g (polynomial_rings_le_lem_500 ms.1 l).1).convex_measure_le_lem_54 28) ≤ IsCombinatoricsGraphLePred60 F R :=
    (Function.iterate_add_apply F 50 29 R).ge.trans ((coreArithmeticDef_1832 H.g ms.1.1).up (i := 50 + 29) (j := 99))
  obtain ⟨d, le, Φ, fx, ⟨P', p1, p2⟩, q⟩ := t
  exact ⟨f, hf, d, le.trans z, Φ, fx, ⟨P', PolynomialRingsNs274.polynomial_rings_eq_lem_1320 p1 z, p2⟩, q⟩
end PureShimuraBounds.C.J
