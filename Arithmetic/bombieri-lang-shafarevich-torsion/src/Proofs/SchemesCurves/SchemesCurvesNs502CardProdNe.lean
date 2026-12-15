import Proofs.AbelianHeights.CanonicalHeightsConvexMeasureLe
import Proofs.SchemesCurves.SchemesCurvesNs502SchemesCurvesEq
import Proofs.SchemesCurves.SchemesCurvesNs954SchemeIff12
import Proofs.SchemesCurves.SchemesCurvesNs128MvpolyPolyWeighted
import Proofs.ComplexAnalytic.KAnalyticEqDiff
import Proofs.WittSubspace.TWittSubspace234
set_option autoImplicit false

namespace CanonicalHeights.P.SchemesCurvesNs502
open CategoryTheory AlgebraicGeometry Filter Matrix CoreArithmeticNs1168.K CoreArithmeticNs2522 CoreArithmeticNs2522.MatrixLinearNs122 CoreArithmeticNs2522.RelativeForm

theorem card_prod_ne_zero_lem {G : ℕ} {W : Matrix (Fin G) (Fin G) ℂ} (sg : MatrixLinearNs1282 W) : ∃ (π : V (Fin G) ≃L[ℝ] (Fin G → ℂ)) (Y : (Fin G → ℂ) → MatrixLinearNs1568 (Fin G) 4 → ℂ), Differentiable ℂ Y ∧
    (∀ b, matrixDef_636 W b ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ matrixDef_636 W b = s • Y (π b)) ∧ ∀ a, ∃ b, core_arithmetic_nonempty_lem 4 W a = matrixDef_636 W b := by
  obtain ⟨Λ, -, idealDef_134⟩ := SchemesCurvesNs286.T.witt_subspace_iff_lem_84 sg
  obtain ⟨π, hπ⟩ := sg.polynomial_rings_prop_lem_1754
  have coreArithmeticDef_584 : ∀ v, matrixDef_636 W v = suppCoeffDef 4 W v := fun v => _root_.funext (witt_subspace_ne_zero_lem_248 sg _)
  have normDef_18 : ∀ v, matrixDef_636 W v ≠ 0 := fun v => abs_ne_zero_lem_314 sg ⟨2, rfl⟩ four_ne_zero (((4 : ℕ) : ℝ) • v)
  exact ⟨π, abelianHeightsDef_556 4 W, idealDef_134.diff, fun v => ⟨normDef_18 v, _, left_ne_zero_of_smul (((coreArithmeticDef_584 v).trans (sg.complex_analytic_eq_lem_190 4 v)).symm.trans_ne (normDef_18 v)), ((coreArithmeticDef_584 v).trans (sg.complex_analytic_eq_lem_190 4 v)).trans (by rw [hπ])⟩,
    fun a => ⟨((4 : ℕ) : ℝ)⁻¹ • a, congrArg (core_arithmetic_nonempty_lem 4 W) (smul_inv_smul₀ (Nat.cast_ne_zero.2 four_ne_zero) a).symm⟩⟩

theorem artin_galois_exists_lem_8 {K : Ground} {A : Arithmetic2.AbelianHeights.AbelianVariety K} {e : Q →+* ℂ} {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {j : V (Fin g) →+ CoreArithmeticNs1650.CoreArithmeticNs2796.CoreArithmeticNs2664 (IsIntegralExistsPred A) e} (t : CoreArithmeticNs1650.CoreArithmeticNs2796.SchemesCurvesNs116 (IsIntegralExistsPred A) Ω j) :
    ∃ (L : V (Fin g) →ₗ[ℝ] Fin g → ℂ) (q : (Fin g → ℂ) → Prop), Function.Surjective L ∧ (∀ᶠ w in residual _, q w) ∧
      ∀ a, q (L a) → ∀ O : A.toOver.left.Opens, Nonempty O → ⊤ ≤ (j a).artinGaloisDef_16 ⁻¹ᵁ O := by
  obtain ⟨U, t₀, u, N, x, dt, hj⟩ := t.exp
  obtain ⟨π, hπ⟩ := t.sg.polynomial_rings_prop_lem_1754
  have := matrix_linear_prop_of_prime_lem_26
  have := A.proper
  refine ⟨(N.mulVecLin.restrictScalars ℝ).comp π.toLinearEquiv.toLinearMap, _, Function.Surjective.comp (g := N.mulVec) (CanonicalHeights.P.SchemesCurvesNs128.artin_galois_eq_of_matrix_lem dt) π.surjective,
    gen A.toOver.hom (e.comp (algebraMap K Q)) (fun w => (u w).artinGaloisDef_16) (fun P h => (x.surj (Additive.ofMul (Over.homMk P h))).imp fun w r => congrArg SchemesCurvesNs36.ArtinGaloisNs1088.artinGaloisDef_16 r)
      (fun w U s => SchemesCurvesNs36.ev (u w).artinGaloisDef_16 U s) (fun w U s h => ?_) (fun U s => x.artin_galois_prop_lem_1672 U s), fun a h => ?_⟩
  · exact (show SchemesCurvesNs36.ev (u w).artinGaloisDef_16 U s = CanonicalHeights.P.SchemesCurvesNs954.ev _ h s from dif_pos h).symm ▸ CanonicalHeights.P.SchemesCurvesNs954.abelian_heights_eventually_lem_10 _ h s
  · rw [hj, ← hπ]
    exact h
end CanonicalHeights.P.SchemesCurvesNs502

open CanonicalHeights.P.SchemesCurvesNs502 CoreArithmeticNs1168.K CoreArithmeticNs2522 CoreArithmeticNs2522.RelativeForm Arithmetic2.AbelianHeights.RelativeForm in
theorem CanonicalHeights.P.polynomial_rings_iff_lem_290 (snd : CanonicalHeights.IsLogNeZeroPred6) (pl : Arithmetic2.AbelianHeights.CoreArithmeticNs2408.CoreArithmeticStruct500) : CanonicalHeights.IsPolynomialRingsExistsPred364 := by
  intro K _ A m c s f n n0 fr dep add eqn
  let _ := s.e.toAlgebra
  obtain ⟨χ, up, h1, h2, h3⟩ := snd K A m c s
  obtain ⟨π, Y, d, hY, hp⟩ := card_prod_ne_zero_lem s.finrankDef_12.sg
  obtain ⟨L, q, polynomialRingsDef_94, hq, hL⟩ := artin_galois_exists_lem_8 s.emb.tr
  have := matrix_linear_prop_of_prime_lem_26
  obtain ⟨z, ⟨z0, core_arithmetic_eq_of_matrix_lem_184⟩, matrixMatrixDef_106⟩ := both (L.comp (χ.comp π.symm.toLinearEquiv.toLinearMap)) (polynomialRingsDef_94.comp (h2.comp π.symm.surjective))
    (propIndicator CanonicalHeights.Q (Y := fun z => Y z ∘ f) (fun i => differentiable_pi.1 d (f i)) fun P k h z => fr P k h fun a => by
      obtain ⟨b, e⟩ := hp a
      obtain ⟨-, r, -, e'⟩ := hY b
      rw [e, e']
      exact (submodule_eq_lem_242 h r (Y (π b) ∘ f)).trans (mul_eq_zero_of_right _ (z _))) hq
  obtain ⟨-, r, abelianHeightsDef_526, e⟩ := hY (π.symm z)
  rw [π.apply_symm_apply] at e
  obtain ⟨ξ, hξ⟩ := (pl K ℂ A (ArtinGaloisStruct12 K)).2.2.1 (s.j (χ (π.symm z))) (hL _ matrixMatrixDef_106)
  have e' : ncard_supp_eq_zero_of_lin_indep_lem (matrixDef_636 s.W) f (π.symm z) = fun i => (Y z ∘ f) (some i) / (Y z ∘ f) none := funext fun i =>
    (congrArg₂ (· / ·) (congrFun e _) (congrFun e _)).trans (mul_div_mul_left _ _ abelianHeightsDef_526)
  exact ⟨{
    p := matrixDef_636 s.W
    down := s.j.comp χ.toAddMonoidHom
    up := up
    f := f
    le := s.le
    ne := n0
    combinatorics_graph_ne_zero_lem_304 := fun b => (hY b).1
    down_up := h1
    prop_fld_2166 := fun σ h => (h3 σ h).1
    prop_fld_1766 := fun σ h => (h3 σ h).2.1
    prop_fld_108 := fun σ h => (h3 σ h).2.2.1
    prop_fld_1880 := fun σ h => (h3 σ h).2.2.2
    schemes_curves_eq_lem_3618 := add
    dependent := dep
    equations := eqn
    generic := ⟨π.symm z, ξ, (congrFun e _).trans_ne (mul_ne_zero abelianHeightsDef_526 z0), e'.symm ▸ core_arithmetic_eq_of_matrix_lem_184, hξ⟩ }⟩
