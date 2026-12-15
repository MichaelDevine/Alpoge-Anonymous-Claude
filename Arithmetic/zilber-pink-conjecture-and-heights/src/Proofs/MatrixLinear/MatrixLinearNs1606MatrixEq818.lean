import Proofs.PolynomialRings.PolynomialRingsNs606NormNeZero
import Proofs.MatrixLinear.ArtinGaloisNs2478MatrixSumEq
import Proofs.ComplexAnalytic.AbAbsLe1194
import Proofs.MatrixLinear.PContEq186
import Proofs.ComplexAnalytic.ComplexAnalyticNs6AbsEq1334
import Proofs.MatrixLinear.PureShimuraMatrixLinearEq
import Proofs.CoreArithmetic.CoreArithmeticNs322PolynomialRingsRing

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace PureShimura.PolynomialRingsNs606.MatrixLinearNs1606
open Matrix Complex Filter Topology PureShimura.L
variable {D : PolynomialRingsNs280} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {g : CoreArithmeticNs1920 D.n ℝ}

theorem matrix_eq_lem_818 (h : MatrixLinearNs2814 D.L g) (y : IsPolynomialRingsEqPred490 D.n ℝ) : D.pm (g *ᵥ y) * g.map ofReal = g.map ofReal * D.pm y := by
  refine N.CoreArithmeticNs322.matrix_eq_lem_2502 ?_
  rw [N.CoreArithmeticNs322.matrix_eq_lem_994, N.CoreArithmeticNs322.matrix_eq_lem_994]
  exact (Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (·.map ofReal) (h y).symm).trans (Matrix.map_mul (f := ofRealHom)))
theorem matrix_linear_eq_lem_9674 (ch : N.PolynomialRingsMapsNs) (h : CombinatoricsGraphNs1064.CoreArithmeticNs1730 D g) (hx : x ∈ D.X) (e : g *ᵥ x = x) (hy : y ∈ D.X) :
    D.co x (g *ᵥ y) = g.map ofReal *ᵥ D.co x y := by
  have a := matrix_eq_lem_818 h.1.2 x
  have b := matrix_eq_lem_818 h.1.2 y
  have c := matrix_linear_eq_of_matrix_lem_1158 g x
  rw [e] at a c
  have d := (((ch D).1 x hx).2 y hy).2.2.1.isUnit
  have d' := (((ch D).1 x hx).2 _ (h.2 y hy)).2.2.1.isUnit
  have k : (D.pm (g *ᵥ y) * D.pm x + (1 - D.pm (g *ᵥ y)) * (1 - D.pm x)) * g.map ofReal =
      g.map ofReal * (D.pm y * D.pm x + (1 - D.pm y) * (1 - D.pm x)) := by
    linear_combination (norm := noncomm_ring) 2 * D.pm (g *ᵥ y) * a + 2 * b * D.pm x - a - b
  rw [PolynomialRingsNs280.co, PolynomialRingsNs280.co, mulVec_smul]
  conv_lhs => rw [c, mulVec_mulVec _ (D.pm _), b, ← mul_nonsing_inv_cancel_right _ (g.map ofReal) d, ← k]
  simp only [mulVec_mulVec, mul_assoc, nonsing_inv_mul_cancel_left _ _ d']
theorem val_lt_lem_294 {e : ℕ} {κ : Type} [Fintype κ] {F : (Fin e → ℂ) → κ → ℂ} (a : AnalyticAt ℂ F 0)
    (i : Function.Injective (fderiv ℂ F 0)) (L : (Fin e → ℂ) →L[ℂ] Fin e → ℂ) (l : ∀ w, L w = w → w = 0) :
    ∃ I : Fin e → κ, 𝓝 0 ≤ (𝓝 0).map fun w j => F w (I j) - F (L w) (I j) := by
  classical
  have d := a.hasStrictFDerivAt.sub (HasStrictFDerivAt.comp (g' := fderiv ℂ F 0) (f := L) 0
    (by rw [map_zero]; exact a.hasStrictFDerivAt) L.hasStrictFDerivAt)
  obtain ⟨I, h⟩ := OptimalSubvarieties.MatrixLinearNs1428.matrix_linear_eq_zero_lem_1490 (fun k => ((ContinuousLinearMap.proj k).comp
    (fderiv ℂ F 0 - (fderiv ℂ F 0).comp L) : (Fin e → ℂ) →L[ℂ] ℂ).toLinearMap) fun z t =>
      l z (i (sub_eq_zero.1 (funext t))).symm
  have := (hasStrictFDerivAt_pi.2 fun j => hasStrictFDerivAt_pi'.1 d (I j)).map_nhds_eq_of_surj (LinearMap.range_eq_top.2
    (LinearMap.surjective_of_injective ((injective_iff_map_eq_zero _).2 fun z t => h z (congrFun t))))
  simp only [Pi.sub_apply, Function.comp_apply, map_zero, sub_self] at this
  exact ⟨I, this.ge⟩

theorem mvpoly_poly_tot_deg_exists_lem_44 (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (IsNormAbsLtPred : N.IsAbsExistsPred366) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (c2 : MatrixLinearNs826.IsPolynomialRingsEqPred1016) (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) : IsCoprimeEqPred := by
  intro D M κ _ θ 𝒯 _ _ B V x δ i₀ o iso fx mp hd n
  have hx := o.1
  have mvpoly_poly_tot_deg_exists_lem_18 := MatrixLinearNs826.ArtinGaloisNs2478.det_card_iff_lem.1 iso
  obtain ⟨K⟩ := c2 D
  obtain ⟨J⟩ := c2 (CombinatoricsGraphNs1064.P.IsCoreArithmeticEqPred2272 hx)
  obtain ⟨-, -, -, -, -, abelianHeightsDef_260, complexAnalyticDef_38, -⟩ := core_arithmetic_le_lem_6338 D V x o
  have mvpolyPolyDef_950 : ∀ v ∈ J.Ω, J.pt v ∈ D.X ∧ D.co x (J.pt v) = J.B *ᵥ v := fun v m => ⟨CombinatoricsGraphNs1064.P.norm_mem_lem hx ▸ (J.bij.1 v m).1, J.toComplexAnalyticNs30.co m⟩
  have core_arithmetic_eq_lem_9840 : ∀ y ∈ D.X, J.A *ᵥ D.co x y ∈ J.Ω ∧ J.pt (J.A *ᵥ D.co x y) = y := fun y m => by
    obtain ⟨a, b, c⟩ := J.bij.2 y ((CombinatoricsGraphNs1064.P.norm_mem_lem hx).symm ▸ m)
    rw [show D.co x y = _ from c.symm, mulVec_mulVec, J.matrixLinearDef_184.1, one_mulVec]
    exact ⟨a, b⟩
  obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := core_arithmetic_eq_lem_9840 x hx
  rw [show D.co x x = 0 by rw [PolynomialRingsNs280.co, show D.pm x *ᵥ mvpoly_poly_eq_lem_10 x = 0 from N.CoreArithmeticNs322.core_arithmetic_eq_zero_lem_154 (matrix_linear_eq_zero_lem_986 _), mulVec_zero, smul_zero],
    mulVec_zero] at matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38
  have sl : ∀ ξ ∈ D.slice V x, D.pm x *ᵥ ξ = ξ := by
    rintro _ ⟨-, ξ, rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec, matrix_linear_eq_lem_9066 (matrix_linear_mem_lem_2604 hx)]
  have absDef_232 : ∀ (α : CoreArithmeticNs1920 D.n ℚ) (φ : ℂ →ₗ[ℚ] ℚ) ξ, φ ∘ ((submoduleMatrixMatrixDef_2 α).map ofReal *ᵥ ξ) = α *ᵥ (φ ∘ ξ) := fun α φ ξ =>
    funext fun i => by simp [submoduleMatrixMatrixDef_2, mulVec, dotProduct, ← Rat.smul_def]
  have st : ∀ ξ ∈ D.slice V x, ((submoduleMatrixMatrixDef_2 δ).map ofReal).mulVecLin ξ ∈ D.slice V x := fun ξ m =>
    ⟨convex_measure_iff_lem_52.2 fun φ => (absDef_232 δ φ ξ).symm ▸ mp.le ⟨_, convex_measure_iff_lem_52.1 m.1 φ, rfl⟩, ((submoduleMatrixMatrixDef_2 δ).map ofReal).mulVecLin ξ, by
      have := matrix_eq_lem_818 mvpoly_poly_tot_deg_exists_lem_18.1.2 x
      rw [show submoduleMatrixMatrixDef_2 δ *ᵥ x = x from fx] at this
      rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, this, ← mulVec_mulVec, sl ξ m]⟩
  let b := (Module.finBasisOfFinrankEq ℂ _ complexAnalyticDef_38).equivFun
  obtain ⟨T, hT⟩ : ∃ T : (Fin (D.finrankDef_12 V x) → ℂ) →L[ℂ] IsPolynomialRingsEqPred490 D.n ℂ, ∀ w, T w = b.symm w :=
    ⟨LinearMap.toContinuousLinearMap ((D.slice V x).subtype ∘ₗ b.symm.toLinearMap), fun _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : (Fin (D.finrankDef_12 V x) → ℂ) →L[ℂ] Fin (D.finrankDef_12 V x) → ℂ, ∀ w, T (L w) = (submoduleMatrixMatrixDef_2 δ).map ofReal *ᵥ T w :=
    ⟨LinearMap.toContinuousLinearMap (b.toLinearMap ∘ₗ LinearMap.restrict _ st ∘ₗ b.symm.toLinearMap), fun w => by
      rw [hT, hT]; exact congrArg Subtype.val (b.symm_apply_apply _)⟩
  have t1 : ∀ w, T w ∈ D.slice V x := fun w => hT w ▸ (b.symm w).2
  have t2 : Function.Injective T := fun w w' e => b.symm.injective (Subtype.ext (by rwa [hT, hT] at e))
  let A := (LinearMap.toContinuousLinearMap J.A.mulVecLin).comp T
  have a0 : ∀ᶠ w in 𝓝 0, J.pt (A w) ∈ D.X ∧ D.co x (J.pt (A w)) = T w := (A.continuous.continuousAt.eventually
    (J.op.1.mem_nhds ((map_zero A).symm ▸ matrix_linear_mem_lem_1776))).mono fun w m => (mvpolyPolyDef_950 _ m).imp_right fun e => e.trans
      ((mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ T w) J.matrixLinearDef_184.2).trans (sl _ (t1 w))))
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := K.bij.2 x hx
  obtain ⟨τ, a1, a2, a3⟩ : ∃ τ : (Fin (D.finrankDef_12 V x) → ℂ) → Fin K.N → ℂ, AnalyticAt ℂ τ 0 ∧ τ 0 = K.cd x ∧
      ∀ᶠ w in 𝓝 0, K.pt (τ w) = J.pt (A w) := by
    have e : ∀ y ∈ D.X, K.A *ᵥ D.co D.y₀ y = K.cd y := fun y m => by
      rw [← (K.bij.2 y m).2.2, mulVec_mulVec, K.matrixLinearDef_184.1, one_mulVec]
    exact ⟨fun w => K.A *ᵥ D.co D.y₀ (J.pt (A w)), ((LinearMap.toContinuousLinearMap K.A.mulVecLin).analyticAt _).comp
      ((CoreArithmeticNs388.matrix_linear_eq_lem_4970 ch artinGaloisDef_260 IsNormAbsLtPred J.toComplexAnalyticNs30 ((CombinatoricsGraphNs1064.P.norm_mem_lem hx).symm ▸ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62) matrix_linear_mem_lem_1776).comp_of_eq (A.analyticAt 0) (map_zero A)),
      by simp only [map_zero, matrix_linear_ne_zero_lem_38, e x hx], a0.mono fun w m => by simp only [e _ m.1, (K.bij.2 _ m.1).2.1]⟩
  have cp : ∀ {ι : Type} [Fintype ι] (R : (Fin K.N → ℂ) → ι → ℂ), AnalyticAt ℂ R (K.cd x) →
      fderiv ℂ (R ∘ τ) 0 = (fderiv ℂ R (K.cd x)).comp (fderiv ℂ τ 0) := fun R a =>
    a2 ▸ fderiv_comp 0 (a2.symm ▸ a.differentiableAt) a1.differentiableAt
  have core_arithmetic_le_lem_4728 : Function.Injective (fderiv ℂ τ 0) := fun u v e => t2 (by
    rw [← T.fderiv (x := 0), ← EventuallyEq.fderiv_eq (f₁ := (fun v => D.co x (K.pt v)) ∘ τ) ((a0.and a3).mono fun w m =>
      (congrArg _ m.2).trans m.1.2), cp _ (CoreArithmeticNs388.matrix_linear_eq_lem_4970 ch artinGaloisDef_260 IsNormAbsLtPred K.toComplexAnalyticNs30 hx linear_recurrence_eq_lem_486)]
    exact congrArg (fderiv ℂ _ (K.cd x)) e)
  obtain ⟨-, -, -, -, artin_galois_prop_lem_1672⟩ := finrankDef_12 D K.toComplexAnalyticNs30
  have matrix_linear_eq_lem_6810 := fun k => (artin_galois_prop_lem_1672 _).1 (B.artin_galois_prop_lem_1672 k).1
  have ar : ∀ k, AnalyticAt ℂ (fun v => MatrixLinearNs2372.F.linear_recurrence_le_lem θ i₀ (K.pt v) k) (K.cd x) := fun k =>
    (matrix_linear_eq_lem_6810 k _ linear_recurrence_eq_lem_486).div (matrix_linear_eq_lem_6810 i₀ _ linear_recurrence_eq_lem_486) (linear_recurrence_eq_lem_500.symm ▸ n)
  obtain ⟨f, core_arithmetic_le_lem_2850⟩ := ComplexAnalyticNs6.artin_galois_eq_lem_7100 B matrix_linear_eq_lem_6810 linear_recurrence_eq_lem_486 (linear_recurrence_eq_lem_500.symm ▸ n)
  have h_eq_hyp_3750 := analyticAt_pi_iff.2 fun p => ar (f p)
  obtain ⟨I, h⟩ := val_lt_lem_294 (h_eq_hyp_3750.comp_of_eq a1 a2) (by rw [cp _ h_eq_hyp_3750]; exact core_arithmetic_le_lem_2850.comp core_arithmetic_le_lem_4728) L fun w e => t2 (by
    have s : T w ∈ core_arithmetic_le_lem (V ⊓ LinearMap.ker (δ - 1).mulVecLin) := convex_measure_iff_lem_52.2 fun φ => ⟨convex_measure_iff_lem_52.1 (t1 w).1 φ, by
      rw [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, ← absDef_232, ← hL, e, one_mulVec, sub_self]⟩
    rw [map_zero, ← sl _ (t1 w)]
    refine N.CoreArithmeticNs322.core_arithmetic_eq_zero_lem_154 ((Submodule.span_le (p := LinearMap.ker (D.artinGaloisDef_152 x).mulVecLin)).2 (Set.image_subset_iff.2 fun a m => ?_) s)
    exact (matrix_linear_mem_lem_1208 x _).trans ((congrArg mvpoly_poly_eq_lem_10 (hd a m.1 (sub_eq_zero.1 (by
      simpa only [mulVecLin_apply, sub_mulVec, one_mulVec] using LinearMap.mem_ker.1 m.2)))).trans (funext fun _ => rfl)))
  have absDef_436 : Tendsto (fun w => J.pt (A w)) (𝓝 0) (𝓝[D.submoduleAbsDef V x] x) := tendsto_nhdsWithin_iff.2 ⟨by
    simpa only [map_zero, matrix_linear_ne_zero_lem_38, Function.comp_def] using (((J.matrix_linear_eq_lem_6810.1 _ matrix_linear_mem_lem_1776).continuousAt.comp_of_eq A.continuous.continuousAt
      (map_zero A))).tendsto, a0.mono fun w m => (abelianHeightsDef_260 _ m.1).2 (m.2.symm ▸ t1 w)⟩
  refine ⟨f ∘ I, h.trans ((map_congr ?_).trans_le (map_mono absDef_436))⟩
  filter_upwards [a0, a3, (L.continuous.tendsto' 0 0 (map_zero L)).eventually a3] with w m e e'
  have := (core_arithmetic_eq_lem_9840 _ (mvpoly_poly_tot_deg_exists_lem_18.2 _ m.1)).2
  rw [matrix_linear_eq_lem_9674 ch mvpoly_poly_tot_deg_exists_lem_18 hx fx m.1, m.2, ← hL] at this
  simp only [Function.comp_def, e, e'.trans this]
  rfl

end PureShimura.PolynomialRingsNs606.MatrixLinearNs1606
