module
public import Proofs.CoreArithmetic.MatrixLinearNs2836CoreArithmeticEqPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836
open MatrixLinearNs24 Matrix

namespace CoreArithmeticNs3366

variable {k E : Type} [Field k] {𝒮 : MatrixLinearNs708 k}

theorem core_arithmetic_exists_of_prime_lem_10 (p : ℕ) [Fact p.Prime] [CharP k p] {T : Type} [CommRing T] [Nontrivial T]
    [Algebra k T] (M : ArtinGaloisNs80 𝒮 T) (η : E → Fin 𝒮.dim → M.val_fld_1912) : ∃ P₀ P, IsCoreArithmeticPropPred6 M p η P₀ P := by
  obtain ⟨_, δ, h_step_hyp_18264, ϖ, hδ, hϖ, -⟩ := core_arithmetic_eq_lem_23298 core_arithmetic_eq_lem_7630 core_arithmetic_eq_lem_3000 core_arithmetic_eq_lem_5376 p k 𝒮 T M
  exact ⟨fun l f e => sumDef_138 M p l (η e) (h_step_hyp_18264 f), fun l f e i => sumDef_138 M p l (η e) (ϖ f i), δ, h_step_hyp_18264, ϖ, hδ, hϖ,
    fun _ _ _ => ⟨rfl, fun _ => rfl⟩⟩

theorem core_arithmetic_eq_zero_of_prime_sum_lem_2 (p : ℕ) [Fact p.Prime] [CharP k p] {T : Type} [CommRing T] [Nontrivial T]
    [Algebra k T] (M : ArtinGaloisNs80 𝒮 T) (f : 𝒮.Frame) (matrix_eq_zero_lem_168 : IsUnit (M.coord (𝒮.red (𝒮.jacobian f)))) (c₀ : T)
    (c : 𝒮.Coord → T) (h : ∀ δ ϖ, CoreArithmeticNs1076 p M.schemesCurvesDef_320.base 1 δ → M.schemesCurvesDef_320.SchemesCurvesNs68 p 1 δ ϖ →
      c₀ + ∑ i, c i * δ (algebraMap _ _ (𝒮.frame f i)) = 0) : c₀ = 0 ∧ ∀ i, c i = 0 := by
  have : CharP T p := charP_of_injective_algebraMap' k p
  have : CharP M.Total p := charP_of_injective_algebraMap M.schemesCurvesDef_320.injective p
  obtain ⟨_, δ, -, -, hδ, -, -⟩ := core_arithmetic_eq_lem_23298 core_arithmetic_eq_lem_7630 core_arithmetic_eq_lem_3000 core_arithmetic_eq_lem_5376 p k 𝒮 T M
  obtain ⟨hb, core_arithmetic_le_lem_6836, hbf, hpf, -⟩ := core_arithmetic_eq_lem_3000 p M.val_fld_1912 T 𝒮.Coord
    (fun i => algebraMap 𝒮.Base M.val_fld_1912 (𝒮.frame f i)) _ (M.schemesCurvesDef_726 f) M.schemesCurvesDef_320.base δ hδ
  obtain ⟨J, hJ'⟩ := matrix_eq_zero_lem_168
  set ι : T := (↑J⁻¹ : T) ^ p
  have hι : ι * M.schemesCurvesDef_320.base (algebraMap 𝒮.Base M.val_fld_1912 (𝒮.jacobian f)) ^ p = 1 := by
    rw [M.prop_fld_1670, ← hJ', ← mul_pow, Units.inv_mul, one_pow]
  have h_eq_hyp_1530 := hb.sum_mem_lem_8 ι
  rw [hι] at h_eq_hyp_1530
  obtain ⟨h_step_hyp_18264, h_irred_hyp_4⟩ := core_arithmetic_eq_lem_5376 p _ _ _ _ _ _ _ _ M.schemesCurvesDef_320 1 _ h_eq_hyp_1530
  have h₀ := h _ h_step_hyp_18264 h_eq_hyp_1530 h_irred_hyp_4
  simp only [hbf, mul_zero, Finset.sum_const_zero, add_zero] at h₀
  refine ⟨h₀, fun j => ?_⟩
  have h_eq_hyp_5496 := (hb.add (core_arithmetic_le_lem_6836 j)).sum_mem_lem_8 ι
  rw [add_zero, hι] at h_eq_hyp_5496
  obtain ⟨ϖ, hϖ⟩ := core_arithmetic_eq_lem_5376 p _ _ _ _ _ _ _ _ M.schemesCurvesDef_320 1 _ h_eq_hyp_5496
  have hj := h _ ϖ h_eq_hyp_5496 hϖ
  simpa [hbf, hpf, h₀, mul_ite, hι] using hj

end CoreArithmeticNs3366

open CoreArithmeticNs3366 in
public theorem core_arithmetic_exists_lem_556 : CoreArithmeticNs3366 := by
  intro core_arithmetic_eq_lem_15176 p _ k E Θ _ _ _ _ _ _ 𝒮 𝒜 Λ η _
  show ∃ P₀ P, IsCoreArithmeticPropPred10 η p P₀ P
  have : CharP 𝒜.Gen p := charP_of_injective_algebraMap' k p
  obtain ⟨h_step_hyp_45102, PolynomialRingsNs1770, hg⟩ := core_arithmetic_exists_of_prime_lem_10 p 𝒜.gen η.gen.η
  have hloc : ∀ a, ∃ h_step_hyp_3394 ArtinGaloisNs1868, IsCoreArithmeticPropPred6 (𝒜.loc a) p (η.loc a).η h_step_hyp_3394 ArtinGaloisNs1868 := fun a =>
    have : Nontrivial (𝒜.Loc a) := (𝒜.res a).mvpolyPolySuppDef_80.domain_nontrivial
    core_arithmetic_exists_of_prime_lem_10 p (𝒜.loc a) (η.loc a).η
  choose h_step_hyp_3394 ArtinGaloisNs1868 ha using hloc
  have hcmp : ∀ a l f e, (𝒜.res a).mvpolyPolySuppDef_80 (h_step_hyp_3394 a l f e) = h_step_hyp_45102 l f e ∧
      ∀ i, (𝒜.res a).mvpolyPolySuppDef_80 (ArtinGaloisNs1868 a l f e i) = PolynomialRingsNs1770 l f e i := by
    intro a l f e
    have hbase : 𝒜.gen.schemesCurvesDef_320.base.comp (𝒜.res a).onBase = (𝒜.res a).mvpolyPolySuppDef_80.comp (𝒜.loc a).schemesCurvesDef_320.base :=
      RingHom.ext (𝒜.res a).toSchemesCurvesNs412.schemes_curves_eq_lem_680
    have hc := core_arithmetic_eq_zero_of_prime_sum_lem_2 p 𝒜.gen f (𝒜.prop_fld_2212 f)
      ((𝒜.res a).mvpolyPolySuppDef_80 (h_step_hyp_3394 a l f e) - h_step_hyp_45102 l f e) (fun i => (𝒜.res a).mvpolyPolySuppDef_80 (ArtinGaloisNs1868 a l f e i) - PolynomialRingsNs1770 l f e i)
      fun δ h_step_hyp_49572 hδ h_irred_hyp => by
        have h₁ := core_arithmetic_eq_lem_15176 p k E (𝒜.Loc a) 𝒜.Gen 𝒮 (𝒜.loc a) 𝒜.gen (𝒜.res a).toSchemesCurvesNs576 (η.loc a).η η.gen.η 1 1 1
          (h_step_hyp_3394 a) (ArtinGaloisNs1868 a) (fun b => δ ((𝒜.res a).onBase b)) h_step_hyp_49572 (ha a) (𝒜.res a).compatible
          (fun e => by simpa only [one_mul] using η.res a e) (hbase ▸ hδ.comp (𝒜.res a).onBase)
          (h_irred_hyp.tensorLiouvilleDef_10 (𝒜.res a).toSchemesCurvesNs412) l f e
        have h₂ := core_arithmetic_eq_lem_15176 p k E 𝒜.Gen 𝒜.Gen 𝒮 𝒜.gen 𝒜.gen (SchemesCurvesNs262.SchemesCurvesNs576.core_arithmetic_eq_lem_114 _) η.gen.η η.gen.η 1 1 1 h_step_hyp_45102 PolynomialRingsNs1770 δ h_step_hyp_49572 hg
          ⟨fun j => by simp [SchemesCurvesNs262.SchemesCurvesNs576.core_arithmetic_eq_lem_114], fun l ω => by rw [SchemesCurvesNs262.SchemesCurvesNs576.matrix_eq_lem_2396]; simp [SchemesCurvesNs262.SchemesCurvesNs576.core_arithmetic_eq_lem_114]⟩
          (fun e => by simp [SchemesCurvesNs262.SchemesCurvesNs576.core_arithmetic_eq_lem_114]) hδ h_irred_hyp.core_arithmetic_eq_lem_114 l f e
        simp only [(𝒜.res a).prop_fld_418, (𝒜.res a).prop_fld_1528, one_pow, one_mul] at h₁
        simp only [SchemesCurvesNs262.SchemesCurvesNs576.core_arithmetic_eq_lem_114, RingHom.id_apply, one_pow, one_mul] at h₂
        simp only [sub_mul, Finset.sum_sub_distrib]
        linear_combination h₁ - h₂
    exact ⟨sub_eq_zero.1 hc.1, fun i => sub_eq_zero.1 (hc.2 i)⟩
  choose Q₀ h_step_hyp_43780 using fun l f e => 𝒜.convex_measure_eq_lem_4896 (h_step_hyp_45102 l f e) fun a => ⟨_, (hcmp a l f e).1⟩
  choose Q hQ using fun l f e i => 𝒜.convex_measure_eq_lem_4896 (PolynomialRingsNs1770 l f e i) fun a => ⟨_, (hcmp a l f e).2 i⟩
  refine ⟨Q₀, Q, ?_, fun a => ?_⟩
  · simp only [h_step_hyp_43780, hQ]
    exact hg
  · have h₀ : ∀ l f e, (𝒜.loc a).coord (Q₀ l f e) = h_step_hyp_3394 a l f e := fun l f e =>
      (𝒜.res a).inj_fld_4 (by rw [(𝒜.res a).prop_fld_1528, h_step_hyp_43780, (hcmp a l f e).1])
    have h₁ : ∀ l f e i, (𝒜.loc a).coord (Q l f e i) = ArtinGaloisNs1868 a l f e i := fun l f e i =>
      (𝒜.res a).inj_fld_4 (by rw [(𝒜.res a).prop_fld_1528, hQ, (hcmp a l f e).2 i])
    simp only [h₀, h₁]
    exact ha a

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
