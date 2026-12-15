module
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2
public import Proofs.CoreArithmetic.NeronCoreArithmeticEqPart2
public import Proofs.CoreArithmetic.NeronCoreArithmeticStruct82
public import Proofs.PolynomialRings.AbelianHeightsModelPolynomialRings446
public import Proofs.CoreArithmetic.AbelianHeightsNormAbsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
open Module NumberField IsDedekindDomain Neron
open scoped NNReal ENNReal nonZeroDivisors

namespace CoreArithmeticNs152

theorem coeff_eq_zero_of_mvpoly_poly_lem_50 {K L₁ : Type} [Field K] [NumberField K] [Field L₁] [NumberField L₁] (a : K →+* ArtinGaloisStruct462)
    (e : L₁ →+* ArtinGaloisStruct462) (c : ArtinGaloisStruct462) : ∃ (L₂ : Type) (_ : Field L₂) (_ : NumberField L₂) (a₂ : L₂ →+* ArtinGaloisStruct462)
      (i : K →+* L₂) (i₁ : L₁ →+* L₂) (c₀ : L₂), a₂.comp i = a ∧ a₂.comp i₁ = e ∧ a₂ c₀ = c := by
  let aQ := a.toRatAlgHom
  let coreArithmeticDef_482 := e.toRatAlgHom
  haveI : FiniteDimensional ℚ aQ.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField aQ).toLinearEquiv
  haveI : FiniteDimensional ℚ coreArithmeticDef_482.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField coreArithmeticDef_482).toLinearEquiv
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {c}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral c)
  let F := aQ.fieldRange ⊔ coreArithmeticDef_482.fieldRange ⊔ IntermediateField.adjoin ℚ {c}
  haveI : NumberField F := { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ F).injective }
  refine ⟨F, inferInstance, inferInstance, algebraMap F ArtinGaloisStruct462,
    a.codRestrict F.toSubfield fun x => (le_sup_left.trans le_sup_left : aQ.fieldRange ≤ F) ⟨x, rfl⟩,
    e.codRestrict F.toSubfield fun x => (le_sup_right.trans le_sup_left : coreArithmeticDef_482.fieldRange ≤ F) ⟨x, rfl⟩,
    ⟨c, (le_sup_right : IntermediateField.adjoin ℚ {c} ≤ F) (IntermediateField.mem_adjoin_simple_self ℚ c)⟩,
    ?_, ?_, rfl⟩
  · ext x; rfl
  · ext x; rfl

theorem artin_galois_prop_lem_1048 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    {m : AbelianHeightsNs168 L K g} {H₁ H₂ : ℝ} (h : IsAbelianHeightsEqPred10 m H₁) (hH : H₁ ≤ H₂) : IsAbelianHeightsEqPred10 m H₂ := by
  obtain ⟨L₁, _, _, a, h⟩ := h
  refine ⟨L₁, inferInstance, inferInstance, a, fun L' K' _ _ _ _ _ b hb => ?_⟩
  obtain ⟨I, hI, hIs, hle⟩ := h L' K' b hb
  exact ⟨I, hI, hIs, hle.trans hH⟩

theorem log_le_lem_222 {x : ℝ≥0} {A A' : ℝ≥0∞} {r : ℕ} (hx : 0 < x) (hA : 0 < A) (hA' : A < ⊤) (hB : 0 < A')
    (hB' : A' < ⊤) (h : (x : ℝ≥0∞) ^ 2 * A' ≤ A ^ r) :
    2 * Real.log x + Real.log A'.toReal ≤ r * Real.log A.toReal := by
  have h' := ENNReal.toReal_mono (ENNReal.pow_ne_top hA'.ne) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.coe_toReal] at h'
  have h_ne_zero_hyp_1938 : 0 < A.toReal := ENNReal.toReal_pos hA.ne' hA'.ne
  have h_lt_hyp_1470 : 0 < A'.toReal := ENNReal.toReal_pos hB.ne' hB'.ne
  have hxpos : (0 : ℝ) < x := hx
  have diff_on_diff_exists_lem_8 := Real.log_le_log (by positivity) h'
  rw [Real.log_mul (by positivity) h_lt_hyp_1470.ne', Real.log_pow, Real.log_pow] at diff_on_diff_exists_lem_8
  push_cast at diff_on_diff_exists_lem_8
  linarith

theorem artin_galois_le_lem_1238 {x y : ℝ≥0} {N N' : ℝ≥0∞} {r : ℕ} (hx : x ≠ 0) (h1 : 1 ≤ (y : ℝ≥0∞) * N')
    (h : (x : ℝ≥0∞) * N' ≤ N ^ r) : 1 ≤ ((x⁻¹ * y : ℝ≥0) : ℝ≥0∞) * N ^ r := by
  have hxy : x⁻¹ * y * x = y := by rw [mul_comm x⁻¹ y, mul_assoc, inv_mul_cancel₀ hx, mul_one]
  calc (1 : ℝ≥0∞) ≤ (y : ℝ≥0∞) * N' := h1
    _ = ((x⁻¹ * y : ℝ≥0) : ℝ≥0∞) * ((x : ℝ≥0∞) * N') := by
      rw [← mul_assoc, ← ENNReal.coe_mul, hxy]
    _ ≤ ((x⁻¹ * y : ℝ≥0) : ℝ≥0∞) * N ^ r := by gcongr

end CoreArithmeticNs152

public theorem artin_galois_eq_lem_6230 : IsCoreArithmeticEqPred2288 := by
  intro h_step_hyp_33654 h_eq_hyp_8428 h_step_hyp_6240 h_exists_hyp_322 h_step_hyp_58122 h_step_hyp_31798 K E F _ _ _ _ _ _ a ψ polynomial_rings_eq_lem_148 L E' F' _ _ _ _ _ _ b ψ' h_step_hyp_48136
    g g' r m m' c H hr hc hreg h_step_hyp_34394 h_step_hyp_6248 hloc h_mem_hyp_368 hbelow
  classical
  obtain ⟨L₁, _, _, a₁, hm'⟩ := hbelow
  obtain ⟨e₁, he₁⟩ := (h_step_hyp_33654 L b).2.2.2 L₁ a₁
  obtain ⟨L₂, _, _, a₂, iK, i₁, c₀, h_step_hyp_53404, hi₁, hc₀⟩ := CoreArithmeticNs152.coeff_eq_zero_of_mvpoly_poly_lem_50 a e₁ c
  obtain ⟨⟨K₂, _, _, _, hK₂⟩, hψ₂⟩ := (h_eq_hyp_8428 K E F a ψ polynomial_rings_eq_lem_148).2 L₂ iK a₂ h_step_hyp_53404
  obtain ⟨ψ₂, h_closed_hyp_18, h_step_hyp_28278, -⟩ := hψ₂ K₂ hK₂
  letI : Algebra K L₂ := iK.toAlgebra
  obtain ⟨m₂, hx₂, hf₂, ha₂⟩ := polynomial_rings_eq_lem_5558 g K L₂ E K₂ (algebraMap E K₂) hK₂ m
  obtain ⟨h_le_hyp_1360, h_step_hyp_8128⟩ := core_arithmetic_eq_lem_23268 g K L₂ E K₂ (algebraMap E K₂) m m₂ hK₂ hx₂ hf₂ ha₂
  have hj : a₂.comp (i₁.comp a₁) = b := by rw [← RingHom.comp_assoc, hi₁, he₁]
  obtain ⟨⟨h_step_hyp_59526, _, _, _, h_step_hyp_61368⟩, h_step_hyp_18802⟩ := (h_eq_hyp_8428 L E' F' b ψ' h_step_hyp_48136).2 L₂ (i₁.comp a₁) a₂ hj
  obtain ⟨h_step_hyp_1922, h_step_hyp_31038, h_step_hyp_40304, -⟩ := h_step_hyp_18802 h_step_hyp_59526 h_step_hyp_61368
  obtain ⟨I, hI0, h_step_hyp_24160, h_mem_hyp_962⟩ := hm' L₂ h_step_hyp_59526 i₁ h_step_hyp_61368
  have h_step_hyp_36812 : ∀ e, h_step_hyp_1922 (algebraMap E' h_step_hyp_59526 e) = ψ' e := fun e => congrArg (· e) h_step_hyp_40304
  have matrix_linear_exists_lem_288 : ∀ e, ψ₂ (algebraMap E K₂ e) = ψ e := fun e => congrArg (· e) h_step_hyp_28278
  have h_le_hyp_10350 : c₀ ≠ 0 := by rintro rfl; exact hc (by rw [← hc₀, map_zero])
  have h_step_hyp_12610 : LinearRecurrenceNs4 L₂ (algebraMap E' h_step_hyp_59526 ∘ fun j => (m'.coord j : E')) := by
    rw [(h_exists_hyp_322 L₂ h_step_hyp_59526 F' a₂ h_step_hyp_1922 h_step_hyp_31038 g' 0 _).1]
    have h := (h_exists_hyp_322 L E' F' b ψ' h_step_hyp_48136 g' 0 (fun j => (m'.coord j : E'))).1.mp ((h_step_hyp_6240 L E' g').1 m').1
    convert h using 1
    funext j
    simp [h_step_hyp_36812]
  have hN := h_step_hyp_58122 L₂ h_step_hyp_59526 F' a₂ h_step_hyp_1922 h_step_hyp_31038 g' (algebraMap E' h_step_hyp_59526 m'.coeff)
    (algebraMap E' h_step_hyp_59526 ∘ fun j => (m'.coord j : E')) I h_step_hyp_12610 hI0 (by rw [h_step_hyp_24160]; rfl)
  set J : FractionalIdeal (𝓞 L₂)⁰ L₂ := FractionalIdeal.spanSingleton (𝓞 L₂)⁰ c₀⁻¹ * I with h_log_height_sum_hyp_2
  have h_lt_hyp_1466 : J ≠ 0 :=
    mul_ne_zero ((FractionalIdeal.spanSingleton_ne_zero_iff).mpr (inv_ne_zero h_le_hyp_10350)) hI0
  have h_step_hyp_18296 : ∀ s : ArtinGaloisDefsNs6, ∃ d ∈ J, 1 ≤ s.v (a₂ d) *
      artinGaloisDef_1520 s (ψ₂ m₂.coeff) (fun j => ψ₂ (m₂.coord j)) ^ r := by
    intro s
    obtain ⟨c', h_step_hyp_55382, h1⟩ := hN s
    refine ⟨c₀⁻¹ * c', FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) h_step_hyp_55382, ?_⟩
    have hx : s.v c ≠ 0 := (Valuation.ne_zero_iff s.v).mpr hc
    have hl := hloc s
    simp only [Function.comp_def, h_step_hyp_36812] at h1
    simp only [hf₂, hx₂, matrix_linear_exists_lem_288]
    rw [map_mul, map_inv₀, hc₀, map_mul, map_inv₀]
    exact CoreArithmeticNs152.artin_galois_le_lem_1238 hx h1 hl
  have hD := h_step_hyp_31798 L₂ K₂ F a₂ ψ₂ h_closed_hyp_18 g m₂ J r h_lt_hyp_1466 hr (h_le_hyp_1360.mpr h_step_hyp_6248) h_step_hyp_18296
  refine CoreArithmeticNs152.artin_galois_prop_lem_1048 (h_step_hyp_8128 _ hD) ?_
  have hσ : ∀ σ : L₂ →+* ℂ, 2 * Real.log ‖σ c₀‖ +
      Real.log (m'.IsCoeffNormSumEqPred (σ.comp (i₁.comp a₁))).toReal ≤ r * Real.log (m.IsCoeffNormSumEqPred (σ.comp iK)).toReal := by
    intro σ
    obtain ⟨τ, hτ⟩ := (h_step_hyp_33654 L₂ a₂).2.2.1 σ
    have h := h_mem_hyp_368 τ
    have hb : τ.comp b = σ.comp (i₁.comp a₁) := by rw [← hj, ← RingHom.comp_assoc, hτ]
    have ha : τ.comp a = σ.comp iK := by rw [← h_step_hyp_53404, ← RingHom.comp_assoc, hτ]
    have hcc : τ c = σ c₀ := by rw [← hc₀, ← hτ]; rfl
    rw [hb, ha, hcc] at h
    have hx : 0 < ‖σ c₀‖₊ := nnnorm_pos.mpr ((map_ne_zero σ).mpr h_le_hyp_10350)
    have h' := CoreArithmeticNs152.log_le_lem_222 hx (hreg _).1 (hreg _).2 (h_step_hyp_34394 _).1 (h_step_hyp_34394 _).2 h
    rwa [coe_nnnorm] at h'
  have hsum : 2 * (∑ σ : L₂ →+* ℂ, Real.log ‖σ c₀‖) +
      ∑ σ : L₂ →+* ℂ, Real.log (m'.IsCoeffNormSumEqPred (σ.comp (i₁.comp a₁))).toReal ≤
      r * ∑ σ : L₂ →+* ℂ, Real.log (m.IsCoeffNormSumEqPred (σ.comp iK)).toReal := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun σ _ => hσ σ
  rw [log_eq_lem_104 L₂ c₀ h_le_hyp_10350] at hsum
  have h_sum_hyp_46 : (∑ σ : L₂ →+* ℂ, Real.log (m'.IsCoeffNormSumEqPred (σ.comp (i₁.comp a₁))).toReal) / finrank ℚ L₂ =
      (∑ t : L →+* ℂ, Real.log (m'.IsCoeffNormSumEqPred t).toReal) / finrank ℚ L := by
    letI : Algebra L L₂ := (i₁.comp a₁).toAlgebra
    haveI : IsScalarTower ℚ L L₂ := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    haveI : FiniteDimensional L L₂ := Module.Finite.of_restrictScalars_finite ℚ L L₂
    exact CoreArithmeticNs2758.finrank_sum_eq_lem_12 (K := L) (L := L₂) fun t => Real.log (m'.IsCoeffNormSumEqPred t).toReal
  have h_le_hyp_4490 : (Algebra.norm ℚ c₀ : ℝ) ≠ 0 := by exact_mod_cast Algebra.norm_ne_zero_iff.mpr h_le_hyp_10350
  have h_exp_le_hyp_28 : (FractionalIdeal.absNorm I : ℝ) ≠ 0 := by
    exact_mod_cast FractionalIdeal.absNorm_eq_zero_iff.not.mpr hI0
  have h_log_le_hyp_1168 : Real.log (FractionalIdeal.absNorm J) =
      -Real.log |(Algebra.norm ℚ c₀ : ℝ)| + Real.log (FractionalIdeal.absNorm I) := by
    have hinv : Algebra.norm ℚ c₀⁻¹ = (Algebra.norm ℚ c₀)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel₀ h_le_hyp_10350, map_one])
    rw [h_log_height_sum_hyp_2, map_mul, FractionalIdeal.absNorm_span_singleton, hinv, abs_inv, Rat.cast_mul, Rat.cast_inv,
      Rat.cast_abs, Real.log_mul (inv_ne_zero (abs_ne_zero.mpr h_le_hyp_4490)) h_exp_le_hyp_28, Real.log_inv]
  have h_step_hyp_44688 : ∀ σ : L₂ →+* ℂ, m₂.IsCoeffNormSumEqPred σ = m.IsCoeffNormSumEqPred (σ.comp iK) := fun σ => ha₂ σ
  beta_reduce at h_mem_hyp_962
  rw [← Finset.sum_div] at h_mem_hyp_962
  simp only [h_step_hyp_44688]
  rw [h_log_le_hyp_1168, ← Finset.sum_div]
  have hn₂ : (0 : ℝ) < finrank ℚ L₂ := by exact_mod_cast Module.finrank_pos
  have prop_fld_1452 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_eq_hyp_2206 : (0 : ℝ) < r := by exact_mod_cast hr
  generalize (∑ σ : L₂ →+* ℂ, Real.log (m.IsCoeffNormSumEqPred (σ.comp iK)).toReal) = S at hsum ⊢
  generalize (∑ σ : L₂ →+* ℂ, Real.log (m'.IsCoeffNormSumEqPred (σ.comp (i₁.comp a₁))).toReal) = T₂ at hsum h_sum_hyp_46
  generalize (∑ t : L →+* ℂ, Real.log (m'.IsCoeffNormSumEqPred t).toReal) = T at h_sum_hyp_46 h_mem_hyp_962
  generalize Real.log |(Algebra.norm ℚ c₀ : ℝ)| = N₂ at hsum ⊢
  generalize Real.log (FractionalIdeal.absNorm I : ℝ) = artinGaloisDef_906 at h_mem_hyp_962 ⊢
  generalize (finrank ℚ L₂ : ℝ) = n₂ at hn₂ h_sum_hyp_46 h_mem_hyp_962 ⊢
  generalize (finrank ℚ L : ℝ) = idealDef_218 at prop_fld_1452 h_sum_hyp_46 h_mem_hyp_962
  generalize (r : ℝ) = rr at h_eq_hyp_2206 hsum ⊢
  have hT : T₂ = n₂ * (T / idealDef_218) := by rw [← h_sum_hyp_46]; field_simp
  have key : -((-N₂ + artinGaloisDef_906) / rr + S / 2) / n₂ ≤ -(artinGaloisDef_906 / n₂ + T / 2 / idealDef_218) / rr := by
    rw [div_le_div_iff₀ hn₂ h_eq_hyp_2206]
    have e1 : ((-N₂ + artinGaloisDef_906) / rr + S / 2) * rr = -N₂ + artinGaloisDef_906 + rr * S / 2 := by
      rw [add_mul, div_mul_cancel₀ _ h_eq_hyp_2206.ne']; ring
    have e2 : (artinGaloisDef_906 / n₂ + T / 2 / idealDef_218) * n₂ = artinGaloisDef_906 + T₂ / 2 := by
      rw [add_mul, div_mul_cancel₀ _ hn₂.ne', hT]; ring
    rw [neg_mul, neg_mul, e1, e2]
    linarith
  have h2 := div_le_div_of_nonneg_right h_mem_hyp_962 h_eq_hyp_2206.le
  linarith

end Arithmetic2.AbelianHeights.Dual
