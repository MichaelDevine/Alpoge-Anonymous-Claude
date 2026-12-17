module
public import Proofs.General.AuxLemmas259
public import Proofs.NumberField.NumberFieldFinrankSubmodule6

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
open NumberField IsDedekindDomain Module AuxNs4886
open scoped nonZeroDivisors

namespace AuxNs4351

variable {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']

theorem aux_mem_lem_1776 {T : FractionalIdeal (𝓞 L')⁰ L'} (hT : T ≠ 0) {x : L'}
    (h : ∀ w : HeightOneSpectrum (𝓞 L'), ∃ z ∈ T, w.valuation L' x ≤ w.valuation L' z) : x ∈ T := by
  have key : ∀ u ∈ T⁻¹, x * u ∈ (1 : FractionalIdeal (𝓞 L')⁰ L') := by
    intro u hu
    have aux_sym_1515 : ∀ w : HeightOneSpectrum (𝓞 L'), w.valuation L' (x * u) ≤ 1 := by
      intro w
      obtain ⟨z, hz, hxz⟩ := h w
      obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).mp ((FractionalIdeal.mem_inv_iff hT).mp hu z hz)
      calc w.valuation L' (x * u) = w.valuation L' x * w.valuation L' u := map_mul _ _ _
        _ ≤ w.valuation L' z * w.valuation L' u := by gcongr
        _ = w.valuation L' (u * z) := by rw [map_mul, mul_comm]
        _ ≤ 1 := hr ▸ w.valuation_le_one r
    obtain ⟨r, hr⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 L') L' _ aux_sym_1515
    exact (FractionalIdeal.mem_one_iff _).mpr ⟨r, hr⟩
  have hle : FractionalIdeal.spanSingleton (𝓞 L')⁰ x * T⁻¹ ≤ 1 := by
    rw [FractionalIdeal.mul_le]
    intro i hi u hu
    obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).mp hi
    obtain ⟨r', hr'⟩ := (FractionalIdeal.mem_one_iff _).mp (key u hu)
    exact (FractionalIdeal.mem_one_iff _).mpr ⟨r * r', by rw [smul_mul_assoc, ← hr', Algebra.smul_def, map_mul]⟩
  have h_step_14262 : FractionalIdeal.spanSingleton (𝓞 L')⁰ x ≤ T :=
    calc FractionalIdeal.spanSingleton (𝓞 L')⁰ x = FractionalIdeal.spanSingleton (𝓞 L')⁰ x * T⁻¹ * T := by
          rw [mul_assoc, inv_mul_cancel₀ hT, mul_one]
      _ ≤ 1 * T := by gcongr
      _ = T := one_mul T
  exact FractionalIdeal.spanSingleton_le_iff_mem.mp h_step_14262

theorem aux_le_lem_1283 {I T : FractionalIdeal (𝓞 L')⁰ L'} (hT : T ≠ 0) {n : ℕ} (hn : n ≠ 0)
    (h : ∀ c ∈ I, ∀ w : HeightOneSpectrum (𝓞 L'), ∃ z ∈ T, w.valuation L' c ^ n ≤ w.valuation L' z) :
    I ^ n ≤ T := by
  have step : ∀ k, ∀ x ∈ I ^ k, ∀ w : HeightOneSpectrum (𝓞 L'), ∃ z ∈ T,
      w.valuation L' x ^ n ≤ w.valuation L' z ^ k := by
    intro k
    induction k with
    | zero =>
      intro x hx w
      rw [pow_zero] at hx
      obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hx
      exact ⟨0, (T : Submodule (𝓞 L') L').zero_mem, by rw [pow_zero]; exact pow_le_one' (w.valuation_le_one r) n⟩
    | succ k ih =>
      intro x hx
      rw [pow_succ] at hx
      refine FractionalIdeal.mul_induction_on
        (C := fun x => ∀ w : HeightOneSpectrum (𝓞 L'), ∃ z ∈ T, w.valuation L' x ^ n ≤ w.valuation L' z ^ (k + 1))
        hx ?_ ?_
      · intro x hx c hc w
        obtain ⟨z₁, hz₁, h₁⟩ := ih x hx w
        obtain ⟨z₂, hz₂, h₂⟩ := h c hc w
        rcases le_total (w.valuation L' z₁) (w.valuation L' z₂) with h12 | h12
        · refine ⟨z₂, hz₂, ?_⟩
          calc w.valuation L' (x * c) ^ n = w.valuation L' x ^ n * w.valuation L' c ^ n := by
                rw [map_mul, mul_pow]
            _ ≤ w.valuation L' z₁ ^ k * w.valuation L' z₂ := mul_le_mul' h₁ h₂
            _ ≤ w.valuation L' z₂ ^ k * w.valuation L' z₂ := by gcongr
            _ = w.valuation L' z₂ ^ (k + 1) := (pow_succ _ _).symm
        · refine ⟨z₁, hz₁, ?_⟩
          calc w.valuation L' (x * c) ^ n = w.valuation L' x ^ n * w.valuation L' c ^ n := by
                rw [map_mul, mul_pow]
            _ ≤ w.valuation L' z₁ ^ k * w.valuation L' z₂ := mul_le_mul' h₁ h₂
            _ ≤ w.valuation L' z₁ ^ k * w.valuation L' z₁ := by gcongr
            _ = w.valuation L' z₁ ^ (k + 1) := (pow_succ _ _).symm
      · intro x y hx hy w
        obtain ⟨z₁, hz₁, h₁⟩ := hx w
        obtain ⟨z₂, hz₂, h₂⟩ := hy w
        rcases le_total (w.valuation L' x) (w.valuation L' y) with hxy | hxy
        · refine ⟨z₂, hz₂, le_trans ?_ h₂⟩
          gcongr
          exact ((w.valuation L').map_add x y).trans (max_le hxy le_rfl)
        · refine ⟨z₁, hz₁, le_trans ?_ h₁⟩
          gcongr
          exact ((w.valuation L').map_add x y).trans (max_le le_rfl hxy)
  intro x hx
  refine aux_mem_lem_1776 hT fun w => ?_
  obtain ⟨z, hz, hxz⟩ := step n x hx w
  exact ⟨z, hz, (pow_le_pow_iff_left₀ zero_le' zero_le' hn).mp hxz⟩

variable [Algebra L L']

theorem aux_lem_544 {J : FractionalIdeal (𝓞 L)⁰ L} (aux_sym_5952 : J ≠ 0) :
    ∃ J' : FractionalIdeal (𝓞 L')⁰ L', J' ≠ 0 ∧ (∀ d ∈ J, algebraMap L L' d ∈ J') ∧
      ((FractionalIdeal.absNorm J' : ℚ) : ℝ) = ((FractionalIdeal.absNorm J : ℚ) : ℝ) ^ finrank L L' := by
  obtain ⟨a, aI, ha, h_step_6214⟩ := FractionalIdeal.exists_eq_spanSingleton_mul J
  have haI : aI ≠ ⊥ := by
    rintro rfl
    apply aux_sym_5952
    rw [h_step_6214, FractionalIdeal.coeIdeal_bot, mul_zero]
  have h_step_4123 : algebraMap (𝓞 L) L a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).mpr ha
  refine ⟨FractionalIdeal.spanSingleton (𝓞 L')⁰ (algebraMap L L' (algebraMap (𝓞 L) L a)⁻¹) *
    ↑(aI.map (algebraMap (𝓞 L) (𝓞 L'))), ?_, ?_, ?_⟩
  · refine mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr ((map_ne_zero _).mpr (inv_ne_zero h_step_4123)))
      (FractionalIdeal.coeIdeal_ne_zero.mpr
        ((Ideal.map_eq_bot_iff_of_injective (RingOfIntegers.algebraMap.injective L L')).not.mpr haI))
  · intro d hd
    rw [h_step_6214, FractionalIdeal.mem_singleton_mul] at hd
    obtain ⟨y, hy, rfl⟩ := hd
    obtain ⟨r, hr, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy
    rw [map_mul]
    exact FractionalIdeal.mem_singleton_mul.mpr ⟨_, (FractionalIdeal.mem_coeIdeal _).mpr
      ⟨algebraMap (𝓞 L) (𝓞 L') r, Ideal.mem_map_of_mem _ hr, rfl⟩, rfl⟩
  · rw [h_step_6214, map_mul, map_mul, FractionalIdeal.absNorm_span_singleton, FractionalIdeal.absNorm_span_singleton,
      FractionalIdeal.coeIdeal_absNorm, FractionalIdeal.coeIdeal_absNorm, Ideal.absNorm_algebraMap,
      AuxNs4886.AuxNs1097.finrank_eq_lem_75]
    simp only [Rat.cast_mul, Rat.cast_abs, Rat.cast_natCast, Nat.cast_pow]
    rw [AuxNs4886.AuxNs1097.finrank_alg_hom_eq_lem_17, mul_pow]
    norm_cast

end AuxNs4351

open AuxNs4351 in
public theorem aux_lem_18899 : auxDef_10522 := by
  intro g L K _ _ _ _ m J n aux_sym_5952 hn h_step_5457 aux_sym_3246
  classical
  obtain ⟨L₁, _, _, a₀, hPQ⟩ := AuxNs50.aux_decl_400 h_step_5457 aux_sym_3246
  refine ⟨L₁, inferInstance, inferInstance, a₀, fun L' K' _ _ _ _ _ b₀ hc => ?_⟩
  obtain ⟨⟨c₀, hc₀, h_step_36896⟩, hS⟩ := hPQ L' K' b₀ hc
  letI : Algebra L L' := (b₀.comp a₀).toAlgebra
  have h_step_6623 : (algebraMap L' K').comp (b₀.comp a₀) = (algebraMap K K').comp (algebraMap L K) := hc.1.symm
  set M := AuxNs4886.AuxNs1097.submoduleDef_119 L' K' (m.kaehlerAlgHomCoeffDef L' K')
  have aux_sym_7333 : M ≠ ⊥ := fun h => h_step_36896 ((Submodule.eq_bot_iff _).mp h c₀ hc₀)
  obtain ⟨J', h_step_51567, h_step_55648, h_step_44070⟩ := aux_lem_544 (L' := L') aux_sym_5952
  have hbound : ∀ c ∈ M, ∀ w : HeightOneSpectrum (𝓞 L'), ∃ z ∈ J', w.valuation L' c ^ n ≤ w.valuation L' z := by
    intro c hc w
    obtain ⟨d, hd, hle⟩ := hS (b₀.comp a₀) h_step_6623 w c hc
    exact ⟨_, h_step_55648 d hd, by rw [← map_pow]; exact hle⟩
  have h_step_53592 : (1 : L') ∈ J' ⊔ 1 := (le_sup_right : (1 : FractionalIdeal (𝓞 L')⁰ L') ≤ J' ⊔ 1)
    ((FractionalIdeal.mem_one_iff _).mpr ⟨1, map_one _⟩)
  have aux_sym_4786 : J' ⊔ 1 ≠ 0 := by
    intro h
    rw [h] at h_step_53592
    exact one_ne_zero ((FractionalIdeal.mem_zero_iff _).mp h_step_53592)
  have h_step_26114 : M ≤ ((J' ⊔ 1 : FractionalIdeal (𝓞 L')⁰ L') : Submodule (𝓞 L') L') := fun c hc =>
    aux_mem_lem_1776 aux_sym_4786 fun w => by
      by_cases hw : w.valuation L' c ≤ 1
      · exact ⟨1, h_step_53592, by rwa [map_one]⟩
      · obtain ⟨z, hz, hcz⟩ := hbound c hc w
        refine ⟨z, (le_sup_left : J' ≤ J' ⊔ 1) hz, le_trans ?_ hcz⟩
        calc w.valuation L' c = w.valuation L' c ^ 1 := (pow_one _).symm
          _ ≤ w.valuation L' c ^ n := pow_le_pow_right₀ (not_le.mp hw).le hn
  set I : FractionalIdeal (𝓞 L')⁰ L' := ⟨M, FractionalIdeal.isFractional_of_le h_step_26114⟩ with h_step_23368
  have hI0 : I ≠ 0 := by
    intro h
    apply aux_sym_7333
    simpa [h_step_23368] using congrArg FractionalIdeal.coeToSubmodule h
  refine ⟨I, hI0, rfl, ?_⟩
  have aux_sym_5406 : I ^ n ≤ J' := aux_le_lem_1283 h_step_51567 hn.ne' fun c hc w => hbound c hc w
  have hle := AuxNs4886.AuxNs1097.aux_le_lem_568 (pow_ne_zero n hI0) aux_sym_5406
  rw [map_pow] at hle
  have h_step_15765 : (0 : ℝ) < ((FractionalIdeal.absNorm J : ℚ) : ℝ) := by
    have h0 : FractionalIdeal.absNorm J ≠ 0 := FractionalIdeal.absNorm_eq_zero_iff.not.mpr aux_sym_5952
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg J) (Ne.symm h0)
  have aux_sym_5417 : (finrank L L' : ℝ) * Real.log ((FractionalIdeal.absNorm J : ℚ) : ℝ) ≤
      n * Real.log ((FractionalIdeal.absNorm I : ℚ) : ℝ) := by
    rw [← Real.log_pow, ← Real.log_pow, ← h_step_44070]
    refine Real.log_le_log ?_ (by exact_mod_cast hle)
    rw [h_step_44070]
    exact pow_pos h_step_15765 _
  have h_step_19598 : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.mpr Module.finrank_pos
  have h_step_47537 : (0 : ℝ) < finrank L L' := Nat.cast_pos.mpr Module.finrank_pos
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfin : (finrank ℚ L' : ℝ) = finrank ℚ L * finrank L L' := by
    rw [← Module.finrank_mul_finrank ℚ L L']
    push_cast
    ring
  rw [hfin]
  have h1 : Real.log ((FractionalIdeal.absNorm J : ℚ) : ℝ) / (n * finrank ℚ L) ≤
      Real.log ((FractionalIdeal.absNorm I : ℚ) : ℝ) / (finrank ℚ L * finrank L L') := by
    rw [div_le_div_iff₀ (mul_pos hnpos h_step_19598) (mul_pos h_step_19598 h_step_47537)]
    nlinarith [mul_le_mul_of_nonneg_left aux_sym_5417 h_step_19598.le]
  have h2 : -(Real.log ((FractionalIdeal.absNorm J : ℚ) : ℝ) / n +
      ∑ σ : L →+* ℂ, Real.log (m.integralRingHomAlgHomDef σ).toReal / 2) / finrank ℚ L =
      -(Real.log ((FractionalIdeal.absNorm J : ℚ) : ℝ) / (n * finrank ℚ L)) -
        (∑ σ : L →+* ℂ, Real.log (m.integralRingHomAlgHomDef σ).toReal / 2) / finrank ℚ L := by
    field_simp
    ring
  rw [h2]
  linarith

end aux_sym_5167.aux_sym_6953.Dual
