module
public import Proofs.General.AuxDefs20
public import Proofs.NumberField.NumberFieldFinrankSubmodule6

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104
open Dual NumberField IsDedekindDomain Module AuxNs4886
open scoped NNReal ENNReal nonZeroDivisors

namespace AuxNs5103

theorem le_of_number_field_ring_hom_lem_4 {L : Type} [Field L] [NumberField L] {a : L →+* aux_sym_7787} {s : aux_sym_3292}
    {w : HeightOneSpectrum (𝓞 L)} (hs : s.AuxNs4698 a w) {x y : L} (h : s.v (a x) ≤ s.v (a y)) :
    w.valuation L x ≤ w.valuation L y := by
  by_cases hy : y = 0
  · subst hy
    have hx : x = 0 := by
      have : s.v (a x) = 0 := le_antisymm (by simpa using h) zero_le'
      simpa using this
    simp [hx]
  · have hy' : 0 < s.v (a y) := zero_lt_iff.2 (by simpa using hy)
    have hwy : 0 < w.valuation L y := zero_lt_iff.2 (by simpa using hy)
    have h1 : s.v (a (x / y)) ≤ 1 := by rw [map_div₀, map_div₀]; exact (div_le_one₀ hy').2 h
    have h2 := (hs (x / y)).1 h1
    rwa [map_div₀, div_le_one₀ hwy] at h2

theorem le_of_ennreal_nnreal_lem_15 {x y : ℝ≥0} {N : ℝ≥0∞} (h1 : 1 ≤ (y : ℝ≥0∞) * N) (h2 : (x : ℝ≥0∞) * N ≤ 1) : x ≤ y := by
  have aux_sym_6804 : N ≠ 0 := by
    rintro rfl
    rw [mul_zero] at h1
    exact absurd h1 (by norm_num)
  by_cases h_step_41961 : N = ⊤
  · subst h_step_41961
    have hx : (x : ℝ≥0∞) = 0 := by
      by_contra aux_sym_8036
      rw [ENNReal.mul_top aux_sym_8036] at h2
      exact absurd h2 (by simp)
    rw [ENNReal.coe_eq_zero] at hx
    rw [hx]
    exact zero_le'
  · lift N to ℝ≥0 using h_step_41961 with n
    have h := h2.trans h1
    rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, ENNReal.coe_le_coe] at h
    exact le_of_mul_le_mul_right h (pos_iff_ne_zero.2 (by simpa using aux_sym_6804))

theorem aux_mem_lem_1776 {L' : Type} [Field L'] [NumberField L'] {T : FractionalIdeal (𝓞 L')⁰ L'}
    (hT : T ≠ 0) {x : L'}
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

variable {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']

theorem finrank_alg_hom_ne_zero_lem {J : FractionalIdeal (𝓞 L)⁰ L} (aux_sym_5952 : J ≠ 0) :
    ∃ J' : FractionalIdeal (𝓞 L')⁰ L', J' ≠ 0 ∧
      (∀ T : FractionalIdeal (𝓞 L')⁰ L', (∀ d ∈ J, algebraMap L L' d ∈ T) → J' ≤ T) ∧
      ((FractionalIdeal.absNorm J' : ℚ) : ℝ) = ((FractionalIdeal.absNorm J : ℚ) : ℝ) ^ finrank L L' := by
  obtain ⟨a, aI, ha, h_step_6214⟩ := FractionalIdeal.exists_eq_spanSingleton_mul J
  have haI : aI ≠ ⊥ := by
    rintro rfl
    apply aux_sym_5952
    rw [h_step_6214, FractionalIdeal.coeIdeal_bot, mul_zero]
  have h_step_4123 : algebraMap (𝓞 L) L a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).mpr ha
  have hst : ∀ t : 𝓞 L, algebraMap (𝓞 L') L' (algebraMap (𝓞 L) (𝓞 L') t) =
      algebraMap L L' (algebraMap (𝓞 L) L t) := fun t => by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  refine ⟨FractionalIdeal.spanSingleton (𝓞 L')⁰ (algebraMap L L' (algebraMap (𝓞 L) L a)⁻¹) *
    ↑(aI.map (algebraMap (𝓞 L) (𝓞 L'))), ?_, ?_, ?_⟩
  · refine mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr ((map_ne_zero _).mpr (inv_ne_zero h_step_4123)))
      (FractionalIdeal.coeIdeal_ne_zero.mpr
        ((Ideal.map_eq_bot_iff_of_injective (RingOfIntegers.algebraMap.injective L L')).not.mpr haI))
  · intro T hT
    rw [FractionalIdeal.mul_le]
    intro i hi j hj
    obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).mp hi
    obtain ⟨y, hy, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hj
    rw [smul_mul_assoc]
    refine (T : Submodule (𝓞 L') L').smul_mem r ?_
    refine Submodule.span_induction
      (p := fun y _ => algebraMap L L' (algebraMap (𝓞 L) L a)⁻¹ * algebraMap (𝓞 L') L' y ∈ T) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨t, ht, rfl⟩
      rw [hst, ← map_mul]
      refine hT _ ?_
      rw [h_step_6214]
      exact FractionalIdeal.mem_singleton_mul.mpr ⟨_, (FractionalIdeal.mem_coeIdeal _).mpr ⟨t, ht, rfl⟩, rfl⟩
    · rw [map_zero, mul_zero]
      exact (T : Submodule (𝓞 L') L').zero_mem
    · intro x y _ _ hx hy
      rw [map_add, mul_add]
      exact (T : Submodule (𝓞 L') L').add_mem hx hy
    · intro c x _ hx
      have e : algebraMap L L' (algebraMap (𝓞 L) L a)⁻¹ * algebraMap (𝓞 L') L' (c • x) =
          c • (algebraMap L L' (algebraMap (𝓞 L) L a)⁻¹ * algebraMap (𝓞 L') L' x) := by
        rw [smul_eq_mul, map_mul, Algebra.smul_def]
        ring
      rw [e]
      exact (T : Submodule (𝓞 L') L').smul_mem c hx
  · rw [h_step_6214, map_mul, map_mul, FractionalIdeal.absNorm_span_singleton, FractionalIdeal.absNorm_span_singleton,
      FractionalIdeal.coeIdeal_absNorm, FractionalIdeal.coeIdeal_absNorm, Ideal.absNorm_algebraMap,
      AuxNs4886.AuxNs1097.finrank_eq_lem_75]
    simp only [Rat.cast_mul, Rat.cast_abs, Rat.cast_natCast, Nat.cast_pow]
    rw [AuxNs4886.AuxNs1097.finrank_alg_hom_eq_lem_17, mul_pow]
    norm_cast

end AuxNs5103

open AuxNs5103 in
public theorem aux_lem_3812 : auxDef_8921 := by
  intro hF L K F _ _ _ _ _ _ a ψ aux_sym_446 g m 𝔞 H aux_sym_2510 aux_sym_7917 hst
  classical
  obtain ⟨L₁, _, _, a₀, hm⟩ := hst
  obtain ⟨a₁, ha₁⟩ := (hF.aux_sym_9273 L a).2.2.2 L₁ a₀
  obtain ⟨⟨K₁, _, _, _, hK₁⟩, hψ₁⟩ := (hF.aux_sym_6226 L K F a ψ aux_sym_446).2 L₁ a₀ a₁ ha₁
  obtain ⟨ψ₁, h_step_2569, h_step_28258, -⟩ := hψ₁ K₁ hK₁
  obtain ⟨I', h_step_2860, h_step_7232, h_step_11739⟩ := hm L₁ K₁ (RingHom.id L₁) (by rw [RingHom.id_comp]; exact hK₁)
  have aux_sym_2202 : ∀ e, ψ₁ (algebraMap K K₁ e) = ψ e := fun e => congrArg (· e) h_step_28258
  have hbasis : AuxNs146 L₁ (algebraMap K K₁ ∘ fun j => (m.coord j : K)) := by
    rw [(hF.aux_sym_512 L₁ K₁ F a₁ ψ₁ h_step_2569 g 0 _).1]
    have h := (hF.aux_sym_512 L K F a ψ aux_sym_446 g 0 (fun j => (m.coord j : K))).1.mp ((hF.aux_sym_6498 L K g).1 m).1
    convert h using 1
    funext j
    simp [aux_sym_2202]
  have hN := hF.aux_sym_409 L₁ K₁ F a₁ ψ₁ h_step_2569 g (algebraMap K K₁ m.coeff)
    (algebraMap K K₁ ∘ fun j => (m.coord j : K)) I' hbasis h_step_2860 (by rw [h_step_7232]; rfl)
  have hmem : ∀ c ∈ 𝔞, a₀ c ∈ I' := by
    intro c hc
    refine aux_mem_lem_1776 h_step_2860 fun w => ?_
    obtain ⟨s, hs⟩ := (hF.aux_sym_9273 L₁ a₁).1 w
    obtain ⟨c', hc', h1⟩ := hN s
    simp only [Function.comp_def, aux_sym_2202] at h1
    refine ⟨c', hc', le_of_number_field_ring_hom_lem_4 hs ?_⟩
    rw [← RingHom.comp_apply a₁ a₀, ha₁]
    exact le_of_ennreal_nnreal_lem_15 h1 (aux_sym_7917 c hc s)
  obtain ⟨e, he, aux_sym_5070⟩ := I'.isFractional
  have aux_sym_8036 : e ≠ 0 := nonZeroDivisors.ne_zero he
  obtain ⟨e', aux_sym_7719⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {e}))
  have aux_sym_1930 : Ideal.absNorm (Ideal.span {e}) ≠ 0 :=
    Ideal.absNorm_eq_zero_iff.not.2 (by simpa using aux_sym_8036)
  have h_step_43002 : IsFractional (𝓞 L)⁰ (𝔞 : Submodule (𝓞 L) L) := by
    refine ⟨(Ideal.absNorm (Ideal.span {e}) : 𝓞 L), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast aux_sym_1930),
      fun c hc => ?_⟩
    obtain ⟨r, hr⟩ := aux_sym_5070 _ (hmem c hc)
    have hint : IsIntegral ℤ (a₀ ((Ideal.absNorm (Ideal.span {e}) : L) * c)) := by
      rw [map_mul, map_natCast]
      have : (Ideal.absNorm (Ideal.span {e}) : L₁) * a₀ c = algebraMap (𝓞 L₁) L₁ (e' * r) := by
        rw [map_mul, hr, Algebra.smul_def, ← mul_assoc, ← map_mul, aux_sym_7719, map_natCast]
      rw [this]
      exact (IsIntegralClosure.isIntegral_iff (A := 𝓞 L₁)).2 ⟨e' * r, rfl⟩
    obtain ⟨y, hy⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 L)).1
      ((isIntegral_algHom_iff a₀.toIntAlgHom a₀.injective).1 hint)
    exact ⟨y, by rw [hy, Algebra.smul_def, map_natCast]⟩
  set I : FractionalIdeal (𝓞 L)⁰ L := ⟨𝔞, h_step_43002⟩ with h_step_23368
  have hI0 : I ≠ 0 := by
    intro h
    apply aux_sym_2510
    simpa [h_step_23368] using congrArg FractionalIdeal.coeToSubmodule h
  refine ⟨I, hI0, rfl, ?_⟩
  letI : Algebra L L₁ := a₀.toAlgebra
  obtain ⟨J', h_step_51567, h_step_6093, h_step_44070⟩ := finrank_alg_hom_ne_zero_lem (L' := L₁) hI0
  have hle := AuxNs4886.AuxNs1097.aux_le_lem_568 h_step_51567 (h_step_6093 I' fun d hd => hmem d hd)
  have h_step_14311 : (0 : ℝ) < ((FractionalIdeal.absNorm I : ℚ) : ℝ) := by
    have h0 : FractionalIdeal.absNorm I ≠ 0 := FractionalIdeal.absNorm_eq_zero_iff.not.mpr hI0
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I) (Ne.symm h0)
  have h_step_33207 : (0 : ℝ) < ((FractionalIdeal.absNorm I' : ℚ) : ℝ) := by
    have h0 : FractionalIdeal.absNorm I' ≠ 0 := FractionalIdeal.absNorm_eq_zero_iff.not.mpr h_step_2860
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I') (Ne.symm h0)
  have aux_sym_5417 : Real.log ((FractionalIdeal.absNorm I' : ℚ) : ℝ) ≤
      finrank L L₁ * Real.log ((FractionalIdeal.absNorm I : ℚ) : ℝ) := by
    rw [← Real.log_pow, ← h_step_44070]
    exact Real.log_le_log h_step_33207 (by exact_mod_cast hle)
  have hD : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.mpr Module.finrank_pos
  have h_step_47537 : (0 : ℝ) < finrank L L₁ := Nat.cast_pos.mpr Module.finrank_pos
  have hfin : (finrank ℚ L₁ : ℝ) = finrank ℚ L * finrank L L₁ := by
    rw [← Module.finrank_mul_finrank ℚ L L₁]
    push_cast
    ring
  have key : Real.log ((FractionalIdeal.absNorm I' : ℚ) : ℝ) / finrank ℚ L₁ ≤
      Real.log ((FractionalIdeal.absNorm I : ℚ) : ℝ) / finrank ℚ L := by
    rw [hfin, div_le_div_iff₀ (mul_pos hD h_step_47537) hD]
    calc Real.log ((FractionalIdeal.absNorm I' : ℚ) : ℝ) * finrank ℚ L
        ≤ finrank L L₁ * Real.log ((FractionalIdeal.absNorm I : ℚ) : ℝ) * finrank ℚ L :=
          mul_le_mul_of_nonneg_right aux_sym_5417 hD.le
      _ = Real.log ((FractionalIdeal.absNorm I : ℚ) : ℝ) * (finrank ℚ L * finrank L L₁) := by ring
  beta_reduce at h_step_11739
  linarith

end aux_sym_5167.aux_sym_6953.AuxNs4104
