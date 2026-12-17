module
public import Proofs.General.AuxLemmas259
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationEq8
public import Proofs.NumberField.NumberFieldRingHomAlgHom6
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyExists

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
namespace AuxNs4402
open Module NumberField IsDedekindDomain AuxNs4886
open scoped NNReal ENNReal nonZeroDivisors

theorem aux_lt_lem_314 {x y : WithZero (Multiplicative ℤ)} (h : x * y = 1) (hy : y ≤ 1) : ¬ x < 1 := by
  intro hx
  have h' : x * y ≤ x * 1 := mul_le_mul' le_rfl hy
  rw [h, mul_one] at h'
  exact lt_irrefl _ (h'.trans_lt hx)

theorem aux_le_lem_9433 {x y : WithZero (Multiplicative ℤ)} (h : x * y = 1) (hx : x ≤ 1) : 1 ≤ y :=
  calc 1 = x * y := h.symm
    _ ≤ 1 * y := mul_le_mul' hx le_rfl
    _ = y := one_mul y

theorem ne_zero_of_number_field_finset_lem {L : Type} [Field L] [NumberField L] (S : Finset (HeightOneSpectrum (𝓞 L))) :
    ∃ D : ℕ, D ≠ 0 ∧ ∀ w ∈ S, w.valuation L (D : L) < 1 := by
  classical
  refine ⟨∏ w ∈ S, Ideal.absNorm w.asIdeal, Finset.prod_ne_zero_iff.mpr fun w _ =>
    Ideal.absNorm_eq_zero_iff.not.mpr w.ne_bot, fun w hw => ?_⟩
  have hmem : ((∏ w ∈ S, Ideal.absNorm w.asIdeal : ℕ) : 𝓞 L) ∈ w.asIdeal := by
    rw [← Finset.mul_prod_erase S _ hw, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  rw [← map_natCast (algebraMap (𝓞 L) L)]
  exact (w.valuation_lt_one_iff_mem _).mpr hmem

theorem lt_of_number_field_ring_hom_lem_2 {L : Type} [Field L] [NumberField L] {a : L →+* aux_sym_7787} {s : aux_sym_3292} {w : HeightOneSpectrum (𝓞 L)}
    (hs : s.AuxNs4698 a w) {D : ℕ} (hD : D ≠ 0) (hw : w.valuation L (D : L) < 1) : s.v (a (D : L)) < 1 := by
  have hD0 : (D : L) ≠ 0 := Nat.cast_ne_zero.mpr hD
  have hinv : ¬ s.v (a (D : L)⁻¹) ≤ 1 := fun h =>
    aux_lt_lem_314 (by rw [← map_mul, mul_inv_cancel₀ hD0, map_one]) ((hs _).mp h) hw
  rw [map_inv₀, map_inv₀, not_le] at hinv
  exact (one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ((map_ne_zero a).mpr hD0)))).mp hinv

theorem ennreal_nnreal_lt_lem_6 {x y : ℝ≥0} {N : ℝ≥0∞} {r : ℕ} (k : ℕ) (h : 1 ≤ (x : ℝ≥0∞) * N ^ r) (hy0 : y ≠ 0)
    (hy : y < 1) : 1 < ((x ^ k * y⁻¹ : ℝ≥0) : ℝ≥0∞) * N ^ (r * k) := by
  have hX : 1 ≤ ((x : ℝ≥0∞) * N ^ r) ^ k := one_le_pow₀ h
  have hy' : (1 : ℝ≥0∞) < ((y⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast (one_lt_inv₀ (pos_iff_ne_zero.mpr hy0)).mpr hy
  calc 1 < ((y⁻¹ : ℝ≥0) : ℝ≥0∞) := hy'
    _ ≤ ((y⁻¹ : ℝ≥0) : ℝ≥0∞) * ((x : ℝ≥0∞) * N ^ r) ^ k := le_mul_of_one_le_right zero_le hX
    _ = ((x ^ k * y⁻¹ : ℝ≥0) : ℝ≥0∞) * N ^ (r * k) := by
      rw [ENNReal.coe_mul, ENNReal.coe_pow, pow_mul]
      ring

end AuxNs4402

open Module NumberField IsDedekindDomain AuxNs4886 AuxNs4402 in
open scoped NNReal ENNReal nonZeroDivisors in
public theorem aux_lem_12610 : auxDef_12686 := by
  intro aux_sym_9614 h_step_41257 h_step_11403 h_step_42762 L K F _ _ _ _ _ _ a ψ aux_sym_446 g m J r aux_sym_5952 hr h_step_5457 hloc
  classical
  obtain ⟨d₀, h_step_37346, hd₀⟩ : ∃ d₀ ∈ J, d₀ ≠ 0 := by
    have h_step_29992 : (J : Submodule (𝓞 L) L) ≠ ⊥ := fun h => aux_sym_5952 (FractionalIdeal.coeToSubmodule_eq_bot.mp h)
    exact Submodule.exists_mem_ne_zero_of_ne_bot h_step_29992
  obtain ⟨aux_sym_8085, hSA⟩ := h_step_41257 L K F a ψ aux_sym_446 g m
  set S₀ := (HeightOneSpectrum.Support.finite (𝓞 L) d₀⁻¹).toFinset with h_step_11691
  obtain ⟨D, hD, h_step_48966⟩ := ne_zero_of_number_field_finset_lem (aux_sym_8085 ∪ S₀)
  have hD0 : (D : L) ≠ 0 := Nat.cast_ne_zero.mpr hD
  set k := ⌈Real.log D⌉₊ + 1 with hk
  have aux_sym_6142 : 0 < k := Nat.succ_pos _
  have hrk : 0 < r * k := Nat.mul_pos hr aux_sym_6142
  set J' := J ^ k * FractionalIdeal.spanSingleton (𝓞 L)⁰ ((D : L)⁻¹) with hJ'
  have hmem : ∀ d ∈ J, d ^ k * (D : L)⁻¹ ∈ J' := fun d hd =>
    FractionalIdeal.mul_mem_mul (by rw [← FractionalIdeal.mem_coe, FractionalIdeal.coe_pow]; exact Submodule.pow_mem_pow _ hd k)
      (FractionalIdeal.mem_spanSingleton_self _ _)
  have h_step_37854 : FractionalIdeal.absNorm J ≠ 0 := FractionalIdeal.absNorm_eq_zero_iff.not.mpr aux_sym_5952
  have hnorm : FractionalIdeal.absNorm J' = FractionalIdeal.absNorm J ^ k * ((D : ℚ)⁻¹) ^ finrank ℚ L := by
    rw [hJ', map_mul, map_pow, FractionalIdeal.absNorm_span_singleton,
      show ((D : L))⁻¹ = algebraMap ℚ L ((D : ℚ)⁻¹) by rw [map_inv₀, map_natCast], Algebra.norm_algebraMap,
      abs_of_nonneg (by positivity)]
  have h_step_51567 : J' ≠ 0 := by
    intro h
    have h' := hnorm
    rw [h, map_zero] at h'
    exact mul_ne_zero (pow_ne_zero _ h_step_37854) (pow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.mpr hD))) h'.symm
  have aux_sym_3246 : numberFieldRingHomAlgHomDef_13 m fun L' _ _ j w' c => ∃ d ∈ J', w'.valuation L' (c ^ (r * k)) ≤ w'.valuation L' (j d) := by
    refine AuxNs1945.aux_lem_8599 L K (fun L' K' _ _ _ _ _ j w' =>
      ∀ c ∈ smoothMultipliers_2 L' (𝓞 L') (m.kaehlerAlgHomCoeffDef L' K'), ∃ d ∈ J', w'.valuation L' (c ^ (r * k)) ≤ w'.valuation L' (j d))
      (aux_sym_8085 ∪ S₀) ?_ ?_
    · obtain ⟨L₁, _, _, a₁, h⟩ := hSA
      refine ⟨L₁, inferInstance, inferInstance, a₁, fun L' K' _ _ _ _ _ b hb j hj w' hw' c hc => ?_⟩
      have hc1 : w'.valuation L' c ≤ 1 :=
        h L' K' b hb j hj w' c hc fun w hw => hw' w (Finset.mem_union_left _ hw)
      refine ⟨d₀ ^ k * (D : L)⁻¹, hmem d₀ h_step_37346, ?_⟩
      letI := j.toAlgebra
      obtain ⟨w, hw⟩ := AuxNs1945.AuxNs764.AuxNs919.aux_exists_lem_398 (L := L) w'
      have h_step_53232 : ¬ 1 < w.valuation L d₀⁻¹ := fun h1 =>
        hw' w (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr h1)) hw
      have hd : ¬ w'.valuation L' (j d₀) < 1 := fun hlt =>
        aux_lt_lem_314 (by rw [← map_mul, mul_inv_cancel₀ hd₀, map_one]) (not_lt.mp h_step_53232) ((hw d₀).mp hlt)
      calc w'.valuation L' (c ^ (r * k)) ≤ 1 := by
            rw [map_pow]
            exact pow_le_one₀ zero_le' hc1
        _ ≤ w'.valuation L' (j (d₀ ^ k * (D : L)⁻¹)) := by
          rw [map_mul, map_pow, map_inv₀, map_natCast, map_mul, map_pow, map_inv₀]
          refine Left.one_le_mul (one_le_pow₀ (not_lt.mp hd)) (aux_le_lem_9433 (x := w'.valuation L' (D : L'))
            (mul_inv_cancel₀ ((Valuation.ne_zero_iff _).mpr (Nat.cast_ne_zero.mpr hD))) ?_)
          simpa using w'.valuation_le_one (K := L') (D : 𝓞 L')
    · intro w hw
      obtain ⟨s, hs⟩ := (aux_sym_9614 L a).1 w
      obtain ⟨d, h_step_11957, hd⟩ := hloc s
      have h_step_33768 : s.v (a (D : L)) < 1 := lt_of_number_field_ring_hom_lem_2 hs hD (h_step_48966 w hw)
      have hgt : 1 < (s.v (a (d ^ k * (D : L)⁻¹)) : ℝ≥0∞) *
          valuationEnnrealNnrealDef s (ψ m.coeff) (fun j => ψ (m.coord j)) ^ (r * k) := by
        simp only [map_mul, map_pow, map_inv₀]
        exact ennreal_nnreal_lt_lem_6 k hd ((Valuation.ne_zero_iff _).mpr ((map_ne_zero a).mpr hD0)) h_step_33768
      obtain ⟨L₁, _, _, a₁, h⟩ := h_step_11403 L K F a ψ aux_sym_446 g m s w (r * k) (d ^ k * (D : L)⁻¹) hs hgt hrk
      exact ⟨L₁, inferInstance, inferInstance, a₁, fun L' K' _ _ _ _ _ b hb j hj w' hw' c hc =>
        ⟨_, hmem d h_step_11957, h L' K' b hb j hj w' c hc hw'⟩⟩
  refine AuxNs303.of_number_field_lem_33 (h_step_42762 g L K m J' (r * k) h_step_51567 hrk h_step_5457 aux_sym_3246) ?_
  have hf : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_step_19598 : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero hD
  have h_step_10155 : ((FractionalIdeal.absNorm J : ℚ) : ℝ) ≠ 0 := by exact_mod_cast h_step_37854
  have aux_sym_5417 : Real.log ((FractionalIdeal.absNorm J' : ℚ) : ℝ) =
      k * Real.log ((FractionalIdeal.absNorm J : ℚ) : ℝ) - finrank ℚ L * Real.log D := by
    rw [hnorm]
    push_cast
    rw [Real.log_mul (pow_ne_zero _ h_step_10155) (pow_ne_zero _ (inv_ne_zero h_step_19598.ne')), Real.log_pow, Real.log_pow,
      Real.log_inv]
    ring
  have h_step_19852 : Real.log D ≤ (r : ℝ) * k := by
    have h1 : Real.log D ≤ k := by
      rw [hk]
      push_cast
      linarith [Nat.le_ceil (Real.log D)]
    have h2 : (k : ℝ) ≤ r * k := by
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    linarith
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have h_step_2061 : (0 : ℝ) < k := by exact_mod_cast aux_sym_6142
  rw [aux_sym_5417]
  push_cast
  set N := Real.log ((FractionalIdeal.absNorm J : ℚ) : ℝ)
  set aux_sym_4990 := ∑ σ : L →+* ℂ, Real.log (m.integralRingHomAlgHomDef σ).toReal / 2
  have key : -((k * N - finrank ℚ L * Real.log D) / (r * k) + aux_sym_4990) / finrank ℚ L =
      -(N / r + aux_sym_4990) / finrank ℚ L + Real.log D / (r * k) := by
    field_simp
    ring
  rw [key]
  have : Real.log D / (r * k) ≤ 1 := (div_le_one (by positivity)).mpr h_step_19852
  linarith

end aux_sym_5167.aux_sym_6953.Dual
