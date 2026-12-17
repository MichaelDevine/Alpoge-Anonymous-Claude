module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace51

public section

namespace aux_sym_5167.aux_sym_3096.AuxNs3460

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Module
open scoped NNReal

variable {K : Type} [Field K] [NumberField K]

private theorem norm_nnreal_le_lem : (1 : ℝ≥0) ≤ ‖discr K‖₊ := by
  rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_nnnorm, Int.norm_eq_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero K)

private theorem finrank_ennreal_le_lem :
    minkowskiBound K ↑1 ≤ ((2 ^ finrank ℚ K * ‖discr K‖₊ : ℝ≥0) : ENNReal) := by
  rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis, Units.val_one,
    FractionalIdeal.absNorm_one, Rat.cast_one, ENNReal.ofReal_one, one_mul,
    mixedEmbedding.finrank, volume_fundamentalDomain_latticeBasis]
  have hD := norm_nnreal_le_lem (K := K)
  have h_step_54948 : NNReal.sqrt ‖discr K‖₊ ≤ ‖discr K‖₊ := by
    rw [NNReal.sqrt_le_iff_le_sq]
    exact le_self_pow₀ hD two_ne_zero
  calc (2 : ENNReal)⁻¹ ^ nrComplexPlaces K * ↑(NNReal.sqrt ‖discr K‖₊) * 2 ^ finrank ℚ K
      ≤ 1 * ↑‖discr K‖₊ * 2 ^ finrank ℚ K := by
        gcongr
        exact pow_le_one₀ (by positivity) (ENNReal.inv_le_one.mpr one_le_two)
    _ = ((2 ^ finrank ℚ K * ‖discr K‖₊ : ℝ≥0) : ENNReal) := by
        push_cast
        ring

private theorem intermediate_field_place_le_lem :
    ∃ θ : 𝓞 K, IntermediateField.adjoin ℚ {(θ : K)} = ⊤ ∧
      ∀ w : InfinitePlace K, w θ ≤ 2 ^ finrank ℚ K * (‖discr K‖₊ : ℝ) + 2 := by
  set B : ℝ≥0 := 2 ^ finrank ℚ K * ‖discr K‖₊ + 1 with h_step_32497
  have hB (c : ℝ≥0) (hc : 1 ≤ c) : minkowskiBound K ↑1 < (c : ENNReal) * B := by
    refine finrank_ennreal_le_lem.trans_lt ?_
    rw [← ENNReal.coe_mul, ENNReal.coe_lt_coe]
    exact (lt_add_one _).trans_le (le_mul_of_one_le_left (by positivity) hc)
  have hB1 : (B : ℝ) = 2 ^ finrank ℚ K * (‖discr K‖₊ : ℝ) + 1 := by
    rw [h_step_32497]
    push_cast
    rfl
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  rcases w₀.isReal_or_isComplex with hw₀ | hw₀
  · obtain ⟨θ, hθ, hlt⟩ := exists_primitive_element_lt_of_isReal K hw₀
      (hB _ (one_le_convexBodyLTFactor K))
    refine ⟨θ, hθ, fun w => (hlt w).le.trans ?_⟩
    have h0 : (0 : ℝ) ≤ 2 ^ finrank ℚ K * (‖discr K‖₊ : ℝ) := by positivity
    rw [NNReal.coe_max, NNReal.coe_one, max_le_iff, hB1]
    constructor <;> linarith
  · obtain ⟨θ, hθ, hlt⟩ := exists_primitive_element_lt_of_isComplex K hw₀
      (hB _ (one_le_convexBodyLT'Factor K))
    refine ⟨θ, hθ, fun w => (hlt w).le.trans ?_⟩
    have h0 : (0 : ℝ) ≤ 2 ^ finrank ℚ K * (‖discr K‖₊ : ℝ) := by positivity
    rw [Real.sqrt_le_iff, hB1]
    constructor <;> nlinarith

theorem aux_lem_22486 : intermediateFieldNumberFieldFinrankDef_7 := by
  intro K _ _
  obtain ⟨θ, hθ, hle⟩ := intermediate_field_place_le_lem (K := K)
  refine ⟨θ, hθ, ?_⟩
  have hD : (‖discr K‖₊ : ℝ) = ((discr K).natAbs : ℝ) := by
    rw [coe_nnnorm, Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]
  have hD1 : (1 : ℝ) ≤ (discr K).natAbs := hD ▸ NNReal.coe_le_coe.mpr norm_nnreal_le_lem
  have hd : (2 : ℝ) ≤ 2 ^ finrank ℚ K := le_self_pow₀ one_le_two finrank_pos.ne'
  rw [house, canonicalEmbedding.norm_le_iff]
  intro φ
  rw [← InfinitePlace.apply]
  refine (hle _).trans ?_
  rw [hD, pow_succ]
  nlinarith

end aux_sym_5167.aux_sym_3096.AuxNs3460
