module
public import Proofs.Galois.GaloisNumberFieldTrace

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField Module

attribute [local instance] FractionRing.liftAlgebra in
private theorem finrank_ideal_eq_of_number_field_lem_5 (F L : Type) [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (I : Ideal (𝓞 F)) :
    Ideal.absNorm (I.map (algebraMap (𝓞 F) (𝓞 L))) = Ideal.absNorm I ^ finrank F L := by
  rw [Ideal.absNorm_algebraMap, IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L]

private theorem finrank_ideal_mem_of_number_field_lem (F L : Type) [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (S : Finset (Ideal (𝓞 F))) :
    Ideal.absNorm (Ideal.span {((finrank F L : ℕ) : 𝓞 L)} *
        (∏ w ∈ S, w).map (algebraMap (𝓞 F) (𝓞 L))) =
      finrank F L ^ finrank ℚ L * (∏ w ∈ S, Ideal.absNorm w) ^ finrank F L := by
  rw [map_mul, Ideal.absNorm_span_natCast, RingOfIntegers.rank, finrank_ideal_eq_of_number_field_lem_5,
    map_prod]

theorem aux_lem_30335 : auxDef_6838 := by
  intro hdvd F L _ _ _ _ _ _ S hS h_step_5122
  have aux_sym_2075 := map_dvd Ideal.absNorm (hdvd F L S h_step_5122)
  rw [finrank_ideal_mem_of_number_field_lem] at aux_sym_2075
  have hn : 0 < finrank F L := finrank_pos
  have hw : ∀ w ∈ S, (Ideal.absNorm w : ℝ) ≠ 0 := fun w h_step_53232 ↦ by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr (hS w h_step_53232))
  have aux_sym_8200 : (∏ w ∈ S, (Ideal.absNorm w : ℝ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hw
  have hpos : (0 : ℝ) < finrank F L ^ finrank ℚ L * (∏ w ∈ S, (Ideal.absNorm w : ℝ)) ^
      finrank F L := by
    have : (0 : ℝ) < finrank F L := by exact_mod_cast hn
    positivity
  have hD : (0 : ℝ) < Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) := by
    have := Ideal.absNorm_eq_zero_iff.not.mpr (differentIdeal_ne_bot (A := 𝓞 F) (B := 𝓞 L))
    exact_mod_cast Nat.pos_of_ne_zero this
  have hle : (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ) ≤
      finrank F L ^ finrank ℚ L * (∏ w ∈ S, (Ideal.absNorm w : ℝ)) ^ finrank F L := by
    have := Nat.le_of_dvd (by exact_mod_cast hpos) aux_sym_2075
    exact_mod_cast this
  calc Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)))
      ≤ Real.log (finrank F L ^ finrank ℚ L * (∏ w ∈ S, (Ideal.absNorm w : ℝ)) ^
          finrank F L) := Real.log_le_log hD hle
    _ = finrank ℚ L * Real.log (finrank F L) +
          finrank F L * ∑ w ∈ S, Real.log (Ideal.absNorm w) := by
      rw [Real.log_mul (by positivity) (pow_ne_zero _ aux_sym_8200), Real.log_pow, Real.log_pow,
        Real.log_prod hw]

end aux_sym_5167.aux_sym_6953
