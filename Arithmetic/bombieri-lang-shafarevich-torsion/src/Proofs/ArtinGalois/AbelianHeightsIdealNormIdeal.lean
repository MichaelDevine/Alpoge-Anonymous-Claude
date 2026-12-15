module
public import Proofs.AbelianHeights.CoreArithmeticNs3868Log30
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart58

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField IsDedekindDomain Module

private lemma ideal_norm_ideal_le_of_galois_lem (D : ℕ) (F L : Type) [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] [IsGalois F L] (hD : finrank F L ≤ D)
    (S : Finset (Ideal (𝓞 F)))
    (hS : ∀ w : Ideal (𝓞 F), w.IsPrime → w ≠ ⊥ → w ∉ S → Algebra.IsUnramifiedIn (𝓞 L) w) :
    Real.log |(discr L : ℝ)| / finrank ℚ L ≤
      Real.log |(discr F : ℝ)| / finrank ℚ F +
        (1 / (finrank ℚ F : ℝ)) * ∑ w ∈ S, Real.log (Ideal.absNorm w) + Real.log D := by
  classical
  have h : GaloisIdealNormIdealStruct4 := core_arithmetic_eq_lem_23442 (polynomial_rings_eq_lem_2488
    (matrix_linear_eq_lem_8902 artin_galois_eq_lem_4306 ideal_ne_lem_4
      core_arithmetic_eq_lem_2038 core_arithmetic_eq_lem_21090))
  have h_mem_hyp_3428 : ∀ w ∈ S.filter (· ≠ ⊥), w ≠ ⊥ := fun w hw => (Finset.mem_filter.mp hw).2
  have h_step_hyp_29526 : ∀ w : Ideal (𝓞 F), w.IsPrime → w ≠ ⊥ → w ∉ S.filter (· ≠ ⊥) →
      Algebra.IsUnramifiedIn (𝓞 L) w := fun w hw coeff_ne_zero_of_val_lem hnot =>
    hS w hw coeff_ne_zero_of_val_lem (fun hmem => hnot (Finset.mem_filter.mpr ⟨hmem, coeff_ne_zero_of_val_lem⟩))
  have key := h F L (S.filter (· ≠ ⊥)) h_mem_hyp_3428 h_step_hyp_29526
  have hsum : ∑ w ∈ S.filter (· ≠ ⊥), Real.log (Ideal.absNorm w) ≤
      ∑ w ∈ S, Real.log (Ideal.absNorm w) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun w _ _ => Real.log_natCast_nonneg _)
  have h_finrank_hyp_4 :=
    NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) L (𝓞 L)
  have hn : 0 < finrank F L := Module.finrank_pos
  have h_eq_hyp_4166 : 0 < finrank ℚ F := Module.finrank_pos
  have hN : 0 < Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (differentIdeal_ne_bot))
  have hDF : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have h_finrank_hyp_62 : finrank ℚ L = finrank ℚ F * finrank F L := (Module.finrank_mul_finrank ℚ F L).symm
  have h_abs_hyp_98 : |(discr L : ℝ)| =
      (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ) * |(discr F : ℝ)| ^ finrank F L := by
    rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs, h_finrank_hyp_4]
    push_cast
    ring
  have h_log_abs_hyp_6 : Real.log |(discr L : ℝ)| = Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)))
      + finrank F L * Real.log |(discr F : ℝ)| := by
    rw [h_abs_hyp_98, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have h_card_le_hyp_258 : Real.log (finrank F L) ≤ Real.log D :=
    Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hD)
  rw [h_finrank_hyp_62] at key
  push_cast at key
  rw [h_log_abs_hyp_6, h_finrank_hyp_62]
  push_cast
  have h_finrank_lt_hyp_14 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast h_eq_hyp_4166
  have hn' : (0 : ℝ) < finrank F L := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity)]
  have matrix_linear_eq_lem_5150 : (Real.log |(discr F : ℝ)| / finrank ℚ F +
      1 / (finrank ℚ F : ℝ) * ∑ w ∈ S, Real.log (Ideal.absNorm w) + Real.log D) *
        ((finrank ℚ F : ℝ) * finrank F L) =
      finrank F L * Real.log |(discr F : ℝ)| + finrank F L * ∑ w ∈ S, Real.log (Ideal.absNorm w)
        + (finrank ℚ F : ℝ) * finrank F L * Real.log D := by
    field_simp
  rw [matrix_linear_eq_lem_5150]
  have h1 : (finrank ℚ F : ℝ) * finrank F L * Real.log (finrank F L) ≤
      (finrank ℚ F : ℝ) * finrank F L * Real.log D :=
    mul_le_mul_of_nonneg_left h_card_le_hyp_258 (by positivity)
  have h2 : (finrank F L : ℝ) * ∑ w ∈ S.filter (· ≠ ⊥), Real.log (Ideal.absNorm w) ≤
      finrank F L * ∑ w ∈ S, Real.log (Ideal.absNorm w) :=
    mul_le_mul_of_nonneg_left hsum hn'.le
  linarith

theorem artin_galois_le_lem_1312 : CoreArithmeticNs3868.IsAbelianHeightsEqPred688 := by
  intro D d K L _ _ hKL _ hL S hS
  change _ ≤ _ + CoreArithmeticNs3868.logDef_30 D
  rw [CoreArithmeticNs3868.logDef_30]
  obtain ⟨L', h_mem_hyp_3192, _, h_finrank_le_hyp_42, hstab, hfix⟩ := artin_galois_eq_lem_1900 K L hKL
  have : NumberField L' := { }
  have h_le_hyp_12390 : K ≤ L' := hKL.trans h_mem_hyp_3192
  obtain ⟨T, hT, h_eq_hyp_5438⟩ := abelian_heights_ne_zero_lem_234 K D.factorial D.factorial_ne_zero
  let : Algebra K L' := (IntermediateField.inclusion h_le_hyp_12390).toRingHom.toAlgebra
  have : IsGalois K L' := artin_galois_eq_lem_2872 K L' h_le_hyp_12390 hstab
  have : IsScalarTower ℚ K L' := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have h_ideal_norm_ideal_lt_hyp_12 : 0 < finrank ℚ K := Module.finrank_pos
  have h_finrank_le_hyp_126 : finrank K L' ≤ D.factorial := by
    have h := Module.finrank_mul_finrank ℚ K L'
    have h1 : finrank K L' ≤ finrank ℚ L' := by
      rw [← h]
      exact Nat.le_mul_of_pos_left _ h_ideal_norm_ideal_lt_hyp_12
    exact h1.trans (h_finrank_le_hyp_42.trans (Nat.factorial_le hL))
  classical
  have hunr : ∀ w : Ideal (𝓞 K), w.IsPrime → w ≠ ⊥ → w ∉ (S ∪ T).image (·.asIdeal) →
      Algebra.IsUnramifiedIn (𝓞 L') w := by
    intro w hw coeff_ne_zero_of_val_lem hnot
    let v : HeightOneSpectrum (𝓞 K) := ⟨w, hw, coeff_ne_zero_of_val_lem⟩
    have h_mem_hyp_2832 : v ∉ S := fun core_arithmetic_eq_lem_15176 => hnot (Finset.mem_image.2 ⟨v, Finset.mem_union_left _ core_arithmetic_eq_lem_15176, rfl⟩)
    have h_step_hyp_43026 : v ∉ T := fun core_arithmetic_eq_lem_15176 => hnot (Finset.mem_image.2 ⟨v, Finset.mem_union_right _ core_arithmetic_eq_lem_15176, rfl⟩)
    have h_ideal_eq_hyp_44 : ((D.factorial : ℕ) : 𝓞 K) ∉ v.asIdeal := fun h => h_step_hyp_43026 (hT v h)
    exact artin_galois_eq_lem_3060 K L' h_le_hyp_12390 hstab v (hfix v (hS v h_mem_hyp_2832 h_ideal_eq_hyp_44))
  have key := ideal_norm_ideal_le_of_galois_lem D.factorial K L' h_finrank_le_hyp_126 ((S ∪ T).image (·.asIdeal)) hunr
  have h_sum_mem_hyp_36 : ∑ w ∈ (S ∪ T).image (·.asIdeal), Real.log (Ideal.absNorm w) ≤
      ∑ v ∈ S ∪ T, Real.log (Ideal.absNorm v.asIdeal) :=
    Finset.sum_image_le_of_nonneg fun _ _ => Real.log_natCast_nonneg _
  have h_log_sum_mem_hyp_2 : ∑ v ∈ S ∪ T, Real.log (Ideal.absNorm v.asIdeal) ≤
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
        ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [← Finset.sum_union_inter]
    have : 0 ≤ ∑ v ∈ S ∩ T, Real.log (Ideal.absNorm v.asIdeal) :=
      Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
    linarith
  have hmono : Real.log |(discr L : ℝ)| / finrank ℚ L ≤
      Real.log |(discr L' : ℝ)| / finrank ℚ L' := by
    let : Algebra L L' := (IntermediateField.inclusion h_mem_hyp_3192).toRingHom.toAlgebra
    exact core_arithmetic_eq_lem_14738 L L'
  have hKr : (0 : ℝ) < finrank ℚ K := by exact_mod_cast h_ideal_norm_ideal_lt_hyp_12
  have hT' : (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) ≤
      Real.log D.factorial := by
    rw [one_div_mul_eq_div, div_le_iff₀ hKr]
    linarith
  have hsplit : (1 / (finrank ℚ K : ℝ)) *
      ∑ w ∈ (S ∪ T).image (·.asIdeal), Real.log (Ideal.absNorm w) ≤
      (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
        (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h_sum_mem_hyp_36.trans h_log_sum_mem_hyp_2) (by positivity)
  have h_eq_hyp_6708 : idealNormIdealDiscrDef K S = Real.log |(discr K : ℝ)| / finrank ℚ K +
      (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [idealNormIdealDiscrDef]
    field_simp
    ring
  linarith

end Arithmetic2.AbelianHeights
