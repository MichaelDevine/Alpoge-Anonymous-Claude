module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix12
public import Proofs.General.AuxLemmas523

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField IsDedekindDomain Module

private lemma finrank_ideal_le_of_galois_lem_3 (D : ℕ) (F L : Type) [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] [IsGalois F L] (hD : finrank F L ≤ D)
    (S : Finset (Ideal (𝓞 F)))
    (hS : ∀ w : Ideal (𝓞 F), w.IsPrime → w ≠ ⊥ → w ∉ S → Algebra.IsUnramifiedIn (𝓞 L) w) :
    Real.log |(discr L : ℝ)| / finrank ℚ L ≤
      Real.log |(discr F : ℝ)| / finrank ℚ F +
        (1 / (finrank ℚ F : ℝ)) * ∑ w ∈ S, Real.log (Ideal.absNorm w) + Real.log D := by
  classical
  have h : galoisNumberFieldFinrankDef_17 := aux_lem_30335 (aux_lem_11399
    (aux_lem_20961 aux_lem_13995 aux_lem_5509
      aux_lem_2785 aux_lem_27241))
  have h_step_44525 : ∀ w ∈ S.filter (· ≠ ⊥), w ≠ ⊥ := fun w hw => (Finset.mem_filter.mp hw).2
  have h_step_26093 : ∀ w : Ideal (𝓞 F), w.IsPrime → w ≠ ⊥ → w ∉ S.filter (· ≠ ⊥) →
      Algebra.IsUnramifiedIn (𝓞 L) w := fun w hw aux_sym_8036 hnot =>
    hS w hw aux_sym_8036 (fun hmem => hnot (Finset.mem_filter.mpr ⟨hmem, aux_sym_8036⟩))
  have key := h F L (S.filter (· ≠ ⊥)) h_step_44525 h_step_26093
  have hsum : ∑ w ∈ S.filter (· ≠ ⊥), Real.log (Ideal.absNorm w) ≤
      ∑ w ∈ S, Real.log (Ideal.absNorm w) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun w _ _ => Real.log_natCast_nonneg _)
  have h_step_7012 :=
    NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) L (𝓞 L)
  have hn : 0 < finrank F L := Module.finrank_pos
  have h_step_23571 : 0 < finrank ℚ F := Module.finrank_pos
  have hN : 0 < Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (differentIdeal_ne_bot))
  have hDF : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have h_step_48615 : finrank ℚ L = finrank ℚ F * finrank F L := (Module.finrank_mul_finrank ℚ F L).symm
  have h_step_36814 : |(discr L : ℝ)| =
      (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ) * |(discr F : ℝ)| ^ finrank F L := by
    rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs, h_step_7012]
    push_cast
    ring
  have h_step_19180 : Real.log |(discr L : ℝ)| = Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)))
      + finrank F L * Real.log |(discr F : ℝ)| := by
    rw [h_step_36814, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have h_step_31351 : Real.log (finrank F L) ≤ Real.log D :=
    Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hD)
  rw [h_step_48615] at key
  push_cast at key
  rw [h_step_19180, h_step_48615]
  push_cast
  have h_step_17363 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast h_step_23571
  have hn' : (0 : ℝ) < finrank F L := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity)]
  have aux_sym_4200 : (Real.log |(discr F : ℝ)| / finrank ℚ F +
      1 / (finrank ℚ F : ℝ) * ∑ w ∈ S, Real.log (Ideal.absNorm w) + Real.log D) *
        ((finrank ℚ F : ℝ) * finrank F L) =
      finrank F L * Real.log |(discr F : ℝ)| + finrank F L * ∑ w ∈ S, Real.log (Ideal.absNorm w)
        + (finrank ℚ F : ℝ) * finrank F L * Real.log D := by
    field_simp
  rw [aux_sym_4200]
  have h1 : (finrank ℚ F : ℝ) * finrank F L * Real.log (finrank F L) ≤
      (finrank ℚ F : ℝ) * finrank F L * Real.log D :=
    mul_le_mul_of_nonneg_left h_step_31351 (by positivity)
  have h2 : (finrank F L : ℝ) * ∑ w ∈ S.filter (· ≠ ⊥), Real.log (Ideal.absNorm w) ≤
      finrank F L * ∑ w ∈ S, Real.log (Ideal.absNorm w) :=
    mul_le_mul_of_nonneg_left hsum hn'.le
  linarith

theorem aux_lem_12088 : AuxNs6654.auxDef_8094 := by
  intro D d K L _ _ hKL _ hL S hS
  change _ ≤ _ + AuxNs6654.logDef_46 D
  rw [AuxNs6654.logDef_46]
  obtain ⟨L', h_step_41376, _, h_step_13311, hstab, hfix⟩ := aux_lem_6110 K L hKL
  have : NumberField L' := { }
  have h_step_44465 : K ≤ L' := hKL.trans h_step_41376
  obtain ⟨T, hT, h_step_31346⟩ := aux_lem_20650 K D.factorial D.factorial_ne_zero
  let : Algebra K L' := (IntermediateField.inclusion h_step_44465).toRingHom.toAlgebra
  have : IsGalois K L' := aux_lem_9377 K L' h_step_44465 hstab
  have : IsScalarTower ℚ K L' := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have h_step_30515 : 0 < finrank ℚ K := Module.finrank_pos
  have h_step_42348 : finrank K L' ≤ D.factorial := by
    have h := Module.finrank_mul_finrank ℚ K L'
    have h1 : finrank K L' ≤ finrank ℚ L' := by
      rw [← h]
      exact Nat.le_mul_of_pos_left _ h_step_30515
    exact h1.trans (h_step_13311.trans (Nat.factorial_le hL))
  classical
  have hunr : ∀ w : Ideal (𝓞 K), w.IsPrime → w ≠ ⊥ → w ∉ (S ∪ T).image (·.asIdeal) →
      Algebra.IsUnramifiedIn (𝓞 L') w := by
    intro w hw aux_sym_8036 hnot
    let v : HeightOneSpectrum (𝓞 K) := ⟨w, hw, aux_sym_8036⟩
    have h_step_36671 : v ∉ S := fun aux_sym_6589 => hnot (Finset.mem_image.2 ⟨v, Finset.mem_union_left _ aux_sym_6589, rfl⟩)
    have h_step_37996 : v ∉ T := fun aux_sym_6589 => hnot (Finset.mem_image.2 ⟨v, Finset.mem_union_right _ aux_sym_6589, rfl⟩)
    have h_step_50115 : ((D.factorial : ℕ) : 𝓞 K) ∉ v.asIdeal := fun h => h_step_37996 (hT v h)
    exact aux_lem_9978 K L' h_step_44465 hstab v (hfix v (hS v h_step_36671 h_step_50115))
  have key := finrank_ideal_le_of_galois_lem_3 D.factorial K L' h_step_42348 ((S ∪ T).image (·.asIdeal)) hunr
  have h_step_12448 : ∑ w ∈ (S ∪ T).image (·.asIdeal), Real.log (Ideal.absNorm w) ≤
      ∑ v ∈ S ∪ T, Real.log (Ideal.absNorm v.asIdeal) :=
    Finset.sum_image_le_of_nonneg fun _ _ => Real.log_natCast_nonneg _
  have h_step_11829 : ∑ v ∈ S ∪ T, Real.log (Ideal.absNorm v.asIdeal) ≤
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
        ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [← Finset.sum_union_inter]
    have : 0 ≤ ∑ v ∈ S ∩ T, Real.log (Ideal.absNorm v.asIdeal) :=
      Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
    linarith
  have hmono : Real.log |(discr L : ℝ)| / finrank ℚ L ≤
      Real.log |(discr L' : ℝ)| / finrank ℚ L' := by
    let : Algebra L L' := (IntermediateField.inclusion h_step_41376).toRingHom.toAlgebra
    exact aux_lem_19044 L L'
  have hKr : (0 : ℝ) < finrank ℚ K := by exact_mod_cast h_step_30515
  have hT' : (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) ≤
      Real.log D.factorial := by
    rw [one_div_mul_eq_div, div_le_iff₀ hKr]
    linarith
  have hsplit : (1 / (finrank ℚ K : ℝ)) *
      ∑ w ∈ (S ∪ T).image (·.asIdeal), Real.log (Ideal.absNorm w) ≤
      (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
        (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h_step_12448.trans h_step_11829) (by positivity)
  have h_step_38512 : auxDef_3661 K S = Real.log |(discr K : ℝ)| / finrank ℚ K +
      (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [auxDef_3661]
    field_simp
    ring
  linarith

end aux_sym_5167.aux_sym_6953
