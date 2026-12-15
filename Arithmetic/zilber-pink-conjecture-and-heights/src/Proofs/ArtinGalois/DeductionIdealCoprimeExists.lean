import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionIdealNormIdealPart3
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart8
import Proofs.ArtinGalois.DeductionArtinGaloisGaloisPart4

namespace Deduction

namespace ArtinGaloisNs1706

open NumberField NumberField.InfinitePlace

noncomputable section

theorem ideal_coprime_exists_of_galois_lem (h₁ : GaloisIdealFinrankStruct6) {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (hc : IsCyclic Gal(L/K)) (m : Ideal (𝓞 K))
    (hm : m ≠ ⊥) :
    Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧ ¬ IsInfPlaceIdealIdealExistsPred K L p ∧
      IsCoprime p m ∧ convexMeasureDef_12 K L p = g} = ⊤ := by
  classical
  have hab : ∀ a b : Gal(L/K), a * b = b * a := by
    let _ := IsCyclic.commGroup (α := Gal(L/K))
    exact fun a b => mul_comm a b
  set G' := Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧ ¬ IsInfPlaceIdealIdealExistsPred K L p ∧
      IsCoprime p m ∧ convexMeasureDef_12 K L p = g} with hG'
  by_contra coeff_ne_zero_of_val_lem
  have hnorm : G'.Normal := ⟨fun n hn g => by rw [hab g n, mul_inv_cancel_right]; exact hn⟩
  set F := IntermediateField.fixedField G' with hF
  have hcF : IsCyclic Gal(F/K) :=
    isCyclic_of_surjective (AlgEquiv.restrictNormalHom F)
      (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := F) L)
  have h_mem_hyp_678 : 1 < Module.finrank K F := by
    have hpos : 0 < Module.finrank K F := Module.finrank_pos
    have hne1 : Module.finrank K F ≠ 1 := by
      intro h1
      rw [IntermediateField.finrank_eq_one_iff] at h1
      apply coeff_ne_zero_of_val_lem
      rw [← IntermediateField.fixingSubgroup_fixedField G', ← hF, h1,
        IntermediateField.fixingSubgroup_bot]
    omega
  obtain ⟨h_step_hyp_18840, h_step_hyp_57162, h_step_hyp_42524, -⟩ := h₁ K L hc
  obtain ⟨h_step_hyp_8806, h_ideal_norm_ideal_eq_hyp_12, h_step_hyp_54626, h_step_hyp_33228⟩ := h₁ K F hcF
  set m' := h_step_hyp_8806 * h_step_hyp_18840 * m with hm'
  have h_ne_zero_hyp_428 : m' ≠ ⊥ := by
    simp only [hm', ne_eq, Ideal.mul_eq_bot, not_or]
    exact ⟨⟨h_ideal_norm_ideal_eq_hyp_12, h_step_hyp_57162⟩, hm⟩
  have h_le_hyp_9346 : m' ≤ h_step_hyp_8806 := le_trans Ideal.mul_le_left Ideal.mul_le_left
  have hfin := h_step_hyp_33228 m' h_ne_zero_hyp_428 h_le_hyp_9346
  have h_step_hyp_6292 : ∀ a b : Gal(F/K), a * b = b * a := by
    let _ := IsCyclic.commGroup (α := Gal(F/K))
    exact fun a b => mul_comm a b
  have h_val_hyp_138 : cardIdealDef_2 K F m' ≤ 1 := by
    apply artin_galois_le_of_galois_ideal_lem
    intro p hp matrix_linear_eq_lem_7668
    have h_eq_hyp_2126 := matrix_linear_eq_lem_7668
    rw [hm', IsCoprime.mul_right_iff, IsCoprime.mul_right_iff] at h_eq_hyp_2126
    obtain ⟨⟨h_step_hyp_43114, hpL⟩, h_le_hyp_2074⟩ := h_eq_hyp_2126
    have key : ∀ I : Ideal (𝓞 K), IsCoprime p I → ¬ I ≤ p := by
      intro I h hI
      rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.mpr hI] at h
      exact hp.ne_top h
    have h_not_hyp_28 : ¬ IsInfPlaceIdealIdealExistsPred K L p := fun h => key _ hpL ((h_step_hyp_42524 p hp).mpr h)
    have h_not_hyp_126 : ¬ IsInfPlaceIdealIdealExistsPred K F p := fun h => key _ h_step_hyp_43114 ((h_step_hyp_54626 p hp).mpr h)
    have hmem : convexMeasureDef_12 K L p ∈ G' := Subgroup.subset_closure ⟨p, hp, h_not_hyp_28, h_le_hyp_2074, rfl⟩
    obtain ⟨Q, h_step_hyp_44898, h_step_hyp_52⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p
    have hQp : Q.under (𝓞 K) = p := h_step_hyp_52.over.symm
    have hσ := artin_galois_prop_of_galois_ideal_lem hab hp h_not_hyp_28 Q hQp
    have hres := artin_galois_prop_of_galois_ideal_lem_12 (F := F) Q _ hσ
    have h1 : (convexMeasureDef_12 K L p).restrictNormal F = 1 := by
      ext x
      rw [AlgEquiv.one_apply]
      have hc1 := AlgEquiv.restrictNormal_commutes (convexMeasureDef_12 K L p) F x
      change (((convexMeasureDef_12 K L p).restrictNormal F x : F) : L) = (x : L)
      change algebraMap F L ((convexMeasureDef_12 K L p).restrictNormal F x) = _
      rw [hc1]
      exact (IntermediateField.mem_fixedField_iff G' _).mp x.2 _ hmem
    rw [h1] at hres
    have : (Q.under (𝓞 F)).IsMaximal := by infer_instance
    have hQF : (Q.under (𝓞 F)).under (𝓞 K) = p := by rw [Ideal.under_under, hQp]
    have h_mem_hyp_1680 : convexMeasureDef_12 K F p = 1 := by
      have h2 := artin_galois_eq_of_galois_ideal_lem_4 h_step_hyp_6292 (Q.under (𝓞 F))
        (artin_galois_eq_of_galois_ideal_lem_10 h_not_hyp_126 _ hQF) 1 hres
      rwa [hQF] at h2
    obtain ⟨P, h_step_hyp_2918, hPp, h_mem_hyp_3346⟩ := ideal_eq_of_galois_lem_10 h_step_hyp_6292 hp h_not_hyp_126 h_mem_hyp_1680
    refine ⟨P, Ring.ne_bot_of_isMaximal_of_not_isField h_step_hyp_2918 (RingOfIntegers.not_isField F), ?_, h_mem_hyp_3346⟩
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hc'
    have hle : m'.map (algebraMap (𝓞 K) (𝓞 F)) ≤ P :=
      calc m'.map (algebraMap (𝓞 K) (𝓞 F)) ≤ P ⊔ m'.map (algebraMap (𝓞 K) (𝓞 F)) := le_sup_right
        _ = P := (h_step_hyp_2918.eq_of_le hc' le_sup_left).symm
    rw [Ideal.map_le_iff_le_comap] at hle
    apply key m' matrix_linear_eq_lem_7668
    rw [← hPp]
    exact hle
  omega

end

end ArtinGaloisNs1706

end Deduction
