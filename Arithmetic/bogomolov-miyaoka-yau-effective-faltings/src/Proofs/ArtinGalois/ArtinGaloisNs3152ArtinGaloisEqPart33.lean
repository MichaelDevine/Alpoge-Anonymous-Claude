import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402
import Proofs.ArtinGalois.ArtinGaloisNs3152ArtinGaloisEqPart11
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq
import Proofs.ArtinGalois.ArtinGaloisNs3152AbsEq1306

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem artin_galois_eq_lem_7954 : IsArtinGaloisEqPred80 := by
  intro hC hK h_card_hyp_78 hG L Ω F _ _ _ _ _ _ b S V hb hV f hn
  have k := hK L Ω F b S V hb hV
  have ch := h_card_hyp_78 L Ω F b S V hb hV f hn.full
  let e := Fintype.equivFin S.ι
  let B := S.convexMeasureDef_14.filter fun β => e β.1 < e (S.matrix_linear_eq_lem_3368 β).1
  have coreArithmeticDef_2210 : ∀ β, β ∈ B ↔ β ∈ S.convexMeasureDef_14 ∧ e β.1 < e (S.matrix_linear_eq_lem_3368 β).1 := fun β => Finset.mem_filter
  have det_eq_lem_342 : ∀ β ∈ S.convexMeasureDef_14, β ∉ B ↔ S.matrix_linear_eq_lem_3368 β ∈ B := fun β hβ => by
    have := e.injective.ne (S.other β (S.inj_iff_lem_34.1 hβ))
    rw [coreArithmeticDef_2210, coreArithmeticDef_2210, S.artin_galois_ne_zero_lem_92, S.prop_fld_1118]
    simp only [hβ, true_and]
    omega
  have card : S.convexMeasureDef_14.card = 2 * B.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := S.convexMeasureDef_14) fun β => e β.1 < e (S.matrix_linear_eq_lem_3368 β).1
    have h2 : (S.convexMeasureDef_14.filter fun β => ¬e β.1 < e (S.matrix_linear_eq_lem_3368 β).1) = B.image S.matrix_linear_eq_lem_3368 := by
      ext β
      rw [Finset.mem_filter, Finset.mem_image]
      refine ⟨fun h => ⟨S.matrix_linear_eq_lem_3368 β, (det_eq_lem_342 β h.1).1 fun hh => h.2 ((coreArithmeticDef_2210 β).1 hh).2, S.prop_fld_1118 β⟩, ?_⟩
      rintro ⟨γ, hγ, rfl⟩
      have h3 := (coreArithmeticDef_2210 γ).1 hγ
      exact ⟨S.artin_galois_ne_zero_lem_92.2 h3.1, by rw [S.prop_fld_1118]; exact h3.2.not_gt⟩
    rw [h2, Finset.card_image_of_injective _ S.inj_bij_eq_lem_2] at h1
    exact h1.symm.trans (two_mul _).symm
  obtain ⟨h1, h2⟩ := hG L Ω F b S V hb hV f B S.matrix_linear_eq_lem_3368 hn.full fun β hβ =>
    ⟨hn.glue β ((coreArithmeticDef_2210 β).1 hβ).1, fun h => (det_eq_lem_342 β ((coreArithmeticDef_2210 β).1 hβ).1).2 h hβ⟩
  have h3 := hn.count
  have combinatorics_graph_eq_lem_462 := fun q hq (h : ∀ β ∈ S.convexMeasureDef_14, β.2.val (q β.1) = (S.matrix_linear_eq_lem_3368 β).2.val (q (S.matrix_linear_eq_lem_3368 β).1)) =>
    h2 (by omega) q hq fun β hβ => h β ((coreArithmeticDef_2210 β).1 hβ).1
  refine ⟨by omega, combinatorics_graph_eq_lem_462, fun β β' hβ => ⟨fun h => by_contra fun coeff_ne_zero_of_val_lem => ?_, ?_⟩⟩
  · let χ : S.CoreArithmeticNs3758 → L := fun γ => if γ = β ∨ γ = S.matrix_linear_eq_lem_3368 β then 1 else 0
    let T : Finset S.CoreArithmeticNs3758 := insert β (insert β' S.convexMeasureDef_14)
    have h_le_hyp_4554 : ∀ γ ∈ T, V.MatrixLinearNs2330 f γ := fun γ hγ => by
      rcases Finset.mem_insert.1 hγ with rfl | hγ
      · exact hβ
      rcases Finset.mem_insert.1 hγ with rfl | hγ
      · exact h.2.1
      · exact (hn.glue γ hγ).1
    have : ∀ i, ∃ q : S.K i, (∀ P, V.MatrixLinearNs2330 f ⟨i, P⟩ → P.suppSumProdDef 0 q) ∧ ∀ P, ⟨i, P⟩ ∈ T → P.val q = χ ⟨i, P⟩ := fun i => by
      obtain ⟨Q, hQ⟩ := matrix_linear_exists_lem_1142 hC ((k.matrix_linear_dvd_of_ideal_prime_lem i f).1 (ch.matrix_linear_dvd_of_ideal_prime_lem i)).2
      obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := hC.val_fld_5480 L (S.K i) (T.preimage (fun P => (⟨i, P⟩ : S.CoreArithmeticNs3758))
        (sigma_mk_injective (β := fun i => Place L (S.K i))).injOn) Q
        (fun P => algebraMap L _ (χ ⟨i, P⟩)) (fun _ => 1) fun hh => hQ (h_le_hyp_4554 ⟨i, Q⟩ (Finset.mem_preimage.1 hh))
      simp only [Finset.mem_preimage, artin_galois_iff_lem_208 hC] at witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
      refine ⟨q, fun P hP => ?_, fun P hP => (witt_subspace_eq_lem_336 P hP).2⟩
      by_cases hT : ⟨i, P⟩ ∈ T
      · exact (witt_subspace_eq_lem_336 P hT).1
      · exact core_arithmetic_exists_lem_182 P hT (by rintro rfl; exact hQ hP)
    choose q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 using this
    obtain ⟨a, ha, hq⟩ := combinatorics_graph_eq_lem_462 q (fun γ hγ => witt_subspace_eq_lem_336 _ _ hγ) fun γ hγ => by
      rw [core_arithmetic_exists_lem_182 _ _ (by simp [T, hγ]), core_arithmetic_exists_lem_182 _ _ (by simp [T, S.artin_galois_ne_zero_lem_92.2 hγ])]
      refine if_congr (or_comm.trans (or_congr ?_ S.inj_bij_eq_lem_2.eq_iff.symm)) rfl rfl
      exact ⟨fun h => by rw [show γ = _ from h]; exact S.prop_fld_1118 β, fun h => by rw [← h]; exact (S.prop_fld_1118 γ).symm⟩
    have h4 := h.2.2 a ha
    unfold CoreArithmeticNs3360.ev at h4
    rw [hq, hq, core_arithmetic_exists_lem_182 _ _ (by simp [T]), core_arithmetic_exists_lem_182 _ _ (by simp [T])] at h4
    simp [χ, coeff_ne_zero_of_val_lem] at h4
  · rintro (rfl | rfl)
    · exact core_arithmetic_eq_lem_23088 V hβ
    · by_cases h : β ∈ S.convexMeasureDef_14
      · exact hn.glue β h
      · rw [S.core_arithmetic_iff_lem_156.1 h]; exact core_arithmetic_eq_lem_23088 V hβ

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
