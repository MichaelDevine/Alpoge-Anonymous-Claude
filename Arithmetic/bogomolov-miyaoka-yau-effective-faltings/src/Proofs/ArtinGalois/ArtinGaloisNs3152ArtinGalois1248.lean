import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F] {t : Ω}

private def artinGaloisDef_1248 (C : AbelianHeightsStateNs L F t) (γ : Ω ≃ₐ[C.N.1] Ω) : CoreArithmeticValuesNs2 Ω F F where
  σ := C.ρ γ
  τ := γ.toRingEquiv
  comm c := C.mvpoly_poly_eq_lem_416 γ c

private theorem artin_galois_prop_lem_376 (hC : LinearRecurrenceNs64) (hD : ArtinGaloisStruct266) (C : AbelianHeightsStateNs L F t)
    (γ : Ω ≃ₐ[C.N.1] Ω) (y : Place Ω F) (hy : y.suppSumProdDef 0 C.X.x) (hK : C.X.K y ≠ 0) :
    let y' := y.convex_measure_le_lem_14 (artinGaloisDef_1248 C γ)
    y'.suppSumProdDef 0 C.X.x ∧ C.X.K y' ≠ 0 ∧ y'.val C.X.x = γ (y.val C.X.x) := by
  intro y'
  have hT := hC.val_fld_4910 Ω F F (artinGaloisDef_1248 C γ) y
  have hσ : ∀ f, (artinGaloisDef_1248 C γ).σ f = C.ρ γ f := fun _ => rfl
  have hτ : ∀ c, (artinGaloisDef_1248 C γ).τ c = γ c := fun _ => rfl
  have hfix := C.fix γ
  obtain ⟨hx, -, h_step_hyp_10820⟩ := hD Ω F C.X y
  obtain ⟨-, -, h_step_hyp_17966⟩ := hD Ω F C.X y'
  have hx0 : C.X.x ≠ 0 := by simpa using hx 0
  refine ⟨?_, ?_, ?_⟩
  · right
    have h1 := (hT C.X.x).1
    rw [hσ, hfix] at h1
    rw [show y' = y.convex_measure_le_lem_14 (artinGaloisDef_1248 C γ) from rfl, h1]
    exact (y.matrix_linear_iff_lem_570 hx0).1 hy
  · set v := y.val C.X.x
    have he : y.suppSumProdDef 1 (C.X.x - algebraMap Ω F v) := y.matrix_linear_prop_lem_254 hC.val_fld_4816 hy
    have coeff_ne_zero_of_val_lem : C.X.x - algebraMap Ω F v ≠ 0 := sub_ne_zero.mpr (hx v)
    have h_step_hyp_30152 : 1 ≤ y.nat_deg_exists_lem (C.X.x - algebraMap Ω F v) := (y.matrix_linear_iff_lem_570 coeff_ne_zero_of_val_lem).1 he
    have sumDef_264 : ∀ c : Ω, C.X.x - algebraMap Ω F c = (1 : Ω) • C.X.x + algebraMap Ω F (-c) := by
      intro c; rw [one_smul, map_neg, sub_eq_add_neg]
    have h0 : y.nat_deg_exists_lem ((1 : Ω) • C.X.x + algebraMap Ω F (-v)) ≠ 0 := by
      rw [← sumDef_264]; omega
    have matrix_linear_mem_of_ideal_lem_42 : C.ρ γ ((1 : Ω) • C.X.x + algebraMap Ω F (-v)) =
        (1 : Ω) • C.X.x + algebraMap Ω F (-γ v) := by
      simp only [one_smul]
      rw [map_add, hfix, C.mvpoly_poly_eq_lem_416, map_neg]
    have h2 := (hT ((1 : Ω) • C.X.x + algebraMap Ω F (-v))).1
    rw [hσ, matrix_linear_mem_of_ideal_lem_42] at h2
    have h3 : y'.nat_deg_exists_lem ((1 : Ω) • C.X.x + algebraMap Ω F (-γ v)) ≠ 0 := by
      rw [show y' = y.convex_measure_le_lem_14 (artinGaloisDef_1248 C γ) from rfl, h2]; exact h0
    rw [h_step_hyp_17966 1 (-γ v) one_ne_zero h3, show y' = y.convex_measure_le_lem_14 (artinGaloisDef_1248 C γ) from rfl, h2,
      ← h_step_hyp_10820 1 (-v) one_ne_zero h0]
    exact hK
  · have h1 := (hT C.X.x).2
    rw [hσ, hfix, hτ] at h1
    exact h1

theorem artin_galois_eq_lem_7418 : IsArtinGaloisEqPred604 := by
  intro hC hD L Ω F _ _ _ _ _ _ t _ C
  let B₀ : Finset Ω := ((C.X.K).support.filter fun y => y.suppSumProdDef 0 C.X.x).image fun y => y.val C.X.x
  refine ⟨insert 0 (insert 1 B₀), ⟨(0, 1), by simp [Finset.mem_offDiag]⟩, ?_, ?_⟩
  · intro y hy hK
    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
    exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hK, hy⟩, rfl⟩
  · intro γ a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · simp
    rcases Finset.mem_insert.mp ha with rfl | ha
    · simp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨h_step_hyp_17542, hy0⟩ := Finset.mem_filter.mp hy
    obtain ⟨h_deriv_hyp_28, hK', hv'⟩ := artin_galois_prop_lem_376 hC hD C γ y hy0 (Finsupp.mem_support_iff.mp h_step_hyp_17542)
    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
    rw [← hv']
    exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hK', h_deriv_hyp_28⟩, rfl⟩

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
