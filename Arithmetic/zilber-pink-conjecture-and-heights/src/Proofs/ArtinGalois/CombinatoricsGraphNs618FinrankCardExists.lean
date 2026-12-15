module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearEqPart8
public import Proofs.WittSubspace.FieldInfPlaceIdeal
public import Proofs.CombinatoricsGraph.FieldAbsLe292
public import Proofs.WittSubspace.FieldInfPlaceIdealPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
open NumberField
namespace AnalyticZeroFree.Field

namespace ConvexMeasureReductionNs
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem finrank_card_exists_lem_4 : (Fintype.card h.D : ℝ) = (Module.finrank ℚ L : ℝ) := by
  rw [Module.finrank_eq_card_basis h.b]

theorem sum_eq_lem_592 : ∃ c : ℝ, ∀ artinGaloisDef_1328 ≥ c, h.IsIdealNormIdealCardExistsPred artinGaloisDef_1328 := by
  classical
  choose C val_fld_5594 hC using fun τ : L ≃ₐ[ℚ] L => ideal_norm_ideal_finrank_le_lem_6 L (h.matrix_linear_eq_of_mvpoly_poly_lem τ)
  refine ⟨∑ τ, C τ, fun artinGaloisDef_1328 prop_fld_2202 τ 𝔞 prop_fld_466 x => ?_⟩
  obtain ⟨y, hy, hyb⟩ := hC τ 𝔞 prop_fld_466 x
  refine ⟨y, hy, fun j => (hyb j).trans ?_⟩
  rw [finrank_card_exists_lem_4]
  gcongr
  exact (Finset.single_le_sum (fun τ _ => (val_fld_5594 τ).le) (Finset.mem_univ τ)).trans prop_fld_2202

theorem artin_galois_eq_lem_7446 : ∃ c : ℝ, ∀ artinGaloisDef_1328 ≥ c, h.IsAbsSumLePred44 artinGaloisDef_1328 := by
  classical
  choose c hc0 hc using fun τ : L ≃ₐ[ℚ] L => abs_le_lem_292 (L := L) (h.matrix_linear_eq_of_mvpoly_poly_lem τ)
  set K : (L ≃ₐ[ℚ] L) → ℝ := fun τ => c τ + ∑ j, house ((h.matrix_linear_eq_of_mvpoly_poly_lem τ j : 𝓞 L) : L) with hK
  have h_le_hyp_10888 : ∀ τ, 0 ≤ ∑ j, house ((h.matrix_linear_eq_of_mvpoly_poly_lem τ j : 𝓞 L) : L) := fun τ =>
    Finset.sum_nonneg fun j _ => house_nonneg _
  have hK0 : ∀ τ, 0 ≤ K τ := fun τ => add_nonneg (hc0 τ) (h_le_hyp_10888 τ)
  refine ⟨∑ τ, K τ, fun artinGaloisDef_1328 prop_fld_2202 τ a => ⟨fun j => ?_, ?_⟩⟩
  · have hKc : K τ ≤ artinGaloisDef_1328 := (Finset.single_le_sum (fun τ _ => hK0 τ) (Finset.mem_univ τ)).trans prop_fld_2202
    have hcc : c τ ≤ artinGaloisDef_1328 := le_trans (by simp only [hK]; linarith [h_le_hyp_10888 τ]) hKc
    exact (hc τ a j).trans (mul_le_mul_of_nonneg_right hcc (house_nonneg _))
  · have hKc : K τ ≤ artinGaloisDef_1328 := (Finset.single_le_sum (fun τ _ => hK0 τ) (Finset.mem_univ τ)).trans prop_fld_2202
    have h_ne_zero_hyp_124 : ∑ j, house ((h.matrix_linear_eq_of_mvpoly_poly_lem τ j : 𝓞 L) : L) ≤ artinGaloisDef_1328 :=
      le_trans (by simp only [hK]; linarith [hc0 τ]) hKc
    have ha : (h.matrix_linear_eq_of_mvpoly_poly_lem τ).equivFun.symm (fun j => (h.matrix_linear_eq_of_mvpoly_poly_lem τ).repr a j) = a :=
      (h.matrix_linear_eq_of_mvpoly_poly_lem τ).equivFun.symm_apply_apply a
    have h1 := abs_sum_le_lem_94 (L := L) (h.matrix_linear_eq_of_mvpoly_poly_lem τ) (fun j => (h.matrix_linear_eq_of_mvpoly_poly_lem τ).repr a j)
    rw [ha] at h1
    refine h1.trans ?_
    calc ∑ j, |((h.matrix_linear_eq_of_mvpoly_poly_lem τ).repr a j : ℝ)| * house ((h.matrix_linear_eq_of_mvpoly_poly_lem τ j : 𝓞 L) : L)
        ≤ ∑ j, |((h.matrix_linear_eq_of_mvpoly_poly_lem τ).repr a j : ℝ)| * artinGaloisDef_1328 := by
          gcongr with j
          exact (Finset.single_le_sum (fun i _ => house_nonneg ((h.matrix_linear_eq_of_mvpoly_poly_lem τ i : 𝓞 L) : L))
            (Finset.mem_univ j)).trans h_ne_zero_hyp_124
      _ = artinGaloisDef_1328 * ∑ j, (|(h.matrix_linear_eq_of_mvpoly_poly_lem τ).repr a j| : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by push_cast; ring

theorem artin_galois_exists_lem_520 : ∃ (m0 : ℕ) (c : ℝ), 0 < m0 ∧ ∀ artinGaloisDef_1328 ≥ c, h.IsGaloisIdealNormIdealExistsPred2 artinGaloisDef_1328 m0 := by
  obtain ⟨c, C, hc, hC, hS⟩ := ideal_norm_ideal_le_lem_4 L
  refine ⟨Nat.factorial ⌈C⌉₊, C + c⁻¹, Nat.factorial_pos _, fun artinGaloisDef_1328 prop_fld_2202 𝔞 prop_fld_466 => ?_⟩
  obtain ⟨π, hπ, -, hb, 𝔪, h_mem_hyp_2074, -, hdvd⟩ := hS 𝔞 prop_fld_466
  refine ⟨π, hπ, 𝔪, h_mem_hyp_2074, Ideal.le_of_dvd hdvd, fun φ => ?_⟩
  obtain ⟨h1, h2⟩ := hb φ
  have hci : 0 < c⁻¹ := inv_pos.2 hc
  rw [finrank_card_exists_lem_4]
  refine ⟨h2.trans ?_, ?_⟩
  · gcongr; linarith
  · have h3 : (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) ≤ c⁻¹ * ‖φ (π : L)‖ := by
      rw [le_inv_mul_iff₀ hc]; exact h1
    exact h3.trans (by gcongr; linarith)

end ConvexMeasureReductionNs

end AnalyticZeroFree.Field
