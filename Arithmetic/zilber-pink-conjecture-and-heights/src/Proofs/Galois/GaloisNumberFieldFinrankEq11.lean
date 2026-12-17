module
public import Proofs.Measure.MeasureGaloisNumberField363
public import Proofs.Measure.MeasureNumberFieldPlaceNeZero5
public import Proofs.NumberField.NumberFieldRingHomAlgHomLe3
public import Proofs.Measure.MeasureNumberFieldPlaceEq6

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
open NumberField
namespace aux_sym_9833.Field

namespace AuxStruct6
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem finrank_card_eq_lem_3 : (Fintype.card h.D : ℝ) = (Module.finrank ℚ L : ℝ) := by
  rw [Module.finrank_eq_card_basis h.b]

theorem aux_exists_lem_134 : ∃ c : ℝ, ∀ aux_sym_9065 ≥ c, h.idealAlgHomCardDef_4 aux_sym_9065 := by
  classical
  choose C aux_sym_9176 hC using fun τ : L ≃ₐ[ℚ] L => finrank_ideal_le_lem_5 L (h.aux_decl_33 τ)
  refine ⟨∑ τ, C τ, fun aux_sym_9065 aux_sym_10160 τ 𝔞 aux_sym_2510 x => ?_⟩
  obtain ⟨y, hy, hyb⟩ := hC τ 𝔞 aux_sym_2510 x
  refine ⟨y, hy, fun j => (hyb j).trans ?_⟩
  rw [finrank_card_eq_lem_3]
  gcongr
  exact (Finset.single_le_sum (fun τ _ => (aux_sym_9176 τ).le) (Finset.mem_univ τ)).trans aux_sym_10160

theorem aux_exists_lem_415 : ∃ c : ℝ, ∀ aux_sym_9065 ≥ c, h.numberFieldAlgHomSumDef aux_sym_9065 := by
  classical
  choose c hc0 hc using fun τ : L ≃ₐ[ℚ] L => aux_le_lem_1289 (L := L) (h.aux_decl_33 τ)
  set K : (L ≃ₐ[ℚ] L) → ℝ := fun τ => c τ + ∑ j, house ((h.aux_decl_33 τ j : 𝓞 L) : L) with hK
  have h_step_38948 : ∀ τ, 0 ≤ ∑ j, house ((h.aux_decl_33 τ j : 𝓞 L) : L) := fun τ =>
    Finset.sum_nonneg fun j _ => house_nonneg _
  have hK0 : ∀ τ, 0 ≤ K τ := fun τ => add_nonneg (hc0 τ) (h_step_38948 τ)
  refine ⟨∑ τ, K τ, fun aux_sym_9065 aux_sym_10160 τ a => ⟨fun j => ?_, ?_⟩⟩
  · have hKc : K τ ≤ aux_sym_9065 := (Finset.single_le_sum (fun τ _ => hK0 τ) (Finset.mem_univ τ)).trans aux_sym_10160
    have hcc : c τ ≤ aux_sym_9065 := le_trans (by simp only [hK]; linarith [h_step_38948 τ]) hKc
    exact (hc τ a j).trans (mul_le_mul_of_nonneg_right hcc (house_nonneg _))
  · have hKc : K τ ≤ aux_sym_9065 := (Finset.single_le_sum (fun τ _ => hK0 τ) (Finset.mem_univ τ)).trans aux_sym_10160
    have h_step_3871 : ∑ j, house ((h.aux_decl_33 τ j : 𝓞 L) : L) ≤ aux_sym_9065 :=
      le_trans (by simp only [hK]; linarith [hc0 τ]) hKc
    have ha : (h.aux_decl_33 τ).equivFun.symm (fun j => (h.aux_decl_33 τ).repr a j) = a :=
      (h.aux_decl_33 τ).equivFun.symm_apply_apply a
    have h1 := sum_le_lem_207 (L := L) (h.aux_decl_33 τ) (fun j => (h.aux_decl_33 τ).repr a j)
    rw [ha] at h1
    refine h1.trans ?_
    calc ∑ j, |((h.aux_decl_33 τ).repr a j : ℝ)| * house ((h.aux_decl_33 τ j : 𝓞 L) : L)
        ≤ ∑ j, |((h.aux_decl_33 τ).repr a j : ℝ)| * aux_sym_9065 := by
          gcongr with j
          exact (Finset.single_le_sum (fun i _ => house_nonneg ((h.aux_decl_33 τ i : 𝓞 L) : L))
            (Finset.mem_univ j)).trans h_step_3871
      _ = aux_sym_9065 * ∑ j, (|(h.aux_decl_33 τ).repr a j| : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by push_cast; ring

theorem aux_lt_lem_691 : ∃ (m0 : ℕ) (c : ℝ), 0 < m0 ∧ ∀ aux_sym_9065 ≥ c, h.idealRingHomComplexDef aux_sym_9065 m0 := by
  obtain ⟨c, C, hc, hC, hS⟩ := finrank_ideal_ne_zero_lem_2 L
  refine ⟨Nat.factorial ⌈C⌉₊, C + c⁻¹, Nat.factorial_pos _, fun aux_sym_9065 aux_sym_10160 𝔞 aux_sym_2510 => ?_⟩
  obtain ⟨π, hπ, -, hb, 𝔪, h_step_26873, -, hdvd⟩ := hS 𝔞 aux_sym_2510
  refine ⟨π, hπ, 𝔪, h_step_26873, Ideal.le_of_dvd hdvd, fun φ => ?_⟩
  obtain ⟨h1, h2⟩ := hb φ
  have hci : 0 < c⁻¹ := inv_pos.2 hc
  rw [finrank_card_eq_lem_3]
  refine ⟨h2.trans ?_, ?_⟩
  · gcongr; linarith
  · have h3 : (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) ≤ c⁻¹ * ‖φ (π : L)‖ := by
      rw [le_inv_mul_iff₀ hc]; exact h1
    exact h3.trans (by gcongr; linarith)

end AuxStruct6

end aux_sym_9833.Field
