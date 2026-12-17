import Proofs.WittVector.WittNumberFieldPlace23
import Proofs.NumberField.NumberFieldMvpolyMatrixNeZero9

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial NumberField aux_sym_5167.V aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681
open aux_sym_5167.V.aux_sym_7037 (aux_sym_388)

theorem le_of_number_field_mvpoly_lem (aux_sym_8186 : numberFieldDef_42) (cancel : numberFieldDef_156) {G : ℕ → ℕ}
    (bound : aux_sym_7037.AuxNs207.numberFieldMvpolyCoeffDef_5 G) {γ α β : Type} (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) {g B : ℕ} (hden : aux_sym_388 g den) (hB : 1 ≤ B) {F : Type}
        [Field F]
    [NumberField F] {ρ J : ℝ} {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : 𝓞 F}
    (hP : NumberFieldMvpolyStruct den num g B ρ J c z τ M) (h_step_22640 : 0 < ρ) (hρ : ρ ≤ 1 / 2) :
    1 ≤ J ∧ 1 ≤ ρ * J ∧ aux_sym_2211 (aux_sym_636 c (z ∘ Sum.inl) den) ≤ G g * ((g + 1) * J) ∧
      ∃ a : 𝓞 F, aux_sym_2211 a ≤ J + 2 ∧ J ≤ aux_sym_4393 (1 + a * aux_sym_636 c (z ∘ Sum.inl) den) ∧
        aux_sym_2211 (1 + a * aux_sym_636 c (z ∘ Sum.inl) den) ≤ (G g * (g + 1) + 4) * J := by
  obtain ⟨hfE, aux_sym_9614⟩ := aux_sym_8186 F
  have hl := aux_sym_5167.V.aux_sym_309.aux_lem_23513 F
  have h_step_29764 : 1 ≤ aux_sym_7889 F := hfE ▸ (aux_sym_9614 1).1
  have h_step_25641 : aux_sym_7889 F ≤ ρ * J := by rw [← hfE]; exact ((aux_sym_9614 1).2.2 B hB).trans hP.aux_sym_7170
  have h_step_35628 : 0 < J := pos_of_mul_pos_right (by linarith) h_step_22640.le
  have h_step_19538 : ρ * J ≤ J / 2 := by nlinarith
  have h_step_16027 : 1 ≤ ρ * J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h_step_34109 : J ≤ (g + 1) * J := by nlinarith
  have h_step_31856 : (g : ℝ) * J ≤ (g + 1) * J := by nlinarith
  have h_step_19628 : aux_sym_2211 (aux_sym_636 c (z ∘ Sum.inl) den) ≤ G g * ((g + 1) * J) :=
    ((bound γ α den g hden).2 F c ((g + 1) * J) (hJ1.trans h_step_34109)
      (fun j => (hP.small j).trans (by linarith))).2 (z ∘ Sum.inl) fun l =>
        ((hP.size (.inl l)).1.trans
          (mul_le_mul_of_nonneg_right (hP.size (.inl l)).2 h_step_35628.le)).trans h_step_31856
  refine ⟨hJ1, h_step_16027, h_step_19628, ?_⟩
  obtain ⟨a, ha, hU⟩ := cancel F (aux_sym_636 c (z ∘ Sum.inl) den) (J + 1) hP.aux_sym_3930 (by linarith)
  refine ⟨a, by linarith, by linarith, ?_⟩
  have h1 := (hl.2 1 (a * aux_sym_636 c (z ∘ Sum.inl) den)).2.1
  rw [aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867.AuxNs6754.aux_eq_zero_lem_1262 aux_sym_5167.V.aux_sym_309.aux_lem_23513,
    max_eq_right (hl.2 _ 0).2.2.2.1] at h1
  have h2 := (hl.2 a (aux_sym_636 c (z ∘ Sum.inl) den)).1
  have h4 : ((G g : ℝ) * (g + 1) + 4) * J = G g * ((g + 1) * J) + 4 * J := by ring
  linarith

end aux_sym_5167.AuxNs1036
