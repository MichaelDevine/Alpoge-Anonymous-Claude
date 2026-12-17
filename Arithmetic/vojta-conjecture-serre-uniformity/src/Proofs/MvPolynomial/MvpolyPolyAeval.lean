module
public import Proofs.MvPolynomial.MvpolyDetDerivLe
public import Proofs.Derivation.DerivationMvpolyMatrixDefs
public import Proofs.MvPolynomial.MvpolyPolyMatrix83
public import Proofs.Valuation.ValuationDerivationMvpolyMem4

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs5494
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs416 aux_sym_5167.aux_sym_6159 aux_sym_5167.AuxNs890.aux_sym_7242

namespace AuxNs6145

theorem aux_lem_16078 {a g g' : ℕ} {K : Type} [Field K] [CharZero K] {n : ℕ} {z : Fin n → K} (h : g ≤ g')
    (hz : auxDef_8578 a g z) : auxDef_8578 a g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := hz
  exact ⟨hi, hn, s, hs, w, fun l => aux_sym_10705 h (hw l), hgen⟩

end AuxNs6145

open aux_sym_5167.aux_sym_6159.AuxNs6145 in
theorem aux_lem_6192 : AuxNs6145 := by
  intro h_step_2522 h_step_10328 a G G' h_step_49494 h_step_47694 hSA g K _ _ O n z D c h_step_26873 hD hz hc hcs h_step_8070 h_step_14244
  have hG : AuxNs5212 a G := h_step_49494.1
  obtain ⟨H, h_step_8519, h_step_53716, h_step_29811⟩ := hcs
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = optionEquivLeft ℤ (Fin n) H := ⟨_, rfl⟩
  have h_step_17208 : Q ≠ 0 := by
    rw [hQ]
    exact fun h => h_step_8519 ((optionEquivLeft ℤ (Fin n)).injective (h.trans (map_zero _).symm))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_45595, -⟩ := aux_lem_31905 (Fin n) (Fin n) g g 0 0
  have h_step_4502 : aux_sym_388 g Q.trailingCoeff := hQ ▸ (h_step_45595 H h_step_53716).2 _
  have hc0 : Q.trailingCoeff ≠ 0 := mt Polynomial.trailingCoeff_eq_zero.mp h_step_17208
  have h_step_45019 := aeval_lt_of_mvpoly_poly_lem_2 hz hc h_step_8070 (hQ ▸ (aeval_eval_lem_3 z c H).symm.trans h_step_29811)
  obtain ⟨p, i, hpb, -, h_step_40064, hpu⟩ := h_step_2522 K O n g z Q.trailingCoeff hz hc0 h_step_4502 h_step_45019
  obtain ⟨-, -, -, -, -, -, -, -, hpd, -⟩ := aux_lem_31905 (Fin n) (Fin n) (g * g + g) (g * g + g) p 0
  obtain ⟨z', hz'⟩ : ∃ z', z' = Function.update z i (aeval z p) := ⟨_, rfl⟩
  have h_step_4656 : aux_sym_211 D z' = aeval z (pderiv i p) := by rw [hz', (h_step_10328 K n D z).1 hD i, aux_sym_93 hD]
  have h_step_45885 : O.valuation (aux_sym_211 D z') = 1 := h_step_4656 ▸ hpu
  have h_step_42397 : aux_sym_211 D z' ≠ 0 := fun h => by rw [h, map_zero] at h_step_45885; exact zero_ne_one h_step_45885
  obtain ⟨h_step_8278, D', hD', hchain⟩ := (h_step_10328 K n D z').2 h_step_42397
  obtain ⟨g₁, hg₁⟩ : ∃ g₁, g₁ = 2 * (g * g + g) + 3 := ⟨_, rfl⟩
  have h_step_31993 : g₁ ≤ G g := by
    have h4 : 4 * (g * g + g + g + 1) ≤ G g :=
      hG.aux_le_lem_5683 (i := 0) (show g ≤ a + g by omega) (show g ≤ a + g by omega)
    omega
  have h_step_49235 : g₁ ≤ G' g := h_step_31993.trans (show G^[1] g ≤ G' g from h_step_49494.le (by norm_num) le_rfl)
  have h_step_34892 : G (G (G g₁)) ≤ G' g :=
    (hG.mono (hG.mono (hG.mono h_step_31993))).trans (show G^[4] g ≤ G' g from h_step_49494.le (by norm_num) le_rfl)
  have hpz : aux_sym_9536 g₁ z (aeval z p) := aux_sym_10705 (by omega) (aeval_of_mvpoly_lem_28 z hpb)
  have h_step_24935 : aux_sym_9536 g₁ z (aeval z (pderiv i p)) := aux_sym_10705 (by omega) (aeval_of_mvpoly_lem_28 z (hpd hpb i))
  have h_step_40667 : ∀ l, aux_sym_9536 g₁ z (z l) := fun l => aux_sym_10705 (by omega) (aux_lem_8943 z l)
  have h_step_41143 : ∀ l, aux_sym_9536 g₁ z (z' l) := by
    intro l
    rcases eq_or_ne l i with rfl | hl
    · simpa [hz'] using hpz
    · simpa [hz', Function.update_apply, hl] using h_step_40667 l
  have h_step_21214 : ∀ l, z' l ∈ O := by
    intro l
    rcases eq_or_ne l i with rfl | hl
    · simpa [hz'] using aux_sym_8037 hz p
    · simpa [hz', Function.update_apply, hl] using hz.2 l
  obtain ⟨h_step_27437, aux_sym_8919⟩ := h_step_47694 g₁ K n z z' (AuxNs6145.aux_lem_16078 (by omega) h_step_26873) h_step_8278 h_step_41143
  have h_step_27804 : ∀ x ∈ O, aux_sym_9536 (G (G g₁)) z' x → ∀ j, D' j x ∈ O := by
    intro x hx hxs j
    have hxz : aux_sym_9536 (G (G (G g₁))) z x := (aux_sym_8919 (G (G g₁)) (hG.aux_sym_582 2 g₁) x).2 hxs
    have h_step_1308 : ∀ l, Function.update z' j x l ∈ O ∧ aux_sym_9536 (G' g) z (Function.update z' j x l) := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simpa using ⟨hx, aux_sym_10705 h_step_34892 hxz⟩
      · simpa [Function.update_apply, hl] using ⟨h_step_21214 l, aux_sym_10705 h_step_49235 (h_step_41143 l)⟩
    have hmem : aux_sym_211 D (Function.update z' j x) ∈ O := mem_of_derivation_lem_37 D fun l k => h_step_14244 _ (h_step_1308 l).1 (h_step_1308 l).2 k
    have hinv : (aux_sym_211 D z')⁻¹ ∈ O := (O.valuation_le_one_iff _).mp (by rw [map_inv₀, h_step_45885, inv_one])
    have h3 : D' j x = aux_sym_211 D (Function.update z' j x) * (aux_sym_211 D z')⁻¹ := by
      rw [← (h_step_10328 K n D' z').1 hD' j x, hchain, mul_inv_cancel_right₀ h_step_42397]
    rw [h3]
    exact mul_mem hmem hinv
  have h_step_38561 : O.valuation (z' i) < 1 := by simpa [hz'] using h_step_40064
  obtain ⟨O', aux_sym_2075, hstab, hdom⟩ := hSA (G g₁) K O n z' D' i h_step_27437 hD' ⟨hz.1, h_step_21214⟩ h_step_38561 h_step_27804
  have hto : ∀ x, aux_sym_9536 g₁ z x → aux_sym_9536 (G g₁) z' x := fun x hx => (aux_sym_8919 g₁ le_rfl x).1 hx
  refine ⟨O', aux_sym_2075, fun j x hx => ?_, fun x hx => hdom x (hto x (aux_sym_10705 (by omega) hx))⟩
  have h_step_14045 : ∀ l, z l ∈ O' := fun l => (hdom (z l) (hto _ (h_step_40667 l))).1 (hz.2 l)
  have h_step_1308 : ∀ l, Function.update z j x l ∈ O' := by
    intro l
    rcases eq_or_ne l j with rfl | hl
    · simpa using hx
    · simpa [Function.update_apply, hl] using h_step_14045 l
  have hmem : aux_sym_211 D' (Function.update z j x) ∈ O' := mem_of_derivation_lem_37 D' fun l k => hstab k _ (h_step_1308 l)
  have h_step_1618 : aux_sym_211 D z' ∈ O' := by rw [h_step_4656]; exact (hdom _ (hto _ h_step_24935)).1 (aux_sym_8037 hz _)
  rw [← (h_step_10328 K n D z).1 hD j x, hchain]
  exact mul_mem hmem h_step_1618

end aux_sym_5167.AuxNs5494
