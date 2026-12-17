import Proofs.Finset.FinsetLe
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace12
import Proofs.NumberField.NumberFieldFinrankLogLe7

namespace aux_sym_5167.aux_sym_10058
open E E.AuxNs6786 V.aux_sym_7037 NumberField Module
open aux_sym_4157 (aux_sym_8097)

section
variable {B : ℕ → ℕ} (hB : ∀ j, B j ≤ aux_sym_8097 8 (j + 180))
include hB

theorem aux_lem_3163 (k : ℕ) : AuxNs1162 6 (k + 20) 170 (aux_sym_5681.AuxNs3439.finsetSumDef_54 B k) := by
  have small : ∀ {h j : ℕ}, j ≤ k + 2 → AuxNs1162 h (k + 20) 0 j := fun hj =>
    aux_lem_13695 (le_trans (by omega) (Nat.lt_two_pow_self (n := k + 20 + 0)).le)
  have term : ∀ j ∈ Finset.range (k + 1), B j ≤ 2 ^ 2 ^ aux_sym_8097 6 (k + 20 + 160) := fun j hj =>
    (hB j).trans (aux_lem_28060 8 (by have := Finset.mem_range.1 hj; omega))
  have hsum := Finset.sum_le_card_nsmul _ _ _ term
  rw [Finset.card_range, smul_eq_mul] at hsum
  have aux_sym_8200 : AuxNs1162 6 (k + 20) _ _ := ((small (by omega : k + 1 ≤ k + 2)).mul
    (show AuxNs1162 6 (k + 20) 160 (2 ^ 2 ^ aux_sym_8097 6 (k + 20 + 160)) from le_rfl)).aux_sym_224 hsum
  exact ((((small le_rfl).aux_lem_612 (small (h := 5) le_rfl))).add aux_sym_8200).mono (by decide)

theorem aux_le_lem_9297 (g : ℕ) : aux_sym_5681.AuxNs3439.auxDef_3659 B g ≤ ack 12 (g + 5) := by
  rw [Nat.add_comm]
  refine (aux_le_lem_872 (fun k => ?_) 7 g).trans (aux_le_lem_1409 11 5 g)
  refine le_trans (aux_lem_3163 hB k) (le_trans (aux_le_lem_10278 8 (k + 20 + 170)) ?_)
  rw [Function.iterate_succ_apply']
  refine ack_mono_right 4 ?_
  have h₁ : k + 5 ≤ ack 4 k := by have := add_add_one_le_ack 4 k; omega
  have h₂ := aux_le_lem_7772 (m := 4) (by omega) (k + 5)
  have h₃ : k < 2 ^ k := Nat.lt_two_pow_self
  have h₄ := ack_mono_right 4 h₁
  have h₅ := lt_ack_right 4 (ack 4 (ack 4 k))
  have h₆ := lt_ack_right 4 (ack 4 (ack 4 (ack 4 k)))
  rw [pow_add] at h₂
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  omega
end

theorem aux_sym_5681.AuxNs3439.AuxNs6293.mono {G G' : ℕ → ℕ} (h : aux_sym_5681.AuxNs3439.AuxNs6293 G) (le : ∀ g, G g ≤ G' g) :
    aux_sym_5681.AuxNs3439.AuxNs6293 G' := by
  have bounded : ∀ {σ : Type} {g : ℕ} {H : MvPolynomial σ ℤ}, aux_sym_388 (G g) H → aux_sym_388 (G' g) H := fun hH =>
    ⟨hH.1.trans (le _), hH.2.trans (Nat.pow_le_pow_right two_pos (le _))⟩
  have aux_sym_3986 : ∀ {σ F : Type} [CommRing F] {g : ℕ} {t : σ → F}, aux_sym_6190 (G g) t → aux_sym_6190 (G' g) t :=
    fun ⟨H, h₀, hH, h₁⟩ => ⟨H, h₀, bounded hH, h₁⟩
  have aux_sym_7575 : ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], auxDef_26 (G g) F ≤ auxDef_26 (G' g) F :=
    fun g F _ _ => (aux_lem_28781 F).2.1 _ _ (le g)
  have rel : ∀ (g : ℕ) (F : Type) [Field F] [NumberField F],
      (finrank ℚ F : ℝ) * auxDef_26 (G g) F ≤ finrank ℚ F * auxDef_26 (G' g) F :=
    fun g F _ _ => mul_le_mul_of_nonneg_left (aux_sym_7575 g F) (Nat.cast_nonneg _)
  obtain ⟨frames, aux_sym_3533, aux_sym_10853, aux_sym_3110, aux_sym_4057⟩ := h
  refine ⟨fun g σ ν _ _ _ _ ρ h₁ h₂ F _ _ x v h₃ => ?_, fun g σ ν B _ _ _ _ _ _ β ρ h₁ h₂ F _ _ x v h₃ => ?_,
    fun g n h₁ F _ _ x => ?_, fun g n N Φ h₁ h₂ h₃ h₄ F _ _ x h₅ h₆ => ?_,
    fun g P T m k N f 𝒞 p q h₁ h₂ h₃ h₄ F _ _ y h₅ => ?_⟩
  · exact (frames g σ ν ρ h₁ h₂ F x v h₃).imp aux_sym_3986 fun h a b ha hb => (h a b ha hb).trans (add_le_add le_rfl (rel g F))
  · exact (aux_sym_3533 g σ ν B β ρ h₁ h₂ F x v h₃).imp
      (fun ⟨H, h₀, hH, h₁⟩ => ⟨H, h₀, ⟨hH.1, hH.2.1.trans (le g), fun α => (hH.2.2 α).trans (le g)⟩, h₁⟩)
      fun h => h.trans (add_le_add le_rfl (rel g F))
  · exact (aux_sym_10853 g n h₁ F x).imp aux_sym_3986 fun h => h.trans (add_le_add le_rfl (rel g F))
  · exact (aux_sym_3110 g n N Φ h₁ h₂ h₃ h₄ F x h₅ h₆).imp
      (fun ⟨H, k, h₀, hk, hH, h₁⟩ => ⟨H, k, h₀, hk, bounded hH, h₁⟩) fun h => h.trans (rel g F)
  · exact (aux_sym_4057 g P T m k N f 𝒞 p q h₁ h₂ h₃ h₄ F y h₅).imp aux_sym_3986 fun h => h.trans (add_le_add le_rfl (aux_sym_7575 g F))

end aux_sym_5167.aux_sym_10058
