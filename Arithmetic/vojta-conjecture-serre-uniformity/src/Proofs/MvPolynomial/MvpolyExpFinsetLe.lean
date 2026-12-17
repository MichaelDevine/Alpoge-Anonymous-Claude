module
public import Proofs.MvPolynomial.MvpolyExpLog

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303.AuxNs47
open MvPolynomial aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270 mvpolyCoeffSumDef_18)
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst AuxNs5252)
open Fintype (card)

namespace AuxNs6565

theorem aux_sym_7553 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem aux_lt_lem_477 (L : ℕ) : 0 < size L := Nat.pow_pos (by norm_num)

theorem aux_lem_30828 {σ : Type} {X Y L L' : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_270 X (size L) P) (hXY : X ≤ Y)
    (hY : 1 ≤ Y) (hL : L ≤ L') : aux_sym_270 Y (size L') P :=
  ⟨hP.1.trans (aux_sym_7553 hL),
    hP.2.trans ((Nat.pow_le_pow_left hXY _).trans (Nat.pow_le_pow_right hY (aux_sym_7553 hL)))⟩

theorem aux_le_lem_4127 {d n : ℕ} (h : d ≤ n) (hn : 1 ≤ n) : d ^ d ≤ n ^ n :=
  (Nat.pow_le_pow_left h d).trans (Nat.pow_le_pow_right hn h)

end AuxNs6565

open AuxNs6565 in
theorem aux_decl_945 : AuxNs6565 := by
  intro h_step_8254 h_step_5210 h_step_24857 s τ _ _ a X L ℓ m J p ω U hsa h_step_46666 h_step_34237 hm hX h_step_17762 hns
  simp only [mvpolyAevalDef_65, not_forall, not_not, exists_prop] at hns
  obtain ⟨H, h_step_8519, h_step_21154, h_step_31196⟩ := hns
  by_cases hsub : subst p H = 0
  · obtain ⟨H', aux_sym_2871, aux_sym_8921, hcoeff, h_step_47758⟩ := h_step_8254 (Fin s) U p H h_step_8519 hsub
    refine Or.inl fun hno => hno H' aux_sym_2871 ⟨aux_sym_8921.trans h_step_21154.1, fun b => ?_⟩ h_step_47758
    obtain ⟨e, he⟩ := hcoeff b
    rw [he]
    exact h_step_21154.2 e
  · obtain ⟨ρ, hρ, het⟩ := h_step_17762
    obtain ⟨j, hj, H'', aux_sym_8921, hnorm, h_step_47661⟩ := h_step_5210 (Fin s) τ p U ρ ω H het hsub h_step_31196
    refine Or.inr ⟨j, hj, Function.update ρ j H'', fun i => ?_, h_step_47661⟩
    have hXY : X ≤ max X ⌈Real.exp (J / m)⌉₊ := le_max_left _ _
    have hY : 1 ≤ max X ⌈Real.exp (J / m)⌉₊ := by omega
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self]
      have hcard : card (Fin s ⊕ U) ≤ a := by
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
        have := Finset.card_le_univ U
        omega
      have hbound := h_step_24857 (Fin s ⊕ U) a ℓ m X J H hcard h_step_46666 hm hX h_step_21154
      refine ⟨aux_sym_8921.trans (h_step_21154.1.trans (aux_sym_7553 (by omega))), hnorm.trans (le_trans ?_ hbound)⟩
      exact Nat.mul_le_mul_right _ (aux_le_lem_4127 h_step_21154.1 (aux_lt_lem_477 ℓ))
    · rw [Function.update_of_ne hij]
      exact aux_lem_30828 (hρ i) hXY hY h_step_34237

end aux_sym_5167.V.AuxNs1303.AuxNs47
