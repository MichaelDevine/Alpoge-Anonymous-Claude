module

public import Proofs.Finset.FinsetCardOptionDefs2
public import Proofs.ZMod.ZmodFinsetCardLe13
import Proofs.Finset.FinsetCardOption56

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section


theorem aux_lem_322 {𝓛 : aux_sym_4874} {P : AuxStruct66} {k nR aux_sym_10039 G q₀ u x : ℕ} {aux_sym_8227 : Bool → ℕ}
    {E : (𝓛.aux_sym_1456 → F) → aux_sym_7418}
    {f : (zmodDef 𝓛.T → 𝓛.aux_sym_360 → F) → aux_sym_7418} (h : AuxNs55 P k P.σ nR aux_sym_10039 G q₀ u aux_sym_8227 E
      fun w : 𝓛.aux_sym_360 × zmodDef 𝓛.T' → aux_sym_7815 (𝓛.l + 1) =>
        f fun g q => w (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2)
    (hQ : 1 ≤ P.Q) (h1 : aux_sym_8227 false ≤ card 𝓛.aux_sym_2924) (h2 : nR ≤ 𝓛.k₀ * 2 ^ 𝓛.T)
    (h3 : aux_sym_10039 ≤ G * (𝓛.aux_sym_9152 * 2 ^ 𝓛.T))
    (hG : 0 < G) (h4 : card 𝓛.aux_sym_9112 ≤ 2 ^ 𝓛.T) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T)
    (aux_sym_10106 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + k + 𝓛.aux_sym_9152 + 𝓛.aux_sym_4055 +
      (𝓛.H + 1) * (𝓛.π + card 𝓛.aux_sym_5425 * (u + card 𝓛.aux_sym_899 + card 𝓛.aux_sym_9112) + 1)) *
        (q₀ + 10 * 𝓛.T) ^ 1030 ≤ x) (h_step_21241 : x ≤ 2 ^ 𝓛.T) :
    ∃ aux_sym_7730 : AuxNs405 𝓛 x, ∀ L : (zmodDef 𝓛.T → 𝓛.aux_sym_360 → F) → aux_sym_7418, (∀ y, AuxNs6840 0 P.i₀ (L y)) →
      ∑ y, aux_sym_2804 P.aux_sym_2504.D (L y) ≤ 2 ^ P.c →
      AuxNs1940 (2 * k / 2 ^ P.aux_sym_2504.s) (aux_sym_4773 P.aux_sym_2504.H P.i₀ (∑ y, L y * f y))
        (aux_sym_4773 P.aux_sym_2504.H (P.i₀ + k)
          (∑ y, L y * ∑ κ, aux_sym_294 (aux_sym_7730.good κ) * (aux_sym_7730.aux_sym_8509 κ).val E (𝓛.auxDef_5156 y))) := by
  obtain ⟨R, aux_sym_3127, _, _, aux_sym_5829, V, hR, h_step_11261, h_step_30236, hS⟩ := h
  have hT : 1000000 ≤ 𝓛.T := le_trans (by norm_num) h5
  set A := 𝓛.k₀ + k + 𝓛.aux_sym_9152 + 𝓛.aux_sym_4055 +
    (𝓛.H + 1) * (𝓛.π + card 𝓛.aux_sym_5425 * (u + card 𝓛.aux_sym_899 + card 𝓛.aux_sym_9112) + 1) with hA
  set q := q₀ + 10 * 𝓛.T with hq
  obtain ⟨hA1, hV, h_step_29740⟩ := AuxNs5827.aux_sym_219 hA.symm
  obtain ⟨a1, a2, a3, aux_sym_6438⟩ := AuxNs5827.aux_le_lem_3072 hA1 (by omega) (h7.trans h_step_21241)
  have aux_sym_2016 : card (zmodDef 𝓛.T × Fin 𝓛.k₀) = 𝓛.k₀ * 2 ^ 𝓛.T := by simp [mul_comm]
  obtain ⟨aux_sym_4323, c0, c1⟩ := AuxNs5827.option_eq_zero_of_card_lem_2 (aux_sym_3127 := aux_sym_3127) (aux_sym_6157 := Fin (2 * 𝓛.T)) (by simp; omega)
  obtain ⟨aux_sym_2767, tg, hF, hc, hw⟩ := hS false _ _ _ (AuxNs5827.aux_sym_8459 (AuxNs5827.auxDef_3673 𝓛)) aux_sym_4323 _ q _
    (AuxNs5827.aux_sym_8952 _) c0 h1 h_step_29740 (by simp; omega)
    ((Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ (by omega))).trans a1) (by omega)
  obtain ⟨e⟩ : Nonempty (R ↪ zmodDef 𝓛.T × Fin 𝓛.k₀) :=
    Function.Embedding.nonempty_of_card_le (by rw [aux_sym_2016]; omega)
  obtain ⟨aux_sym_8509, h_step_6258, aux_sym_875⟩ := AuxNs5827.option_eq_of_card_lem
    (AuxStruct77 := fun κ => (∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧ AuxNs429.aux_sym_8606 P.σ aux_sym_5829 fun r => κ (e r))
    c0 c1 (hF.aux_sym_9758 fun r => e r) (fun κ hκ => hw _ (.inr hκ.2))
    (fun κ hκ => Nat.le_of_mul_le_mul_left ((hc _ hκ.2).trans h3) hG) hV a1 (by simp; omega) h4
  have ha : 50 * (card (zmodDef 𝓛.T × Fin 𝓛.k₀) + 2 * k + 1) * (2 * 𝓛.T + 1 + 1) ≤
      150 * (A * 2 ^ 𝓛.T * q) := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 50
      (by rw [aux_sym_2016]; omega : card (zmodDef 𝓛.T × Fin 𝓛.k₀) + 2 * k + 1 ≤ 2 * (A * 2 ^ 𝓛.T)))
      (by omega : 2 * 𝓛.T + 1 + 1 ≤ q)
    nlinarith
  refine ⟨⟨_, fun κ => aux_sym_8509 (Function.uncurry κ), fun κ hκ => (h_step_6258 _ hκ).1,
    (aux_sym_875.aux_decl_172 (aux_sym_6047.aux_decl_173 e (w := 2 * 𝓛.T + 1) P.σ hR.1 (by rw [aux_sym_2016, pow_succ]; omega))).le
      ((AuxNs5827.aux_le_lem_6021 (Nat.mul_pos (by omega) (Nat.two_pow_pos _)) (by omega) ha
        (hV.card_option_le_lem_14 (by omega))).trans ?_) fun _ => rfl⟩, fun L hL hL2 => ?_⟩
  · exact (Nat.mul_right_comm _ _ _).trans_le (Nat.mul_le_mul_right _ h7)
  convert AuxNs5827.sum_eq_zero_of_option_lem hR hQ e L hL hL2 using 4 with y
  refine (Fintype.sum_equiv (Equiv.curry _ _ _) _ _ fun κ => ?_).symm
  simp only [Equiv.curry_apply, Function.uncurry_curry, aux_sym_294]
  split_ifs with hκ
  · rw [(h_step_6258 κ hκ).2]
  · simp

end
end aux_sym_4249.AuxNs385
