module

public import Proofs.Finset.FinsetCardOptionDefs2
public import Proofs.Finset.FinsetCardSumLe7
import Proofs.Finset.FinsetCardOption8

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

theorem aux_lem_322 {𝓛 : aux_sym_4874} {P : AuxStruct66} {k nR aux_sym_10039 G q₀ u x : ℕ} {aux_sym_8227 : Bool → ℕ} {E : (𝓛.aux_sym_1456 → F) → aux_sym_7418}
    {f : (zmodDef 𝓛.T → 𝓛.aux_sym_360 → F) → aux_sym_7418} (h : AuxNs55 P k P.σ nR aux_sym_10039 G q₀ u aux_sym_8227 E
      fun w : 𝓛.aux_sym_360 × zmodDef 𝓛.T' → aux_sym_7815 (𝓛.l + 1) => f fun g q => w (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2)
    (hQ : 1 ≤ P.Q) (h1 : aux_sym_8227 false ≤ card 𝓛.aux_sym_2924) (h2 : nR ≤ 𝓛.k₀ * 2 ^ 𝓛.T) (h3 : aux_sym_10039 ≤ G * (𝓛.aux_sym_9152 * 2 ^ 𝓛.T))
    (hG : 0 < G) (h4 : card 𝓛.aux_sym_9112 ≤ 2 ^ 𝓛.T) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T) (aux_sym_10106 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + k + 𝓛.aux_sym_9152 + 𝓛.aux_sym_4055 + (𝓛.H + 1) * (𝓛.π + card 𝓛.aux_sym_5425 * (u + card 𝓛.aux_sym_899 + card 𝓛.aux_sym_9112) + 1)) *
      (q₀ + 10 * 𝓛.T) ^ 1030 ≤ x) (h_step_21241 : x ≤ 2 ^ 𝓛.T) :
    ∃ aux_sym_7730 : AuxNs405 𝓛 x, ∀ L : (zmodDef 𝓛.T → 𝓛.aux_sym_360 → F) → aux_sym_7418, (∀ y, AuxNs6840 0 P.i₀ (L y)) → ∑ y, aux_sym_2804 P.aux_sym_2504.D (L y) ≤ 2 ^ P.c →
      AuxNs1940 (2 * k / 2 ^ P.aux_sym_2504.s) (aux_sym_4773 P.aux_sym_2504.H P.i₀ (∑ y, L y * f y))
        (aux_sym_4773 P.aux_sym_2504.H (P.i₀ + k) (∑ y, L y * ∑ κ, aux_sym_294 (aux_sym_7730.good κ) * (aux_sym_7730.aux_sym_8509 κ).val E (𝓛.auxDef_5156 y))) := by
  obtain ⟨R, aux_sym_3127, _, _, aux_sym_5829, V, h_step_35311, hR, h_step_7668, hS⟩ := h
  generalize hA : 𝓛.k₀ + k + 𝓛.aux_sym_9152 + 𝓛.aux_sym_4055 +
    (𝓛.H + 1) * (𝓛.π + card 𝓛.aux_sym_5425 * (u + card 𝓛.aux_sym_899 + card 𝓛.aux_sym_9112) + 1) = A at h7
  generalize hq : q₀ + 10 * 𝓛.T = q at h7
  obtain ⟨hA1, hV, hu⟩ := AuxNs5827.aux_sym_219 hA
  obtain ⟨h_step_48168, hN, aux_sym_5010, hk⟩ := AuxNs5827.aux_le_lem_3072 hA1 (by omega) (h7.trans h_step_21241)
  have hx : A * 2 ^ 𝓛.T * q ^ 1030 ≤ x * 2 ^ 𝓛.T := by rw [mul_right_comm]; exact Nat.mul_le_mul_right _ h7
  clear h7 hA
  obtain ⟨aux_sym_4323, c0, c1⟩ := AuxNs5827.option_eq_zero_of_card_lem_2 (aux_sym_3127 := aux_sym_3127) (aux_sym_6157 := Fin (2 * 𝓛.T)) (by rw [Fintype.card_fin]; omega)
  obtain ⟨aux_sym_2767, tg, hF, hc, hw⟩ := hS false 𝓛.aux_sym_2924 _ _ (AuxNs5827.aux_sym_8459 (AuxNs5827.auxDef_3673 𝓛)) aux_sym_4323 (A * 2 ^ 𝓛.T) q (2 * 𝓛.T + 1)
    (AuxNs5827.aux_sym_8952 _) c0 h1 hu (by simp; omega) (by rw [pow_succ]; omega) (by omega)
  obtain ⟨e⟩ : Nonempty (R ↪ zmodDef 𝓛.T × Fin 𝓛.k₀) :=
    Function.Embedding.nonempty_of_card_le (by simpa [mul_comm] using hR.trans h2)
  let AuxStruct77 := fun κ : zmodDef 𝓛.T × Fin 𝓛.k₀ → F =>
    (∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧ AuxNs429.aux_sym_8606 P.σ aux_sym_5829 fun r => κ (e r)
  obtain ⟨aux_sym_8509, p1, p2⟩ := AuxNs5827.option_eq_of_card_lem (AuxStruct77 := AuxStruct77) (v := fun κ => V fun r => κ (e r)) (q := q) c0 c1 (hF.aux_sym_9758 e)
    (fun κ g => hw _ (.inr g.2)) (fun κ g => Nat.le_of_mul_le_mul_left ((hc _ g.2).trans h3) hG) hV h_step_48168
    (by rw [Fintype.card_fin]; omega) h4
  have aux_sym_1123 : card (zmodDef 𝓛.T × Fin 𝓛.k₀) = 𝓛.k₀ * 2 ^ 𝓛.T := by simp [mul_comm]
  have aux_sym_838 := p2.aux_decl_172 (aux_sym_6047.aux_decl_173 e (w := 2 * 𝓛.T + 1) P.σ h_step_35311.1 (by rw [aux_sym_1123, pow_succ]; omega))
  refine ⟨⟨fun κ => AuxStruct77 fun p => κ p.1 p.2, fun κ => aux_sym_8509 fun p => κ p.1 p.2, fun κ g => (p1 _ g).1,
    aux_sym_838.le ?_ fun _ => rfl⟩, fun L l1 aux_sym_1247 => ?_⟩
  · refine (AuxNs5827.aux_le_lem_6021 (by omega) (by omega) ?_ (hV.card_option_le_lem_14 (by omega))).trans hx
    rw [aux_sym_1123, mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul (show _ ≤ 3 * (A * 2 ^ 𝓛.T) by omega)
      (show _ ≤ q by omega))).trans_eq (by ring)
  · convert AuxNs5827.sum_eq_zero_of_option_lem h_step_35311 hQ e L l1 aux_sym_1247 using 4 with y
    refine (Fintype.sum_equiv (Equiv.curry _ _ F) _ _ fun κ => ?_).symm
    change _ = aux_sym_294 (AuxStruct77 κ) * (aux_sym_8509 κ).val E _
    by_cases g : AuxStruct77 κ
    · rw [(p1 κ g).2]
    · rw [aux_sym_7818 g, zero_mul, zero_mul]

end
end aux_sym_4249.AuxNs385
