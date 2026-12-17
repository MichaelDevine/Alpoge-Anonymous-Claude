module

public import Proofs.Finset.FinsetCardOption26
public import Foundations.Finset.FinsetCardOptionLe
import Proofs.Finset.FinsetCardSumLe3
import Proofs.Finset.FinsetCardOptionEqZero

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs429
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open AuxNs1576

private def cardOptionSumDef_6 {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (g : G → H) (m c₀ : ℕ) : Prop :=
  ∀ (E : Type) [Fintype E] (loc : E → H), ∃ (pos : ℕ → E → H) (mv : ℕ → E → Option G),
    pos 0 = loc ∧ (∀ i e, pos (i + 1) e = pos i e + (mv i e).elim 0 g) ∧
    card G * ∑ u, ∑ o, (∑ i : Fin m, aux_sym_5 fun e => pos i e = u ∧ mv i e = some o) ^ 2 ≤
      2 * (1000 * ∑ u, aux_sym_5 (loc · = u) ^ 2 + c₀) ∧
    ∀ v, card H * aux_sym_5 (pos m · = v) ^ 2 ≤ 1000 * ∑ u, aux_sym_5 (loc · = u) ^ 2 + c₀

private lemma aux_exists_lem_249 {k a : ℕ} (hk : k ≤ a * a) :
    ∃ (g : Fin (2 * 4 ^ a) → zmodDef k) (m c₀ : ℕ), cardOptionSumDef_6 g m c₀ := by
  obtain ⟨g, m, c₀, h⟩ := @aux_sym_10863.aux_lem_81 ⟨ZMod 2⟩ a k hk
  refine ⟨g, m, c₀, fun E _ loc => ?_⟩
  obtain ⟨pos, mv, start, step, load, top⟩ := h E loc
  simp only [← aux_eq_lem_13941] at load top
  refine ⟨pos, mv, start, step, ?_, fun v => ?_⟩
  · rw [Fintype.card_fin, mul_assoc]
    exact Nat.mul_le_mul_left 2 load
  · simpa using top v

private lemma aux_lem_10495 {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] {g : G → H} {m c₀ : ℕ}
    (hb : cardOptionSumDef_6 g m c₀) {C d β ld : ℕ} (hβ : 0 < β) (hC : ld * d ≤ C * β) :
    aux_sym_995 (fun o => Equiv.addRight (g o)) d β ld (4000 + C ^ 2 * 4000) := by
  obtain ⟨h, hh⟩ : ∃ h, h = card H := ⟨_, rfl⟩
  have h0 : 0 < h := hh ▸ Fintype.card_pos
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * (h * h) + h * β := ⟨_, rfl⟩
  refine ⟨(8 * m + 9) + h * (t + 2) + (2 * c₀ + C ^ 2 * (2 * c₀ + 2 * (h * t ^ 2))), fun J _ a b => ?_⟩
  obtain ⟨pos, mv, start, step, load, top⟩ := hb (J × Bool) fun e => cond e.2 a b e.1
  obtain ⟨c, hc⟩ := card_le_lem_323 (pos m)
  obtain ⟨v, -, aux_sym_6589⟩ := exists_max_image univ (fun v => aux_sym_5 (pos m · = v)) univ_nonempty
  obtain ⟨r, r₁, r₂⟩ := aux_le_lem_799 (aux_sym_5 (pos m · = v) + 2 * (h * h)) h0 hβ
  rw [add_assoc, ← ht] at r₂
  rw [← hh] at hc top
  obtain ⟨s, inj, hs⟩ := aux_sym_69 (p := pos m) (c := fun e => c e.1) (r := r) (β := β) fun u w =>
    Nat.le_of_mul_le_mul_left ((hc u w).trans ((Nat.add_le_add_right (aux_sym_6589 u (mem_univ _)) _).trans r₁)) h0
  have aux_sym_1207 : ∀ p : J × Bool → Prop, aux_sym_5 p ≤ 2 * card J := fun p => (card_le_univ _).trans (by simp [mul_comm])
  have cells : h * (h * (r * β)) ≤ h * (t + 2) * (card J + 1) := by
    have := aux_sym_1207 (pos m · = v)
    rw [mul_assoc h (t + 2)]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  refine ⟨r, fun p => ∑ i : Fin m, aux_sym_5 fun e => pos i e = p.1 ∧ mv i e = some p.2, ?_, fun p => ?_, ?_,
    fun 𝓦 Λ cl h_step_55972 => ?_⟩
  ·
    have : r ≤ h * (h * (r * β)) := (Nat.le_mul_of_pos_right r hβ).trans
      ((Nat.le_mul_of_pos_left _ h0).trans (Nat.le_mul_of_pos_left _ h0))
    simp only [add_mul _ _ (card J + 1)]
    omega
  ·
    have : ∑ i : Fin m, aux_sym_5 (fun e => pos i e = p.1 ∧ mv i e = some p.2) ≤ (8 * m + 9) * (card J + 1) := by
      refine (sum_le_card_nsmul _ _ _ fun _ _ => aux_sym_1207 _).trans ?_
      rw [card_univ, Fintype.card_fin, smul_eq_mul]
      nlinarith
    simp only [add_mul _ _ (card J + 1)] at this ⊢
    omega
  ·
    have aux_sym_4185 := aux_le_lem_10304 hC r₂
    have hQ := sum_le_lem_78 a b
    have aux_sym_6589 := top v
    rw [← hh]
    generalize ∑ u, aux_sym_5 (a · = u) ^ 2 + ∑ u, aux_sym_5 (b · = u) ^ 2 = Z at *
    have := Nat.mul_le_mul_left (C ^ 2) (by omega : 2 * (h * aux_sym_5 (pos m · = v) ^ 2) + 2 * (h * t ^ 2) ≤
      4000 * Z + (2 * c₀ + 2 * (h * t ^ 2)))
    rw [mul_add _ (4000 * Z)] at this
    rw [add_mul, mul_assoc (C ^ 2)]
    dsimp only
    omega
  ·
    obtain ⟨f, hf, value⟩ := card_sum_eq_lem_4 (start ▸ aux_sym_7360 (𝓦 := 𝓦) g step m) inj hs cl h_step_55972
    refine ⟨f, hf.mono ?_ fun _ => le_rfl, value⟩
    have : (4 * m + 3) * (card J * 2) + 3 * card J ≤ (8 * m + 9) * (card J + 1) := by nlinarith
    simp only [← hh, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, add_mul _ _ (card J + 1)] at this ⊢
    omega

theorem aux_sym_10026 : AuxNs1576 := by
  refine fun C => ⟨4000 + C ^ 2 * 4000, fun k a d β ld hk hβ hC => ?_⟩
  obtain ⟨g, m, c₀, hb⟩ := aux_exists_lem_249 hk
  exact ⟨_, aux_lem_10495 hb hβ hC⟩

end
end aux_sym_4249.AuxNs385.AuxNs429
