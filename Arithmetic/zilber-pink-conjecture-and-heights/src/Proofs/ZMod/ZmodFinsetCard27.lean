module

public import Proofs.Finset.FinsetCardOption26
public import Foundations.Finset.FinsetCardOptionLe2
import Proofs.Finset.FinsetCardSumLe22
import Proofs.Finset.FinsetCardOptionEqZero2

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

private def cardOptionSumDef_6 {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (g : G → H)
    (m c₀ : ℕ) : Prop :=
  ∀ (E : Type) [Fintype E] (loc : E → H), ∃ (pos : ℕ → E → H) (mv : ℕ → E → Option G),
    pos 0 = loc ∧ (∀ i e, pos (i + 1) e = pos i e + (mv i e).elim 0 g) ∧
    card G * ∑ u, ∑ o, (∑ i : Fin m, aux_sym_5 fun e => pos i e = u ∧ mv i e = some o) ^ 2 ≤
      2 * (1000 * ∑ u, aux_sym_5 (loc · = u) ^ 2 + c₀) ∧
    ∀ v, card H * aux_sym_5 (pos m · = v) ^ 2 ≤ 1000 * ∑ u, aux_sym_5 (loc · = u) ^ 2 + c₀

private lemma aux_exists_lem_249 {k a : ℕ} (hk : k ≤ a * a) :
    ∃ (g : Fin (2 * 4 ^ a) → zmodDef k) (m c₀ : ℕ), cardOptionSumDef_6 g m c₀ := by
  obtain ⟨g, m, C, hC⟩ := @aux_sym_10863.aux_lem_81 ⟨ZMod 2⟩ a k hk
  refine ⟨g, m, C, fun E _ loc => ?_⟩
  obtain ⟨pos, mv, h0, h1, h2, h3⟩ := hC E loc
  refine ⟨pos, mv, h0, h1, ?_, fun v => ?_⟩
  · rw [Fintype.card_fin, mul_assoc]
    exact Nat.mul_le_mul_left 2 (by simpa only [aux_eq_lem_13941] using h2)
  · simpa [aux_eq_lem_13941] using h3 v

private lemma aux_lem_10495 {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    {g : G → H} {m c₀ : ℕ} (hb : cardOptionSumDef_6 g m c₀) {C d β ld : ℕ} (hβ : 0 < β)
    (hC : ld * d ≤ C * β) :
    aux_sym_995 (fun o => Equiv.addRight (g o)) d β ld (4000 + C ^ 2 * 4000) := by
  have hH : 0 < card H := Fintype.card_pos
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * (card H * card H) + card H * β := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 8 * m + 9 + card H * (t + 2) + 2 * c₀ +
    C ^ 2 * (2 * c₀ + 2 * (card H * t ^ 2)) := ⟨_, rfl⟩
  refine ⟨c, fun J _ a b => ?_⟩
  have h_step_15598 : (8 * m + 9) * (card J + 1) + card H * (t + 2) * (card J + 1) ≤
      c * (card J + 1) := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have aux_sym_4977 : ∀ p : J × Bool → Prop, aux_sym_5 p ≤ card J * 2 := fun p => by
    unfold aux_sym_5; exact (card_filter_le _ _).trans_eq (by simp)
  obtain ⟨pos, mv, h0, h1, h2, h3⟩ := hb (J × Bool) fun e => cond e.2 a b e.1
  beta_reduce at h2 h3
  obtain ⟨cc, hcc⟩ := card_le_lem_323 (pos m)
  obtain ⟨v₀, -, hv₀⟩ := exists_max_image univ (fun u => aux_sym_5 (pos m · = u)) univ_nonempty
  obtain ⟨r, hr1, aux_sym_4352⟩ := aux_le_lem_799 (aux_sym_5 (pos m · = v₀) + 2 * (card H * card H)) hH hβ
  obtain ⟨s, inj, hs⟩ := aux_sym_69 (r := r) (p := pos m) (c := fun e => cc e.1) fun u w =>
    Nat.le_of_mul_le_mul_left
      (((hcc u w).trans (by have := hv₀ u (mem_univ _); omega)).trans hr1) hH
  have hX : card H * (r * β) ≤ aux_sym_5 (pos m · = v₀) + t := by omega
  have h_step_23792 : card H * (r * β) ≤ card J * 2 + t := hX.trans (by have := aux_sym_4977 (pos m · = v₀); omega)
  have hS := sum_le_lem_78 a b
  refine ⟨r, fun p => ∑ i : Fin m, aux_sym_5 fun e => pos i e = p.1 ∧ mv i e = some p.2, ?_, fun p => ?_,
    ?_, fun 𝓦 Λ cl h_step_55972 => ?_⟩
  · have := (Nat.le_mul_of_pos_right r hβ).trans ((Nat.le_mul_of_pos_left _ hH).trans h_step_23792)
    nlinarith [Nat.le_mul_of_pos_left t hH, Nat.zero_le (card H * (t + 2) * card J)]
  · refine (sum_le_sum fun i _ => aux_sym_4977 _).trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    nlinarith [Nat.zero_le (m * card J), Nat.zero_le (card H * (t + 2) * (card J + 1))]
  · dsimp only
    have k := aux_le_lem_10304 (M := aux_sym_5 (pos m · = v₀)) hC hX
    have aux_sym_5555 : C ^ 2 * (2 * (card H * aux_sym_5 (pos m · = v₀) ^ 2) + 2 * (card H * t ^ 2)) ≤
        C ^ 2 * (4000 * (∑ u, aux_sym_5 (a · = u) ^ 2 + ∑ u, aux_sym_5 (b · = u) ^ 2) +
          (2 * c₀ + 2 * (card H * t ^ 2))) :=
      Nat.mul_le_mul_left _ (by have := h3 v₀; omega)
    nlinarith [Nat.zero_le (card H * (t + 2)), Nat.zero_le m]
  · have hw := aux_sym_7360 (𝓦 := 𝓦) g h1 m
    rw [h0] at hw
    obtain ⟨f, hf, he⟩ := card_sum_eq_lem_4 (c := cc) hw inj hs cl h_step_55972
    refine ⟨f, hf.mono ?_ fun _ => le_rfl, he⟩
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul_left (card H) h_step_23792, Nat.zero_le (card H * t * card J)]

theorem aux_sym_10026 : AuxNs1576 := fun C => ⟨4000 + C ^ 2 * 4000, fun k a d β ld hk hβ hC => by
  obtain ⟨g, m, c₀, hb⟩ := aux_exists_lem_249 hk
  exact ⟨_, aux_lem_10495 hb hβ hC⟩⟩

end
end aux_sym_4249.AuxNs385.AuxNs429
