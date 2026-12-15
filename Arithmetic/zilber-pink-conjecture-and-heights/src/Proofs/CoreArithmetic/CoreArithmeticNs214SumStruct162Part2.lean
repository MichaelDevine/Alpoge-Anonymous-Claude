module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs214CombinatoricsGraphNs734
public import Foundations.TensorSpectrum.CoreArithmeticNs3962SumLePart2
import Proofs.CoreArithmetic.CoreArithmeticNs848AbsLe366Part2
import Proofs.CoreArithmetic.CoreArithmeticNs848CoreArithmeticEqPart2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open CoreArithmeticNs848

private def SumStruct162 {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (g : G → H)
    (m c₀ : ℕ) : Prop :=
  ∀ (E : Type) [Fintype E] (loc : E → H), ∃ (pos : ℕ → E → H) (mv : ℕ → E → Option G),
    pos 0 = loc ∧ (∀ i e, pos (i + 1) e = pos i e + (mv i e).elim 0 g) ∧
    card G * ∑ u, ∑ o, (∑ i : Fin m, absDef fun e => pos i e = u ∧ mv i e = some o) ^ 2 ≤
      2 * (1000 * ∑ u, absDef (loc · = u) ^ 2 + c₀) ∧
    ∀ v, card H * absDef (pos m · = v) ^ 2 ≤ 1000 * ∑ u, absDef (loc · = u) ^ 2 + c₀

private lemma core_arithmetic_exists_lem_638 {k a : ℕ} (hk : k ≤ a * a) :
    ∃ (g : Fin (2 * 4 ^ a) → BitHypercube k) (m c₀ : ℕ), SumStruct162 g m c₀ := by
  obtain ⟨g, m, C, hC⟩ := @CoreArithmeticNs3962.core_arithmetic_eq_lem_42 ⟨ZMod 2⟩ a k hk
  refine ⟨g, m, C, fun E _ loc => ?_⟩
  obtain ⟨pos, mv, h0, h1, h2, h3⟩ := hC E loc
  refine ⟨pos, mv, h0, h1, ?_, fun v => ?_⟩
  · rw [Fintype.card_fin, mul_assoc]
    exact Nat.mul_le_mul_left 2 (by simpa only [card_le_lem_1030] using h2)
  · simpa [card_le_lem_1030] using h3 v

private lemma core_arithmetic_eq_lem_8122 {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    {g : G → H} {m c₀ : ℕ} (hb : SumStruct162 g m c₀) {C d β ld : ℕ} (hβ : 0 < β)
    (hC : ld * d ≤ C * β) :
    ConvexMeasureGenNs (fun o => Equiv.addRight (g o)) d β ld (4000 + C ^ 2 * 4000) := by
  have hH : 0 < card H := Fintype.card_pos
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * (card H * card H) + card H * β := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 8 * m + 9 + card H * (t + 2) + 2 * c₀ +
    C ^ 2 * (2 * c₀ + 2 * (card H * t ^ 2)) := ⟨_, rfl⟩
  refine ⟨c, fun J _ a b => ?_⟩
  have h_step_hyp_17692 : (8 * m + 9) * (card J + 1) + card H * (t + 2) * (card J + 1) ≤
      c * (card J + 1) := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have core_arithmetic_le_lem_2992 : ∀ p : J × Bool → Prop, absDef p ≤ card J * 2 := fun p => by
    unfold absDef; exact (card_filter_le _ _).trans_eq (by simp)
  obtain ⟨pos, mv, h0, h1, h2, h3⟩ := hb (J × Bool) fun e => cond e.2 a b e.1
  beta_reduce at h2 h3
  obtain ⟨cc, hcc⟩ := core_arithmetic_le_lem_5102 (pos m)
  obtain ⟨v₀, -, hv₀⟩ := exists_max_image univ (fun u => absDef (pos m · = u)) univ_nonempty
  obtain ⟨r, hr1, norm_le_lem_480⟩ := sum_le_lem_120 (absDef (pos m · = v₀) + 2 * (card H * card H)) hH hβ
  obtain ⟨s, inj, hs⟩ := core_arithmetic_le_lem_12 (r := r) (p := pos m) (c := fun e => cc e.1) fun u w =>
    Nat.le_of_mul_le_mul_left
      (((hcc u w).trans (by have := hv₀ u (mem_univ _); omega)).trans hr1) hH
  have hX : card H * (r * β) ≤ absDef (pos m · = v₀) + t := by omega
  have h_le_hyp_6646 : card H * (r * β) ≤ card J * 2 + t := hX.trans (by have := core_arithmetic_le_lem_2992 (pos m · = v₀); omega)
  have hS := sum_le_lem_274 a b
  refine ⟨r, fun p => ∑ i : Fin m, absDef fun e => pos i e = p.1 ∧ mv i e = some p.2, ?_, fun p => ?_,
    ?_, fun 𝓦 Λ cl h_mem_hyp_4370 => ?_⟩
  · have := (Nat.le_mul_of_pos_right r hβ).trans ((Nat.le_mul_of_pos_left _ hH).trans h_le_hyp_6646)
    nlinarith [Nat.le_mul_of_pos_left t hH, Nat.zero_le (card H * (t + 2) * card J)]
  · refine (sum_le_sum fun i _ => core_arithmetic_le_lem_2992 _).trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    nlinarith [Nat.zero_le (m * card J), Nat.zero_le (card H * (t + 2) * (card J + 1))]
  · dsimp only
    have k := core_arithmetic_le_lem_6576 (M := absDef (pos m · = v₀)) hC hX
    have linear_recurrence_eq_lem_500 : C ^ 2 * (2 * (card H * absDef (pos m · = v₀) ^ 2) + 2 * (card H * t ^ 2)) ≤
        C ^ 2 * (4000 * (∑ u, absDef (a · = u) ^ 2 + ∑ u, absDef (b · = u) ^ 2) +
          (2 * c₀ + 2 * (card H * t ^ 2))) :=
      Nat.mul_le_mul_left _ (by have := h3 v₀; omega)
    nlinarith [Nat.zero_le (card H * (t + 2)), Nat.zero_le m]
  · have hw := sum_eq_lem_1714 (𝓦 := 𝓦) g h1 m
    rw [h0] at hw
    obtain ⟨f, hf, he⟩ := core_arithmetic_prop_of_inj_sum_lem (c := cc) hw inj hs cl h_mem_hyp_4370
    refine ⟨f, hf.mono ?_ fun _ => le_rfl, he⟩
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul_left (card H) h_le_hyp_6646, Nat.zero_le (card H * t * card J)]

theorem core_arithmetic_eq_lem_23394 : CoreArithmeticNs848 := fun C => ⟨4000 + C ^ 2 * 4000, fun k a d β ld hk hβ hC => by
  obtain ⟨g, m, c₀, hb⟩ := core_arithmetic_exists_lem_638 hk
  exact ⟨_, core_arithmetic_eq_lem_8122 hb hβ hC⟩⟩

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
