module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs214CombinatoricsGraphNs734
public import Foundations.TensorSpectrum.CoreArithmeticNs3962SumLe
import Proofs.CoreArithmetic.CoreArithmeticNs848AbsLe366
import Proofs.CoreArithmetic.CoreArithmeticNs848CoreArithmeticEq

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

private def SumStruct162 {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (g : G → H) (m c₀ : ℕ) : Prop :=
  ∀ (E : Type) [Fintype E] (loc : E → H), ∃ (pos : ℕ → E → H) (mv : ℕ → E → Option G),
    pos 0 = loc ∧ (∀ i e, pos (i + 1) e = pos i e + (mv i e).elim 0 g) ∧
    card G * ∑ u, ∑ o, (∑ i : Fin m, absDef fun e => pos i e = u ∧ mv i e = some o) ^ 2 ≤
      2 * (1000 * ∑ u, absDef (loc · = u) ^ 2 + c₀) ∧
    ∀ v, card H * absDef (pos m · = v) ^ 2 ≤ 1000 * ∑ u, absDef (loc · = u) ^ 2 + c₀

private lemma core_arithmetic_exists_lem_638 {k a : ℕ} (hk : k ≤ a * a) :
    ∃ (g : Fin (2 * 4 ^ a) → BitHypercube k) (m c₀ : ℕ), SumStruct162 g m c₀ := by
  obtain ⟨g, m, c₀, h⟩ := @CoreArithmeticNs3962.core_arithmetic_eq_lem_42 ⟨ZMod 2⟩ a k hk
  refine ⟨g, m, c₀, fun E _ loc => ?_⟩
  obtain ⟨pos, mv, start, step, load, top⟩ := h E loc
  simp only [← card_le_lem_1030] at load top
  refine ⟨pos, mv, start, step, ?_, fun v => ?_⟩
  · rw [Fintype.card_fin, mul_assoc]
    exact Nat.mul_le_mul_left 2 load
  · simpa using top v

private lemma core_arithmetic_eq_lem_8122 {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] {g : G → H} {m c₀ : ℕ}
    (hb : SumStruct162 g m c₀) {C d β ld : ℕ} (hβ : 0 < β) (hC : ld * d ≤ C * β) :
    ConvexMeasureGenNs (fun o => Equiv.addRight (g o)) d β ld (4000 + C ^ 2 * 4000) := by
  obtain ⟨h, hh⟩ : ∃ h, h = card H := ⟨_, rfl⟩
  have h0 : 0 < h := hh ▸ Fintype.card_pos
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * (h * h) + h * β := ⟨_, rfl⟩
  refine ⟨(8 * m + 9) + h * (t + 2) + (2 * c₀ + C ^ 2 * (2 * c₀ + 2 * (h * t ^ 2))), fun J _ a b => ?_⟩
  obtain ⟨pos, mv, start, step, load, top⟩ := hb (J × Bool) fun e => cond e.2 a b e.1
  obtain ⟨c, hc⟩ := core_arithmetic_le_lem_5102 (pos m)
  obtain ⟨v, -, core_arithmetic_eq_lem_15176⟩ := exists_max_image univ (fun v => absDef (pos m · = v)) univ_nonempty
  obtain ⟨r, r₁, r₂⟩ := sum_le_lem_120 (absDef (pos m · = v) + 2 * (h * h)) h0 hβ
  rw [add_assoc, ← ht] at r₂
  rw [← hh] at hc top
  obtain ⟨s, inj, hs⟩ := core_arithmetic_le_lem_12 (p := pos m) (c := fun e => c e.1) (r := r) (β := β) fun u w =>
    Nat.le_of_mul_le_mul_left ((hc u w).trans ((Nat.add_le_add_right (core_arithmetic_eq_lem_15176 u (mem_univ _)) _).trans r₁)) h0
  have coreArithmeticDef_324 : ∀ p : J × Bool → Prop, absDef p ≤ 2 * card J := fun p => (card_le_univ _).trans (by simp [mul_comm])
  have cells : h * (h * (r * β)) ≤ h * (t + 2) * (card J + 1) := by
    have := coreArithmeticDef_324 (pos m · = v)
    rw [mul_assoc h (t + 2)]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  refine ⟨r, fun p => ∑ i : Fin m, absDef fun e => pos i e = p.1 ∧ mv i e = some p.2, ?_, fun p => ?_, ?_,
    fun 𝓦 Λ cl h_mem_hyp_4370 => ?_⟩
  ·
    have : r ≤ h * (h * (r * β)) := (Nat.le_mul_of_pos_right r hβ).trans
      ((Nat.le_mul_of_pos_left _ h0).trans (Nat.le_mul_of_pos_left _ h0))
    simp only [add_mul _ _ (card J + 1)]
    omega
  ·
    have : ∑ i : Fin m, absDef (fun e => pos i e = p.1 ∧ mv i e = some p.2) ≤ (8 * m + 9) * (card J + 1) := by
      refine (sum_le_card_nsmul _ _ _ fun _ _ => coreArithmeticDef_324 _).trans ?_
      rw [card_univ, Fintype.card_fin, smul_eq_mul]
      nlinarith
    simp only [add_mul _ _ (card J + 1)] at this ⊢
    omega
  ·
    have sumDef_256 := core_arithmetic_le_lem_6576 hC r₂
    have hQ := sum_le_lem_274 a b
    have core_arithmetic_eq_lem_15176 := top v
    rw [← hh]
    generalize ∑ u, absDef (a · = u) ^ 2 + ∑ u, absDef (b · = u) ^ 2 = Z at *
    have := Nat.mul_le_mul_left (C ^ 2) (by omega : 2 * (h * absDef (pos m · = v) ^ 2) + 2 * (h * t ^ 2) ≤
      4000 * Z + (2 * c₀ + 2 * (h * t ^ 2)))
    rw [mul_add _ (4000 * Z)] at this
    rw [add_mul, mul_assoc (C ^ 2)]
    dsimp only
    omega
  ·
    obtain ⟨f, hf, value⟩ := core_arithmetic_prop_of_inj_sum_lem (start ▸ sum_eq_lem_1714 (𝓦 := 𝓦) g step m) inj hs cl h_mem_hyp_4370
    refine ⟨f, hf.mono ?_ fun _ => le_rfl, value⟩
    have : (4 * m + 3) * (card J * 2) + 3 * card J ≤ (8 * m + 9) * (card J + 1) := by nlinarith
    simp only [← hh, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, add_mul _ _ (card J + 1)] at this ⊢
    omega

theorem core_arithmetic_eq_lem_23394 : CoreArithmeticNs848 := by
  refine fun C => ⟨4000 + C ^ 2 * 4000, fun k a d β ld hk hβ hC => ?_⟩
  obtain ⟨g, m, c₀, hb⟩ := core_arithmetic_exists_lem_638 hk
  exact ⟨_, core_arithmetic_eq_lem_8122 hb hβ hC⟩

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
