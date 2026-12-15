module
public import Proofs.WittSubspace.DivisorialModelsExistsPred56
import Proofs.CoreArithmetic.CompleteVarietiesCoreArithmeticEqPart2
import Proofs.AbelianHeights.AbelianHeightsNs390BoundsWittSubspaceMvpoly
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.DivisorialModels
open AbcStatement NumberField MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties
open Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390 (artin_galois_prop_lem_3028 polynomial_rings_eq_lem_4206 artin_galois_mem_lem_24)

namespace PolynomialRingsNs1128

theorem witt_subspace_eq_lem_3286 {F : Type} [Field F] [NumberField F] (w : Place F) {a c : ℕ} (h : a ≤ c)
    (hc : w.bound (factorial_2 c) = 1) : w.bound (factorial_2 a) = 1 := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0, Nat.factorial_ne_zero] at hm
  have he : factorial_2 c = factorial_2 a * ⟨m, hm0⟩ := PNat.eq hm
  have hl := (core_arithmetic_eq_lem_14218 F).2.1 w
  rw [he, (hl (factorial_2 a) ⟨m, hm0⟩).2.1] at hc
  have h1 := (hl (factorial_2 a) 1).1
  have h2 := (hl ⟨m, hm0⟩ 1).1
  exact le_antisymm (by nlinarith) h1

theorem tensor_liouville_eq_zero_lem_2 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) : z.val 1 = 1 := by
  rw [polynomial_rings_eq_lem_4206 z z.A.one_mem]
  exact map_one z.φ

theorem artin_galois_eq_zero_lem_6 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) : z.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 z z.A.zero_mem]
  exact map_zero z.φ

theorem polynomial_rings_not_of_val_lem_4 {K : Type} [Field K] (O : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (h1 : O.valuation x ≤ 1) (h2 : O.valuation x⁻¹ < 1) : False := by
  have h := (mul_le_of_le_one_left' h1 : O.valuation x * O.valuation x⁻¹ ≤ O.valuation x⁻¹)
  rw [← map_mul, mul_inv_cancel₀ hx, map_one] at h
  exact lt_irrefl _ (h.trans_lt h2)

end PolynomialRingsNs1128

open PolynomialRingsNs1128 in
theorem polynomial_rings_eq_lem_5792 : PolynomialRingsNs1128 := by
  classical
  intro G G' h_step_hyp_58680 hL hC h_step_hyp_50318 E g F _ _ z w hcard hz hw
  have hG := h_step_hyp_58680.1
  set g₀ := G g
  have h_le_hyp_3748 : g ≤ g₀ := hG.core_arithmetic_le_lem_262 1 g
  have h_le_hyp_8022 : g₀ ≤ G' g := h_step_hyp_58680.le (i := 1) le_rfl (by norm_num)
  have hτ : Fintype.card E.τ ≤ g₀ := hcard.trans h_le_hyp_3748
  obtain ⟨h_finite_hyp_88, hSc⟩ := hC E g₀ hτ
  let S : Set E.K := {f | AlgOfSize g₀ E.y f}
  have : Fintype S := h_finite_hyp_88.fintype
  have h_step_hyp_35856 : Fintype.card S ≤ G g₀ := by
    rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    exact hSc
  set g₁ := G^[2] g
  have h_le_hyp_11966 : G g₀ ≤ g₁ := le_rfl
  have h_le_hyp_11562 : g₀ ≤ g₁ := hG.core_arithmetic_le_lem_262 1 g₀
  have h_le_hyp_13604 : g₁ ≤ G' g := h_step_hyp_58680.le (i := 2) le_rfl (by norm_num)
  have h_step_hyp_39806 : G g₁ ≤ G' g := h_step_hyp_58680.le (i := 3) (Function.iterate_succ_apply' G 2 g).ge (by norm_num)
  let α := {f : S // w (z.val f) ≤ 1}
  let β := {f : S // w (z.val f) < 1}
  let a : α → E.K := fun f => f.1.1
  let b : β → E.K := fun f => f.1.1
  have hFa : E.ConvexMeasureNs1988 g₁ a :=
    ⟨hτ.trans h_le_hyp_11562, (Fintype.card_subtype_le _).trans (h_step_hyp_35856.trans h_le_hyp_11966), fun f => artin_galois_prop_lem_3028 h_le_hyp_11562 f.1.2⟩
  have h_step_hyp_11026 : E.ConvexMeasureNs1988 g₁ b :=
    ⟨hτ.trans h_le_hyp_11562, (Fintype.card_subtype_le _).trans (h_step_hyp_35856.trans h_le_hyp_11966), fun f => artin_galois_prop_lem_3028 h_le_hyp_11562 f.1.2⟩
  have hgen : IsWittSubspaceMemPred14 (G g₁) E.y z := fun f hf => hz f (artin_galois_prop_lem_3028 h_step_hyp_39806 hf)
  have hw₁ : Place.bound (.inr w) (factorial_2 g₁) = 1 := witt_subspace_eq_lem_3286 _ h_le_hyp_13604 hw
  have hw₂ : Place.bound (.inr w) (factorial_2 (G g₁)) = 1 := witt_subspace_eq_lem_3286 _ h_step_hyp_39806 hw
  obtain ⟨O, h_step_hyp_42518, h_step_hyp_55252⟩ : ∃ O : ValuationSubring E.K, SchemesCurvesSchemeNs O a ∧ ∀ j, O.valuation (b j) < 1 := by
    by_contra hno
    push_neg at hno
    obtain ⟨j, hj⟩ := h_step_hyp_50318 E g₁ α β a b hFa h_step_hyp_11026 hno F z (.inr w) hgen fun i => by
      rw [hw₁]
      exact i.2
    rw [hw₂, one_mul] at hj
    exact not_lt.mpr hj j.2
  refine ⟨O, h_step_hyp_42518.1, fun x hx => ?_⟩
  have hx₀ : AlgOfSize g₀ E.y x := artin_galois_prop_lem_3028 h_le_hyp_3748 hx
  have hxi : AlgOfSize g₀ E.y x⁻¹ := (hL.1 E g x x hx hx).2.2.2.1
  have hxA : x ∈ z.A := hz x (artin_galois_prop_lem_3028 h_le_hyp_8022 hx₀)
  have h_mem_hyp_786 : x⁻¹ ∈ z.A := hz _ (artin_galois_prop_lem_3028 h_le_hyp_8022 hxi)
  have hinv : x ≠ 0 → w (z.val x⁻¹) = (w (z.val x))⁻¹ := by
    intro h0
    have h1 : z.val x * z.val x⁻¹ = 1 := by rw [← artin_galois_mem_lem_24 z hxA h_mem_hyp_786, mul_inv_cancel₀ h0, tensor_liouville_eq_zero_lem_2]
    rw [eq_inv_of_mul_eq_one_right h1, map_inv₀]
  have h_step_hyp_8582 : w (z.val 0) = 0 := by rw [artin_galois_eq_zero_lem_6, map_zero]
  have artin_galois_subset_lem_58 : w (z.val x) ≤ 1 → x ∈ O := fun h => h_step_hyp_42518.2 ⟨⟨x, hx₀⟩, h⟩
  have h_step_hyp_6864 : w (z.val x) < 1 → O.valuation x < 1 := fun h => h_step_hyp_55252 ⟨⟨x, hx₀⟩, h⟩
  have h_step_hyp_2082 : w (z.val x⁻¹) ≤ 1 → x⁻¹ ∈ O := fun h => h_step_hyp_42518.2 ⟨⟨x⁻¹, hxi⟩, h⟩
  have h_exists_hyp_146 : w (z.val x⁻¹) < 1 → O.valuation x⁻¹ < 1 := fun h => h_step_hyp_55252 ⟨⟨x⁻¹, hxi⟩, h⟩
  refine ⟨⟨fun h_eq_hyp_5250 => ?_, artin_galois_subset_lem_58⟩, ⟨fun core_arithmetic_eq_lem_15176 => ?_, h_step_hyp_6864⟩⟩
  · by_contra hgt
    push_neg at hgt
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [h_step_hyp_8582] at hgt
      exact absurd hgt (by norm_num)
    have hlt : w (z.val x⁻¹) < 1 := by
      rw [hinv h0]
      exact inv_lt_one_of_one_lt₀ hgt
    exact polynomial_rings_not_of_val_lem_4 O h0 ((O.valuation_le_one_iff x).mpr h_eq_hyp_5250) (h_exists_hyp_146 hlt)
  · by_contra IsSumExistsPred28
    push_neg at IsSumExistsPred28
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [h_step_hyp_8582] at IsSumExistsPred28
      exact absurd IsSumExistsPred28 (by norm_num)
    have hle : w (z.val x⁻¹) ≤ 1 := by
      rw [hinv h0]
      exact inv_le_one_of_one_le₀ IsSumExistsPred28
    exact polynomial_rings_not_of_val_lem_4 O (inv_ne_zero h0) ((O.valuation_le_one_iff _).mpr (h_step_hyp_2082 hle)) (by rwa [inv_inv])

end Arithmetic2.DivisorialModels
