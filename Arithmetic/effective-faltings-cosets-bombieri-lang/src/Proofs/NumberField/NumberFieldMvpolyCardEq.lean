module
public import Proofs.NumberField.NumberFieldPlaceMvpoly87
import Proofs.General.AuxLemmas60
import Proofs.NumberField.NumberFieldMvpolyLog6
import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6159
open aux_sym_4157 NumberField MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416
open aux_sym_5167.AuxNs890.aux_sym_7242 (aux_sym_10705 aux_sym_6400 aux_lem_585)

namespace AuxNs3362

theorem eq_of_number_field_lem_62 {F : Type} [Field F] [NumberField F] (w : aux_sym_9762 F) {a c : ℕ} (h : a ≤ c)
    (hc : w.bound (aux_decl_18 c) = 1) : w.bound (aux_decl_18 a) = 1 := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0, Nat.factorial_ne_zero] at hm
  have he : aux_decl_18 c = aux_decl_18 a * ⟨m, hm0⟩ := PNat.eq hm
  have hl := (aux_lem_18416 F).2.1 w
  rw [he, (hl (aux_decl_18 a) ⟨m, hm0⟩).2.1] at hc
  have h1 := (hl (aux_decl_18 a) 1).1
  have h2 := (hl ⟨m, hm0⟩ 1).1
  exact le_antisymm (by nlinarith) h1

theorem aux_lem_319 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) : z.val 1 = 1 := by
  rw [aux_sym_6400 z z.A.one_mem]
  exact map_one z.φ

theorem aux_sym_290 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) : z.val 0 = 0 := by
  rw [aux_sym_6400 z z.A.zero_mem]
  exact map_zero z.φ

theorem aux_lem_14323 {K : Type} [Field K] (O : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (h1 : O.valuation x ≤ 1) (h2 : O.valuation x⁻¹ < 1) : False := by
  have h := (mul_le_of_le_one_left' h1 : O.valuation x * O.valuation x⁻¹ ≤ O.valuation x⁻¹)
  rw [← map_mul, mul_inv_cancel₀ hx, map_one] at h
  exact lt_irrefl _ (h.trans_lt h2)

end AuxNs3362

open AuxNs3362 in
theorem aux_lem_25825 : AuxNs3362 := by
  classical
  intro G G' h_step_51950 hL hC h_step_44540 E g F _ _ z w hcard hz hw
  have hG := h_step_51950.1
  set g₀ := G g
  have h_step_13593 : g ≤ g₀ := hG.aux_sym_582 1 g
  have h_step_28778 : g₀ ≤ G' g := h_step_51950.le (i := 1) le_rfl (by norm_num)
  have hτ : Fintype.card E.τ ≤ g₀ := hcard.trans h_step_13593
  obtain ⟨h_step_24276, hSc⟩ := hC E g₀ hτ
  let S : Set E.K := {f | aux_sym_9536 g₀ E.y f}
  have : Fintype S := h_step_24276.fintype
  have h_step_31628 : Fintype.card S ≤ G g₀ := by
    rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    exact hSc
  set g₁ := G^[2] g
  have h_step_42954 : G g₀ ≤ g₁ := le_rfl
  have h_step_41592 : g₀ ≤ g₁ := hG.aux_sym_582 1 g₀
  have h_step_49235 : g₁ ≤ G' g := h_step_51950.le (i := 2) le_rfl (by norm_num)
  have h_step_35149 : G g₁ ≤ G' g := h_step_51950.le (i := 3) (Function.iterate_succ_apply' G 2 g).ge (by norm_num)
  let α := {f : S // w (z.val f) ≤ 1}
  let β := {f : S // w (z.val f) < 1}
  let a : α → E.K := fun f => f.1.1
  let b : β → E.K := fun f => f.1.1
  have hFa : E.AuxStruct302 g₁ a :=
    ⟨hτ.trans h_step_41592, (Fintype.card_subtype_le _).trans (h_step_31628.trans h_step_42954), fun f => aux_sym_10705 h_step_41592 f.1.2⟩
  have h_step_9688 : E.AuxStruct302 g₁ b :=
    ⟨hτ.trans h_step_41592, (Fintype.card_subtype_le _).trans (h_step_31628.trans h_step_42954), fun f => aux_sym_10705 h_step_41592 f.1.2⟩
  have hgen : auxDef_12161 (G g₁) E.y z := fun f hf => hz f (aux_sym_10705 h_step_35149 hf)
  have hw₁ : aux_sym_9762.bound (.inr w) (aux_decl_18 g₁) = 1 := eq_of_number_field_lem_62 _ h_step_49235 hw
  have hw₂ : aux_sym_9762.bound (.inr w) (aux_decl_18 (G g₁)) = 1 := eq_of_number_field_lem_62 _ h_step_35149 hw
  obtain ⟨O, h_step_37536, h_step_48929⟩ : ∃ O : ValuationSubring E.K, AuxNs711 O a ∧ ∀ j, O.valuation (b j) < 1 := by
    by_contra hno
    push_neg at hno
    obtain ⟨j, hj⟩ := h_step_44540 E g₁ α β a b hFa h_step_9688 hno F z (.inr w) hgen fun i => by
      rw [hw₁]
      exact i.2
    rw [hw₂, one_mul] at hj
    exact not_lt.mpr hj j.2
  refine ⟨O, h_step_37536.1, fun x hx => ?_⟩
  have hx₀ : aux_sym_9536 g₀ E.y x := aux_sym_10705 h_step_13593 hx
  have hxi : aux_sym_9536 g₀ E.y x⁻¹ := (hL.1 E g x x hx hx).2.2.2.1
  have hxA : x ∈ z.A := hz x (aux_sym_10705 h_step_28778 hx₀)
  have h_step_9631 : x⁻¹ ∈ z.A := hz _ (aux_sym_10705 h_step_28778 hxi)
  have hinv : x ≠ 0 → w (z.val x⁻¹) = (w (z.val x))⁻¹ := by
    intro h0
    have h1 : z.val x * z.val x⁻¹ = 1 := by rw [← aux_lem_585 z hxA h_step_9631, mul_inv_cancel₀ h0, aux_lem_319]
    rw [eq_inv_of_mul_eq_one_right h1, map_inv₀]
  have h_step_7558 : w (z.val 0) = 0 := by rw [aux_sym_290, map_zero]
  have aux_sym_9163 : w (z.val x) ≤ 1 → x ∈ O := fun h => h_step_37536.2 ⟨⟨x, hx₀⟩, h⟩
  have h_step_6001 : w (z.val x) < 1 → O.valuation x < 1 := fun h => h_step_48929 ⟨⟨x, hx₀⟩, h⟩
  have h_step_1801 : w (z.val x⁻¹) ≤ 1 → x⁻¹ ∈ O := fun h => h_step_37536.2 ⟨⟨x⁻¹, hxi⟩, h⟩
  have h_step_16281 : w (z.val x⁻¹) < 1 → O.valuation x⁻¹ < 1 := fun h => h_step_48929 ⟨⟨x⁻¹, hxi⟩, h⟩
  refine ⟨⟨fun h_step_30374 => ?_, aux_sym_9163⟩, ⟨fun aux_sym_6589 => ?_, h_step_6001⟩⟩
  · by_contra hgt
    push_neg at hgt
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [h_step_7558] at hgt
      exact absurd hgt (by norm_num)
    have hlt : w (z.val x⁻¹) < 1 := by
      rw [hinv h0]
      exact inv_lt_one_of_one_lt₀ hgt
    exact aux_lem_14323 O h0 ((O.valuation_le_one_iff x).mpr h_step_30374) (h_step_16281 hlt)
  · by_contra aux_sym_1561
    push_neg at aux_sym_1561
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [h_step_7558] at aux_sym_1561
      exact absurd aux_sym_1561 (by norm_num)
    have hle : w (z.val x⁻¹) ≤ 1 := by
      rw [hinv h0]
      exact inv_le_one_of_one_le₀ aux_sym_1561
    exact aux_lem_14323 O (inv_ne_zero h0) ((O.valuation_le_one_iff _).mpr (h_step_1801 hle)) (by rwa [inv_inv])

end aux_sym_5167.aux_sym_6159
