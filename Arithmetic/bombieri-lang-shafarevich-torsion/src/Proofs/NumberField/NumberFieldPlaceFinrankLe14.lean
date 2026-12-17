import Proofs.NumberField.NumberFieldPlaceMvpoly46
import Proofs.NumberField.NumberFieldPlaceMatrixLe6

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Module aux_sym_5167.AuxNs1036.AuxNs6737.AuxNs2209
open aux_sym_4157 (ht)

private theorem le_of_number_field_place_lem_13 {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    {K D W : ℕ} {x : ι → F} {J : ℝ} {u : Bool → F} {aux_sym_6518 : InfinitePlace F → AuxNs38 ι}
    {κ₁ : FinitePlace F → AuxNs38 ι} {S : Finset (FinitePlace F)} (hx : ∀ l, x l ≠ 0)
    (hK : placeFinrankLogDef_5 K D W x J u aux_sym_6518 κ₁ S) (v : InfinitePlace F) (l : ι) :
    (0 ≤ (aux_sym_6518 v).e l → v (x l) ≤ 1) ∧ ((aux_sym_6518 v).e l < 0 → 1 ≤ v (x l)) := by
  obtain ⟨-, -, -, hu, hb⟩ := hK.2.1 v
  have h₂ := (hb l).2
  exact aux_le_lem_6690 v.1 (hx l) (hK.1 true).1 hu (δ := 1) le_rfl (hb l).1
    (by rw [Nat.cast_one]; exact h₂)

private theorem le_of_number_field_place_lem_10 {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    {K D W : ℕ} {x : ι → F} {J : ℝ} {u : Bool → F} {aux_sym_6518 : InfinitePlace F → AuxNs38 ι}
    {κ₁ : FinitePlace F → AuxNs38 ι} {S : Finset (FinitePlace F)} (hx : ∀ l, x l ≠ 0)
    (hK : placeFinrankLogDef_5 K D W x J u aux_sym_6518 κ₁ S) (w : FinitePlace F) (l : ι) :
    (0 ≤ (κ₁ w).e l → w (x l) ≤ 1) ∧ ((κ₁ w).e l < 0 → 1 ≤ w (x l)) := by
  obtain ⟨-, -, -, hu, hb, -⟩ := hK.2.2.1 w
  have h₂ := (hb l).2
  by_cases h2 : (κ₁ w).kind = 2
  · simp only [h2, ↓reduceIte] at h₂
    exact aux_le_lem_6690 w.1 (hx l) (hK.1 false).1 hu (δ := 1) le_rfl (hb l).1
      (by rw [Nat.cast_one]; exact h₂)
  · simp only [h2, ↓reduceIte, add_zero] at h₂
    exact aux_le_lem_6690 w.1 (hx l) (hK.1 false).1 hu (δ := 0) zero_le_one (hb l).1
      (by rw [Nat.cast_zero, add_zero]; exact h₂)

private theorem finrank_eq_of_number_field_lem_5 {F : Type} [Field F] [NumberField F] (y : F) :
    Height.logHeight₁ y = finrank ℚ F * ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [ht]
  field_simp

theorem aux_lem_14717 : numberFieldPlaceFinrankDef_2 := by
  intro F ι φ _ _ _ _ K D W x J u aux_sym_6518 κ₁ S sh a b l₁ e t hx hK ha hb
  have key := eq_of_place_lem_60 (hx l₁) (fun f => 0 ≤ (sh f).e l₁) e t a b
    (fun v => by simpa [ha v, not_le] using le_of_number_field_place_lem_13 hx hK v l₁)
    (fun w => by simpa [hb w, not_le] using le_of_number_field_place_lem_10 hx hK w l₁)
  rw [key, finrank_eq_of_number_field_lem_5]
  exact le_of_eq (by ring)

end aux_sym_5167.AuxNs1036
