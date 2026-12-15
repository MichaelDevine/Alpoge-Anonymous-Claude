import Proofs.WittSubspace.FixedDegreeMatrixStruct24
import Proofs.WittSubspace.WittSubspaceNs360SignWittSubspaceLe

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Module Arithmetic2.FixedDegree.WittSubspaceSignNs.WittSubspaceNs360
open AbcStatement (ht)

private theorem witt_subspace_le_of_inf_place_fin_place_lem_10 {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    {K D W : ℕ} {x : ι → F} {J : ℝ} {u : Bool → F} {inf_place_fld_8 : InfinitePlace F → WittSubspaceNs8 ι}
    {κ₁ : FinitePlace F → WittSubspaceNs8 ι} {S : Finset (FinitePlace F)} (hx : ∀ l, x l ≠ 0)
    (hK : IsInfPlaceFinPlacePropPred K D W x J u inf_place_fld_8 κ₁ S) (v : InfinitePlace F) (l : ι) :
    (0 ≤ (inf_place_fld_8 v).e l → v (x l) ≤ 1) ∧ ((inf_place_fld_8 v).e l < 0 → 1 ≤ v (x l)) := by
  obtain ⟨-, -, -, hu, hb⟩ := hK.2.1 v
  have h₂ := (hb l).2
  exact witt_subspace_le_lem_854 v.1 (hx l) (hK.1 true).1 hu (δ := 1) le_rfl (hb l).1
    (by rw [Nat.cast_one]; exact h₂)

private theorem witt_subspace_le_of_inf_place_fin_place_lem {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    {K D W : ℕ} {x : ι → F} {J : ℝ} {u : Bool → F} {inf_place_fld_8 : InfinitePlace F → WittSubspaceNs8 ι}
    {κ₁ : FinitePlace F → WittSubspaceNs8 ι} {S : Finset (FinitePlace F)} (hx : ∀ l, x l ≠ 0)
    (hK : IsInfPlaceFinPlacePropPred K D W x J u inf_place_fld_8 κ₁ S) (w : FinitePlace F) (l : ι) :
    (0 ≤ (κ₁ w).e l → w (x l) ≤ 1) ∧ ((κ₁ w).e l < 0 → 1 ≤ w (x l)) := by
  obtain ⟨-, -, -, hu, hb, -⟩ := hK.2.2.1 w
  have h₂ := (hb l).2
  by_cases h2 : (κ₁ w).kind = 2
  · simp only [h2, ↓reduceIte] at h₂
    exact witt_subspace_le_lem_854 w.1 (hx l) (hK.1 false).1 hu (δ := 1) le_rfl (hb l).1
      (by rw [Nat.cast_one]; exact h₂)
  · simp only [h2, ↓reduceIte, add_zero] at h₂
    exact witt_subspace_le_lem_854 w.1 (hx l) (hK.1 false).1 hu (δ := 0) zero_le_one (hb l).1
      (by rw [Nat.cast_zero, add_zero]; exact h₂)

private theorem log_height_finrank_eq_lem_28 {F : Type} [Field F] [NumberField F] (y : F) :
    Height.logHeight₁ y = finrank ℚ F * ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [ht]
  field_simp

theorem witt_subspace_eq_lem_1566 : InfPlaceFinPlaceFinrankStruct := by
  intro F ι φ _ _ _ _ K D W x J u inf_place_fld_8 κ₁ S sh a b l₁ e t hx hK ha hb
  have key := log_height_eq_of_inf_place_fin_place_lem (hx l₁) (fun f => 0 ≤ (sh f).e l₁) e t a b
    (fun v => by simpa [ha v, not_le] using witt_subspace_le_of_inf_place_fin_place_lem_10 hx hK v l₁)
    (fun w => by simpa [hb w, not_le] using witt_subspace_le_of_inf_place_fin_place_lem hx hK w l₁)
  rw [key, log_height_finrank_eq_lem_28]
  exact le_of_eq (by ring)

end Arithmetic2.FixedDegree
