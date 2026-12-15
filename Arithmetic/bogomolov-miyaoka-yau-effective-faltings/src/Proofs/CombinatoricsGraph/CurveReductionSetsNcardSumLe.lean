module
public import Proofs.CoreArithmetic.CurveReductionLevelCoreArithmeticExists
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs3424

@[expose] public section

noncomputable section

open Arithmetic2.V.EffectiveForm Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

section Sets
variable {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b : ℕ} {α β : Type*} {Z W : Set α}

private theorem ncard_sum_le_lem_12 (s : Finset β) (U : β → Set α) :
    (⋃ l ∈ s, U l).encard ≤ ∑ l ∈ s, (U l).encard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.encard_union_le _ _).trans (add_le_add le_rfl ih)

include hG

theorem _root_.Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170.ncard_le_lem_58 {j : ℕ} (IsConvexMeasureExistsPred82 : Z.encard ≤ (G^[i] b : ℕ)) (hij : i ≤ j) :
    Z.encard ≤ (G^[j] b : ℕ) :=
  IsConvexMeasureExistsPred82.trans (by exact_mod_cast hG.core_arithmetic_le_lem_2330 hij le_rfl)

theorem _root_.Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170.ncard_le_lem_2 (IsConvexMeasureExistsPred82 : Z.encard ≤ (G^[i] b : ℕ)) (hW : W.encard ≤ (G^[i] b : ℕ)) :
    (Z ∪ W).encard ≤ (G^[i + 1] b : ℕ) := by
  calc (Z ∪ W).encard ≤ Z.encard + W.encard := Set.encard_union_le Z W
    _ ≤ ((G^[i] b + G^[i] b : ℕ) : ℕ∞) := by push_cast; exact add_le_add IsConvexMeasureExistsPred82 hW
    _ ≤ (G^[i + 1] b : ℕ) := by exact_mod_cast hG.log_le_lem_14 le_rfl le_rfl

theorem _root_.Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170.ncard_le_lem (a : α) (IsConvexMeasureExistsPred82 : Z.encard ≤ (G^[i] b : ℕ)) :
    (insert a Z).encard ≤ (G^[i + 1] b : ℕ) := by
  calc (insert a Z).encard ≤ Z.encard + 1 := Set.encard_insert_le Z a
    _ ≤ ((G^[i] b + 1 : ℕ) : ℕ∞) := by push_cast; exact add_le_add IsConvexMeasureExistsPred82 le_rfl
    _ ≤ (G^[i + 1] b : ℕ) := by exact_mod_cast hG.combinatorics_graph_le_lem_26 le_rfl

theorem _root_.Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170.card_ncard_le_lem_6 (a : α) : ({a} : Set α).encard ≤ (G^[i + 1] b : ℕ) := by
  rw [Set.encard_singleton]
  exact_mod_cast hG.matrix_linear_le_lem_14

theorem _root_.Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170.ncard_le_of_card_lem_2 [Finite β] (hβ : Nat.card β ≤ G^[i] b) (u : β → α)
    (T : Set β) :
    (u '' T).encard ≤ (G^[i] b : ℕ) := by
  calc (u '' T).encard ≤ T.encard := Set.encard_image_le u T
    _ ≤ ENat.card β := Set.encard_le_card
    _ = (Nat.card β : ℕ∞) := ENat.card_eq_coe_natCard β
    _ ≤ (G^[i] b : ℕ) := by exact_mod_cast hG.up hβ le_rfl

theorem _root_.Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170.ncard_le_lem_76 [Finite β] (hβ : Nat.card β ≤ G^[i] b) (u : β → α) :
    (Set.range u).encard ≤ (G^[i] b : ℕ) := by
  rw [← Set.image_univ]
  exact hG.ncard_le_of_card_lem_2 hβ u Set.univ

theorem _root_.Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170.ncard_le_of_card_lem_10 [Finite β] (hβ : Nat.card β ≤ G^[i] b) {U : β → Set α}
    (hU : ∀ l, (U l).encard ≤ (G^[i] b : ℕ)) : (⋃ l, U l).encard ≤ (G^[i + 1] b : ℕ) := by
  have := Fintype.ofFinite β
  have hsub : (⋃ l, U l) ⊆ ⋃ l ∈ (Finset.univ : Finset β), U l := by simp
  calc (⋃ l, U l).encard ≤ ∑ l ∈ (Finset.univ : Finset β), (U l).encard :=
        (Set.encard_le_encard hsub).trans (ncard_sum_le_lem_12 _ U)
    _ ≤ (Finset.univ : Finset β).card • ((G^[i] b : ℕ) : ℕ∞) :=
        Finset.sum_le_card_nsmul _ _ _ fun l _ => hU l
    _ = ((Nat.card β * G^[i] b : ℕ) : ℕ∞) := by
        rw [Finset.card_univ, Fintype.card_eq_nat_card, nsmul_eq_mul]; push_cast; rfl
    _ ≤ (G^[i + 1] b : ℕ) := by exact_mod_cast hG.tensor_liouville_le_lem_8 hβ le_rfl

theorem _root_.Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170.ncard_le_of_card_lem [Finite β] (hβ : Nat.card β ≤ G^[i] b) (T : Set β)
    {U : β → Set α}
    (hU : ∀ l, (U l).encard ≤ (G^[i] b : ℕ)) : (⋃ l ∈ T, U l).encard ≤ (G^[i + 1] b : ℕ) :=
  (Set.encard_le_encard (Set.iUnion₂_subset fun l _ => Set.subset_iUnion U l)).trans (hG.ncard_le_of_card_lem_10 hβ hU)

end Sets

variable {R : Type} [CommRing R] (ν : IsSubadditiveTensorNorm R) {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b : ℕ}
include hG

theorem IsSubadditiveTensorNorm.ncard_le_lem_112 {q : R[X]} (hq : ν.witt_subspace_eq_of_mvpoly_poly_lem.size q ≤ G^[i] b) :
    (mvpolyPolyDef_422 q).encard ≤ (G^[i + 2] b : ℕ) := by
  have hd : q.natDegree + 1 ≤ G^[i + 1] b := hG.combinatorics_graph_le_lem_26 (ν.nat_deg_abs_le_lem_2 hG hq)
  have hsub : mvpolyPolyDef_422 q ⊆ insert 0 (Set.range fun j : Fin (q.natDegree + 1) => q.coeff j) := by
    rintro _ ⟨k, rfl⟩
    by_cases hk : k ≤ q.natDegree
    · exact Set.mem_insert_of_mem _ ⟨⟨k, by omega⟩, rfl⟩
    · exact Set.mem_insert_iff.2 (Or.inl (coeff_eq_zero_of_natDegree_lt (not_le.1 hk)))
  exact (Set.encard_le_encard hsub).trans
    (hG.ncard_le_lem 0 (hG.ncard_le_lem_76 (hG.card_le_lem_784 hd) _))

theorem IsSubadditiveTensorNorm.ncard_le_lem_10 {q : R[X][Y]} (hq : ν.CombinatoricsGraphNs350.size q ≤ G^[i] b) :
    (coeffDef_48 q).encard ≤ (G^[i + 5] b : ℕ) := by
  have hd : q.natDegree + 2 ≤ G^[i + 3] b := by
    have h₁ := hG.combinatorics_graph_le_lem_26 (hG.combinatorics_graph_le_lem_26 (ν.witt_subspace_eq_of_mvpoly_poly_lem.nat_deg_abs_le_lem_2 hG hq))
    exact hG.up (by omega) (by omega)
  have hsub : coeffDef_48 q ⊆ ⋃ j : Fin (q.natDegree + 2), mvpolyPolyDef_422 (q.coeff j) := by
    rintro _ ⟨⟨k, j⟩, rfl⟩
    by_cases hj : j ≤ q.natDegree
    · exact Set.mem_iUnion.2 ⟨⟨j, by omega⟩, k, rfl⟩
    · refine Set.mem_iUnion.2 ⟨⟨q.natDegree + 1, by omega⟩, 0, ?_⟩
      simp only [coeff_eq_zero_of_natDegree_lt (not_le.1 hj),
        coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self q.natDegree), coeff_zero]
  have hU : ∀ j : Fin (q.natDegree + 2), (mvpolyPolyDef_422 (q.coeff (j : ℕ))).encard ≤ (G^[i + 3] b : ℕ) :=
    fun j => ν.ncard_le_lem_112 hG (ν.witt_subspace_eq_of_mvpoly_poly_lem.coeff_abs_le_of_finrank_lem hG hq j)
  exact (Set.encard_le_encard hsub).trans
    (hG.ncard_le_lem_58 (hG.ncard_le_of_card_lem_10 (hG.card_le_lem_784 hd) hU) (by omega))

end Arithmetic2.CurveReduction
