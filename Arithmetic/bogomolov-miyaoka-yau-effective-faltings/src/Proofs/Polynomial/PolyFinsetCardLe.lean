module
public import Proofs.Polynomial.PolyRingHomFinset10
public import Proofs.Polynomial.PolyRingHomSubalgebra

@[expose] public section

noncomputable section

open aux_sym_5167.V.aux_sym_7037 Polynomial
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

section Sets
variable {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b : ℕ} {α β : Type*} {Z W : Set α}

private theorem i_union_sum_le_of_finset_lem_8 (s : Finset β) (U : β → Set α) :
    (⋃ l ∈ s, U l).encard ≤ ∑ l ∈ s, (U l).encard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.encard_union_le _ _).trans (add_le_add le_rfl ih)

include hG

theorem _root_.aux_sym_5167.V.aux_sym_7037.aux_sym_8606.aux_le_lem_5803 {j : ℕ} (aux_sym_5944 : Z.encard ≤ (G^[i] b : ℕ)) (hij : i ≤ j) :
    Z.encard ≤ (G^[j] b : ℕ) :=
  aux_sym_5944.trans (by exact_mod_cast hG.aux_sym_3857 hij le_rfl)

theorem _root_.aux_sym_5167.V.aux_sym_7037.aux_sym_8606.aux_le_lem_98 (aux_sym_5944 : Z.encard ≤ (G^[i] b : ℕ)) (hW : W.encard ≤ (G^[i] b : ℕ)) :
    (Z ∪ W).encard ≤ (G^[i + 1] b : ℕ) := by
  calc (Z ∪ W).encard ≤ Z.encard + W.encard := Set.encard_union_le Z W
    _ ≤ ((G^[i] b + G^[i] b : ℕ) : ℕ∞) := by push_cast; exact add_le_add aux_sym_5944 hW
    _ ≤ (G^[i + 1] b : ℕ) := by exact_mod_cast hG.aux_sym_266 le_rfl le_rfl

theorem _root_.aux_sym_5167.V.aux_sym_7037.aux_sym_8606.aux_le_lem_2 (a : α) (aux_sym_5944 : Z.encard ≤ (G^[i] b : ℕ)) :
    (insert a Z).encard ≤ (G^[i + 1] b : ℕ) := by
  calc (insert a Z).encard ≤ Z.encard + 1 := Set.encard_insert_le Z a
    _ ≤ ((G^[i] b + 1 : ℕ) : ℕ∞) := by push_cast; exact add_le_add aux_sym_5944 le_rfl
    _ ≤ (G^[i + 1] b : ℕ) := by exact_mod_cast hG.aux_le_lem_105 le_rfl

theorem _root_.aux_sym_5167.V.aux_sym_7037.aux_sym_8606.aux_le_lem_6894 (a : α) : ({a} : Set α).encard ≤ (G^[i + 1] b : ℕ) := by
  rw [Set.encard_singleton]
  exact_mod_cast hG.aux_sym_95

theorem _root_.aux_sym_5167.V.aux_sym_7037.aux_sym_8606.le_of_card_lem [Finite β] (hβ : Nat.card β ≤ G^[i] b) (u : β → α)
    (T : Set β) :
    (u '' T).encard ≤ (G^[i] b : ℕ) := by
  calc (u '' T).encard ≤ T.encard := Set.encard_image_le u T
    _ ≤ ENat.card β := Set.encard_le_card
    _ = (Nat.card β : ℕ∞) := ENat.card_eq_coe_natCard β
    _ ≤ (G^[i] b : ℕ) := by exact_mod_cast hG.up hβ le_rfl

theorem _root_.aux_sym_5167.V.aux_sym_7037.aux_sym_8606.aux_le_lem_8561 [Finite β] (hβ : Nat.card β ≤ G^[i] b) (u : β → α) :
    (Set.range u).encard ≤ (G^[i] b : ℕ) := by
  rw [← Set.image_univ]
  exact hG.le_of_card_lem hβ u Set.univ

theorem _root_.aux_sym_5167.V.aux_sym_7037.aux_sym_8606.i_union_le_lem_6 [Finite β] (hβ : Nat.card β ≤ G^[i] b) {U : β → Set α}
    (hU : ∀ l, (U l).encard ≤ (G^[i] b : ℕ)) : (⋃ l, U l).encard ≤ (G^[i + 1] b : ℕ) := by
  have := Fintype.ofFinite β
  have hsub : (⋃ l, U l) ⊆ ⋃ l ∈ (Finset.univ : Finset β), U l := by simp
  calc (⋃ l, U l).encard ≤ ∑ l ∈ (Finset.univ : Finset β), (U l).encard :=
        (Set.encard_le_encard hsub).trans (i_union_sum_le_of_finset_lem_8 _ U)
    _ ≤ (Finset.univ : Finset β).card • ((G^[i] b : ℕ) : ℕ∞) :=
        Finset.sum_le_card_nsmul _ _ _ fun l _ => hU l
    _ = ((Nat.card β * G^[i] b : ℕ) : ℕ∞) := by
        rw [Finset.card_univ, Fintype.card_eq_nat_card, nsmul_eq_mul]; push_cast; rfl
    _ ≤ (G^[i + 1] b : ℕ) := by exact_mod_cast hG.aux_sym_351 hβ le_rfl

theorem _root_.aux_sym_5167.V.aux_sym_7037.aux_sym_8606.i_union_le_lem [Finite β] (hβ : Nat.card β ≤ G^[i] b) (T : Set β)
    {U : β → Set α}
    (hU : ∀ l, (U l).encard ≤ (G^[i] b : ℕ)) : (⋃ l ∈ T, U l).encard ≤ (G^[i + 1] b : ℕ) :=
  (Set.encard_le_encard (Set.iUnion₂_subset fun l _ => Set.subset_iUnion U l)).trans (hG.i_union_le_lem_6 hβ hU)

end Sets

variable {R : Type} [CommRing R] (ν : AuxStruct2 R) {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b : ℕ}
include hG

theorem AuxStruct2.le_of_poly_lem_136 {q : R[X]} (hq : ν.aux_decl_80.size q ≤ G^[i] b) :
    (coeffDef_19 q).encard ≤ (G^[i + 2] b : ℕ) := by
  have hd : q.natDegree + 1 ≤ G^[i + 1] b := hG.aux_le_lem_105 (ν.poly_le_lem_3 hG hq)
  have hsub : coeffDef_19 q ⊆ insert 0 (Set.range fun j : Fin (q.natDegree + 1) => q.coeff j) := by
    rintro _ ⟨k, rfl⟩
    by_cases hk : k ≤ q.natDegree
    · exact Set.mem_insert_of_mem _ ⟨⟨k, by omega⟩, rfl⟩
    · exact Set.mem_insert_iff.2 (Or.inl (coeff_eq_zero_of_natDegree_lt (not_le.1 hk)))
  exact (Set.encard_le_encard hsub).trans
    (hG.aux_le_lem_2 0 (hG.aux_le_lem_8561 (hG.card_le_lem_283 hd) _))

theorem AuxStruct2.le_of_poly_lem_10 {q : R[X][Y]} (hq : ν.aux_sym_3472.size q ≤ G^[i] b) :
    (polyCoeffDef_23 q).encard ≤ (G^[i + 5] b : ℕ) := by
  have hd : q.natDegree + 2 ≤ G^[i + 3] b := by
    have h₁ := hG.aux_le_lem_105 (hG.aux_le_lem_105 (ν.aux_decl_80.poly_le_lem_3 hG hq))
    exact hG.up (by omega) (by omega)
  have hsub : polyCoeffDef_23 q ⊆ ⋃ j : Fin (q.natDegree + 2), coeffDef_19 (q.coeff j) := by
    rintro _ ⟨⟨k, j⟩, rfl⟩
    by_cases hj : j ≤ q.natDegree
    · exact Set.mem_iUnion.2 ⟨⟨j, by omega⟩, k, rfl⟩
    · refine Set.mem_iUnion.2 ⟨⟨q.natDegree + 1, by omega⟩, 0, ?_⟩
      simp only [coeff_eq_zero_of_natDegree_lt (not_le.1 hj),
        coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self q.natDegree), coeff_zero]
  have hU : ∀ j : Fin (q.natDegree + 2), (coeffDef_19 (q.coeff (j : ℕ))).encard ≤ (G^[i + 3] b : ℕ) :=
    fun j => ν.le_of_poly_lem_136 hG (ν.aux_decl_80.aux_le_lem_10105 hG hq j)
  exact (Set.encard_le_encard hsub).trans
    (hG.aux_le_lem_5803 (hG.i_union_le_lem_6 (hG.card_le_lem_283 hd) hU) (by omega))

end aux_sym_5167.aux_sym_3096
