module
public import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758
public import Proofs.WittSubspace.EffectiveFormTangent2
public import Proofs.WittSubspace.CoreArithmeticNs3310MvpolyPolyLe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs2802
open MvPolynomial Module AbcStatement Arithmetic2.V Arithmetic2.V.EffectiveForm

variable {C : Type} [Field C] [CharZero C] {ι : Type} [Fintype ι]

open Classical in
def artinGaloisDef_62 (W : ι → C) (i : ι) : C := if W i = 0 then 1 else W i

theorem artin_galois_ne_zero_lem_788 (W : ι → C) (i : ι) : artinGaloisDef_62 W i ≠ 0 := by
  unfold artinGaloisDef_62
  split_ifs with h
  · exact one_ne_zero
  · exact h

theorem card_mem_lem_38 (W : ι → C) (i : ι) : artinGaloisDef_62 W i ∈ gen W := by
  unfold artinGaloisDef_62
  split_ifs
  · exact one_mem _
  · exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩

def cardDef_42 (W : ι → C) : Fin (Fintype.card ι + 1) → C :=
  Fin.cons 1 fun b => artinGaloisDef_62 W ((Fintype.equivFin ι).symm b)

theorem abs_mem_of_card_lem (W : ι → C) (b : Fin (Fintype.card ι + 1)) : cardDef_42 W b ∈ gen W := by
  induction b using Fin.cases with
  | zero => simp [cardDef_42]
  | succ b => simpa [cardDef_42] using card_mem_lem_38 W _

theorem card_eq_zero_lem_54 (W : ι → C) : IntermediateField.adjoin ℚ (Set.range (cardDef_42 W)) = gen W := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_) (IntermediateField.adjoin_le_iff.2 ?_)
  · rintro _ ⟨b, rfl⟩
    exact abs_mem_of_card_lem W b
  · rintro _ ⟨i, rfl⟩
    by_cases hi : W i = 0
    · rw [hi]; exact zero_mem _
    · refine IntermediateField.subset_adjoin _ _ ⟨(Fintype.equivFin ι i).succ, ?_⟩
      simp [cardDef_42, artinGaloisDef_62, hi]

def combinatorics_graph_eq_of_finrank_lem (W : ι → C) (b : Fin (Fintype.card ι + 1)) : gen W := ⟨cardDef_42 W b, abs_mem_of_card_lem W b⟩

theorem matrix_linear_eq_lem_1924 (W : ι → C) : IntermediateField.adjoin ℚ (Set.range (combinatorics_graph_eq_of_finrank_lem W)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  have hz : (z : C) ∈ (IntermediateField.adjoin ℚ (Set.range (combinatorics_graph_eq_of_finrank_lem W))).map (gen W).val := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    exact (card_eq_zero_lem_54 W).symm ▸ z.2
  obtain ⟨z', hz', h_eq_hyp_7932⟩ := hz
  exact (Subtype.ext h_eq_hyp_7932 : z' = z) ▸ hz'

def polynomial_rings_eq_lem_1972 (W : ι → C) {n : ℕ} (deriv_sum_eq_of_coeff_lem : Basis (Fin n) (gen W) (Derivation ℚ (gen W) (gen W))) : Pair where
  K := gen W
  M := Fintype.card ι
  x := combinatorics_graph_eq_of_finrank_lem W
  x_zero := Subtype.ext (by simp [combinatorics_graph_eq_of_finrank_lem, cardDef_42])
  x_ne b h := by
    have h' : cardDef_42 W b = 0 := congrArg Subtype.val h
    induction b using Fin.cases with
    | zero => simp [cardDef_42] at h'
    | succ b => exact artin_galois_ne_zero_lem_788 W _ (by simpa [cardDef_42] using h')
  adjoin_x := matrix_linear_eq_lem_1924 W
  n := n
  deriv_sum_eq_of_coeff_lem := deriv_sum_eq_of_coeff_lem
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def polynomialRingsDef_90 (T₀ : Finset ι) (s : Fin T₀.card) : Fin (Fintype.card ι + 1) :=
  (Fintype.equivFin ι (T₀.equivFin.symm s : ι)).succ

end Corollaries.LogCotangent.ArtinGaloisNs2802
