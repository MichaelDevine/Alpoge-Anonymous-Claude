module

public import Proofs.ArtinGalois.AbelianHeightsNs352ArtinGalois574

@[expose] public section

namespace Corollaries.AbelianHeightsNs352

open Polynomial Finset

open scoped Classical in
private noncomputable def IsCardSumLePred2 (d c : ℕ) : Finset ℤ[X] :=
  (Fintype.piFinset fun _ : Fin (d + 1) => Icc (-(c : ℤ)) c).image
    fun a => ∑ i : Fin (d + 1), monomial (i : ℕ) (a i)

private theorem card_le_lem_718 (d c : ℕ) :
    (IsCardSumLePred2 d c).card ≤ (2 * c + 1) ^ (d + 1) := by
  refine card_image_le.trans_eq ?_
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1
  omega

private theorem nat_deg_le_lem_286 {d c : ℕ} {P : ℤ[X]}
    (hP : P ∈ IsCardSumLePred2 d c) : P.natDegree ≤ d := by
  obtain ⟨a, -, rfl⟩ := mem_image.1 hP
  exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 i.2)

private theorem combinatorics_graph_mem_of_coeff_nat_deg_lem_2 {d c : ℕ} {P : ℤ[X]} (hd : P.natDegree ≤ d)
    (hc : ∀ i, (P.coeff i).natAbs ≤ c) : P ∈ IsCardSumLePred2 d c := by
  refine mem_image.2
    ⟨fun i : Fin (d + 1) => P.coeff i, Fintype.mem_piFinset.2 fun i => mem_Icc.2 ?_, ?_⟩
  · have := hc i
    omega
  · rw [Fin.sum_univ_eq_sum_range (fun i => monomial i (P.coeff i)),
      ← as_sum_range' P (d + 1) (Nat.lt_succ_of_le hd)]

theorem combinatorics_graph_eq_lem_1320 : NcardAbsStruct22 := by
  intro F _ _ d c
  classical
  let roots := (IsCardSumLePred2 d c).biUnion fun P => (P.aroots F).toFinset
  have hsub : {x : F | IsPolyCoeffNatDegExistsPred4 d c x} ⊆ roots := by
    rintro x ⟨P, hP, hd, hc, hx⟩
    refine mem_biUnion.2 ⟨P, combinatorics_graph_mem_of_coeff_nat_deg_lem_2 hd hc, Multiset.mem_toFinset.2 ?_⟩
    exact mem_aroots.2 ⟨hP, hx⟩
  have hcard : roots.card ≤ abelianHeightsDef_528 d c := by
    refine (card_biUnion_le_card_mul _ _ d fun P hP => ?_).trans ?_
    · exact (Multiset.toFinset_card_le _).trans <| (card_roots' _).trans <|
        natDegree_map_le.trans (nat_deg_le_lem_286 hP)
    · rw [abelianHeightsDef_528, mul_comm]
      exact Nat.mul_le_mul_left d (card_le_lem_718 d c)
  calc {x : F | IsPolyCoeffNatDegExistsPred4 d c x}.encard ≤ (roots : Set F).encard :=
        Set.encard_le_encard hsub
    _ = roots.card := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ abelianHeightsDef_528 d c := by exact_mod_cast hcard

end Corollaries.AbelianHeightsNs352
