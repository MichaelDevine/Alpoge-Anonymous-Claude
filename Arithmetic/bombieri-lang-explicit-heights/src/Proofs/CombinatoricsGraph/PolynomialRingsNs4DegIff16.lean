import Proofs.AbelianHeights.PolynomialRingsNs4PolynomialRingsLe

namespace Arithmetic2.AbelianHeightsStateNs.PolynomialRingsNs4

namespace CombinatoricsGraphNs564

theorem deg_iff_lem_16 (q D : ℕ) (μ : Fin q →₀ ℕ) : μ ∈ IsPolynomialRingsLePred30 q D ↔ μ.degree = D := by
  rw [IsPolynomialRingsLePred30, Finset.mem_map_equiv, Finset.Nat.mem_antidiagonalTuple, Finsupp.degree_eq_sum]
  rfl

theorem combinatorics_graph_eq_lem_6324 (q' D : ℕ) :
    Set.InjOn (fun v : Fin (q' + 1) → ℕ => fun i : Fin q' => v i.castSucc)
      (Finset.Nat.antidiagonalTuple (q' + 1) D) := by
  intro v core_arithmetic_eq_lem_15176 w hw hvw
  simp only [Finset.mem_coe, Finset.Nat.mem_antidiagonalTuple,
    Fin.sum_univ_castSucc] at core_arithmetic_eq_lem_15176 hw
  have h_eq_zero_hyp_48 : ∀ i : Fin q', v i.castSucc = w i.castSucc := fun i => congrFun hvw i
  have hsum : ∑ i : Fin q', v i.castSucc = ∑ i : Fin q', w i.castSucc :=
    Finset.sum_congr rfl fun i _ => h_eq_zero_hyp_48 i
  funext i
  refine Fin.lastCases ?_ (fun j => h_eq_zero_hyp_48 j) i
  omega

theorem card_le_lem_904 (q' D : ℕ) :
    (Finset.Nat.antidiagonalTuple (q' + 1) D).card ≤ (D + 1) ^ q' := by
  have h := Finset.card_le_card_of_injOn (fun v : Fin (q' + 1) → ℕ => fun i : Fin q' => v i.castSucc)
    (t := Fintype.piFinset fun _ : Fin q' => Finset.range (D + 1)) ?_ (combinatorics_graph_eq_lem_6324 q' D)
  · simpa [Fintype.card_piFinset] using h
  · intro v core_arithmetic_eq_lem_15176
    simp only [Finset.mem_coe, Finset.Nat.mem_antidiagonalTuple] at core_arithmetic_eq_lem_15176
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
    intro i
    have := Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i.castSucc)
    omega

end CombinatoricsGraphNs564

open CombinatoricsGraphNs564 in
theorem combinatorics_graph_exists_lem_120 : CombinatoricsGraphNs564 := by
  intro q D
  refine ⟨deg_iff_lem_16 q D, fun hq => ?_⟩
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  rw [IsPolynomialRingsLePred30, Finset.card_map, Nat.add_sub_cancel]
  exact card_le_lem_904 q' D

end Arithmetic2.AbelianHeightsStateNs.PolynomialRingsNs4
