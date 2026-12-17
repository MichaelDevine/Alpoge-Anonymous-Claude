import Proofs.NumberField.NumberFieldMvpolyMatrix103

namespace aux_sym_5167.AuxNs409.AuxNs8

namespace AuxNs3643

theorem aux_iff_lem_1961 (q D : ℕ) (μ : Fin q →₀ ℕ) : μ ∈ auxDef_1897 q D ↔ μ.degree = D := by
  rw [auxDef_1897, Finset.mem_map_equiv, Finset.Nat.mem_antidiagonalTuple, Finsupp.degree_eq_sum]
  rfl

theorem finset_lem_88 (q' D : ℕ) :
    Set.InjOn (fun v : Fin (q' + 1) → ℕ => fun i : Fin q' => v i.castSucc)
      (Finset.Nat.antidiagonalTuple (q' + 1) D) := by
  intro v aux_sym_6589 w hw hvw
  simp only [Finset.mem_coe, Finset.Nat.mem_antidiagonalTuple,
    Fin.sum_univ_castSucc] at aux_sym_6589 hw
  have h_step_18679 : ∀ i : Fin q', v i.castSucc = w i.castSucc := fun i => congrFun hvw i
  have hsum : ∑ i : Fin q', v i.castSucc = ∑ i : Fin q', w i.castSucc :=
    Finset.sum_congr rfl fun i _ => h_step_18679 i
  funext i
  refine Fin.lastCases ?_ (fun j => h_step_18679 j) i
  omega

theorem finset_card_le_lem_73 (q' D : ℕ) :
    (Finset.Nat.antidiagonalTuple (q' + 1) D).card ≤ (D + 1) ^ q' := by
  have h := Finset.card_le_card_of_injOn (fun v : Fin (q' + 1) → ℕ => fun i : Fin q' => v i.castSucc)
    (t := Fintype.piFinset fun _ : Fin q' => Finset.range (D + 1)) ?_ (finset_lem_88 q' D)
  · simpa [Fintype.card_piFinset] using h
  · intro v aux_sym_6589
    simp only [Finset.mem_coe, Finset.Nat.mem_antidiagonalTuple] at aux_sym_6589
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
    intro i
    have := Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i.castSucc)
    omega

end AuxNs3643

open AuxNs3643 in
theorem aux_lem_8837 : AuxNs3643 := by
  intro q D
  refine ⟨aux_iff_lem_1961 q D, fun hq => ?_⟩
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  rw [auxDef_1897, Finset.card_map, Nat.add_sub_cancel]
  exact finset_card_le_lem_73 q' D

end aux_sym_5167.AuxNs409.AuxNs8
