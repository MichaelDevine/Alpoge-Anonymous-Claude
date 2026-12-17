import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixDet119

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.H.AuxNs1662

open Finset

theorem card_le_of_finset_lem_36 (J : Finset (Fin 8)) (E : ℕ) (aux_sym_5952 : J.Nonempty) :
    (E + 1) ^ (J.card - 1) ≤ (finsetDef_62 J (8 * E)).card := by
  obtain ⟨aux_sym_3336, hj0⟩ := aux_sym_5952
  set K := J.erase aux_sym_3336 with hK
  let t : Fin 8 → Finset ℕ := fun j => if j ∈ K then range (E + 1) else {0}
  let φ : (Fin 8 → ℕ) → (Fin 8 → ℕ) := fun a => a + Pi.single aux_sym_3336 (8 * E - ∑ j, a j)
  have hcard : (Fintype.piFinset t).card = (E + 1) ^ (J.card - 1) := by
    rw [Fintype.card_piFinset]
    have : ∀ j, (t j).card = if j ∈ K then E + 1 else 1 := by
      intro j; by_cases h : j ∈ K <;> simp [t, h]
    simp only [this]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, hK,
      Finset.card_erase_of_mem hj0]
  rw [← hcard]
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro a ha
    have ha' : ∀ j, a j ∈ t j := Fintype.mem_piFinset.mp ha
    have hle : ∀ j, a j ≤ E := by
      intro j; have := ha' j; by_cases h : j ∈ K
      · simp only [t, h, if_true, mem_range] at this; omega
      · simp only [t, h, if_false, mem_singleton] at this; omega
    have hsum : ∑ j, a j ≤ 8 * E := by
      calc ∑ j, a j ≤ ∑ _j : Fin 8, E := Finset.sum_le_sum (fun j _ => hle j)
        _ = 8 * E := by simp
    simp only [finsetDef_62, coe_filter, Set.mem_ofPred_eq, Finset.Nat.mem_antidiagonalTuple]
    refine ⟨?_, fun j hj => ?_⟩
    · simp only [φ, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', mem_univ, if_true]
      omega
    · have h_step_39851 : j ∉ K := fun h => hj (Finset.mem_of_mem_erase h)
      have hj1 : j ≠ aux_sym_3336 := fun h => hj (h ▸ hj0)
      have := ha' j
      simp only [t, h_step_39851, if_false, mem_singleton] at this
      simp [φ, this, hj1]
  · intro a ha a' ha' h
    have aux_sym_4153 : ∀ j, a j ∈ t j := Fintype.mem_piFinset.mp ha
    have aux_sym_2090 : ∀ j, a' j ∈ t j := Fintype.mem_piFinset.mp ha'
    have hK0 : aux_sym_3336 ∉ K := by simp [hK]
    funext j
    by_cases hj : j = aux_sym_3336
    · subst hj
      have h1 := aux_sym_4153 j; have h2 := aux_sym_2090 j
      simp only [t, hK0, if_false, mem_singleton] at h1 h2
      rw [h1, h2]
    · have := congrFun h j
      simpa [φ, Pi.single_apply, hj] using this

theorem finset_card_le_lem_91 (y δ D : ℕ) (hy : 1 ≤ y) (hδ : 1 ≤ δ) (Y : Finset (Fin 8)) (hY : Y.card ≤ y) :
    ((Finset.Nat.antidiagonalTuple 8 D).filter (fun β => ∀ j, j ∉ Y → β j < δ)).card ≤
      δ ^ 8 * (D + 1) ^ (y - 1) := by
  rcases Y.eq_empty_or_nonempty with hE | ⟨aux_sym_3336, hj0⟩
  · subst hE
    have hsub : (Finset.Nat.antidiagonalTuple 8 D).filter (fun β => ∀ j, j ∉ (∅ : Finset (Fin 8)) → β j < δ)
        ⊆ Fintype.piFinset (fun _ => range δ) := by
      intro β hβ
      simp only [mem_filter, Finset.notMem_empty, not_false_eq_true, forall_const] at hβ
      exact Fintype.mem_piFinset.mpr (fun j => mem_range.mpr (hβ.2 j))
    calc _ ≤ (Fintype.piFinset (fun _ : Fin 8 => range δ)).card := card_le_card hsub
      _ = δ ^ 8 := by simp
      _ ≤ δ ^ 8 * (D + 1) ^ (y - 1) := Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _)
  · let t : Fin 8 → Finset ℕ := fun j =>
      if j = aux_sym_3336 then {0} else if j ∈ Y then range (D + 1) else range δ
    let φ : (Fin 8 → ℕ) → (Fin 8 → ℕ) := fun β => Function.update β aux_sym_3336 0
    have h1 : ((Finset.Nat.antidiagonalTuple 8 D).filter (fun β => ∀ j, j ∉ Y → β j < δ)).card ≤
        (Fintype.piFinset t).card := by
      refine Finset.card_le_card_of_injOn φ ?_ ?_
      · intro β hβ
        simp only [coe_filter, Set.mem_ofPred_eq, Finset.Nat.mem_antidiagonalTuple] at hβ
        refine Fintype.mem_piFinset.mpr (fun j => ?_)
        by_cases hj : j = aux_sym_3336
        · subst hj; simp [t, φ]
        · by_cases h_step_16028 : j ∈ Y
          · have : β j ≤ D := hβ.1 ▸ Finset.single_le_sum (fun i _ => Nat.zero_le (β i)) (mem_univ j)
            simp [t, φ, hj, h_step_16028]; omega
          · simp [t, φ, hj, h_step_16028, hβ.2 j h_step_16028]
      · intro β hβ β' hβ' h
        simp only [coe_filter, Set.mem_ofPred_eq, Finset.Nat.mem_antidiagonalTuple] at hβ hβ'
        have aux_sym_8036 : ∀ j, j ≠ aux_sym_3336 → β j = β' j := by
          intro j hj
          have := congrFun h j
          simpa [φ, Function.update_of_ne hj] using this
        have hs : ∑ j ∈ univ.erase aux_sym_3336, β j = ∑ j ∈ univ.erase aux_sym_3336, β' j :=
          Finset.sum_congr rfl (fun j hj => aux_sym_8036 j (Finset.ne_of_mem_erase hj))
        have e1 := Finset.add_sum_erase univ β (mem_univ aux_sym_3336)
        have e2 := Finset.add_sum_erase univ β' (mem_univ aux_sym_3336)
        funext j
        by_cases hj : j = aux_sym_3336
        · subst hj; omega
        · exact aux_sym_8036 j hj
    have h2 : (Fintype.piFinset t).card ≤ (D + 1) ^ (Y.erase aux_sym_3336).card * δ ^ 8 := by
      rw [Fintype.card_piFinset]
      calc ∏ j, (t j).card ≤ ∏ j, ((if j ∈ Y.erase aux_sym_3336 then D + 1 else 1) * δ) := by
            refine Finset.prod_le_prod' (fun j _ => ?_)
            by_cases hj : j = aux_sym_3336
            · subst hj; simp [t]; omega
            · by_cases h_step_16028 : j ∈ Y
              · simp [t, hj, h_step_16028]; nlinarith
              · simp [t, hj, h_step_16028]
        _ = (D + 1) ^ (Y.erase aux_sym_3336).card * δ ^ 8 := by
            rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const,
              Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h3 : (D + 1) ^ (Y.erase aux_sym_3336).card ≤ (D + 1) ^ (y - 1) := by
      apply Nat.pow_le_pow_right (Nat.succ_pos _)
      rw [Finset.card_erase_of_mem hj0]; omega
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ ≤ (D + 1) ^ (y - 1) * δ ^ 8 := Nat.mul_le_mul_right _ h3
      _ = _ := Nat.mul_comm _ _

theorem card_le_lem_361 (y δ D : ℕ) (hy : 1 ≤ y) (hδ : 1 ≤ δ) :
    (aux_sym_22 y δ D).card ≤ 2 ^ 8 * δ ^ 8 * (D + 1) ^ (y - 1) := by
  let P := (univ : Finset (Fin 8)).powerset.filter (fun Y => Y.card ≤ y)
  let S : Finset (Fin 8) → Finset (Fin 8 → ℕ) := fun Y =>
    (Finset.Nat.antidiagonalTuple 8 D).filter (fun β => ∀ j, j ∉ Y → β j < δ)
  have hsub : aux_sym_22 y δ D ⊆ P.biUnion S := by
    intro β hβ
    simp only [aux_sym_22, mem_filter] at hβ
    have hY : univ.filter (fun j => δ ≤ β j) ∈ P := by
      simp only [P, mem_filter, mem_powerset]
      exact ⟨subset_univ _, hβ.2⟩
    have hS : β ∈ S (univ.filter (fun j => δ ≤ β j)) := by
      simp only [S, mem_filter]
      refine ⟨hβ.1, fun j hj => ?_⟩
      simp only [mem_univ, true_and] at hj
      omega
    rw [Finset.mem_biUnion]
    exact ⟨_, hY, hS⟩
  calc (aux_sym_22 y δ D).card ≤ (P.biUnion S).card := card_le_card hsub
    _ ≤ ∑ Y ∈ P, (S Y).card := card_biUnion_le
    _ ≤ ∑ _Y ∈ P, δ ^ 8 * (D + 1) ^ (y - 1) := by
        refine Finset.sum_le_sum (fun Y hY => ?_)
        simp only [P, mem_filter] at hY
        exact finset_card_le_lem_91 y δ D hy hδ Y hY.2
    _ = P.card * (δ ^ 8 * (D + 1) ^ (y - 1)) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ 8 * (δ ^ 8 * (D + 1) ^ (y - 1)) := by
        apply Nat.mul_le_mul_right
        calc P.card ≤ (univ : Finset (Fin 8)).powerset.card := card_filter_le _ _
          _ = 2 ^ 8 := by simp
    _ = _ := by ring

end aux_sym_1422.H.AuxNs1662

namespace aux_sym_1422.H

theorem aux_lem_20841 : cardDef_52 := fun y δ D hy _ hδ => AuxNs1662.card_le_lem_361 y δ D hy hδ

theorem aux_lem_17849 : finsetCardDef_15 := fun J E aux_sym_5952 => AuxNs1662.card_le_of_finset_lem_36 J E aux_sym_5952

end aux_sym_1422.H
