module
public import Proofs.MvPolynomial.MvpolyMatrixCard2
public import Proofs.MvPolynomial.MvpolyMatrixDet107

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs279
open MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace AuxNs2603

theorem aux_le_lem_7442 {a : ℕ} {G G' : ℕ → ℕ} (hS : aux_sym_5167.V.AuxNs391.AuxNs57 a G G') (g : ℕ) :
    4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ G' g := by
  have h_step_19720 : ∀ b, b ≤ G b := fun b =>
    le_trans (by
      unfold aux_sym_5167.V.AuxNs391.aux_sym_6031
      calc b ≤ a + b + 2 := by omega
        _ = (a + b + 2) ^ 1 := (pow_one _).symm
        _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (Nat.one_le_pow _ _ (by omega)))
      (hS.1.2 b)
  have aux_sym_8526 : ∀ n b, b ≤ G^[n] b := fun n => Function.id_le_iterate_of_id_le h_step_19720 n
  have aux_sym_8491 : G g ≤ G^[9] g := by
    rw [Function.iterate_succ_apply']
    exact hS.1.1 (aux_sym_8526 8 g)
  have h4 : 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ (g + 2) ^ 4 := by
    calc 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ 4 * g ^ 3 + 4 * g ^ 2 + 4 * g + (g ^ 4 + 4 * g ^ 3 + 20 * g ^ 2 + 28 * g + 16) :=
          Nat.le_add_right _ _
      _ = (g + 2) ^ 4 := by ring
  have aux_sym_8343 : (g + 2) ^ 4 ≤ aux_sym_5167.V.AuxNs391.aux_sym_6031 a g := by
    unfold aux_sym_5167.V.AuxNs391.aux_sym_6031
    calc (g + 2) ^ 4 ≤ (a + g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
          (by have := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2; omega)
  exact h4.trans (aux_sym_8343.trans ((hS.1.2 g).trans (aux_sym_8491.trans (hS.2 g))))

end AuxNs2603

open AuxNs2603 AuxNs3416 in
theorem aux_lem_19071 : AuxNs2603 := by
  intro a G G' hS g σ ν F _ _ _ _ _ ρ x v hcard hρ hT
  have hD : aeval x (aux_sym_343 ρ).det ≠ 0 := by rw [mvpoly_matrix_eq_lem_16]; exact hT.2.1
  rw [Fintype.card_sum] at hcard
  have hB : 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ G' g := aux_le_lem_7442 hS g
  have hh : Fintype.card ν * (2 * g + Fintype.card ν) ≤ 3 * g ^ 2 := by
    calc Fintype.card ν * (2 * g + Fintype.card ν) ≤ g * (3 * g) := Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * g ^ 2 := by ring
  have h_step_37174 : Fintype.card ν * (2 * g + Fintype.card ν) ≤ G' g := by
    refine hh.trans (le_trans ?_ hB)
    calc 3 * g ^ 2 ≤ 3 * g ^ 2 + (4 * g ^ 3 + g ^ 2 + 4 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
  refine ⟨fun v' hT' => ?_, fun s l => ⟨_, _, aux_sym_6714 h_step_37174 (card_of_mvpoly_lem_7 hρ s l),
    aux_sym_6714 h_step_37174 (det_card_of_mvpoly_lem_5 hρ), hD, det_aeval_eq_of_mvpoly_lem_2 hT s l⟩, fun I => ?_⟩
  · funext s l
    exact mul_left_cancel₀ hD ((det_aeval_eq_of_mvpoly_lem_2 hT' s l).trans (det_aeval_eq_of_mvpoly_lem_2 hT s l).symm)
  by_cases hz : ∃ t, x (I t) = 0
  · obtain ⟨t, ht⟩ := hz
    refine ⟨0, 1, mvpoly_lem_83 _, aux_sym_413 _, by simp, ?_⟩
    rw [map_one, map_zero, one_mul, matrixDetDef_2]
    exact Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [ht]
  push Not at hz
  refine ⟨_, _, aux_sym_6714 ?_ (det_of_mvpoly_matrix_lem_9 _ fun s t => card_of_mvpoly_lem_7 hρ s (I t)),
    aux_sym_6714 ?_ (prod_of_mvpoly_lem_2 Finset.univ _ fun t _ => aux_lem_8754 (det_card_of_mvpoly_lem_5 hρ) (mvpoly_lem_226 (I t))),
    ?_, matrix_det_of_mvpoly_lem_3 hT I hz⟩
  · calc Fintype.card σ * (Fintype.card ν * (2 * g + Fintype.card ν) + Fintype.card σ) ≤ g * (3 * g ^ 2 + g) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ g * (3 * g ^ 2 + g) + (g ^ 3 + 3 * g ^ 2 + 4 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
      _ ≤ G' g := hB
  · rw [Finset.card_univ]
    calc Fintype.card σ * (Fintype.card ν * (2 * g + Fintype.card ν) + 1) ≤ g * (3 * g ^ 2 + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ g * (3 * g ^ 2 + 1) + (g ^ 3 + 4 * g ^ 2 + 3 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
      _ ≤ G' g := hB
  · simp only [map_prod, map_mul, aeval_X]
    exact Finset.prod_ne_zero_iff.2 fun t _ => mul_ne_zero hD (hz t)

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs279
