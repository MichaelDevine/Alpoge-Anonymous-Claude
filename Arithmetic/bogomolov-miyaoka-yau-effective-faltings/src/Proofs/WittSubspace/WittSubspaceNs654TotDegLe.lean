import Proofs.WittSubspace.OneWittSubspaceNs76

open scoped BigOperators
noncomputable section
namespace Arithmetic2.Flat.One.WittSubspaceNs654
open MvPolynomial WittSubspaceNs70 Arithmetic2.WittSubspaceNs82 Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156

theorem tot_deg_le_lem_36 {r : ℕ} (f : WittSubspaceNs76 r) : f.e ≤ r ^ 2 := by
  obtain ⟨j, _ | i⟩ := f
  · exact Nat.le_self_pow two_ne_zero r
  · exact i.2

theorem polynomial_rings_mem_lem_542 {r : ℕ} (q : CoreArithmeticNs2806 r) : 0 < mvpolyPolyIdealDef r q ∧ mvpolyPolyIdealDef r q ≤ 12 * r ^ 2 + 9 := by
  have h := Nat.le_self_pow two_ne_zero r
  rcases q with i | ⟨⟨j, _ | i⟩, s⟩
  · exact ⟨one_pos, by show 1 ≤ _; omega⟩
  · fin_cases s
    · show 0 < 1 ∧ 1 ≤ _; omega
    · show 0 < 2 ∧ 2 ≤ _; omega
    · show 0 < r + 1 ∧ r + 1 ≤ _; omega
  · have := i.2
    fin_cases s
    · show 0 < 4 ∧ 4 ≤ _; omega
    · show 0 < 8 * ((i : ℕ) + 1) + 9 ∧ 8 * ((i : ℕ) + 1) + 9 ≤ _; omega
    · show 0 < 12 * ((i : ℕ) + 1) + 8 ∧ 12 * ((i : ℕ) + 1) + 8 ≤ _; omega

theorem matrix_linear_le_lem_2140 (t : ℕ) : 324 ≤ IsConvexMeasureLePred64 t ^ 2 ∧
    MatrixLinearNs1090 (wittSubspaceDef_748 3 (computable_eq_lem_26 t)) * computable_eq_lem_26 t ≤ IsCoeffNatDegTotDegLePred (wittSubspaceDef_768 3) (computable_eq_lem_26 t) (wittSubspaceDef_748 3 (computable_eq_lem_26 t)) ∧
    IsCoeffNatDegTotDegLePred (wittSubspaceDef_768 3) (computable_eq_lem_26 t) (wittSubspaceDef_748 3 (computable_eq_lem_26 t)) ≤ wittSubspaceDef_902 (wittSubspaceDef_768 3) (computable_eq_lem_26 t) (wittSubspaceDef_748 3 (computable_eq_lem_26 t)) ∧
    1 ≤ wittSubspaceDef_902 (wittSubspaceDef_768 3) (computable_eq_lem_26 t) (wittSubspaceDef_748 3 (computable_eq_lem_26 t)) ∧
    20 * IsConvexMeasureLePred64 t ^ 2 * wittSubspaceDef_902 (wittSubspaceDef_768 3) (computable_eq_lem_26 t) (wittSubspaceDef_748 3 (computable_eq_lem_26 t)) ≤ degree_2 t := by
  refine ⟨Nat.pow_le_pow_left (show 18 ≤ IsConvexMeasureLePred64 t by unfold IsConvexMeasureLePred64 wittSubspaceDef_336; omega) 2,
    Nat.mul_le_mul (Nat.le_mul_of_pos_left _ two_pos) (Nat.le_add_right _ _), Nat.le_mul_of_pos_left _ (Nat.succ_pos _),
    ?_, Nat.le_add_right _ _⟩
  unfold wittSubspaceDef_902 IsCoeffNatDegTotDegLePred MatrixLinearNs1090 wittSubspaceDef_768
  exact Nat.succ_le_of_lt (by positivity)

theorem witt_subspace_le_lem_316 (t : ℕ) : 20 * IsConvexMeasureLePred64 t ^ 2 ≤ degree_2 t :=
  (Nat.le_mul_of_pos_right _ (matrix_linear_le_lem_2140 t).2.2.2.1).trans (matrix_linear_le_lem_2140 t).2.2.2.2

theorem exp_le_lem_82 (t : ℕ) (q : CoreArithmeticNs2806 (IsConvexMeasureLePred64 t)) : 0 < mvpolyPolyIdealDef (IsConvexMeasureLePred64 t) q ∧ mvpolyPolyIdealDef (IsConvexMeasureLePred64 t) q ≤ degree_2 t := by
  have h₁ := polynomial_rings_mem_lem_542 q
  have h₂ := witt_subspace_le_lem_316 t
  have h₃ := (matrix_linear_le_lem_2140 t).1
  omega

theorem witt_subspace_le_lem_544 (t : ℕ) : wittSubspaceDef_902 (wittSubspaceDef_768 3) (computable_eq_lem_26 t) (wittSubspaceDef_748 3 (computable_eq_lem_26 t)) ≤ degree_2 t :=
  (Nat.le_mul_of_pos_left _ (by have := (matrix_linear_le_lem_2140 t).1; omega)).trans (matrix_linear_le_lem_2140 t).2.2.2.2

theorem abelian_heights_le_lem_226 (t : ℕ) (f : WittSubspaceNs76 (IsConvexMeasureLePred64 t)) : f.wittSubspaceDef_534 (wittSubspaceDef_768 3) (computable_eq_lem_26 t) (wittSubspaceDef_748 3 (computable_eq_lem_26 t)) ≤ degree_2 t := by
  obtain ⟨-, h₁, h₂, -, h₃⟩ := matrix_linear_le_lem_2140 t
  refine ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans
    (Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans (tot_deg_le_lem_36 f)))))).trans (le_trans ?_ h₃)
  rw [mul_left_comm]
  exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by norm_num)) (h₁.trans h₂)

private theorem coeff_abs_le_lem_14 {ι : Type} (s a : ι →₀ ℕ) {c : ℤ} (hc : |c| ≤ 1) : |(monomial s c).coeff a| ≤ 1 := by
  classical
  rw [coeff_monomial]
  split_ifs
  · exact hc
  · simp

theorem polynomial_rings_eq_of_mvpoly_poly_lem_482 (t : ℕ) (q : CoreArithmeticNs2806 (IsConvexMeasureLePred64 t)) {n : ℕ} (hn : n ≤ degree_2 t) :
    IsForm (degree_2 t) (mvpolyPolyIdealDef (IsConvexMeasureLePred64 t)) (X q ^ n) (n * mvpolyPolyIdealDef (IsConvexMeasureLePred64 t) q) := by
  refine ⟨(totalDegree_X_pow q n).trans_le hn, fun a => ?_, (isWeightedHomogeneous_X ℤ _ q).pow n, ?_⟩
  · rw [X_pow_eq_monomial]
    exact (coeff_abs_le_lem_14 _ a (by simp)).trans (one_le_pow₀ one_le_two)
  · rw [sq]
    exact Nat.mul_le_mul hn (exp_le_lem_82 t q).2

theorem witt_subspace_prop_lem_354 (t : ℕ) (f : WittSubspaceNs76 (IsConvexMeasureLePred64 t)) :
    IsForm (degree_2 t) (mvpolyPolyIdealDef (IsConvexMeasureLePred64 t)) f.mvpolyPolyAbsDef_2 (f.mvpolyPolyIdealDef 2 + 1) := by
  have h₁ := witt_subspace_le_lem_316 t
  have h₂ := (matrix_linear_le_lem_2140 t).1
  have h₃ := tot_deg_le_lem_36 f
  have h₄ : f.mvpolyPolyIdealDef 2 ≤ 12 * IsConvexMeasureLePred64 t ^ 2 + 9 := (polynomial_rings_mem_lem_542 (.inr (f, 2))).2
  have hw : f.e * f.mvpolyPolyIdealDef 0 + f.mvpolyPolyIdealDef 1 = f.mvpolyPolyIdealDef 2 + 1 := by
    obtain ⟨j, _ | i⟩ := f
    · show IsConvexMeasureLePred64 t * 1 + 2 = IsConvexMeasureLePred64 t + 1 + 1
      omega
    · show (i + 1 : ℕ) * 4 + (8 * (i + 1 : ℕ) + 9) = 12 * (i + 1 : ℕ) + 8 + 1
      omega
  have hrel : f.mvpolyPolyAbsDef_2 = monomial (Finsupp.single (.inr (f, 2)) 1 + Finsupp.single (.inl 1) 1) 1 +
      monomial (Finsupp.single (.inr (f, 2)) 1 + Finsupp.single (.inl 0) 1) (-matrix_linear_exists_of_poly_lem f.1) +
      monomial (Finsupp.single (.inr (f, 0)) f.e + Finsupp.single (.inr (f, 1)) 1) (-1) := by
    simp only [WittSubspaceNs76.mvpolyPolyAbsDef_2, poly_eq_lem_2, monomial_single_add, ← C_mul_X_pow_eq_monomial, map_neg, map_one, eq_intCast,
      Int.cast_one]
    ring
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : |-matrix_linear_exists_of_poly_lem f.1| ≤ 1 := by
    generalize f.1 = j
    fin_cases j <;> simp [matrix_linear_exists_of_poly_lem]
  have IsPolyCoeffNatDegLePred6 : ∀ (x y : CoreArithmeticNs2806 (IsConvexMeasureLePred64 t)) (i : ℕ) (c : ℤ), i + 1 ≤ degree_2 t →
      (monomial (Finsupp.single x i + Finsupp.single y 1) c).totalDegree ≤ degree_2 t := fun x y i c h =>
    (totalDegree_monomial_le _ _).trans (by
      rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl,
        Finsupp.sum_single_index rfl]
      exact h)
  have hhom : ∀ (x y : CoreArithmeticNs2806 (IsConvexMeasureLePred64 t)) (i : ℕ) (c : ℤ), i * mvpolyPolyIdealDef (IsConvexMeasureLePred64 t) x + mvpolyPolyIdealDef (IsConvexMeasureLePred64 t) y = f.mvpolyPolyIdealDef 2 + 1 →
      (monomial (Finsupp.single x i + Finsupp.single y 1) c).IsWeightedHomogeneous (mvpolyPolyIdealDef (IsConvexMeasureLePred64 t)) (f.mvpolyPolyIdealDef 2 + 1) :=
    fun x y i c h => isWeightedHomogeneous_monomial _ _ _ (by
      rw [map_add, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, one_smul, h])
  rw [hrel]
  refine ⟨(totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le (IsPolyCoeffNatDegLePred6 _ _ _ _ (by omega)) (IsPolyCoeffNatDegLePred6 _ _ _ _ (by omega)))) (IsPolyCoeffNatDegLePred6 _ _ _ _ (by omega))), fun a => ?_,
    ((hhom _ _ _ _ (by rw [one_mul]; rfl)).add (hhom _ _ _ _ (by rw [one_mul]; rfl))).add (hhom _ _ _ _ hw),
    le_trans (by omega) (Nat.le_self_pow two_ne_zero _)⟩
  rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply]
  refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add (coeff_abs_le_lem_14 _ a (by simp))
    (coeff_abs_le_lem_14 _ a witt_subspace_prop_of_mvpoly_poly_lem_138)) (coeff_abs_le_lem_14 _ a (by simp))).trans ?_)
  exact le_trans (by norm_num) (pow_le_pow_right₀ one_le_two (show 2 ≤ degree_2 t by omega))

end Arithmetic2.Flat.One.WittSubspaceNs654
