import Proofs.AbelianHeights.AbelianHeightsNs338MvpolyPolyEq
import Proofs.PolynomialRings.PolynomialRingsNs592MvpolyPolyDerivPart2

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338
open MvPolynomial PolynomialRingsNs592

private abbrev PolynomialRingsStruct324 {d N : ℕ} (a : Fin d → ℚ) (ξ : Fin N → MvPolynomial (Fin d) ℤ) : Type :=
  {i // aeval a (ξ i) ≠ 0}

private abbrev WittSubspaceStruct6 {d N : ℕ} (r : ℕ) (a : Fin d → ℚ)
    (ξ : Fin N → MvPolynomial (Fin d) ℤ) : Type :=
  Fin r ⊕ (Unit ⊕ PolynomialRingsStruct324 a ξ)

section System
variable {Y b s r d N : ℕ} {a : Fin d → ℚ} (S : WittSubspaceNs940.MatrixLinearStateNs Y b s r a)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)

private def shift (i : Fin r) : ℤ := if mvpolyPolyDef_66 S i = 0 then 1 else 0

private def IsIdealCardAbsExistsPred (i : Fin r) : MvPolynomial (Fin s ⊕ WittSubspaceStruct6 r a ξ) ℤ :=
  X (.inr (.inl i)) - C (shift S i)

private def mvpolyPolyDef_978 (i : Fin r) : MvPolynomial (Fin s ⊕ WittSubspaceStruct6 r a ξ) ℤ :=
  (S.eqn i).sum fun k P => rename Sum.inl P * IsIdealCardAbsExistsPred S ξ i ^ k

private def mvpolyPolySumDef_74 (l : Fin d) : MvPolynomial (Fin s ⊕ WittSubspaceStruct6 r a ξ) ℤ :=
  ∑ k, C (S.scale * S.right l (.inl k)) * X (.inl k) + ∑ i, C (S.right l (.inr i)) * IsIdealCardAbsExistsPred S ξ i

private def mvpolyPolyDef_368 (c : ℕ) : WittSubspaceStruct6 r a ξ → MvPolynomial (Fin s ⊕ WittSubspaceStruct6 r a ξ) ℤ
  | .inl i => mvpolyPolyDef_978 S ξ i
  | .inr (.inl _) => X (.inr (.inr (.inl ()))) - C 2
  | .inr (.inr k) => C (S.scale ^ c) * X (.inr (.inr (.inr k))) - aeval (mvpolyPolySumDef_74 S ξ)
                       (PolynomialRingsNs592.IsMvpolyPolySuppLePred16 S.scale c (ξ k.1))

private def core_arithmetic_nonempty_lem : Fin s ⊕ WittSubspaceStruct6 r a ξ → ℚ
  | .inl j => S.combinatorics_graph_eq_of_finrank_lem j
  | .inr (.inl i) => mvpolyPolyDef_66 S i + shift S i
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr k)) => aeval a (ξ k.1)

private def tangent_2 (w : Fin s → Fin r → ℚ) (j : Fin s) : Fin s ⊕ WittSubspaceStruct6 r a ξ → ℚ
  | .inl l => if j = l then 1 else 0
  | .inr (.inl i) => w j i
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr k)) => ∑ l, aeval a (pderiv l (ξ k.1)) * sumDef_548 S w j l

private def MatrixLinearNs108 (i : Fin r) : ℚ := (S.eqn i).sum fun k P =>
    aeval S.combinatorics_graph_eq_of_finrank_lem P * (k * mvpolyPolyDef_66 S i ^ (k - 1))

private theorem deriv_eq_of_mvpoly_poly_lem_192 (i : Fin r) :
    MatrixLinearNs108 S i = (S.eqn i).derivative.eval₂ (aeval S.combinatorics_graph_eq_of_finrank_lem).toRingHom (mvpolyPolyDef_66 S i) := by
  rw [Polynomial.derivative_apply, Polynomial.sum_def, Polynomial.eval₂_finsetSum, MatrixLinearNs108,
      Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, map_natCast]
  simp
  ring

private theorem sum_eq_lem_72 (l : Fin d) :
    ∑ m, (S.right l m : ℚ) * ∑ l', (S.left m l' : ℚ) * a l' = a l := by
  have h1 : ∀ l', ∑ m, (S.right l m : ℚ) * S.left m l' = if l = l' then 1 else 0 := by
    intro l'
    have h := congrFun (congrFun S.inv.2.1 l) l'
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    split_ifs at h ⊢ <;> exact_mod_cast h
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, h1]
  simp

private theorem mvpoly_poly_eq_lem_760 (i : Fin r) : aeval (core_arithmetic_nonempty_lem S ξ) (IsIdealCardAbsExistsPred S ξ i) = mvpolyPolyDef_66 S i := by
  simp [IsIdealCardAbsExistsPred, core_arithmetic_nonempty_lem]

private theorem matrix_linear_eq_of_mvpoly_poly_lem_154 (P : MvPolynomial (Fin s) ℤ) :
    aeval (core_arithmetic_nonempty_lem S ξ) (rename Sum.inl P) = aeval S.combinatorics_graph_eq_of_finrank_lem P := by
  rw [aeval_rename]
  rfl

private theorem matrix_linear_eq_zero_lem_724 (l : Fin d) : aeval (core_arithmetic_nonempty_lem S ξ) (mvpolyPolySumDef_74 S ξ l) = S.scale * a l := by
  rw [← sum_eq_lem_72 S l, Fintype.sum_sum_type]
  simp only [mvpolyPolySumDef_74, map_add, map_sum, map_mul, map_intCast, aeval_X, mvpoly_poly_eq_lem_760,
    eq_intCast, core_arithmetic_nonempty_lem, WittSubspaceNs940.MatrixLinearStateNs.combinatorics_graph_eq_of_finrank_lem, mvpolyPolyDef_66, mul_add, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => ?_ <;> ring

private theorem matrix_linear_eq_zero_lem_626 (i : Fin r) : aeval (core_arithmetic_nonempty_lem S ξ) (mvpolyPolyDef_978 S ξ i) = 0 := by
  have h := (S.prop_fld_488 i).2.2
  rw [Polynomial.eval₂_eq_sum] at h
  simp only [mvpolyPolyDef_978, Polynomial.sum_def, map_sum, map_mul, map_pow, matrix_linear_eq_of_mvpoly_poly_lem_154,
      mvpoly_poly_eq_lem_760]
  exact h

private theorem deriv_sum_eq_lem_6 (v : Fin s ⊕ WittSubspaceStruct6 r a ξ → ℚ) (i : Fin r) :
    mvpolyPolyDerivDef_24 (core_arithmetic_nonempty_lem S ξ) v (mvpolyPolyDef_978 S ξ i) =
      (S.eqn i).sum (fun k P => (∑ l, aeval S.combinatorics_graph_eq_of_finrank_lem (pderiv l P) * v (.inl l)) * mvpolyPolyDef_66 S
        i ^ k) + MatrixLinearNs108 S i * v (.inr (.inl i)) := by
  have hr : ∀ P : MvPolynomial (Fin s) ℤ,
      mvpolyPolyDerivDef_24 (core_arithmetic_nonempty_lem S ξ) v (rename Sum.inl P) = ∑ l,
          aeval S.combinatorics_graph_eq_of_finrank_lem (pderiv l P) * v (.inl l) := by
    intro P
    have he : rename Sum.inl P = aeval (fun m =>
        (X (Sum.inl m) : MvPolynomial (Fin s ⊕ WittSubspaceStruct6 r a ξ) ℤ)) P := by
      induction P using MvPolynomial.induction_on with
      | C z => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p m h => simp only [map_mul, rename_X, aeval_X, h]
    rw [he]
    have hp : (fun m => core_arithmetic_nonempty_lem S ξ (Sum.inl m)) = S.combinatorics_graph_eq_of_finrank_lem := funext fun _ => rfl
    rw [deriv_sum_eq_of_mvpoly_poly_lem_128]
    simp only [aeval_X, mvpoly_poly_deriv_eq_lem_208, hp]
  have hs : mvpolyPolyDerivDef_24 (core_arithmetic_nonempty_lem S ξ) v (IsIdealCardAbsExistsPred S ξ i) = v (.inr (.inl i)) := by
    rw [IsIdealCardAbsExistsPred, polynomial_rings_eq_of_mvpoly_poly_lem_518, mvpoly_poly_deriv_eq_lem_208, polynomial_rings_eq_zero_lem_38, sub_zero]
  simp only [mvpolyPolyDef_978, MatrixLinearNs108, Polynomial.sum_def, sum_mem_of_mvpoly_poly_lem_70, polynomial_rings_eq_of_mvpoly_poly_lem_1374, polynomial_rings_eq_of_mvpoly_poly_lem_16, hr, hs,
    map_pow, matrix_linear_eq_of_mvpoly_poly_lem_154, mvpoly_poly_eq_lem_760, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc]
  ring

private theorem sum_eq_lem_698 (v : Fin s ⊕ WittSubspaceStruct6 r a ξ → ℚ) (l : Fin d) :
    mvpolyPolyDerivDef_24 (core_arithmetic_nonempty_lem S ξ) v (mvpolyPolySumDef_74 S ξ l) =
      ∑ k, (S.scale : ℚ) * S.right l (.inl k) * v (.inl k) + ∑ i,
          (S.right l (.inr i) : ℚ) * v (.inr (.inl i)) := by
  simp only [mvpolyPolySumDef_74, IsIdealCardAbsExistsPred, polynomial_rings_eq_of_mvpoly_poly_lem_1148, sum_mem_of_mvpoly_poly_lem_70, mvpoly_poly_eq_lem_962, polynomial_rings_eq_of_mvpoly_poly_lem_518, mvpoly_poly_deriv_eq_lem_208,
    polynomial_rings_eq_zero_lem_38, sub_zero]
  push_cast
  rfl

private theorem matrix_linear_eq_zero_of_tot_deg_lem {c : ℕ} (hξ : ∀ i, (ξ i).totalDegree ≤ c) (i : WittSubspaceStruct6 r a ξ) :
    aeval (core_arithmetic_nonempty_lem S ξ) (mvpolyPolyDef_368 S ξ c i) = 0 := by
  rcases i with i | _ | k
  · exact matrix_linear_eq_zero_lem_626 S ξ i
  · simp [mvpolyPolyDef_368, core_arithmetic_nonempty_lem]
  · simp only [mvpolyPolyDef_368, map_sub, map_mul, aeval_C, aeval_X, polynomial_rings_eq_of_mvpoly_poly_lem_232, matrix_linear_eq_zero_lem_724, core_arithmetic_nonempty_lem]
    rw [show (fun l => (S.scale : ℚ) * a l) = fun l => algebraMap ℤ ℚ S.scale * a l from rfl,
      polynomial_rings_eq_of_mvpoly_poly_lem_304 _ (hξ k.1)]
    simp

private theorem deriv_sum_eq_lem_16 (c : ℕ) (v : Fin s ⊕ WittSubspaceStruct6 r a ξ → ℚ) (k : PolynomialRingsStruct324 a ξ) :
    mvpolyPolyDerivDef_24 (core_arithmetic_nonempty_lem S ξ) v (mvpolyPolyDef_368 S ξ c (.inr (.inr k))) =
      (S.scale : ℚ) ^ c * v (.inr (.inr (.inr k))) - ∑ l, aeval (fun m => (S.scale : ℚ) * a m)
        (pderiv l (PolynomialRingsNs592.IsMvpolyPolySuppLePred16 S.scale c (ξ k.1))) * mvpolyPolyDerivDef_24 (core_arithmetic_nonempty_lem S ξ) v (mvpolyPolySumDef_74 S
            ξ l) := by
  simp only [mvpolyPolyDef_368, polynomial_rings_eq_of_mvpoly_poly_lem_518, mvpoly_poly_eq_lem_962, mvpoly_poly_deriv_eq_lem_208, deriv_sum_eq_of_mvpoly_poly_lem_128, matrix_linear_eq_zero_lem_724]
  push_cast
  rfl

private theorem matrix_linear_eq_lem_12816 (w : Fin s → Fin r → ℚ) (hq : S.scale ≠ 0) (j : Fin s)
    (l : Fin d) :
    mvpolyPolyDerivDef_24 (core_arithmetic_nonempty_lem S ξ) (tangent_2 S ξ w j) (mvpolyPolySumDef_74 S ξ l) = S.scale * sumDef_548 S w j l := by
  rw [sum_eq_lem_698]
  simp only [tangent_2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    sumDef_548, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (S.scale : ℚ) ≠ 0 := by exact_mod_cast hq
  field_simp

private theorem matrix_linear_eq_zero_of_tot_deg_lem_2 {c : ℕ} (w : Fin s → Fin r → ℚ) (hS : PolynomialRingsLinearNs S w)
    (hq : S.scale ≠ 0)
    (hξ : ∀ i, (ξ i).totalDegree ≤ c) (j : Fin s) (i : WittSubspaceStruct6 r a ξ) :
    mvpolyPolyDerivDef_24 (core_arithmetic_nonempty_lem S ξ) (tangent_2 S ξ w j) (mvpolyPolyDef_368 S ξ c i) = 0 := by
  rcases i with i | _ | k
  · rw [mvpolyPolyDef_368, deriv_sum_eq_lem_6, deriv_eq_of_mvpoly_poly_lem_192]
    simp only [tangent_2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [add_comm]
    exact (hS i).2 j
  · rw [mvpolyPolyDef_368, polynomial_rings_eq_of_mvpoly_poly_lem_518, mvpoly_poly_deriv_eq_lem_208, polynomial_rings_eq_zero_lem_38]
    simp [tangent_2]
  · rw [deriv_sum_eq_lem_16]
    simp only [matrix_linear_eq_lem_12816 S ξ w hq]
    rw [deriv_sum_eq_of_mvpoly_poly_lem_28 _ (hξ k.1)]
    simp [tangent_2]

private theorem deriv_eq_lem_100 (c : ℕ) (i j : WittSubspaceStruct6 r a ξ) :
    aeval (core_arithmetic_nonempty_lem S ξ) (pderiv (.inr j) (mvpolyPolyDef_368 S ξ c i)) =
      mvpolyPolyDerivDef_24 (core_arithmetic_nonempty_lem S ξ) (fun l => if l = .inr j then 1 else 0) (mvpolyPolyDef_368 S ξ c i) :=
  (deriv_eq_of_mvpoly_poly_lem_180 _ _ _).symm

private theorem matrix_linear_ne_zero_lem_72 (c : ℕ) (w : Fin s → Fin r → ℚ) (hS : PolynomialRingsLinearNs S w)
    (hq : S.scale ≠ 0) :
    aeval (core_arithmetic_nonempty_lem S ξ) (PolynomialRingsNs1930.WittSubspaceNs138.matrixDetDerivDef (mvpolyPolyDef_368 S ξ c)) ≠ 0 := by
  rw [PolynomialRingsNs1930.WittSubspaceNs138.matrixDetDerivDef, AlgHom.map_det]
  set M := (aeval (core_arithmetic_nonempty_lem S ξ)).mapMatrix
      (Matrix.of fun i j => pderiv (.inr j) (mvpolyPolyDef_368 S ξ c i)) with h_step_hyp_22732
  have hM : ∀ i j, M i j = mvpolyPolyDerivDef_24 (core_arithmetic_nonempty_lem S ξ) (fun l => if l = .inr j then 1 else 0)
      (mvpolyPolyDef_368 S ξ c i) := by
    intro i j
    rw [h_step_hyp_22732, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, deriv_eq_lem_100]
  have h12 : M.toBlocks₁₂ = 0 := by
    ext i j
    simp [Matrix.toBlocks₁₂, hM, mvpolyPolyDef_368, deriv_sum_eq_lem_6, Polynomial.sum_def]
  have h_step_hyp_13094 : M.toBlocks₁₁ = Matrix.diagonal (MatrixLinearNs108 S) := by
    ext i j
    simp [Matrix.toBlocks₁₁, hM, mvpolyPolyDef_368, deriv_sum_eq_lem_6, Polynomial.sum_def,
        Matrix.diagonal_apply]
  have h_step_hyp_50038 : M.toBlocks₂₂.toBlocks₁₂ = 0 := by
    ext i j
    simp only [Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.of_apply, hM, mvpolyPolyDef_368, polynomial_rings_eq_of_mvpoly_poly_lem_518,
      mvpoly_poly_deriv_eq_lem_208, polynomial_rings_eq_zero_lem_38]
    simp
  have h_step_hyp_5866 : M.toBlocks₂₂.toBlocks₁₁ = 1 := by
    ext i j
    simp only [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.of_apply, hM, mvpolyPolyDef_368, polynomial_rings_eq_of_mvpoly_poly_lem_518,
      mvpoly_poly_deriv_eq_lem_208, polynomial_rings_eq_zero_lem_38]
    simp
  have h_step_hyp_55168 : M.toBlocks₂₂.toBlocks₂₂ = Matrix.diagonal fun _ => (S.scale : ℚ) ^ c := by
    ext i j
    simp only [Matrix.toBlocks₂₂, Matrix.of_apply, hM, deriv_sum_eq_lem_16, sum_eq_lem_698]
    simp [Matrix.diagonal_apply]
  rw [← Matrix.fromBlocks_toBlocks M, h12, Matrix.det_fromBlocks_zero₁₂, h_step_hyp_13094, Matrix.det_diagonal,
    ← Matrix.fromBlocks_toBlocks M.toBlocks₂₂, h_step_hyp_50038, Matrix.det_fromBlocks_zero₁₂, h_step_hyp_5866, h_step_hyp_55168,
    Matrix.det_one, Matrix.det_diagonal, one_mul]
  have hq' : (S.scale : ℚ) ≠ 0 := by exact_mod_cast hq
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
      (Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ hq')
  rw [deriv_eq_of_mvpoly_poly_lem_192]
  exact (hS i).1

private theorem tot_deg_le_lem_224 (i : Fin r) : (shift S i).natAbs ≤ 1 := by
  unfold shift
  split_ifs <;> simp

private theorem tot_deg_le_lem_142 (i : Fin r) : (IsIdealCardAbsExistsPred S ξ i).totalDegree ≤ 1 ∧
    ExplicitBounds.mvpolyPolySuppDef_48 (IsIdealCardAbsExistsPred S ξ i) ≤ 2 := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (by rw [totalDegree_C]; omega)),
    (mvpoly_poly_card_le_lem_22 _ _).trans ?_⟩
  rw [mvpoly_poly_eq_lem_168, mvpoly_poly_eq_lem_286]
  have := tot_deg_le_lem_224 S i
  omega

private theorem tot_deg_le_lem_196 (hY : 2 ≤ Y) (i : Fin r) :
    (mvpolyPolyDef_978 S ξ i).totalDegree ≤ 2 * b ∧ ExplicitBounds.mvpolyPolySuppDef_48 (mvpolyPolyDef_978 S ξ i) ≤ Y ^ (3 * b) := by
  have mvpoly_poly_submodule_exists_lem_6 := (S.prop_fld_488 i).2.1
  have hk : ∀ k ∈ (S.eqn i).support, k ≤ b :=
      fun k hk => (Polynomial.le_natDegree_of_mem_supp k hk).trans mvpoly_poly_submodule_exists_lem_6.1
  have h_coeff_eq_hyp_48 := tot_deg_le_lem_142 S ξ i
  rw [mvpolyPolyDef_978, Polynomial.sum_def]
  constructor
  · refine tot_deg_sum_le_of_mvpoly_poly_lem_14 _ _ fun k hk' => (totalDegree_mul _ _).trans ?_
    have h1 := (totalDegree_rename_le (Sum.inl : Fin s → Fin s ⊕ WittSubspaceStruct6 r a ξ)
        ((S.eqn i).coeff k)).trans (mvpoly_poly_submodule_exists_lem_6.2 k).1
    have h2 := (totalDegree_pow (IsIdealCardAbsExistsPred S ξ i) k).trans (Nat.mul_le_mul_left k h_coeff_eq_hyp_48.1)
    have := hk k hk'
    omega
  · have hcard : (S.eqn i).support.card ≤ b + 1 :=
      (Finset.card_le_card Polynomial.supp_subset_range_natDegree_succ).trans (by simp [mvpoly_poly_submodule_exists_lem_6.1])
    refine (card_sum_le_of_mvpoly_poly_lem_4 _ _ (B := Y ^ b * Y ^ b) fun k hk' => ?_).trans ?_
    · refine (ExplicitBounds.mvpoly_poly_le_lem_272 _ _).trans (Nat.mul_le_mul ?_ ?_)
      · rw [polynomial_rings_eq_of_mvpoly_poly_lem_1322 Sum.inl_injective]
        exact (mvpoly_poly_submodule_exists_lem_6.2 k).2
      · exact (ExplicitBounds.mvpoly_poly_le_lem_182 _ _).trans ((Nat.pow_le_pow_left (h_coeff_eq_hyp_48.2.trans hY) k).trans
          (Nat.pow_le_pow_right (by omega) (hk k hk')))
    · have hb : b + 1 ≤ Y ^ b := Nat.succ_le_of_lt
          (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hY b))
      calc _ ≤ Y ^ b * (Y ^ b * Y ^ b) := Nat.mul_le_mul_right _ (hcard.trans hb)
        _ = Y ^ (3 * b) := by ring

private theorem tot_deg_le_lem_198 (hY : 2 ≤ Y) (hd : s + r = d) (hb : d ≤ b) (l : Fin d) :
    (mvpolyPolySumDef_74 S ξ l).totalDegree ≤ 1 ∧ ExplicitBounds.mvpolyPolySuppDef_48 (mvpolyPolySumDef_74 S ξ l) ≤ Y ^ (3 * b + 1) := by
  have hq := S.prop_fld_222.2
  have hR := S.inv.2.2.2
  have h_le_hyp_1480 : 1 ≤ Y ^ b := Nat.one_le_pow _ _ (by omega)
  constructor
  · refine (totalDegree_add _ _).trans (max_le
      (tot_deg_sum_le_of_mvpoly_poly_lem_14 _ _ fun k _ => mvpoly_poly_tot_deg_le_lem_136 _ _)
      (tot_deg_sum_le_of_mvpoly_poly_lem_14 _ _ fun i _ => (totalDegree_mul _ _).trans ?_))
    rw [totalDegree_C, zero_add]
    exact (tot_deg_le_lem_142 S ξ i).1
  · have h1 : ExplicitBounds.mvpolyPolySuppDef_48 (∑ k, C (S.scale * S.right l (.inl k)) * X (.inl k) :
        MvPolynomial (Fin s ⊕ WittSubspaceStruct6 r a ξ) ℤ) ≤ s * (2 * (Y ^ b * Y ^ b)) := by
      refine (card_sum_le_of_mvpoly_poly_lem_4 _ _ (B := 2 * (Y ^ b * Y ^ b)) fun k _ => ?_).trans (by simp)
      rw [mvpoly_poly_tot_deg_le_lem_64, Int.natAbs_mul]
      have := hR l (.inl k)
      nlinarith [Nat.mul_le_mul hq this]
    have h2 : ExplicitBounds.mvpolyPolySuppDef_48 (∑ i, C (S.right l (.inr i)) * IsIdealCardAbsExistsPred S ξ i) ≤ r * (2 * (Y ^ b * Y ^
        b)) := by
      refine (card_sum_le_of_mvpoly_poly_lem_4 _ _ (B := 2 * (Y ^ b * Y ^ b)) fun i _ => ?_).trans (by simp)
      refine (ExplicitBounds.mvpoly_poly_le_lem_272 _ _).trans ?_
      rw [mvpoly_poly_eq_lem_168]
      have h3 := (tot_deg_le_lem_142 S ξ i).2
      have h4 := hR l (.inr i)
      nlinarith [Nat.mul_le_mul h4 h3]
    refine (ExplicitBounds.mvpoly_poly_supp_le_lem_46 _ _).trans ?_
    have h_step_hyp_55956 : d ≤ Y ^ b := hb.trans (ExplicitBounds.abs_le_lem_1302 hY b)
    calc _ ≤ s * (2 * (Y ^ b * Y ^ b)) + r * (2 * (Y ^ b * Y ^ b)) := add_le_add h1 h2
      _ = d * (2 * (Y ^ b * Y ^ b)) := by rw [← hd]; ring
      _ ≤ Y ^ b * (Y * (Y ^ b * Y ^ b)) := Nat.mul_le_mul h_step_hyp_55956 (Nat.mul_le_mul_right _ hY)
      _ = Y ^ (3 * b + 1) := by ring

private theorem tot_deg_le_of_mvpoly_poly_lem_76 (hY : 2 ≤ Y) (hd : s + r = d) (hb : d ≤ b) {c : ℕ}
    (P : MvPolynomial (Fin d) ℤ)
    (hP : WittSubspaceNs940.ConvexMeasurePermNs 2 c P) :
    (aeval (mvpolyPolySumDef_74 S ξ) (PolynomialRingsNs592.IsMvpolyPolySuppLePred16 S.scale c P)).totalDegree ≤ c ∧
      ExplicitBounds.mvpolyPolySuppDef_48 (aeval (mvpolyPolySumDef_74 S ξ) (PolynomialRingsNs592.IsMvpolyPolySuppLePred16 S.scale c P)) ≤ Y ^ (c + b * c + (3
          * b + 1) * c) := by
  have hq := S.prop_fld_222.2
  have h_le_hyp_1480 : 1 ≤ Y ^ b := Nat.one_le_pow _ _ (by omega)
  have hL : ∀ l, WittSubspaceNs940.ConvexMeasurePermNs (Y ^ (3 * b + 1)) 1 (mvpolyPolySumDef_74 S ξ l) := fun l => by
    have := tot_deg_le_lem_198 S ξ hY hd hb l
    exact ⟨this.1, by rw [pow_one]; exact this.2⟩
  have hm : ∀ m ∈ P.support, (m.sum fun _ e => e) ≤ c := fun m hm => (le_totalDegree hm).trans hP.1
  simp only [PolynomialRingsNs592.IsMvpolyPolySuppLePred16, map_sum]
  constructor
  · exact tot_deg_sum_le_of_mvpoly_poly_lem_14 _ _ fun m hm' =>
        (WittSubspaceNs940.tot_deg_le_of_mvpoly_poly_lem_138 _ hL m _).1.trans ((one_mul _).le.trans (hm m hm'))
  · refine (ExplicitBounds.sum_le_of_mvpoly_poly_lem_54 _ _).trans ?_
    calc _ ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * (Y ^ (b * c) * Y ^ ((3 * b + 1) * c)) :=
          Finset.sum_le_sum fun m hm' => by
            refine (WittSubspaceNs940.tot_deg_le_of_mvpoly_poly_lem_138 _ hL m _).2.trans ?_
            rw [Int.natAbs_mul, Int.natAbs_pow, mul_assoc]
            refine Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ ?_)
            · calc S.scale.natAbs ^ (c - m.sum fun _ e => e) ≤ (Y ^ b) ^ (c - m.sum fun _ e => e) :=
                    Nat.pow_le_pow_left hq _
                _ ≤ (Y ^ b) ^ c := Nat.pow_le_pow_right h_le_hyp_1480 (Nat.sub_le _ _)
                _ = Y ^ (b * c) := (pow_mul _ _ _).symm
            · rw [one_mul, ← pow_mul]
              exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (hm m hm'))
      _ = ExplicitBounds.mvpolyPolySuppDef_48 P * (Y ^ (b * c) * Y ^ ((3 * b + 1) * c)) := by rw [ExplicitBounds.mvpolyPolySuppDef_48, Finset.sum_mul]
      _ ≤ Y ^ c * (Y ^ (b * c) * Y ^ ((3 * b + 1) * c)) :=
          Nat.mul_le_mul_right _ (hP.2.trans (Nat.pow_le_pow_left hY c))
      _ = Y ^ (c + b * c + (3 * b + 1) * c) := by ring

private theorem matrix_linear_prop_lem_2026 (hY : 2 ≤ Y) (hd : s + r = d) (hb : d ≤ b) {c : ℕ}
    (hξ : ∀ i, WittSubspaceNs940.ConvexMeasurePermNs 2 c (ξ i))
    (i : WittSubspaceStruct6 r a ξ) : WittSubspaceNs940.ConvexMeasurePermNs Y (4 * (c + 1) * (b + 1)) (mvpolyPolyDef_368 S ξ c i) := by
  have hT : ∀ {e : ℕ}, e ≤ 4 * (c + 1) * (b + 1) → Y ^ e ≤ Y ^ (4 * (c + 1) * (b + 1)) :=
    fun h => Nat.pow_le_pow_right (by omega) h
  rcases i with i | _ | k
  · have h := tot_deg_le_lem_196 S ξ hY i
    exact ⟨h.1.trans (by nlinarith), h.2.trans (hT (by nlinarith))⟩
  · refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by nlinarith))
      (by rw [totalDegree_C]; omega)), (mvpoly_poly_card_le_lem_22 _ _).trans ?_⟩
    rw [mvpoly_poly_eq_lem_168, mvpoly_poly_eq_lem_286]
    refine le_trans ?_ (hT (e := 2) (by nlinarith))
    have : (2 : ℤ).natAbs = 2 := rfl
    rw [this]
    nlinarith
  · have h := tot_deg_le_of_mvpoly_poly_lem_76 S ξ hY hd hb _ (hξ k.1)
    have hq := S.prop_fld_222.2
    refine ⟨(totalDegree_sub _ _).trans (max_le ((mvpoly_poly_tot_deg_le_lem_136 _ _).trans (by nlinarith))
      (h.1.trans (by nlinarith))), (mvpoly_poly_card_le_lem_22 _ _).trans ?_⟩
    rw [mvpoly_poly_tot_deg_le_lem_64, Int.natAbs_pow]
    set E := c + b * c + (3 * b + 1) * c
    have h1 : S.scale.natAbs ^ c ≤ Y ^ E := (Nat.pow_le_pow_left hq c).trans (by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by simp only [E]; nlinarith))
    calc _ ≤ Y ^ E + Y ^ E := add_le_add h1 h.2
      _ ≤ Y ^ (E + 1) := by rw [pow_succ]; nlinarith
      _ ≤ _ := hT (by simp only [E]; nlinarith)

private theorem abs_ne_zero_lem_314 (hc : ∀ i, S.combinatorics_graph_eq_of_finrank_lem i ≠ 0) (l : Fin s ⊕ WittSubspaceStruct6 r a ξ) :
    core_arithmetic_nonempty_lem S ξ l ≠ 0 := by
  rcases l with j | i | _ | k
  · exact hc j
  · simp only [core_arithmetic_nonempty_lem, shift]
    split_ifs with h <;> simp [h]
  · simp [core_arithmetic_nonempty_lem]
  · exact k.2

private theorem mvpoly_poly_tot_deg_le_lem_46 (hY : 2 ≤ Y) (hb : d ≤ b) {c : ℕ} (hξ : ∀ i, WittSubspaceNs940.ConvexMeasurePermNs 2 c (ξ i))
    (l : Fin s ⊕ WittSubspaceStruct6 r a ξ) :
    ∃ P : MvPolynomial (Fin d) ℤ, P.totalDegree ≤ c + 1 ∧ ExplicitBounds.mvpolyPolySuppDef_48 P ≤ Y ^ (c + 3 * b + 1) ∧
      core_arithmetic_nonempty_lem S ξ l = aeval a P := by
  have hL := S.inv.2.2.1
  have hq := S.prop_fld_222.2
  have h_step_hyp_55956 : d ≤ Y ^ b := hb.trans (ExplicitBounds.abs_le_lem_1302 hY b)
  have h_le_hyp_1480 : 1 ≤ Y ^ b := Nat.one_le_pow _ _ (by omega)
  have hmono : ∀ {e : ℕ}, e ≤ c + 3 * b + 1 → Y ^ e ≤ Y ^ (c + 3 * b + 1) :=
    fun h => Nat.pow_le_pow_right (by omega) h
  rcases l with j | i | _ | k
  · refine ⟨∑ l, C (S.left (.inl j) l) * X l,
      tot_deg_sum_le_of_mvpoly_poly_lem_14 _ _ fun l _ => (mvpoly_poly_tot_deg_le_lem_136 _ _).trans (by omega), ?_, ?_⟩
    · refine (card_sum_le_of_mvpoly_poly_lem_4 _ _ (B := Y ^ b)
          fun l _ => by rw [mvpoly_poly_tot_deg_le_lem_64]; exact hL _ _).trans ?_
      simp only [Finset.card_univ, Fintype.card_fin]
      calc d * Y ^ b ≤ Y ^ b * Y ^ b := Nat.mul_le_mul_right _ h_step_hyp_55956
        _ = Y ^ (2 * b) := by ring
        _ ≤ _ := hmono (by omega)
    · simp [core_arithmetic_nonempty_lem, WittSubspaceNs940.MatrixLinearStateNs.combinatorics_graph_eq_of_finrank_lem]
  · refine ⟨∑ l, C (S.scale * S.left (.inr i) l) * X l + C (shift S i), ?_, ?_, ?_⟩
    · exact (totalDegree_add _ _).trans (max_le (tot_deg_sum_le_of_mvpoly_poly_lem_14 _ _ fun l _ =>
        (mvpoly_poly_tot_deg_le_lem_136 _ _).trans (by omega)) (by rw [totalDegree_C]; omega))
    · refine (ExplicitBounds.mvpoly_poly_supp_le_lem_46 _ _).trans ?_
      rw [mvpoly_poly_eq_lem_168]
      have h1 : ExplicitBounds.mvpolyPolySuppDef_48 (∑ l, C (S.scale * S.left (.inr i) l) * X l : MvPolynomial (Fin d) ℤ) ≤
          d * (Y ^ b * Y ^ b) := by
        refine (card_sum_le_of_mvpoly_poly_lem_4 _ _ (B := Y ^ b * Y ^ b) fun l _ => ?_).trans (by simp)
        rw [mvpoly_poly_tot_deg_le_lem_64, Int.natAbs_mul]
        exact Nat.mul_le_mul hq (hL _ _)
      have h2 := tot_deg_le_lem_224 S i
      have h3 : d * (Y ^ b * Y ^ b) ≤ Y ^ b * (Y ^ b * Y ^ b) := Nat.mul_le_mul_right _ h_step_hyp_55956
      have h4 : 1 ≤ Y ^ b * (Y ^ b * Y ^ b) := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc _ ≤ Y ^ b * (Y ^ b * Y ^ b) + Y ^ b * (Y ^ b * Y ^ b) := by omega
        _ ≤ Y * (Y ^ b * (Y ^ b * Y ^ b)) := by nlinarith
        _ = Y ^ (3 * b + 1) := by ring
        _ ≤ _ := hmono (by omega)
    · simp [core_arithmetic_nonempty_lem, mvpolyPolyDef_66, Finset.mul_sum, mul_assoc]
  · refine ⟨C 2, by rw [totalDegree_C]; omega, ?_, by simp [core_arithmetic_nonempty_lem]⟩
    rw [mvpoly_poly_eq_lem_168]
    calc (2 : ℤ).natAbs = 2 := rfl
      _ ≤ Y := hY
      _ = Y ^ 1 := (pow_one Y).symm
      _ ≤ _ := hmono (by omega)
  · exact ⟨ξ k.1, (hξ k.1).1.trans (by omega),
      (hξ k.1).2.trans ((Nat.pow_le_pow_left hY c).trans (hmono (by omega))), rfl⟩

end System

theorem matrix_linear_eq_lem_10878 : MvpolyPolyMatrixStruct52 := by
  intro Y b c s r d N a S w ξ hY hd hb hS hξ hc
  have hq := S.prop_fld_222.1
  have IsPolyCoeffNatDegLePred6 : ∀ i, (ξ i).totalDegree ≤ c := fun i => (hξ i).1
  let e : WittSubspaceStruct6 r a ξ ≃ Fin (Fintype.card (WittSubspaceStruct6 r a ξ)) := Fintype.equivFin _
  let σ : Fin s ⊕ WittSubspaceStruct6 r a ξ ≃ Fin s ⊕ Fin (Fintype.card (WittSubspaceStruct6 r a ξ)) :=
      Equiv.sumCongr (Equiv.refl _) e
  have hσ : (core_arithmetic_nonempty_lem S ξ ∘ σ.symm) ∘ σ = core_arithmetic_nonempty_lem S ξ := funext fun u => by simp
  refine ⟨Fintype.card (WittSubspaceStruct6 r a ξ), fun i => rename σ (mvpolyPolyDef_368 S ξ c (e.symm i)),
    core_arithmetic_nonempty_lem S ξ ∘ σ.symm, Matrix.of fun j u => tangent_2 S ξ w j (σ.symm u), fun k =>
    σ (.inr (.inr (.inr k))), Fintype.card_pos_iff.2 ⟨.inr (.inl ())⟩, ?_, fun i => ⟨?_, ?_⟩, ?_,
    fun l => abs_ne_zero_lem_314 S ξ hc _,
    ⟨fun j u => by simp [σ, tangent_2], fun j i => ?_⟩, fun i => by simp [σ, core_arithmetic_nonempty_lem],
    fun k => ⟨by simp [σ, core_arithmetic_nonempty_lem], fun j => by simp [σ, tangent_2]⟩, fun l =>
        mvpoly_poly_tot_deg_le_lem_46 S ξ hY hb hξ (σ.symm l)⟩
  · have := Fintype.card_subtype_le (fun i : Fin N => aeval a (ξ i) ≠ 0)
    simp only [WittSubspaceStruct6, PolynomialRingsStruct324, Fintype.card_sum, Fintype.card_unit,
        Fintype.card_fin] at this ⊢
    omega
  · have h := matrix_linear_prop_lem_2026 S ξ hY hd hb hξ (e.symm i)
    exact ⟨(totalDegree_rename_le _ _).trans h.1, (polynomial_rings_eq_of_mvpoly_poly_lem_1322 σ.injective _).le.trans h.2⟩
  · rw [aeval_rename, hσ]
    exact matrix_linear_eq_zero_of_tot_deg_lem S ξ IsPolyCoeffNatDegLePred6 (e.symm i)
  · have key : aeval (core_arithmetic_nonempty_lem S ξ ∘ σ.symm)
        (PolynomialRingsNs1930.WittSubspaceNs138.matrixDetDerivDef fun i => rename σ (mvpolyPolyDef_368 S ξ c (e.symm i))) =
            aeval (core_arithmetic_nonempty_lem S ξ) (PolynomialRingsNs1930.WittSubspaceNs138.matrixDetDerivDef (mvpolyPolyDef_368 S ξ c)) := by
      rw [PolynomialRingsNs1930.WittSubspaceNs138.matrixDetDerivDef, PolynomialRingsNs1930.WittSubspaceNs138.matrixDetDerivDef, AlgHom.map_det,
        AlgHom.map_det, ← Matrix.det_submatrix_equiv_self e.symm]
      congr 1
      ext i j
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply]
      have : (Sum.inr j : Fin s ⊕ Fin (Fintype.card (WittSubspaceStruct6 r a ξ))) = σ (.inr (e.symm j)) := by
        simp [σ]
      rw [this, pderiv_rename σ.injective, aeval_rename, hσ]
    rw [key]
    exact matrix_linear_ne_zero_lem_72 S ξ c w hS hq
  · rw [← Equiv.sum_comp σ]
    simp only [pderiv_rename σ.injective, aeval_rename, hσ, Matrix.of_apply, Equiv.symm_apply_apply]
    exact matrix_linear_eq_zero_of_tot_deg_lem_2 S ξ w hS hq IsPolyCoeffNatDegLePred6 j (e.symm i)

end ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338
