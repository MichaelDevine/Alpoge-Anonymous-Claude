import Proofs.MatrixLinear.CoreArithmeticNs2628MatrixAbsLe
import Proofs.MatrixLinear.MatrixLinearNs26MatrixEqZero
set_option autoImplicit false
noncomputable section
namespace CanonicalHeights.P.CombinatoricsGraphNs624
open Matrix TorsionPoints TorsionPoints.P.CoreArithmeticNs2628
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 artinGaloisDef_1040 absDef_314 artinGaloisDef_132)
open Fintype (card)

theorem combinatorics_graph_eq_of_matrix_lem_144 {ι : Type} [Fintype ι] {g g' b E F : Matrix ι ι ℤ} (h : g * F * gᵀ = F) (h' : g'ᵀ * E * g' = E) :
    (F * ((g' * b * g)ᵀ * E * (g' * b * g))).trace = (F * (bᵀ * E * b)).trace := by
  have : F * ((g' * b * g)ᵀ * E * (g' * b * g)) = F * gᵀ * (bᵀ * (g'ᵀ * E * g') * b) * g := by
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [this, h', trace_mul_cycle, ← Matrix.mul_assoc g, h]

theorem conj {A : Type} [Monoid A] {g g' b j j' : A} (e1 : g * j = j' * g) (e2 : g' * j' = j * g') (c : b * j' = j' * b) :
    g' * b * g * j = j * (g' * b * g) := by
  rw [mul_assoc, e1, ← mul_assoc, mul_assoc g', c, ← mul_assoc, e2]
  simp only [mul_assoc]

theorem gen (artin_galois_eq_lem_6830 : IsArtinGaloisExistsPred522) (card_le_lem_176 : IsCoreArithmeticLePred84) (matrix_linear_iff_of_submodule_lem_24 : MatrixStruct20) (matrix_linear_eq_lem_2562 : MatrixStruct104) (adj : IsMatrixLinearEqZeroPred12) (num : CoreArithmeticNs938) {h R : ℕ} {k : MatrixLinearNs2372.MatrixLinearNs1854.AlgClosureLoc10} {W : ArtinGaloisNs1088 h}
    (sc : Sc h R) (fd : FiniteDimensional ℚ k) (matrix_linear_eventually_lem_124 : Over k W) (a : AbelianHeightsNs14 h ℤ) (ha : IsAbsPropPred2 ℝ a * -artinGaloisDef_132 W = -artinGaloisDef_132 W * IsAbsPropPred2 ℝ a) :
    a ∈ AddSubgroup.closure {b : AbelianHeightsNs14 h ℤ | IsAbsPropPred2 ℝ b * -artinGaloisDef_132 W = -artinGaloisDef_132 W * IsAbsPropPred2 ℝ b ∧
      (J (Fin h) ℤ * (bᵀ * -J (Fin h) ℤ * b)).trace ≤ tensorPower 99 R (Module.finrank ℚ k)} := by
  obtain ⟨γ, 𝔥, red, adm, matrix_linear_le_lem_2338⟩ := artin_galois_eq_lem_6830 h R k W sc fd matrix_linear_eventually_lem_124
  obtain ⟨matrix_linear_mem_of_mvpoly_poly_lem_134, sc⟩ := sc
  obtain ⟨-, rR, hR⟩ := sc h le_rfl
  have core : Core (MatrixLinearNs2372.arithmeticAction γ.1 W) _ := ⟨red, card_le_lem_176 h R _ _ 𝔥 matrix_linear_mem_of_mvpoly_poly_lem_134 hR adm matrix_linear_le_lem_2338⟩
  obtain ⟨hact, mvpoly_poly_submodule_exists_lem_6, -, hα⟩ := MatrixLinearNs2372.abelian_heights_eq_lem_1568 h
  have h1 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  have hgi : IsAbsPropPred2 ℝ (γ⁻¹).1 * IsAbsPropPred2 ℝ γ.1 = 1 := by rw [← matrix_eq_lem_372, h1, P.MatrixLinearNs26.matrix_eq_zero_lem_264]
  have hcx : artinGaloisDef_132 (MatrixLinearNs2372.arithmeticAction γ.1 W) = IsAbsPropPred2 ℝ γ.1 * artinGaloisDef_132 W * IsAbsPropPred2 ℝ (γ⁻¹).1 := by
    have := ((hα _ (mvpoly_poly_submodule_exists_lem_6 γ).1).2 W matrix_linear_eventually_lem_124.1).2.1
    rw [← hact] at this
    rw [this, P.MatrixLinearNs26.matrix_linear_eq_lem_7458, Matrix.inv_eq_left_inv hgi]
  clear red adm matrix_linear_le_lem_2338 hact mvpoly_poly_submodule_exists_lem_6 hα
  generalize MatrixLinearNs2372.arithmeticAction γ.1 W = τ at core hcx
  generalize Module.finrank ℚ k = d at core ⊢
  have e1 : IsAbsPropPred2 ℝ γ.1 * -artinGaloisDef_132 W = -artinGaloisDef_132 τ * IsAbsPropPred2 ℝ γ.1 := by
    rw [hcx, Matrix.neg_mul, Matrix.mul_assoc, hgi, Matrix.mul_one, Matrix.mul_neg]
  have e2 : IsAbsPropPred2 ℝ (γ⁻¹).1 * -artinGaloisDef_132 τ = -artinGaloisDef_132 W * IsAbsPropPred2 ℝ (γ⁻¹).1 := by
    rw [hcx, Matrix.mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc, hgi, Matrix.one_mul, Matrix.neg_mul]
  have m := core.1.1
  have c2 : card (artinGaloisDef_1040 h) = h + h := by simp
  have o : IsAbsPropPred2 ℝ (1 : AbelianHeightsNs14 h ℤ) * -artinGaloisDef_132 τ = -artinGaloisDef_132 τ * IsAbsPropPred2 ℝ (1 : AbelianHeightsNs14 h ℤ) := by rw [P.MatrixLinearNs26.matrix_eq_zero_lem_264, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨N, hN, pr, -⟩ := (matrix_linear_iff_of_submodule_lem_24 (artinGaloisDef_1040 h) h R _ τ (-artinGaloisDef_132 τ) matrix_linear_mem_of_mvpoly_poly_lem_134 hR ⟨1, 1, Matrix.mul_one 1, o, o⟩ m).2 core
  have abelianHeightsDef_526 : (0 : ℝ) < MatrixLinearNs2372.N.zmodZmodDef h := Nat.cast_pos.2 (MatrixLinearNs2372.N.abelian_heights_lt_lem_88 h)
  obtain ⟨c', IsSumEqPred54, c0, witt_subspace_eq_lem_3180⟩ := MatrixLinearNs2372.combinatorics_graph_eq_lem_3918 h (1 / MatrixLinearNs2372.N.zmodZmodDef h) (one_div_pos.2 abelianHeightsDef_526) R matrix_linear_mem_of_mvpoly_poly_lem_134 (by omega)
    (by rw [one_div, inv_inv]; exact Nat.cast_le.2 rR)
  have witt_subspace_le_lem_560 := (witt_subspace_eq_lem_3180 τ core.1).1
  rw [← matrix_linear_eq_lem_3952 m] at witt_subspace_le_lem_560
  have matrix_linear_le_lem_2338 := matrix_linear_eq_lem_2562 (artinGaloisDef_1040 h) (CoreArithmeticNs1418.E 2 R) N c' _ _ _ (matrix_linear_mem_of_mvpoly_poly_lem_134.E 2) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 2 (by omega)) c0 IsSumEqPred54 witt_subspace_le_lem_560
    (adj Unit (artinGaloisDef_1040 h) (.matrixMatrixDef_216 (-artinGaloisDef_132 τ)) 1 _ ⊥ (deriv_eq_lem_828 m)).1 pr
  have sumDef_200 : tensorPower 12 (CoreArithmeticNs1418.E 2 R) N ≤ tensorPower 19 R d := by
    rw [tensorPower, CoreArithmeticNs1418.abs_le_lem_1444]
    exact num.1 14 18 19 R N d matrix_linear_mem_of_mvpoly_poly_lem_134 (by omega) (by omega) (hN.trans (num.1 4 17 18 R _ d matrix_linear_mem_of_mvpoly_poly_lem_134 (by omega) (by omega)
      (num.1 9 16 17 R _ d matrix_linear_mem_of_mvpoly_poly_lem_134 (by omega) (by omega) le_rfl)))
  have core_arithmetic_le_lem_1694 := matrix_linear_exists_lem_1464 19 R d
  have h_val_hyp_172 : tensorPower 19 R d ^ 7 ≤ tensorPower 99 R d := ((num.2.1 0 R _ matrix_linear_mem_of_mvpoly_poly_lem_134).2.2 7 (le_trans (by norm_num) matrix_linear_mem_of_mvpoly_poly_lem_134)).2.1.trans
    (num.1 1 19 99 R _ d matrix_linear_mem_of_mvpoly_poly_lem_134 (by omega) (by omega) le_rfl)
  generalize tensorPower 19 R d = Y at sumDef_200 core_arithmetic_le_lem_1694 h_val_hyp_172
  generalize tensorPower 99 R d = Z at h_val_hyp_172 ⊢
  generalize tensorPower 12 (CoreArithmeticNs1418.E 2 R) N = X at sumDef_200 matrix_linear_le_lem_2338
  have MatrixLinearNs1718 : 1 ≤ Y := le_trans (by norm_num) (le_trans matrix_linear_mem_of_mvpoly_poly_lem_134 core_arithmetic_le_lem_1694)
  have abelianHeightsDef_244 : card (artinGaloisDef_1040 h) ≤ Y := by omega
  have matrix_eq_lem_2602 := matrix_linear_le_lem_2338 ((P.MatrixLinearNs26.matrix_linear_iff_of_matrix_lem_2 (.matrixMatrixDef_216 (-artinGaloisDef_132 τ)) (γ.1 * a * (γ⁻¹).1)).2 (by rw [matrix_eq_lem_372, matrix_eq_lem_372]; exact conj e2 e1 ha))
  have matrix_linear_eq_lem_13958 : a = (γ⁻¹).1 * (γ.1 * a * (γ⁻¹).1) * γ.1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [matrix_linear_eq_lem_13958]
  clear matrix_linear_eq_lem_13958
  generalize γ.1 * a * (γ⁻¹).1 = x at matrix_eq_lem_2602
  induction matrix_eq_lem_2602 using AddSubgroup.closure_induction with
  | mem b hb =>
    refine AddSubgroup.subset_closure ⟨by rw [matrix_eq_lem_372, matrix_eq_lem_372]; exact conj e1 e2 hb.1.1, ?_⟩
    rw [combinatorics_graph_eq_of_matrix_lem_144 (SymplecticGroup.mem_iff.1 γ.2) (by
      rw [Matrix.mul_neg, Matrix.neg_mul, SymplecticGroup.mem_iff'.1 (γ⁻¹).2])]
    have mvpoly_poly_eq_lem_1986 : ∀ i l, |b i l| ≤ Y := fun i l => (hb.2 i l).trans (Nat.cast_le.2 sumDef_200)
    have polynomial_rings_eq_lem_4406 := abs_le_of_matrix_lem_26 (p := bᵀ) (fun i l => mvpoly_poly_eq_lem_1986 l i) (fun i l => (abs_le_lem_172 i l).trans (Nat.one_le_cast.2 MatrixLinearNs1718)) mvpoly_poly_eq_lem_1986 abelianHeightsDef_244
    have polynomial_rings_eq_lem_3516 := abs_le_of_matrix_lem_44 (p := J (Fin h) ℤ) (A := 1) (fun i l => by simpa using abs_le_lem_172 i l) polynomial_rings_eq_lem_4406 abelianHeightsDef_244
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => (le_abs_self _).trans (polynomial_rings_eq_lem_3516 i i)).trans ?_
    have : card (artinGaloisDef_1040 h) * (Y * (1 * Y ^ 5)) ≤ Z := (Nat.mul_le_mul_right _ abelianHeightsDef_244).trans ((show _ = Y ^ 7 by ring).trans_le h_val_hyp_172)
    rw [nsmul_eq_mul, Finset.card_univ]
    exact_mod_cast this
  | zero => rw [Matrix.mul_zero, Matrix.zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem hx hy
  | neg x _ hx => rw [Matrix.mul_neg, Matrix.neg_mul]; exact neg_mem hx

end CanonicalHeights.P.CombinatoricsGraphNs624
