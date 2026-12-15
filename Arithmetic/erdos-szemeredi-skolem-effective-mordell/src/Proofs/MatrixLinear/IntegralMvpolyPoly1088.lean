module
public import Proofs.WittSubspace.IntegralPrimeNcardAbs
public import Proofs.WittSubspace.IntegralWittSubspace720

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module AbcStatement Arithmetic2.V.EffectiveForm Corollaries.CoreArithmeticNs1128

def mvpolyPolyDef_1088 : Fin 4 → MvPolynomial (Fin 5 ⊕ Unit ⊕ Fin 4) ℤ :=
  ![MvPolynomial.X (.inr (.inr 0)) ^ 2 - MvPolynomial.X (.inr (.inl ())) ^ 3 -
      MvPolynomial.X (.inl 0) * MvPolynomial.X (.inr (.inl ())) - MvPolynomial.X (.inl 1),
    2 * MvPolynomial.X (.inr (.inr 1)) - 3 * MvPolynomial.X (.inr (.inl ())) ^ 2 - MvPolynomial.X (.inl 0),
    MvPolynomial.X (.inr (.inr 2)) - MvPolynomial.X (.inr (.inl ())) - 1,
    MvPolynomial.X (.inr (.inr 3)) ^ 2 - 2 * MvPolynomial.X (.inr (.inr 3)) + 1 -
      MvPolynomial.X (.inr (.inl ())) ^ 3 - MvPolynomial.X (.inl 0) * MvPolynomial.X (.inr (.inl ())) -
      MvPolynomial.X (.inl 1)]

variable {F : Type} [Field F]

def matrixLinearDef_672 (a b c : F) : Fin 5 → F := ![a, b, c, 6, 4 * a ^ 3 + 27 * b ^ 2]

def matrixLinearDef_1274 (a x y : F) : Unit ⊕ Fin 4 → F :=
  Sum.elim (fun _ => x) ![y, (3 * x ^ 2 + a) / 2, x + 1, y + 1]

def matrixLinearDef_708 (a x y : F) : Unit → Unit ⊕ Fin 4 → F :=
  fun _ => Sum.elim (fun _ => 1) ![(3 * x ^ 2 + a) / (2 * y), 3 * x, 1, (3 * x ^ 2 + a) / (2 * y)]

def matrixLinearDef_1498 : Fin 5 → Unit ⊕ Fin 4 := ![.inl (), .inr 0, .inr 1, .inr 2, .inr 3]

theorem matrix_linear_eq_lem_324 (a x y : F) (i : Fin 5) :
    matrixLinearDef_1274 a x y (matrixLinearDef_1498 i) = wittSubspaceDef_720 a x y i := by
  fin_cases i <;> simp [matrixLinearDef_1274, matrixLinearDef_1498, wittSubspaceDef_720]

theorem matrix_linear_eq_lem_5650 (a x y : F) (i : Fin 5) :
    matrixDetDef_4 (matrixLinearDef_1274 a x y) (matrixLinearDef_708 a x y) (fun _ => matrixLinearDef_1498 i) = IsWittSubspaceExistsPred226 a x y i := by
  rw [matrixDetDef_4, Matrix.det_unique]
  fin_cases i <;> simp [matrixLinearDef_1274, matrixLinearDef_1498, matrixLinearDef_708, IsWittSubspaceExistsPred226]
  · rw [div_div]; ring
  · rw [div_div_eq_mul_div]; ring
  · rw [div_div]

private def MatrixLinearNs2674 {σ : Type} (d s : ℕ) (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ d ∧ ∑ m ∈ P.support, (P.coeff m).natAbs ≤ s

private lemma supp_coeff_le_of_mvpoly_poly_lem_112 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ m ∈ (P + Q).support, ((P + Q).coeff m).natAbs ≤
      ∑ m ∈ P.support, (P.coeff m).natAbs + ∑ m ∈ Q.support, (Q.coeff m).natAbs := by
  classical
  have hP : ∑ m ∈ P.support, (P.coeff m).natAbs = ∑ m ∈ P.support ∪ Q.support, (P.coeff m).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun m _ hm => by
      rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]
  have hQ : ∑ m ∈ Q.support, (Q.coeff m).natAbs = ∑ m ∈ P.support ∪ Q.support, (Q.coeff m).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun m _ hm => by
      rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]
  have hPQ : ∑ m ∈ (P + Q).support, ((P + Q).coeff m).natAbs =
      ∑ m ∈ P.support ∪ Q.support, ((P + Q).coeff m).natAbs :=
    Finset.sum_subset MvPolynomial.support_add fun m _ hm => by
      rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]
  rw [hP, hQ, hPQ, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private lemma MatrixLinearNs2674.add {σ : Type} {d s t : ℕ} {P Q : MvPolynomial σ ℤ} (hP : MatrixLinearNs2674 d s P)
    (hQ : MatrixLinearNs2674 d t Q) : MatrixLinearNs2674 d (s + t) (P + Q) :=
  ⟨(MvPolynomial.totalDegree_add P Q).trans (max_le hP.1 hQ.1),
    (supp_coeff_le_of_mvpoly_poly_lem_112 P Q).trans (Nat.add_le_add hP.2 hQ.2)⟩

private lemma MatrixLinearNs2674.mvpoly_poly_eq_lem_14 {σ : Type} {d s : ℕ} {P : MvPolynomial σ ℤ} (hP : MatrixLinearNs2674 d s P) :
    MatrixLinearNs2674 d s (-P) := by
  refine ⟨(MvPolynomial.totalDegree_neg P).le.trans hP.1, ?_⟩
  simpa [MvPolynomial.support_neg] using hP.2

private lemma MatrixLinearNs2674.core_arithmetic_prop_lem_12 {σ : Type} {d s t : ℕ} {P Q : MvPolynomial σ ℤ} (hP : MatrixLinearNs2674 d s P)
    (hQ : MatrixLinearNs2674 d t Q) : MatrixLinearNs2674 d (s + t) (P - Q) := by
  rw [sub_eq_add_neg]; exact hP.add hQ.mvpoly_poly_eq_lem_14

private lemma supp_coeff_sum_mem_lem_22 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    ∑ n ∈ (MvPolynomial.monomial m c).support, ((MvPolynomial.monomial m c).coeff n).natAbs = c.natAbs := by
  classical
  by_cases hc : c = 0 <;> simp [MvPolynomial.support_monomial, hc]

private lemma mvpoly_poly_prop_lem_172 {σ : Type} {d n : ℕ} (hn : n ≤ d) (i : σ) :
    MatrixLinearNs2674 d 1 (MvPolynomial.X i ^ n : MvPolynomial σ ℤ) := by
  refine ⟨(MvPolynomial.totalDegree_X_pow i n).le.trans hn, ?_⟩
  rw [MvPolynomial.X_pow_eq_monomial, supp_coeff_sum_mem_lem_22]; rfl

private lemma mvpoly_poly_prop_lem_104 {σ : Type} {d : ℕ} (hd : 1 ≤ d) (i : σ) :
    MatrixLinearNs2674 d 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  simpa using mvpoly_poly_prop_lem_172 hd i

private lemma mvpoly_poly_prop_lem_220 {σ : Type} {d : ℕ} (hd : 2 ≤ d) (i j : σ) :
    MatrixLinearNs2674 d 1 (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial σ ℤ) := by
  refine ⟨(MvPolynomial.totalDegree_mul _ _).trans ?_, ?_⟩
  · simpa [MvPolynomial.totalDegree_X] using hd
  · rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, supp_coeff_sum_mem_lem_22]; rfl

private lemma mvpoly_poly_tot_deg_eq_lem_32 {σ : Type} (d : ℕ) : MatrixLinearNs2674 d 1 (1 : MvPolynomial σ ℤ) := by
  refine ⟨MvPolynomial.totalDegree_one.le.trans (Nat.zero_le d), ?_⟩
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply, supp_coeff_sum_mem_lem_22]; rfl

private lemma MatrixLinearNs2674.matrix_linear_prop_of_mvpoly_poly_lem_12 {σ : Type} {d s : ℕ} {P : MvPolynomial σ ℤ} (hP : MatrixLinearNs2674 d s P) :
    MatrixLinearNs2674 d (s + s) (2 * P) := by
  rw [_root_.two_mul]; exact hP.add hP

private lemma MatrixLinearNs2674.matrix_linear_prop_of_mvpoly_poly_lem_234 {σ : Type} {d s : ℕ} {P : MvPolynomial σ ℤ} (hP : MatrixLinearNs2674 d s P) :
    MatrixLinearNs2674 d (s + s + s) (3 * P) := by
  rw [show (3 : MvPolynomial σ ℤ) * P = P + P + P by ring]; exact (hP.add hP).add hP

theorem matrix_linear_le_lem_348 {g : ℕ} (hg : 3 ≤ g) (i : Fin 4) : Bounded2 g (mvpolyPolyDef_1088 i) := by
  have h_dvd_hyp_98 : 8 ≤ 2 ^ g := (show 8 ≤ 2 ^ 3 by norm_num).trans (Nat.pow_le_pow_right two_pos hg)
  suffices h : ∃ s ≤ 8, MatrixLinearNs2674 3 s (mvpolyPolyDef_1088 i) from
    let ⟨s, hs, h⟩ := h; ⟨h.1.trans hg, h.2.trans (hs.trans h_dvd_hyp_98)⟩
  fin_cases i <;> simp only [mvpolyPolyDef_1088]
  · exact ⟨_, by norm_num, (((mvpoly_poly_prop_lem_172 (by norm_num) _).core_arithmetic_prop_lem_12 (mvpoly_poly_prop_lem_172 (by norm_num) _)).core_arithmetic_prop_lem_12
      (mvpoly_poly_prop_lem_220 (by norm_num) _ _)).core_arithmetic_prop_lem_12 (mvpoly_poly_prop_lem_104 (by norm_num) _)⟩
  · exact ⟨_, by norm_num, (((mvpoly_poly_prop_lem_104 (by norm_num) _).matrix_linear_prop_of_mvpoly_poly_lem_12).core_arithmetic_prop_lem_12
      ((mvpoly_poly_prop_lem_172 (by norm_num) _).matrix_linear_prop_of_mvpoly_poly_lem_234)).core_arithmetic_prop_lem_12 (mvpoly_poly_prop_lem_104 (by norm_num) _)⟩
  · exact ⟨_, by norm_num, ((mvpoly_poly_prop_lem_104 (by norm_num) _).core_arithmetic_prop_lem_12 (mvpoly_poly_prop_lem_104 (by norm_num) _)).core_arithmetic_prop_lem_12 (mvpoly_poly_tot_deg_eq_lem_32 _)⟩
  · exact ⟨_, by norm_num, (((((mvpoly_poly_prop_lem_172 (by norm_num) _).core_arithmetic_prop_lem_12 (mvpoly_poly_prop_lem_104 (by norm_num) _).matrix_linear_prop_of_mvpoly_poly_lem_12).add
      (mvpoly_poly_tot_deg_eq_lem_32 _)).core_arithmetic_prop_lem_12 (mvpoly_poly_prop_lem_172 (by norm_num) _)).core_arithmetic_prop_lem_12 (mvpoly_poly_prop_lem_220 (by norm_num) _ _)).core_arithmetic_prop_lem_12
      (mvpoly_poly_prop_lem_104 (by norm_num) _)⟩

private lemma mvpoly_poly_deriv_eq_zero_lem_14 {σ : Type} (i : σ) (n : ℕ) [n.AtLeastTwo] :
    MvPolynomial.pderiv i (no_index (OfNat.ofNat n) : MvPolynomial σ ℤ) = 0 := by
  rw [← map_ofNat MvPolynomial.C n, MvPolynomial.pderiv_C]

theorem matrix_linear_prop_lem_2194 [CharZero F] {a b x y : F} (c : F) (h_mem_hyp_2010 : y ^ 2 = x ^ 3 + a * x + b)
    (hy : y ≠ 0) : IsMatrixLinearEqZeroPred40 mvpolyPolyDef_1088 (matrixLinearDef_672 a b c) (matrixLinearDef_1274 a x y) (matrixLinearDef_708 a x y) := by
  unfold IsMatrixLinearEqZeroPred40
  refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
  · fin_cases i <;> simp [mvpolyPolyDef_1088, matrixLinearDef_672, matrixLinearDef_1274]
    all_goals first | linear_combination h_mem_hyp_2010 | ring
  · have hM : (Matrix.of fun i j => MvPolynomial.aeval (Sum.elim (matrixLinearDef_672 a b c) (matrixLinearDef_1274 a x y))
        (MvPolynomial.pderiv (.inr (.inr j)) (mvpolyPolyDef_1088 i))) = Matrix.diagonal ![2 * y, 2, 1, 2 * y] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [mvpolyPolyDef_1088, matrixLinearDef_672, matrixLinearDef_1274, MvPolynomial.pderiv_X, mvpoly_poly_deriv_eq_zero_lem_14]
      ring
    rw [hM, Matrix.det_diagonal, Fin.prod_univ_four]
    simp [hy]
  · simp [matrixLinearDef_708]
  · fin_cases i <;>
      simp [mvpolyPolyDef_1088, matrixLinearDef_672, matrixLinearDef_1274, matrixLinearDef_708, Fintype.sum_sum_type, Fin.sum_univ_four,
        MvPolynomial.pderiv_X, Pi.single_apply, mvpoly_poly_deriv_eq_zero_lem_14] <;>
      field_simp <;> ring

end Corollaries.Integral
