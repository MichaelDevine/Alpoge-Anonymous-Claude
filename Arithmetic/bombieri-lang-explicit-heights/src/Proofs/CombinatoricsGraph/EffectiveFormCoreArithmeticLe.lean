module
public import Proofs.WittSubspace.EffectiveFormCardLePred42
public import Proofs.PolynomialRings.ArtinGaloisNs2960PolynomialRingsLePart3

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm
open MvPolynomial
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs mvpolyPolySuppDef_48 sum_le_of_mvpoly_poly_lem_54 prod_le_of_mvpoly_poly_lem_6 mvpoly_poly_supp_eq_zero_lem_6 mvpoly_poly_prod_le_lem_10
  polynomial_rings_lt_lem_240)

private theorem core_arithmetic_le_lem_6308 {τ : Type} {a b : ℕ} {P : MvPolynomial τ ℤ} (hP : ConvexMeasurePermNs 2 a P)
    (hab : a ≤ b) : ConvexMeasurePermNs 2 b P :=
  (polynomial_rings_lt_lem_240 τ 2 a b P P le_rfl).1 hP hab

private theorem combinatorics_graph_prop_of_mvpoly_poly_lem_130 {τ : Type} {b : ℕ} {P : MvPolynomial τ ℤ} (hP : ConvexMeasurePermNs 2 b P) :
    ConvexMeasurePermNs 2 b (-P) :=
  (polynomial_rings_lt_lem_240 τ 2 b b P P le_rfl).2.1 hP

private theorem mvpoly_poly_prop_lem_382 {τ : Type} (b : ℕ) :
    ConvexMeasurePermNs 2 b (0 : MvPolynomial τ ℤ) ∧ ConvexMeasurePermNs 2 b (1 : MvPolynomial τ ℤ) :=
  ⟨⟨by simp, by simp [mvpolyPolySuppDef_48]⟩, ⟨by simp, by rw [mvpoly_poly_prod_le_lem_10]; exact Nat.one_le_two_pow⟩⟩

private theorem det_card_prop_of_mvpoly_poly_lem {τ n : Type} [Fintype n] [DecidableEq n] {b : ℕ}
    (M : Matrix n n (MvPolynomial τ ℤ)) (hM : ∀ i j, ConvexMeasurePermNs 2 b (M i j)) :
    ConvexMeasurePermNs 2 (Fintype.card n * b + Fintype.card n * Fintype.card n) M.det := by
  have h_abs_hyp_36 (π : Equiv.Perm n) :
      ConvexMeasurePermNs 2 (Fintype.card n * b) (Equiv.Perm.sign π • ∏ i, M (π i) i) := by
    have hp : ConvexMeasurePermNs 2 (Fintype.card n * b) (∏ i, M (π i) i) := by
      refine ⟨(totalDegree_finsetProd _ _).trans ?_, (prod_le_of_mvpoly_poly_lem_6 _ _).trans ?_⟩
      · have h := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => (hM (π i) i).1
        rwa [Finset.card_univ, smul_eq_mul] at h
      · rw [mul_comm, pow_mul]
        have h := Finset.prod_le_pow_card Finset.univ _ _ fun i _ => (hM (π i) i).2
        rwa [Finset.card_univ] at h
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h]
    · simpa using hp
    · simpa using combinatorics_graph_prop_of_mvpoly_poly_lem_130 hp
  rw [Matrix.det_apply]
  refine ⟨(totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun π _ => (h_abs_hyp_36 π).1.trans (Nat.le_add_right _ _)),
    (sum_le_of_mvpoly_poly_lem_54 _ _).trans ?_⟩
  calc ∑ π, mvpolyPolySuppDef_48 (Equiv.Perm.sign π • ∏ i, M (π i) i)
      ≤ Fintype.card (Equiv.Perm n) * 2 ^ (Fintype.card n * b) := by
        have h := Finset.sum_le_card_nsmul Finset.univ _ _ fun π _ => (h_abs_hyp_36 π).2
        rwa [Finset.card_univ, smul_eq_mul] at h
    _ ≤ 2 ^ (Fintype.card n * Fintype.card n) * 2 ^ (Fintype.card n * b) := by
        rw [Fintype.card_perm]
        gcongr
        calc (Fintype.card n).factorial ≤ Fintype.card n ^ Fintype.card n := Nat.factorial_le_pow _
          _ ≤ (2 ^ Fintype.card n) ^ Fintype.card n :=
            Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
          _ = _ := by rw [← pow_mul]
    _ = 2 ^ (Fintype.card n * b + Fintype.card n * Fintype.card n) := by rw [← pow_add, add_comm]

private theorem combinatorics_graph_le_lem_700 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    g * (3 * g * g + 1) + g * g ≤ G' g := by
  have coreArithmeticDef_2274 : id ≤ G := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.1.2 b))
  calc g * (3 * g * g + 1) + g * g ≤ (g + 2) ^ (g + 2) := by
        rcases lt_or_ge g 2 with hg | hg
        · interval_cases g <;> norm_num
        · calc g * (3 * g * g + 1) + g * g ≤ (g + 2) ^ 4 := by
                ring_nf
                linarith [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
            _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G g := hG.1.2 g
    _ ≤ G^[99] g := by
        rw [Function.iterate_succ_apply]
        exact Function.id_le_iterate_of_id_le coreArithmeticDef_2274 98 (G g)
    _ ≤ G' g := hG.2 g

private theorem matrix_det_eq_of_mvpoly_poly_lem_32 {τ n F : Type} [Fintype n] [DecidableEq n] [Field F] (x : τ → F)
    (M : Matrix n n (MvPolynomial τ ℤ)) : aeval x M.det = (M.map (aeval x)).det := by
  simpa using AlgHom.map_det (aeval x) M

variable {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]

private def mvpolyPolyMatrixDef_158 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) :
    Matrix ν ν (MvPolynomial (σ ⊕ ν) ℤ) :=
  Matrix.of fun i j => pderiv (.inr j) (ρ i)

private def detMvpolyPolyDef (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (s : σ) :
    σ ⊕ ν → MvPolynomial (σ ⊕ ν) ℤ
  | .inl t => if s = t then (mvpolyPolyMatrixDef_158 ρ).det else 0
  | .inr j => ((mvpolyPolyMatrixDef_158 ρ).updateCol j fun i => -pderiv (.inl s) (ρ i)).det

private theorem det_eq_of_mvpoly_poly_lem_16 {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F}
    {v : σ → σ ⊕ ν → F} (core_arithmetic_eq_lem_15176 : Tangent2 ρ x v) (s : σ) (l : σ ⊕ ν) :
    aeval x (mvpolyPolyMatrixDef_158 ρ).det * v s l = aeval x (detMvpolyPolyDef ρ s l) := by
  obtain ⟨-, -, h_supp_mem_hyp_54, hsum⟩ := core_arithmetic_eq_lem_15176
  cases l with
  | inl t => simp only [detMvpolyPolyDef, h_supp_mem_hyp_54]; split_ifs <;> simp
  | inr j =>
    set J := (mvpolyPolyMatrixDef_158 ρ).map (aeval x)
    have hw : J.mulVec (fun j => v s (.inr j)) = fun i => -aeval x (pderiv (.inl s) (ρ i)) := by
      funext i
      have h := hsum s i
      simp only [Fintype.sum_sum_type, h_supp_mem_hyp_54, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true] at h
      simp only [J, Matrix.mulVec, dotProduct, Matrix.map_apply, mvpolyPolyMatrixDef_158,
        Matrix.of_apply]
      simp_rw [mul_comm (aeval x _) (v s _)]
      linear_combination h
    have mvpoly_poly_coeff_eq_lem_106 : ((mvpolyPolyMatrixDef_158 ρ).updateCol j fun i => -pderiv (.inl s) (ρ i)).map (aeval x) =
        J.updateCol j (J.mulVec fun j => v s (.inr j)) := by
      rw [hw]
      ext i k
      simp only [Matrix.map_apply, Matrix.updateCol_apply, J]
      split_ifs <;> simp
    rw [detMvpolyPolyDef, matrix_det_eq_of_mvpoly_poly_lem_32, matrix_det_eq_of_mvpoly_poly_lem_32, mvpoly_poly_coeff_eq_lem_106, ← Matrix.cramer_apply,
      Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl

private theorem matrix_det_eq_of_mvpoly_poly_lem_30 {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F}
    {v : σ → σ ⊕ ν → F} (core_arithmetic_eq_lem_15176 : Tangent2 ρ x v) (I : σ → σ ⊕ ν) (hx : ∀ t, x (I t) ≠ 0) :
    aeval x (Matrix.diagonal fun t => (mvpolyPolyMatrixDef_158 ρ).det * X (I t)).det * matrixDetDef_4 x v I =
      aeval x (Matrix.of fun s t => detMvpolyPolyDef ρ s (I t)).det := by
  rw [matrix_det_eq_of_mvpoly_poly_lem_32, matrix_det_eq_of_mvpoly_poly_lem_32, matrixDetDef_4, mul_comm, ← Matrix.det_mul,
    Matrix.diagonal_map (map_zero _)]
  congr 1
  ext s t
  simp only [Matrix.mul_diagonal, Matrix.map_apply, Matrix.of_apply, map_mul, aeval_X,
    ← det_eq_of_mvpoly_poly_lem_16 core_arithmetic_eq_lem_15176]
  field_simp [hx t]

theorem det_ne_zero_lem_162 : CombinatoricsGraphQuotientsNs := by
  intro G G' hG g σ ν F _ _ _ _ _ ρ x v hcard hρ core_arithmetic_eq_lem_15176
  have hsize := combinatorics_graph_le_lem_700 hG g
  rw [Fintype.card_sum] at hcard
  have diff_deriv_eq_lem_12 (l : σ ⊕ ν) (i : ν) : ConvexMeasurePermNs 2 (2 * g) (pderiv l (ρ i)) :=
    (polynomial_rings_lt_lem_240 _ 2 g g (ρ i) (ρ i) le_rfl).2.2.2.2.1 l (hρ i)
  have diff_det_eq_of_matrix_lem_6 (M : Matrix ν ν (MvPolynomial (σ ⊕ ν) ℤ)) (hM : ∀ i j, ConvexMeasurePermNs 2 (2 * g) (M i j)) :
      ConvexMeasurePermNs 2 (3 * g * g) M.det :=
    core_arithmetic_le_lem_6308 (det_card_prop_of_mvpoly_poly_lem M hM) (by nlinarith)
  have hD : ConvexMeasurePermNs 2 (3 * g * g) (mvpolyPolyMatrixDef_158 ρ).det := diff_det_eq_of_matrix_lem_6 _ fun i j => diff_deriv_eq_lem_12 _ _
  have hnum (s : σ) (l : σ ⊕ ν) : ConvexMeasurePermNs 2 (3 * g * g) (detMvpolyPolyDef ρ s l) := by
    cases l with
    | inl t => simp only [detMvpolyPolyDef]; split_ifs; exacts [hD, (mvpoly_poly_prop_lem_382 _).1]
    | inr j =>
      refine diff_det_eq_of_matrix_lem_6 _ fun i k => ?_
      rw [Matrix.updateCol_apply]
      split_ifs
      exacts [combinatorics_graph_prop_of_mvpoly_poly_lem_130 (diff_deriv_eq_lem_12 _ i), diff_deriv_eq_lem_12 _ _]
  have hD0 : aeval x (mvpolyPolyMatrixDef_158 ρ).det ≠ 0 := by
    rw [matrix_det_eq_of_mvpoly_poly_lem_32]
    convert core_arithmetic_eq_lem_15176.2.1 using 2
    ext i j
    simp [mvpolyPolyMatrixDef_158]
  have h_eq_hyp_6070 (P : MvPolynomial (σ ⊕ ν) ℤ) (b : ℕ) (hP : ConvexMeasurePermNs 2 b P)
      (hb : b ≤ g * (3 * g * g + 1) + g * g) : Bounded2 (G' g) P :=
    core_arithmetic_le_lem_6308 hP (hb.trans hsize)
  have h_le_hyp_5046 : 3 * g * g ≤ g * (3 * g * g + 1) + g * g := by
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp
    · exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ hg).trans (Nat.le_add_right _ _))
  refine ⟨fun v' hv' => ?_, fun s l => ?_, fun I => ?_⟩
  · funext s l
    exact mul_left_cancel₀ hD0 ((det_eq_of_mvpoly_poly_lem_16 hv' s l).trans (det_eq_of_mvpoly_poly_lem_16 core_arithmetic_eq_lem_15176 s l).symm)
  · exact ⟨_, _, h_eq_hyp_6070 _ _ (hnum s l) h_le_hyp_5046, h_eq_hyp_6070 _ _ hD h_le_hyp_5046, hD0, det_eq_of_mvpoly_poly_lem_16 core_arithmetic_eq_lem_15176 s l⟩
  by_cases hx : ∀ t, x (I t) ≠ 0
  · refine ⟨_, _, h_eq_hyp_6070 _ _ (det_card_prop_of_mvpoly_poly_lem _ fun s t => core_arithmetic_le_lem_6308 (hnum s (I t)) (Nat.le_succ _)) ?_,
      h_eq_hyp_6070 _ _ (det_card_prop_of_mvpoly_poly_lem (b := 3 * g * g + 1) _ fun s t => ?_) ?_, ?_,
      matrix_det_eq_of_mvpoly_poly_lem_30 core_arithmetic_eq_lem_15176 I hx⟩
    · nlinarith
    · rw [Matrix.diagonal_apply]
      split_ifs
      · exact (polynomial_rings_lt_lem_240 _ 2 _ _ _ _ le_rfl).2.2.2.1 hD
          ⟨by simp, by rw [X, mvpoly_poly_supp_eq_zero_lem_6]; simp⟩
      · exact core_arithmetic_le_lem_6308 (mvpoly_poly_prop_lem_382 _).1 (Nat.zero_le _)
    · nlinarith
    · rw [matrix_det_eq_of_mvpoly_poly_lem_32, Matrix.diagonal_map (by simp), Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun t _ => by simpa using mul_ne_zero hD0 (hx t)
  · simp only [not_forall, not_not] at hx
    obtain ⟨t, ht⟩ := hx
    refine ⟨0, 1, (mvpoly_poly_prop_lem_382 _).1, (mvpoly_poly_prop_lem_382 _).2, by simp, ?_⟩
    rw [matrixDetDef_4, Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [ht]]
    simp

end Arithmetic2.V.EffectiveForm
