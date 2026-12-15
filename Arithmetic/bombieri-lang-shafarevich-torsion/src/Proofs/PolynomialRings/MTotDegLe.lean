import Mathlib
import Proofs.PolynomialRings.MPolynomialRingsEq
import Proofs.MatrixLinear.MatrixLinearNs1122MatrixLinearEq
import Proofs.PolynomialRings.GPolynomialRingsNs612
import Proofs.PolynomialRings.EDerivSuppMemMvpoly
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.M

namespace PolynomialRingsNs1690

open MvPolynomial AbelianHeightsNs446 AbelianHeightsNs446.E

section PolynomialRingsLemmasNs

variable {σ τ R : Type*} [CommRing R]

theorem tot_deg_le_of_mvpoly_poly_lem_164 {S : Type*} [CommRing S] (f : R →+* S) (p : MvPolynomial σ R) :
    (map f p).totalDegree ≤ p.totalDegree := by
  classical
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset f p)

theorem tot_deg_le_of_mvpoly_poly_lem_18 (g : σ → MvPolynomial τ R) (hg : ∀ i, (g i).totalDegree ≤ 1)
    (p : MvPolynomial σ R) : (bind₁ g p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun i _ => (totalDegree_pow (g i) (s i)).trans
    (Nat.mul_le_mul_left _ (hg i))) ?_
  simp only [mul_one]
  exact le_totalDegree hs

theorem matrix_linear_eq_of_lin_indep_matrix_lem_10 {a b : MvPolynomial σ R} {p q : ℕ} (ha : a.totalDegree ≤ p) (hb : b.totalDegree ≤ q) :
    (a + b).totalDegree ≤ max p q :=
  (totalDegree_add a b).trans (max_le_max ha hb)

theorem tot_deg_le_of_mvpoly_poly_lem_84 {a b : MvPolynomial σ R} {p q : ℕ} (ha : a.totalDegree ≤ p) (hb : b.totalDegree ≤ q) :
    (a - b).totalDegree ≤ max p q :=
  (totalDegree_sub a b).trans (max_le_max ha hb)

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_126 {a b : MvPolynomial σ R} {p q : ℕ} (ha : a.totalDegree ≤ p) (hb : b.totalDegree ≤ q) :
    (a * b).totalDegree ≤ p + q :=
  (totalDegree_mul a b).trans (Nat.add_le_add ha hb)

theorem mvpoly_poly_tot_deg_le_lem_190 {a : MvPolynomial σ R} {p : ℕ} (ha : a.totalDegree ≤ p) : (-a).totalDegree ≤ p := by
  rw [totalDegree_neg]; exact ha

theorem sum_prod_exists_lem_10 {a : MvPolynomial σ R} {p : ℕ} (n : ℕ) (ha : a.totalDegree ≤ p) :
    (a ^ n).totalDegree ≤ n * p :=
  (totalDegree_pow a n).trans (Nat.mul_le_mul_left n ha)

theorem mvpoly_poly_tot_deg_le_lem (i : σ) : (X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  classical
  refine (totalDegree_monomial_le _ _).trans ?_
  simp

theorem mvpoly_poly_tot_deg_le_lem_148 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : MvPolynomial σ R).totalDegree ≤ 0 := by
  rw [← map_ofNat C n, totalDegree_C]

theorem mvpoly_poly_tot_deg_le_lem_228 : (1 : MvPolynomial σ R).totalDegree ≤ 0 := by
  rw [totalDegree_one]

theorem combinatorics_graph_exists_lem_108 : (0 : MvPolynomial σ R).totalDegree ≤ 0 := by
  rw [totalDegree_zero]

end PolynomialRingsLemmasNs

theorem matrix_tot_deg_le_lem_4 (i : Fin 5) : (e ℤ (X i)).totalDegree ≤ 2 := by
  rw [MatrixLinearNs1122.matrix_linear_eq_lem_7378]
  fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact combinatorics_graph_exists_lem_108.trans (by norm_num)
  · exact combinatorics_graph_exists_lem_108.trans (by norm_num)
  · exact (tot_deg_le_of_mvpoly_poly_lem_84 (sum_prod_exists_lem_10 2 (mvpoly_poly_tot_deg_le_lem _)) (mvpoly_poly_tot_deg_le_lem _)).trans (by norm_num)
  · exact (combinatorics_graph_prop_of_mvpoly_poly_lem_126 (mvpoly_poly_tot_deg_le_lem_148 _) (tot_deg_le_of_mvpoly_poly_lem_84 (combinatorics_graph_prop_of_mvpoly_poly_lem_126 (mvpoly_poly_tot_deg_le_lem _) (mvpoly_poly_tot_deg_le_lem _)) (mvpoly_poly_tot_deg_le_lem _))).trans (by norm_num)
  · exact (combinatorics_graph_prop_of_mvpoly_poly_lem_126 (mvpoly_poly_tot_deg_le_lem_148 _) (tot_deg_le_of_mvpoly_poly_lem_84 (combinatorics_graph_prop_of_mvpoly_poly_lem_126 (mvpoly_poly_tot_deg_le_lem _) (mvpoly_poly_tot_deg_le_lem _)) (sum_prod_exists_lem_10 2 (mvpoly_poly_tot_deg_le_lem _)))).trans (by norm_num)

theorem matrix_tot_deg_le_lem_2 (i : Fin 5) : (h ℤ (X i)).totalDegree ≤ 2 := by
  rw [MatrixLinearNs1122.deriv_lt_lem_14]
  fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact combinatorics_graph_exists_lem_108.trans (by norm_num)
  · exact combinatorics_graph_exists_lem_108.trans (by norm_num)
  · exact (combinatorics_graph_prop_of_mvpoly_poly_lem_126 (mvpoly_poly_tot_deg_le_lem_148 _) (mvpoly_poly_tot_deg_le_lem _)).trans (by norm_num)
  · exact (combinatorics_graph_prop_of_mvpoly_poly_lem_126 (mvpoly_poly_tot_deg_le_lem_148 _) (mvpoly_poly_tot_deg_le_lem _)).trans (by norm_num)
  · exact (combinatorics_graph_prop_of_mvpoly_poly_lem_126 (mvpoly_poly_tot_deg_le_lem_148 _) (mvpoly_poly_tot_deg_le_lem _)).trans (by norm_num)

theorem matrix_tot_deg_le_lem (i : Fin 5) : (artin_galois_prop_of_ideal_lem_22 ℤ (X i)).totalDegree ≤ 2 := by
  rw [MatrixLinearNs1122.deriv_lt_lem_8]
  fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact combinatorics_graph_exists_lem_108.trans (by norm_num)
  · exact combinatorics_graph_exists_lem_108.trans (by norm_num)
  · exact mvpoly_poly_tot_deg_le_lem_228.trans (by norm_num)
  · exact combinatorics_graph_exists_lem_108.trans (by norm_num)
  · exact combinatorics_graph_exists_lem_108.trans (by norm_num)

theorem mvpoly_poly_matrix_le_lem_8 (m i : Fin 3) : (matrixDef_416 ℤ m i).totalDegree ≤ 2 := by
  simp only [matrixDef_416, Matrix.of_apply]
  fin_cases m
  · exact matrix_tot_deg_le_lem_4 _
  · exact matrix_tot_deg_le_lem_2 _
  · exact matrix_tot_deg_le_lem _

theorem tot_deg_le_of_mvpoly_poly_lem_296 {σ R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) (MvPolynomial σ R)) (c : ℕ)
    (h : ∀ i j, (M i j).totalDegree ≤ c) (m i : Fin 3) : (M.adjugate m i).totalDegree ≤ c + c := by
  rw [Matrix.adjugate_fin_three]
  fin_cases m <;> fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one,
    Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact (tot_deg_le_of_mvpoly_poly_lem_84 (combinatorics_graph_prop_of_mvpoly_poly_lem_126 (h _ _) (h _ _)) (combinatorics_graph_prop_of_mvpoly_poly_lem_126 (h _ _) (h _ _))).trans (max_self _).le
  · exact (matrix_linear_eq_of_lin_indep_matrix_lem_10 (mvpoly_poly_tot_deg_le_lem_190 (combinatorics_graph_prop_of_mvpoly_poly_lem_126 (h _ _) (h _ _))) (combinatorics_graph_prop_of_mvpoly_poly_lem_126 (h _ _) (h _ _))).trans (max_self _).le
  · exact (tot_deg_le_of_mvpoly_poly_lem_84 (combinatorics_graph_prop_of_mvpoly_poly_lem_126 (h _ _) (h _ _)) (combinatorics_graph_prop_of_mvpoly_poly_lem_126 (h _ _) (h _ _))).trans (max_self _).le
  · exact (matrix_linear_eq_of_lin_indep_matrix_lem_10 (mvpoly_poly_tot_deg_le_lem_190 (combinatorics_graph_prop_of_mvpoly_poly_lem_126 (h _ _) (h _ _))) (combinatorics_graph_prop_of_mvpoly_poly_lem_126 (h _ _) (h _ _))).trans (max_self _).le
  · exact (tot_deg_le_of_mvpoly_poly_lem_84 (combinatorics_graph_prop_of_mvpoly_poly_lem_126 (h _ _) (h _ _)) (combinatorics_graph_prop_of_mvpoly_poly_lem_126 (h _ _) (h _ _))).trans (max_self _).le
  · exact (matrix_linear_eq_of_lin_indep_matrix_lem_10 (mvpoly_poly_tot_deg_le_lem_190 (combinatorics_graph_prop_of_mvpoly_poly_lem_126 (h _ _) (h _ _))) (combinatorics_graph_prop_of_mvpoly_poly_lem_126 (h _ _) (h _ _))).trans (max_self _).le
  · exact (tot_deg_le_of_mvpoly_poly_lem_84 (combinatorics_graph_prop_of_mvpoly_poly_lem_126 (h _ _) (h _ _)) (combinatorics_graph_prop_of_mvpoly_poly_lem_126 (h _ _) (h _ _))).trans (max_self _).le
  · exact (matrix_linear_eq_of_lin_indep_matrix_lem_10 (mvpoly_poly_tot_deg_le_lem_190 (combinatorics_graph_prop_of_mvpoly_poly_lem_126 (h _ _) (h _ _))) (combinatorics_graph_prop_of_mvpoly_poly_lem_126 (h _ _) (h _ _))).trans (max_self _).le
  · exact (tot_deg_le_of_mvpoly_poly_lem_84 (combinatorics_graph_prop_of_mvpoly_poly_lem_126 (h _ _) (h _ _)) (combinatorics_graph_prop_of_mvpoly_poly_lem_126 (h _ _) (h _ _))).trans (max_self _).le

theorem tot_deg_le_lem_202 (m i : Fin 3) : ((matrixDef_416 ℤ).adjugate m i).totalDegree ≤ 4 :=
  tot_deg_le_of_mvpoly_poly_lem_296 (matrixDef_416 ℤ) 2 mvpoly_poly_matrix_le_lem_8 m i

theorem tot_deg_le_lem_66 (i : Fin 5) : (D ℤ (X i : LinearRecurrenceStruct16 ℤ)).totalDegree ≤ 3 :=
  (AbelianHeightsNs446.G.PolynomialRingsNs1720.mvpoly_poly_deriv_le_lem (X i)).trans (by have := mvpoly_poly_tot_deg_le_lem (R := ℤ) i; omega)

theorem tot_deg_le_lem_190 : (MatrixLinearNs90 ℤ).totalDegree ≤ 3 :=
  (tot_deg_le_of_mvpoly_poly_lem_84 (sum_prod_exists_lem_10 3 (mvpoly_poly_tot_deg_le_lem (R := ℤ) (3 : Fin 5))) (sum_prod_exists_lem_10 2 (mvpoly_poly_tot_deg_le_lem (R := ℤ) (4 : Fin 5)))).trans (by norm_num)

theorem log_card_sum_le_lem {MvpolyPolyStruct378 : Type*} [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378] (d : Derivation ℚ MvpolyPolyStruct378 MvpolyPolyStruct378) {n : ℕ}
    (η : Fin n → MvpolyPolyStruct378) (P : MvPolynomial (Fin n) ℤ) :
    d (aeval η P) = ∑ j, aeval η (pderiv j P) * d (η j) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_intCast]
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, pderiv_X, map_add,
      add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    simp [Pi.single_apply, mul_comm, mul_left_comm, mul_assoc]

end PolynomialRingsNs1690

end AbelianHeightsNs446.M

namespace AbelianHeightsNs446.M

namespace PolynomialRingsNs1690

open MvPolynomial AbelianHeightsNs446 AbelianHeightsNs446.E

theorem matrix_iff_lem_64 {K : Type*} [Field K] [CharZero K] (d : Derivation ℚ K K) (y : Fin 5 → K) (n : Fin 3 → K) :
    IsSumEqPred14 d y n ↔ Matrix.vecMul n ((matrixDef_416 ℤ).map (aeval y)) =
      fun i => d (y (matrixDef_650 i)) - d (y 0) * aeval y (D ℤ (X (matrixDef_650 i))) := by
  simp only [IsSumEqPred14, funext_iff, Matrix.vecMul, dotProduct, Matrix.map_apply, matrixDef_416, Matrix.of_apply]
  constructor
  · intro h i
    rw [h i]
    ring
  · intro h i
    linear_combination -(h i)

theorem det_eq_lem_46 (K : Type*) [Field K] (y : Fin 5 → K) :
    ((matrixDef_416 ℤ).map (aeval y)).det = 24 * aeval y (MatrixLinearNs90 ℤ) := by
  have h := RingHom.map_det (aeval y).toRingHom (matrixDef_416 ℤ)
  rw [matrix_det_eq_lem_156 ℤ] at h
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_ofNat] at h
  rw [h]
  rfl

end PolynomialRingsNs1690

open MvPolynomial AbelianHeightsNs446 AbelianHeightsNs446.E

theorem polynomial_rings_eq_lem_3500 : PolynomialRingsStruct72 := by
  intro K _ _ d y hy
  classical
  set A := (matrixDef_416 ℤ).map (aeval y) with hA
  have diff_det_eq_of_matrix_lem_6 : IsUnit A.det := by
    rw [hA, PolynomialRingsNs1690.det_eq_lem_46]
    exact (mul_ne_zero (by norm_num) hy).isUnit
  set r : Fin 3 → K := fun i => d (y (matrixDef_650 i)) - d (y 0) * aeval y (D ℤ (X (matrixDef_650 i))) with hr
  refine ⟨Matrix.vecMul r A⁻¹, ?_, ?_⟩
  · show IsSumEqPred14 d y (Matrix.vecMul r A⁻¹)
    rw [PolynomialRingsNs1690.matrix_iff_lem_64, ← hA, ← hr, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ diff_det_eq_of_matrix_lem_6,
      Matrix.vecMul_one]
  · intro n hn
    change IsSumEqPred14 d y n at hn
    rw [PolynomialRingsNs1690.matrix_iff_lem_64, ← hA, ← hr] at hn
    rw [← hn, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ diff_det_eq_of_matrix_lem_6, Matrix.vecMul_one]

namespace PolynomialRingsNs1690

theorem matrix_linear_prop_of_matrix_lem {MvpolyPolyStruct378 : Type*} [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378] (d : Derivation ℚ MvpolyPolyStruct378 MvpolyPolyStruct378) (η : Fin 10 → MvpolyPolyStruct378)
    (Δ : MvpolyPolyStruct378) (hΔ : Δ ≠ 0) (G : Fin 10 → MvPolynomial (Fin 10) ℚ) (c : ℕ)
    (hG : ∀ j, (G j).totalDegree ≤ c) (h_le_hyp_6002 : ∀ j, Δ * d (η j) = aeval η (G j))
    (L : Fin 5 → MvPolynomial (Fin 10) ℤ) (hL : ∀ i, (L i).totalDegree ≤ 1)
    (val_fld_5152 : aeval (fun i => aeval η (L i)) (MatrixLinearNs90 ℤ) ≠ 0) (n : Fin 3 → MvpolyPolyStruct378)
    (hn : IsSumEqPred14 d (fun i => aeval η (L i)) n) (k : Fin 3) :
    ∃ N : MvPolynomial (Fin 10) ℚ, N.totalDegree ≤ c + 8 ∧
      n k = aeval η N / (Δ * aeval (fun i => aeval η (L i)) (MatrixLinearNs90 ℤ)) := by
  classical
  set y : Fin 5 → MvpolyPolyStruct378 := fun i => aeval η (L i) with hy
  let HP : MvPolynomial (Fin 10) ℤ → MvPolynomial (Fin 10) ℚ :=
    fun P => ∑ j, map (algebraMap ℤ ℚ) (pderiv j P) * G j
  have h_le_hyp_12056 : ∀ P, aeval η (HP P) = Δ * d (aeval η P) := by
    intro P
    simp only [HP, map_sum, map_mul, aeval_map_algebraMap, log_card_sum_le_lem, Finset.mul_sum, ← h_le_hyp_6002]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h_step_hyp_42434 : ∀ P, (HP P).totalDegree ≤ P.totalDegree + c := by
    intro P
    refine totalDegree_finsetSum_le fun j _ => (combinatorics_graph_prop_of_mvpoly_poly_lem_126 ((tot_deg_le_of_mvpoly_poly_lem_164 _ _).trans ?_) (hG j))
    exact (AbelianHeightsNs446.E.PolynomialRingsDerivNs.deriv_tot_deg_le_of_mvpoly_poly_lem_30 j P).trans (Nat.sub_le _ _)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ Q : LinearRecurrenceStruct16 ℤ, aeval y Q = aeval η (map (algebraMap ℤ ℚ) (bind₁ L Q)) := by
    intro Q
    rw [aeval_map_algebraMap, aeval_bind₁]
  set A := (matrixDef_416 ℤ).map (aeval y) with hA
  have abelianHeightsDef_556 := (matrix_iff_lem_64 d y n).1 hn
  rw [← hA] at abelianHeightsDef_556
  have key : Matrix.vecMul (Matrix.vecMul n A) A.adjugate = A.det • n := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]
  rw [abelianHeightsDef_556, hA, det_eq_lem_46] at key
  have hadj : ((matrixDef_416 ℤ).map (aeval y)).adjugate = (matrixDef_416 ℤ).adjugate.map (aeval y) := by
    have := RingHom.map_adjugate (aeval y).toRingHom (matrixDef_416 ℤ)
    exact this.symm
  rw [hadj] at key
  have hk := congrFun key k
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hk
  refine ⟨C (1 / 24 : ℚ) * ∑ i : Fin 3, (HP (L (matrixDef_650 i)) - HP (L 0) *
      map (algebraMap ℤ ℚ) (bind₁ L (D ℤ (X (matrixDef_650 i))))) * map (algebraMap ℤ ℚ) (bind₁ L ((matrixDef_416 ℤ).adjugate i k)), ?_, ?_⟩
  · refine (combinatorics_graph_prop_of_mvpoly_poly_lem_126 (totalDegree_C _).le (?_ : _ ≤ c + 8)).trans (by omega)
    refine totalDegree_finsetSum_le fun i _ => ?_
    refine (combinatorics_graph_prop_of_mvpoly_poly_lem_126 (tot_deg_le_of_mvpoly_poly_lem_84 (h_step_hyp_42434 _) (combinatorics_graph_prop_of_mvpoly_poly_lem_126 (h_step_hyp_42434 _) ((tot_deg_le_of_mvpoly_poly_lem_164 _ _).trans
      ((tot_deg_le_of_mvpoly_poly_lem_18 L hL _).trans (tot_deg_le_lem_66 _))))) ((tot_deg_le_of_mvpoly_poly_lem_164 _ _).trans
      ((tot_deg_le_of_mvpoly_poly_lem_18 L hL _).trans (tot_deg_le_lem_202 _ _)))).trans ?_
    have h1 := hL (matrixDef_650 i)
    have h0 := hL 0
    omega
  · rw [eq_div_iff (mul_ne_zero hΔ val_fld_5152)]
    simp only [map_mul, map_sum, map_sub, aeval_C, h_le_hyp_12056, ← matrix_linear_eq_of_mvpoly_poly_lem_12]
    have hsum : ∑ x : Fin 3, (Δ * d (aeval η (L (matrixDef_650 x))) - Δ * d (aeval η (L 0)) *
        aeval y (D ℤ (X (matrixDef_650 x)))) * aeval y ((matrixDef_416 ℤ).adjugate x k) =
        Δ * (24 * aeval y (MatrixLinearNs90 ℤ) * n k) := by
      rw [← hk, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum]
    simp only [map_div₀, map_one, map_ofNat]
    field_simp

end PolynomialRingsNs1690

theorem polynomial_rings_eq_lem_7180 (core_arithmetic_eq_lem_23628 : AbelianHeightsNs446.E.MvpolyPolyTotDegStruct34) : MvpolyPolyStruct414 := by
  intro F _ _ x z δ ξ lam mu m MvpolyPolyStruct378 _ _ η d i hδ hS hG hu hi hD
  have h_eq_hyp_688 := hS.2.2.2.1
  have hLP := hS.2.1
  have hu' := hu
  simp only [sumDef_606] at hu'
  have hq := right_ne_zero_of_mul hu'
  have hy := right_ne_zero_of_mul (left_ne_zero_of_mul hu')
  have hΔ := left_ne_zero_of_mul (left_ne_zero_of_mul hu')
  have hE := core_arithmetic_eq_lem_23628 F MvpolyPolyStruct378 z δ ξ m η d i (by omega) h_eq_hyp_688 hG hΔ hi hD
  choose G h_eq_hyp_7670 h_step_hyp_26470 using hE
  have h_step_hyp_43458 : ∀ L : Fin 5 → MvPolynomial (Fin 10) ℤ, (∀ i, (L i).totalDegree ≤ 1) →
      (map (algebraMap ℤ ℚ) (bind₁ L (MatrixLinearNs90 ℤ))).totalDegree ≤ 3 := fun L hL =>
    (PolynomialRingsNs1690.tot_deg_le_of_mvpoly_poly_lem_164 _ _).trans ((PolynomialRingsNs1690.tot_deg_le_of_mvpoly_poly_lem_18 L hL _).trans PolynomialRingsNs1690.tot_deg_le_lem_190)
  have h_step_hyp_60178 : ∀ i : Fin 5, (lam (Fin.castAdd 5 i)).totalDegree ≤ 1 :=
    fun i => ((hLP.1 _).1).totalDegree_le
  have h_eq_hyp_5380 : ∀ i : Fin 5, (lam (Fin.natAdd 5 i)).totalDegree ≤ 1 :=
    fun i => ((hLP.1 _).1).totalDegree_le
  refine ⟨fun n hn k => ?_, fun n hn k => ?_⟩
  · obtain ⟨N, hN, h_le_hyp_9864⟩ := PolynomialRingsNs1690.matrix_linear_prop_of_matrix_lem d η _ hΔ G (10 * δ) h_eq_hyp_7670 h_step_hyp_26470 _ h_step_hyp_60178 hy n hn k
    refine ⟨N * map (algebraMap ℤ ℚ) (bind₁ (fun i => lam (Fin.natAdd 5 i)) (MatrixLinearNs90 ℤ)), ?_, ?_⟩
    · exact (PolynomialRingsNs1690.combinatorics_graph_prop_of_mvpoly_poly_lem_126 hN (h_step_hyp_43458 _ h_eq_hyp_5380)).trans (by omega)
    · have e1 : mvpolyPolyMvpolyDef_70 lam η = fun i => aeval η (lam (Fin.castAdd 5 i)) := rfl
      have e2 : mvpolyPolyMvpolyDef_294 lam η = fun i => aeval η (lam (Fin.natAdd 5 i)) := rfl
      rw [h_le_hyp_9864, pow_one, sumDef_606, map_mul, aeval_map_algebraMap, aeval_bind₁]
      rw [e1] at hy
      rw [e2] at hq
      rw [e1, e2]
      field_simp
  · obtain ⟨N, hN, h_le_hyp_9864⟩ := PolynomialRingsNs1690.matrix_linear_prop_of_matrix_lem d η _ hΔ G (10 * δ) h_eq_hyp_7670 h_step_hyp_26470 _ h_eq_hyp_5380 hq n hn k
    refine ⟨N * map (algebraMap ℤ ℚ) (bind₁ (fun i => lam (Fin.castAdd 5 i)) (MatrixLinearNs90 ℤ)), ?_, ?_⟩
    · exact (PolynomialRingsNs1690.combinatorics_graph_prop_of_mvpoly_poly_lem_126 hN (h_step_hyp_43458 _ h_step_hyp_60178)).trans (by omega)
    · have e1 : mvpolyPolyMvpolyDef_70 lam η = fun i => aeval η (lam (Fin.castAdd 5 i)) := rfl
      have e2 : mvpolyPolyMvpolyDef_294 lam η = fun i => aeval η (lam (Fin.natAdd 5 i)) := rfl
      rw [h_le_hyp_9864, pow_one, sumDef_606, map_mul, aeval_map_algebraMap, aeval_bind₁]
      rw [e1] at hy
      rw [e2] at hq
      rw [e1, e2]
      field_simp

end AbelianHeightsNs446.M
