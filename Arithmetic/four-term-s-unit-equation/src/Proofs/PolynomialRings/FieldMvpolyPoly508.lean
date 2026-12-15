import Proofs.AbelianHeights.FieldFinPlaceLog

noncomputable section

namespace Arithmetic2.LevelSeven.Field

open Classical MvPolynomial Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.LevelSeven.ExplicitInequalities IntermediateField NumberField Height Module
open IsDedekindDomain ArtinGaloisNs780

namespace CombinatoricsGraphNs856

def mvpolyPolyDef_508 (al x0 x1 : ℤ) : Fin 4 → Fin 3 → ℤ :=
  ![![1, -al, x0], ![0, 1, x1], ![0, 0, 1], ![-1, al - 1, -(x0 + x1 + 1)]]

def mvpolyPolyMvpolyDef_196 (G : MvPolynomial (Fin 3) ℤ) (al x0 x1 : ℤ) : MvPolynomial (Fin 2) ℤ :=
  aeval (fun j : Fin 3 => matrix_linear_prop_of_mvpoly_poly_lem_16 (mvpolyPolyDef_508 al x0 x1) 1 (X 0) (X 1) j.castSucc) G

def sum_le_lem_8 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem complex_analytic_eq_of_mvpoly_poly_lem_38 {σ : Type} (G : MvPolynomial σ ℤ) (e : ℕ) (he : G.IsHomogeneous e)
    (r : ℚ) (v : σ → ℚ) : aeval (fun j => r * v j) G = r ^ e * aeval v G := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 := he (mem_support_iff.mp hd)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at IsPolyCoeffNatDegLePred6
  rw [mul_left_comm]
  congr 1
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← IsPolyCoeffNatDegLePred6, Finsupp.sum]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_918 {σ K : Type} [CommRing K] (G : MvPolynomial σ ℤ) (e : ℕ)
    (he : G.IsHomogeneous e) (r : K) (v : σ → K) :
    aeval (fun j => r * v j) G = r ^ e * aeval v G := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 := he (mem_support_iff.mp hd)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at IsPolyCoeffNatDegLePred6
  rw [mul_left_comm]
  congr 1
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← IsPolyCoeffNatDegLePred6, Finsupp.sum]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_116 {σ K : Type} [CommRing K] (G : MvPolynomial σ ℤ) (r : σ → ℤ) :
    ((eval r G : ℤ) : K) = aeval (fun j => (r j : K)) G := by
  rw [aeval_def, eval₂_eq, eval_eq]
  push_cast
  rfl

theorem polynomial_rings_eq_of_mvpoly_poly_lem_598 {σ K : Type} [Field K] [CharZero K] (G : MvPolynomial σ ℤ) (v : σ → K) :
    aeval v (map (Int.castRingHom ℚ) G) = aeval v G := by
  rw [← algebraMap_int_eq, aeval_map_algebraMap]

theorem polynomialRingsDef_18 {K : Type} [Field K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (he : G.IsHomogeneous e) (al x0 x1 : ℤ) (s : Fin 4 → K) (hs : IsPolynomialRingsPropPred2 s)
    (hsG : aeval (Fin.init s) G = 0) (hb : s 0 - x0 * s 2 + al * (s 1 - x1 * s 2) ≠ 0) :
    (∀ j, ∑ i, mvpolyPolyDef_508 al x0 x1 i j = 0) ∧
      (∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = matrix_linear_prop_of_mvpoly_poly_lem_16 (mvpolyPolyDef_508 al x0 x1) z x y) ∧
      (∀ i, s i = (s 0 - x0 * s 2 + al * (s 1 - x1 * s 2)) * matrix_linear_prop_of_mvpoly_poly_lem_16 (mvpolyPolyDef_508 al x0 x1) 1
        ((s 1 - x1 * s 2) / (s 0 - x0 * s 2 + al * (s 1 - x1 * s 2)))
        (s 2 / (s 0 - x0 * s 2 + al * (s 1 - x1 * s 2))) i) ∧
      aeval ![(s 1 - x1 * s 2) / (s 0 - x0 * s 2 + al * (s 1 - x1 * s 2)),
        s 2 / (s 0 - x0 * s 2 + al * (s 1 - x1 * s 2))] (mvpolyPolyMvpolyDef_196 G al x0 x1) = 0 := by
  have hsum : s 0 + s 1 + s 2 + s 3 = 0 := by simpa [Fin.sum_univ_four] using hs.1
  obtain ⟨A, hA⟩ : ∃ A, A = s 1 - x1 * s 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = s 0 - x0 * s 2 + al * A := ⟨_, rfl⟩
  rw [← hA, ← hB] at hb ⊢
  have h0 : s 0 = B - al * A + x0 * s 2 := by rw [hB]; ring
  have h1 : s 1 = A + x1 * s 2 := by rw [hA]; ring
  have h3 : s 3 = -B + (al - 1) * A - (x0 + x1 + 1) * s 2 := by
    rw [hB, hA]; linear_combination hsum
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> simp [mvpolyPolyDef_508, Fin.sum_univ_four]
  · intro v core_arithmetic_eq_lem_15176
    have hv' : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using core_arithmetic_eq_lem_15176
    refine ⟨v 0 - x0 * v 2 + al * (v 1 - x1 * v 2), v 1 - x1 * v 2, v 2, ?_⟩
    funext i
    fin_cases i <;> simp [matrix_linear_prop_of_mvpoly_poly_lem_16, mvpolyPolyDef_508]
    linarith
  · intro i
    fin_cases i <;> simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, mvpolyPolyDef_508] <;> simp <;> field_simp <;>
      simp only [h0, h1, h3] <;> ring
  · unfold mvpolyPolyMvpolyDef_196
    rw [aeval_eq_bind₁, aeval_bind₁]
    have matrix_linear_exists_lem_288 : (fun j : Fin 3 => aeval ![A / B, s 2 / B]
        (matrix_linear_prop_of_mvpoly_poly_lem_16 (mvpolyPolyDef_508 al x0 x1) 1 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) j.castSucc)) =
        fun j => B⁻¹ * Fin.init s j := by
      funext j
      fin_cases j <;> simp [matrix_linear_prop_of_mvpoly_poly_lem_16, mvpolyPolyDef_508, Fin.init] <;> field_simp <;> simp only [h0, h1] <;> ring
    rw [matrix_linear_exists_lem_288, polynomial_rings_eq_of_mvpoly_poly_lem_918 G e he, hsG, mul_zero]

theorem tot_deg_le_of_mvpoly_poly_lem_124 {σ τ : Type} (G : MvPolynomial σ ℤ) (g : σ → MvPolynomial τ ℤ)
    (hg : ∀ i, (g i).totalDegree ≤ 1) : (aeval g G).totalDegree ≤ G.totalDegree := by
  rw [aeval_def, eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hd)
  rw [Finsupp.sum]
  exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
    (by simpa using Nat.mul_le_mul_left (d i) (hg i))

theorem matrix_linear_eq_of_mvpoly_poly_lem_434 {σ : Type} (G : MvPolynomial σ ℤ) (r : σ → ℤ) :
    ((eval r G : ℤ) : ℚ) = aeval (fun j => (r j : ℚ)) G := by
  rw [aeval_def, eval₂_eq, eval_eq]
  push_cast
  rfl

theorem witt_subspace_ne_zero_of_mvpoly_poly_lem (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (hG : G ≠ 0)
    (he : G.IsHomogeneous e) : (aeval ![X 0, X 1, 1] G : MvPolynomial (Fin 2) ℤ) ≠ 0 := by
  intro hD0
  apply hG
  have hF : (G * X 2).IsHomogeneous (e + 1) := he.mul (isHomogeneous_X _ _)
  have h0 : G * X 2 = 0 := by
    refine hF.eq_zero_of_forall_eval_eq_zero fun r => ?_
    rw [eval_mul, eval_X]
    by_cases hr : r 2 = 0
    · simp [hr]
    apply mul_eq_zero_of_left
    have hrq : (r 2 : ℚ) ≠ 0 := by exact_mod_cast hr
    have key : ((eval r G : ℤ) : ℚ) = (r 2 : ℚ) ^ e *
        aeval ![(r 0 : ℚ) / r 2, (r 1 : ℚ) / r 2]
          (aeval ![X 0, X 1, 1] G : MvPolynomial (Fin 2) ℤ) := by
      rw [matrix_linear_eq_of_mvpoly_poly_lem_434, aeval_eq_bind₁ ![X 0, X 1, 1], aeval_bind₁, ← complex_analytic_eq_of_mvpoly_poly_lem_38 G e he]
      refine congrArg (fun f => aeval f G) ?_
      funext j
      fin_cases j <;> simp <;> field_simp
    rw [hD0, map_zero, mul_zero] at key
    exact_mod_cast key
  exact (mul_eq_zero.mp h0).resolve_right (X_ne_zero _)

theorem polynomial_rings_prop_lem_22 (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (hG : G ≠ 0) (he : G.IsHomogeneous e) :
    ∃ x0 x1 : ℤ, 0 ≤ x0 ∧ x0 ≤ e ∧ 0 ≤ x1 ∧ x1 ≤ e ∧ eval ![x0, x1, 1] G ≠ 0 := by
  set D : MvPolynomial (Fin 2) ℤ := aeval ![X 0, X 1, 1] G with h_step_hyp_8568
  have hD : D ≠ 0 := witt_subspace_ne_zero_of_mvpoly_poly_lem G e hG he
  have h_step_hyp_47186 : D.totalDegree ≤ e := by
    refine (tot_deg_le_of_mvpoly_poly_lem_124 G _ fun i => ?_).trans (by rw [he.totalDegree hG])
    fin_cases i <;> simp [totalDegree_X]
  obtain ⟨t, ht, htd⟩ := Finset.exists_mem_eq_sup D.support (support_nonempty.mpr hD)
    fun s => s.sum fun _ e => e
  have h_le_hyp_7034 : D.totalDegree = Finsupp.degree t := htd
  obtain ⟨p, hpS, hp⟩ := combinatorial_nullstellensatz_exists_eval_nonzero D t
    (mem_support_iff.mp ht) h_le_hyp_7034 (fun _ => Finset.Icc (0 : ℤ) e) fun i => by
      have h1 : t i ≤ D.totalDegree :=
        (monomial_le_degreeOf i ht).trans (degreeOf_le_totalDegree _ _)
      simp only [Int.card_Icc]
      omega
  refine ⟨p 0, p 1, (Finset.mem_Icc.mp (hpS 0)).1, (Finset.mem_Icc.mp (hpS 0)).2,
    (Finset.mem_Icc.mp (hpS 1)).1, (Finset.mem_Icc.mp (hpS 1)).2, ?_⟩
  have : eval p D = eval ![p 0, p 1, 1] G := by
    simp only [← aeval_eq_eval]
    rw [h_step_hyp_8568, aeval_eq_bind₁ ![X 0, X 1, 1], aeval_bind₁]
    refine congrArg (fun f => aeval f G) ?_
    funext j
    fin_cases j <;> simp
  rwa [← this]

theorem coeff_sum_mem_of_mvpoly_poly_lem_32 {σ : Type} (P : MvPolynomial σ ℤ) (S : Finset (σ →₀ ℕ))
    (h : P.support ⊆ S) : sum_le_lem_8 P = ∑ a ∈ S, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem supp_coeff_le_of_mvpoly_poly_lem_48 {σ : Type} (P Q : MvPolynomial σ ℤ) : sum_le_lem_8 (P + Q) ≤ sum_le_lem_8 P + sum_le_lem_8 Q := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_32 (P + Q) (P.support ∪ Q.support) support_add,
    coeff_sum_mem_of_mvpoly_poly_lem_32 P _ Finset.subset_union_left, coeff_sum_mem_of_mvpoly_poly_lem_32 Q _ Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by
    rw [show (P + Q).coeff a = P.coeff a + Q.coeff a by simp]; exact Int.natAbs_add_le _ _

theorem sum_le_lem_106 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    sum_le_lem_8 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, sum_le_lem_8 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sum_le_lem_8]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supp_coeff_le_of_mvpoly_poly_lem_48 _ _).trans (by omega)

theorem mvpoly_poly_supp_le_lem_18 {σ : Type} (d : σ →₀ ℕ) (a : ℤ) : sum_le_lem_8 (monomial d a) = a.natAbs := by
  classical
  by_cases ha : a = 0
  · simp [sum_le_lem_8, ha]
  · simp [sum_le_lem_8, support_monomial, ha]

theorem supp_coeff_le_of_mvpoly_poly_lem_104 {σ : Type} (P Q : MvPolynomial σ ℤ) : sum_le_lem_8 (P * Q) ≤ sum_le_lem_8 P * sum_le_lem_8 Q := by
  classical
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp
  rw [h, show sum_le_lem_8 P * sum_le_lem_8 Q =
      ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs by
        rw [sum_le_lem_8, sum_le_lem_8, Finset.sum_mul_sum]]
  refine (sum_le_lem_106 _ _).trans (Finset.sum_le_sum fun a _ => (sum_le_lem_106 _ _).trans (le_of_eq ?_))
  exact Finset.sum_congr rfl fun b _ => by rw [mvpoly_poly_supp_le_lem_18, Int.natAbs_mul]

theorem mvpoly_poly_le_lem_206 {σ : Type} : sum_le_lem_8 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', mvpoly_poly_supp_le_lem_18]; rfl

theorem mvpoly_poly_abs_le_lem_22 {σ : Type} (P : MvPolynomial σ ℤ) (n : ℕ) : sum_le_lem_8 (P ^ n) ≤ sum_le_lem_8 P ^ n := by
  induction n with
  | zero => simp [mvpoly_poly_le_lem_206]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (supp_coeff_le_of_mvpoly_poly_lem_104 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem prod_le_of_mvpoly_poly_lem_34 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    sum_le_lem_8 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, sum_le_lem_8 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpoly_poly_le_lem_206]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (supp_coeff_le_of_mvpoly_poly_lem_104 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem polynomial_rings_le_of_mvpoly_poly_lem_94 {σ τ : Type} (G : MvPolynomial σ ℤ) (e M : ℕ) (hG : G.totalDegree ≤ e)
    (hM : 1 ≤ M) (g : σ → MvPolynomial τ ℤ) (hg : ∀ i, sum_le_lem_8 (g i) ≤ M) :
    sum_le_lem_8 (aeval g G) ≤ sum_le_lem_8 G * M ^ e := by
  rw [aeval_def, eval₂_eq]
  refine (sum_le_lem_106 _ _).trans ?_
  rw [sum_le_lem_8, Finset.sum_mul]
  refine Finset.sum_le_sum fun d hd => ?_
  refine (supp_coeff_le_of_mvpoly_poly_lem_104 _ _).trans (Nat.mul_le_mul ?_ ?_)
  · rw [algebraMap_eq, ← monomial_zero', mvpoly_poly_supp_le_lem_18]
  · refine (prod_le_of_mvpoly_poly_lem_34 _ _).trans ?_
    calc ∏ i ∈ d.support, sum_le_lem_8 (g i ^ d i) ≤ ∏ i ∈ d.support, M ^ d i :=
          Finset.prod_le_prod fun i _ => (mvpoly_poly_abs_le_lem_22 _ _).trans (Nat.pow_le_pow_left (hg i) _)
      _ = M ^ (d.sum fun _ e => e) := by rw [Finset.prod_pow_eq_pow_sum, Finsupp.sum]
      _ ≤ M ^ e := Nat.pow_le_pow_right hM ((le_totalDegree hd).trans hG)

theorem mvpoly_poly_tot_deg_eq_zero_lem_10 (m : ℕ) : 3 * (m + 1) ^ 2 + 2 * m + 1 ≤ 2 ^ (2 * m + 3) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [show 2 * (m + 1) + 3 = 2 * m + 3 + 2 by ring, pow_add]
    nlinarith

theorem mvpoly_poly_tot_deg_eq_zero_lem_4 {σ : Type} (n : ℤ) : ((n : MvPolynomial σ ℤ)).totalDegree = 0 := by
  rw [← eq_intCast (C : ℤ →+* MvPolynomial σ ℤ) n, totalDegree_C]

theorem mvpoly_poly_eq_lem_1170 {σ : Type} (n : ℤ) : sum_le_lem_8 (n : MvPolynomial σ ℤ) = n.natAbs := by
  rw [← eq_intCast (C : ℤ →+* MvPolynomial σ ℤ) n, ← monomial_zero', mvpoly_poly_supp_le_lem_18]

theorem mvpoly_poly_tot_deg_le_lem_106 {σ : Type} (i : σ) : sum_le_lem_8 (X i : MvPolynomial σ ℤ) = 1 := by
  rw [X, mvpoly_poly_supp_le_lem_18]; rfl

theorem mvpoly_poly_tot_deg_le_lem_118 (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4) :
    (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) i).totalDegree ≤ 1 := by
  unfold matrix_linear_prop_of_mvpoly_poly_lem_16
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · rw [mul_one, mvpoly_poly_tot_deg_eq_zero_lem_4]; omega
  · refine (totalDegree_mul _ _).trans ?_
    rw [mvpoly_poly_tot_deg_eq_zero_lem_4, totalDegree_X]
  · refine (totalDegree_mul _ _).trans ?_
    rw [mvpoly_poly_tot_deg_eq_zero_lem_4, totalDegree_X]

theorem mvpoly_poly_le_lem_46 (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4) :
    sum_le_lem_8 (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) i) ≤
      (c i 0).natAbs + (c i 1).natAbs + (c i 2).natAbs := by
  unfold matrix_linear_prop_of_mvpoly_poly_lem_16
  refine (supp_coeff_le_of_mvpoly_poly_lem_48 _ _).trans (Nat.add_le_add ((supp_coeff_le_of_mvpoly_poly_lem_48 _ _).trans (Nat.add_le_add ?_ ?_)) ?_)
  · rw [mul_one, mvpoly_poly_eq_lem_1170]
  · refine (supp_coeff_le_of_mvpoly_poly_lem_104 _ _).trans ?_
    rw [mvpoly_poly_eq_lem_1170, mvpoly_poly_tot_deg_le_lem_106, mul_one]
  · refine (supp_coeff_le_of_mvpoly_poly_lem_104 _ _).trans ?_
    rw [mvpoly_poly_eq_lem_1170, mvpoly_poly_tot_deg_le_lem_106, mul_one]

theorem abs_le_lem_230 (al x0 x1 : ℤ) (ha : 0 ≤ al) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (i : Fin 4)
    (j : Fin 3) :
    |mvpolyPolyDef_508 al x0 x1 i j| ≤ al + x0 + x1 + 1 := by
  fin_cases i <;> fin_cases j <;> simp [mvpolyPolyDef_508]
  all_goals first
    | linarith
    | (rw [abs_le]; constructor <;> linarith)

theorem mvpoly_poly_le_lem_164 (al x0 x1 : ℤ) (ha : 0 ≤ al) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (i : Fin 3) :
    ((sum_le_lem_8 (matrix_linear_prop_of_mvpoly_poly_lem_16 (mvpolyPolyDef_508 al x0 x1) 1 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) (Fin.castSucc i)) : ℕ) : ℤ) ≤
      al + x0 + x1 + 1 := by
  refine (Nat.cast_le.mpr (mvpoly_poly_le_lem_46 _ _)).trans ?_
  push_cast
  fin_cases i <;> simp [mvpolyPolyDef_508, abs_of_nonneg ha, abs_of_nonneg h0, abs_of_nonneg h1] <;> linarith

theorem size (m e : ℕ) (G : MvPolynomial (Fin 3) ℤ) (he : G.IsHomogeneous e) (hem : e ≤ m)
    (hG : sum_le_lem_8 G ≤ 2 ^ (m * (m + 3))) (al x0 x1 : ℤ) (matrix_linear_ne_zero_lem_686 : 0 ≤ al ∧ al ≤ 3 * (e + 1) ^ 2)
    (hx : 0 ≤ x0 ∧ x0 ≤ e ∧ 0 ≤ x1 ∧ x1 ≤ e) :
    Bounded2 ((m + 3) ^ 3) (mvpolyPolyMvpolyDef_196 G al x0 x1) ∧
      ∀ i j, (mvpolyPolyDef_508 al x0 x1 i j).natAbs ≤ 2 ^ ((m + 3) ^ 3) := by
  obtain ⟨ha0, polynomial_rings_lt_lem_106⟩ := matrix_linear_ne_zero_lem_686
  obtain ⟨h0, h_ne_zero_hyp_652, h1, h_step_hyp_19634⟩ := hx
  set M : ℕ := 3 * (m + 1) ^ 2 + 2 * m + 1 with h_step_hyp_22732
  have hsum : al + x0 + x1 + 1 ≤ (M : ℤ) := by
    have h_step_hyp_8160 : (e : ℤ) ≤ m := by exact_mod_cast hem
    have hsq : ((e : ℤ) + 1) ^ 2 ≤ ((m : ℤ) + 1) ^ 2 := by nlinarith
    simp only [h_step_hyp_22732]
    push_cast
    linarith
  have hM2 : M ≤ 2 ^ (2 * m + 3) := mvpoly_poly_tot_deg_eq_zero_lem_10 m
  have hmono : 2 * m + 3 ≤ (m + 3) ^ 3 := by nlinarith
  have hM3 : M ≤ 2 ^ ((m + 3) ^ 3) := hM2.trans (Nat.pow_le_pow_right (by norm_num) hmono)
  have core_arithmetic_mem_lem_832 : ∀ i j, (mvpolyPolyDef_508 al x0 x1 i j).natAbs ≤ M := fun i j => by
    have := (abs_le_lem_230 al x0 x1 ha0 h0 h1 i j).trans hsum
    rw [← Int.natCast_natAbs] at this
    exact_mod_cast this
  have h_supp_le_hyp_2 : G.totalDegree ≤ e := by
    by_cases h_ne_zero_hyp_1506 : G = 0
    · simp [h_ne_zero_hyp_1506]
    · rw [he.totalDegree h_ne_zero_hyp_1506]
  have IsPolyCoeffNatDegLePred6 : (mvpolyPolyMvpolyDef_196 G al x0 x1).totalDegree ≤ e :=
    (tot_deg_le_of_mvpoly_poly_lem_124 G _ fun i => mvpoly_poly_tot_deg_le_lem_118 _ _).trans h_supp_le_hyp_2
  refine ⟨⟨IsPolyCoeffNatDegLePred6.trans (hem.trans (by nlinarith)), ?_⟩, fun i j => (core_arithmetic_mem_lem_832 i j).trans hM3⟩
  change sum_le_lem_8 (mvpolyPolyMvpolyDef_196 G al x0 x1) ≤ _
  have artin_galois_le_lem_3434 : ∀ i : Fin 3,
      sum_le_lem_8 (matrix_linear_prop_of_mvpoly_poly_lem_16 (mvpolyPolyDef_508 al x0 x1) 1 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) (Fin.castSucc i)) ≤ M :=
    fun i => by exact_mod_cast (mvpoly_poly_le_lem_164 al x0 x1 ha0 h0 h1 i).trans hsum
  refine (polynomial_rings_le_of_mvpoly_poly_lem_94 G e M h_supp_le_hyp_2 (by omega) _ artin_galois_le_lem_3434).trans ?_
  calc sum_le_lem_8 G * M ^ e ≤ 2 ^ (m * (m + 3)) * (2 ^ (2 * m + 3)) ^ m :=
        Nat.mul_le_mul hG ((Nat.pow_le_pow_right (by omega) hem).trans (Nat.pow_le_pow_left hM2 m))
    _ = 2 ^ (m * (m + 3) + (2 * m + 3) * m) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ ((m + 3) ^ 3) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

def mvpolyPolyDef_432 (σ R : Type) [CommRing R] :
    MvPolynomial σ R →ₐ[R] Polynomial (MvPolynomial σ R) :=
  aeval fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X

theorem poly_deg_eq_lem {σ R : Type} [CommRing R] (u : σ →₀ ℕ) (a : R) :
    mvpolyPolyDef_432 σ R (monomial u a) = Polynomial.monomial u.degree (monomial u a) := by
  rw [mvpolyPolyDef_432, aeval_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, monomial_eq]
  simp only [mul_pow, Finsupp.prod_mul, Polynomial.algebraMap_apply, algebraMap_eq]
  rw [Finsupp.prod, Finsupp.prod, Finsupp.prod, Finset.prod_pow_eq_pow_sum, map_mul, map_prod]
  simp only [map_pow]
  rw [Finsupp.degree_apply]
  ring

theorem coeff_eq_of_mvpoly_poly_lem_232 {σ R : Type} [CommRing R] (F : MvPolynomial σ R) (m : ℕ) :
    (mvpolyPolyDef_432 σ R F).coeff m = homogeneousComponent m F := by
  induction F using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [poly_deg_eq_lem, Polynomial.coeff_monomial]
    ext d
    rw [coeff_homogeneousComponent, coeff_monomial]
    by_cases hud : u = d
    · subst hud
      by_cases h : u.degree = m <;> simp [h]
    · by_cases h : u.degree = m <;> simp [h, hud, coeff_monomial]
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, hp, hq, map_add]

theorem polynomial_rings_exists_of_mvpoly_poly_lem_12 {σ R : Type} [CommRing R] [IsDomain R] {P H : MvPolynomial σ R}
    {n : ℕ} (hH : H ≠ 0) (hn : H.IsHomogeneous n) (hP : P ∣ H) : ∃ d, P.IsHomogeneous d := by
  obtain ⟨Q, rfl⟩ := hP
  have hfg : mvpolyPolyDef_432 σ R P * mvpolyPolyDef_432 σ R Q =
      Polynomial.monomial n (P * Q) := by
    rw [← map_mul]
    ext m : 1
    rw [coeff_eq_of_mvpoly_poly_lem_232, Polynomial.coeff_monomial, homogeneousComponent_of_mem hn]
    by_cases h : m = n
    · simp [h]
    · simp [h, Ne.symm h]
  have hf : mvpolyPolyDef_432 σ R P ≠ 0 := by
    intro h
    rw [h, zero_mul] at hfg
    exact hH ((Polynomial.monomial_eq_zero_iff _ _).mp hfg.symm)
  have hg : mvpolyPolyDef_432 σ R Q ≠ 0 := by
    intro h
    rw [h, mul_zero] at hfg
    exact hH ((Polynomial.monomial_eq_zero_iff _ _).mp hfg.symm)
  have h1 := Polynomial.natDegree_mul hf hg
  rw [hfg, Polynomial.natDegree_monomial_eq _ hH] at h1
  have h2 := Polynomial.natTrailingDegree_mul hf hg
  rw [hfg, Polynomial.natTrailingDegree_monomial hH] at h2
  have h3 := Polynomial.natTrailingDegree_le_natDegree (mvpolyPolyDef_432 σ R P)
  have h4 := Polynomial.natTrailingDegree_le_natDegree (mvpolyPolyDef_432 σ R Q)
  refine ⟨(mvpolyPolyDef_432 σ R P).natDegree, fun u hu => ?_⟩
  have hc : (homogeneousComponent u.degree P).coeff u ≠ 0 := by
    rw [coeff_homogeneousComponent, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    exact hu
  rw [← coeff_eq_of_mvpoly_poly_lem_232] at hc
  rw [show (Finsupp.weight 1) u = u.degree by rw [Finsupp.degree_eq_weight_one]; rfl]
  by_contra coeff_ne_zero_of_val_lem
  rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h | h
  · exact hc (by
      rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (p := mvpolyPolyDef_432 σ R P)
        (by omega)]
      simp)
  · exact hc (by rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]; simp)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_132 {σ : Type} (v : σ → ℤ) (P : MvPolynomial σ ℤ) :
    eval (fun i => (v i : ℚ)) (map (Int.castRingHom ℚ) P) = (eval v P : ℚ) := by
  rw [eval_map, eval, coe_eval₂Hom]
  have := eval₂_comp_left (Int.castRingHom ℚ) (RingHom.id ℤ) v P
  simp only [eq_intCast, RingHom.comp_id] at this
  exact this.symm

theorem mvpoly_poly_eq_lem_2142 {σ : Type} (P : MvPolynomial σ ℚ) (hP : ∀ a, ∃ z : ℤ, P.coeff a = z) :
    ∃ G : MvPolynomial σ ℤ, map (Int.castRingHom ℚ) G = P := by
  have : P ∈ Set.range (map (Int.castRingHom ℚ)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    rw [Finset.mem_coe, mem_coeffs_iff] at hc
    obtain ⟨a, -, rfl⟩ := hc
    obtain ⟨z, hz⟩ := hP a
    exact ⟨z, by simp [hz]⟩
  exact this

theorem mvpoly_poly_irred_exists_lem {K : Type} [Field K] [CharZero K] (k : ℕ) (H : MvPolynomial (Fin 3) ℤ)
    (v : Fin 3 → K) (hH : H ≠ 0) (hk : H.IsHomogeneous k) (core_arithmetic_eq_lem_15176 : aeval v H = 0) :
    ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ), Irreducible (map (Int.castRingHom ℚ) G) ∧
      G.IsHomogeneous e ∧ 1 ≤ e ∧ e ≤ k ∧ aeval v G = 0 ∧
      (∀ p : ℤ, (∀ a, p ∣ G.coeff a) → IsUnit p) ∧
      map (Int.castRingHom ℚ) G ∣ map (Int.castRingHom ℚ) H := by
  classical
  have hinj : Function.Injective (map (σ := Fin 3) (Int.castRingHom ℚ)) :=
    map_injective _ (RingHom.injective_int _)
  set ArtinGaloisNs2100 := map (Int.castRingHom ℚ) H with h_le_hyp_4384
  have h_ne_zero_hyp_1818 : ArtinGaloisNs2100 ≠ 0 := fun h => hH (hinj (by rw [← h_le_hyp_4384, h, map_zero]))
  have h_step_hyp_49772 : ArtinGaloisNs2100.IsHomogeneous k := hk.map _
  have h_le_hyp_120 : aeval v ArtinGaloisNs2100 = 0 := by
    rw [h_le_hyp_4384, polynomial_rings_eq_of_mvpoly_poly_lem_598, core_arithmetic_eq_lem_15176]
  obtain ⟨F, h_step_hyp_40660, h_step_hyp_38258⟩ : ∃ F ∈ UniqueFactorizationMonoid.factors ArtinGaloisNs2100, aeval v F = 0 := by
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod h_ne_zero_hyp_1818
    have h := congrArg (aeval v) hu
    rw [map_mul, h_le_hyp_120, map_multiset_prod] at h
    have hu0 : aeval v (u : MvPolynomial (Fin 3) ℚ) ≠ 0 := (u.isUnit.map (aeval v)).ne_zero
    have h' := (mul_eq_zero.mp h).resolve_right hu0
    rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at h'
    obtain ⟨F, hF, hF0⟩ := h'
    exact ⟨F, hF, hF0⟩
  have h_irred_hyp_84 := UniqueFactorizationMonoid.irreducible_of_factor F h_step_hyp_40660
  have h_eq_hyp_5366 := UniqueFactorizationMonoid.dvd_of_mem_factors h_step_hyp_40660
  have hF0 : F ≠ 0 := h_irred_hyp_84.ne_zero
  obtain ⟨e, h_eq_hyp_8116⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_12 h_ne_zero_hyp_1818 h_step_hyp_49772 h_eq_hyp_5366
  have h_le_hyp_12408 : e ≤ k := by
    obtain ⟨Q, hQ⟩ := h_eq_hyp_5366
    have h_ne_zero_hyp_604 : Q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hQ
      exact h_ne_zero_hyp_1818 hQ
    have := totalDegree_mul_of_isDomain hF0 h_ne_zero_hyp_604
    rw [← hQ, h_step_hyp_49772.totalDegree h_ne_zero_hyp_1818, h_eq_hyp_8116.totalDegree hF0] at this
    omega
  have he1 : 1 ≤ e := by
    by_contra h0
    have he0 : e = 0 := by omega
    have htd : F.totalDegree = 0 := by rw [h_eq_hyp_8116.totalDegree hF0, he0]
    rw [totalDegree_eq_zero_iff_eq_C] at htd
    rw [htd, aeval_C] at h_step_hyp_38258
    have hc0 : F.coeff 0 = 0 := (algebraMap ℚ K).injective (h_step_hyp_38258.trans (map_zero _).symm)
    rw [hc0, C_0] at htd
    exact hF0 htd
  set D : ℕ := ∏ a ∈ F.support, (F.coeff a).den with hD
  have hD0 : (D : ℚ) ≠ 0 := by
    rw [hD, Nat.cast_ne_zero, Finset.prod_ne_zero_iff]
    exact fun a _ => (F.coeff a).den_nz
  obtain ⟨MatrixLinearNs1222, h_ne_zero_hyp_1506⟩ := mvpoly_poly_eq_lem_2142 (C (D : ℚ) * F) (fun a => by
    rw [coeff_C_mul]
    by_cases haF : a ∈ F.support
    · obtain ⟨t, ht⟩ : (F.coeff a).den ∣ D := Finset.dvd_prod_of_mem _ haF
      refine ⟨(F.coeff a).num * t, ?_⟩
      rw [ht]
      push_cast
      rw [← Rat.mul_den_eq_num (F.coeff a)]
      ring
    · rw [notMem_support_iff.mp haF, mul_zero]
      exact ⟨0, by simp⟩)
  have h_ne_zero_hyp_900 : MatrixLinearNs1222 ≠ 0 := by
    rintro rfl
    rw [map_zero] at h_ne_zero_hyp_1506
    exact mul_ne_zero ((isUnit_iff_ne_zero.mpr hD0).map C).ne_zero hF0 h_ne_zero_hyp_1506.symm
  set g : ℤ := MatrixLinearNs1222.support.gcd MatrixLinearNs1222.coeff with h_step_hyp_50890
  have hg : ∀ a, g ∣ MatrixLinearNs1222.coeff a := by
    intro a
    by_cases ha : a ∈ MatrixLinearNs1222.support
    · exact Finset.gcd_dvd ha
    · rw [notMem_support_iff.mp ha]
      exact dvd_zero _
  have hg0 : g ≠ 0 := by
    rw [h_step_hyp_50890, Ne, Finset.gcd_eq_zero_iff]
    intro h
    apply h_ne_zero_hyp_900
    ext a
    by_cases ha : a ∈ MatrixLinearNs1222.support
    · simpa using h a ha
    · simpa using notMem_support_iff.mp ha
  obtain ⟨G, hG⟩ := mvpoly_poly_eq_lem_2142 (C ((g : ℚ)⁻¹) * map (Int.castRingHom ℚ) MatrixLinearNs1222) (fun a => by
    obtain ⟨t, ht⟩ := hg a
    refine ⟨t, ?_⟩
    rw [coeff_C_mul, coeff_map, ht]
    have : (g : ℚ) ≠ 0 := by exact_mod_cast hg0
    simp only [eq_intCast, Int.cast_mul]
    field_simp)
  have h_cont_hyp_150 : ∀ a, MatrixLinearNs1222.coeff a = g * G.coeff a := by
    intro a
    have h := congrArg (fun P => P.coeff a) hG
    simp only [coeff_map, coeff_C_mul, eq_intCast] at h
    have : (g : ℚ) ≠ 0 := by exact_mod_cast hg0
    have h2 : ((MatrixLinearNs1222.coeff a : ℤ) : ℚ) = (g * G.coeff a : ℤ) := by
      push_cast
      rw [h]
      field_simp
    exact_mod_cast h2
  set c : ℚ := (g : ℚ)⁻¹ * D with hc
  have hc0 : c ≠ 0 := mul_ne_zero (inv_ne_zero (by exact_mod_cast hg0)) hD0
  have h_le_hyp_14450 : map (Int.castRingHom ℚ) G = C c * F := by
    rw [hG, h_ne_zero_hyp_1506, ← mul_assoc, ← C_mul]
  have h_eq_hyp_7768 : IsUnit (C c : MvPolynomial (Fin 3) ℚ) := (isUnit_iff_ne_zero.mpr hc0).map C
  refine ⟨G, e, ?_, ?_, he1, h_le_hyp_12408, ?_, ?_, ?_⟩
  · rw [h_le_hyp_14450, irreducible_isUnit_mul h_eq_hyp_7768]
    exact h_irred_hyp_84
  · apply IsHomogeneous.of_map (RingHom.injective_int (Int.castRingHom ℚ))
    rw [h_le_hyp_14450]
    exact h_eq_hyp_8116.C_mul c
  · rw [← polynomial_rings_eq_of_mvpoly_poly_lem_598, h_le_hyp_14450, map_mul, h_step_hyp_38258, mul_zero]
  · intro p hp
    have hpg : p * g ∣ g := by
      rw [h_step_hyp_50890]
      refine Finset.dvd_gcd fun a _ => ?_
      rw [h_cont_hyp_150 a, mul_comm p g]
      exact mul_dvd_mul_left g (hp a)
    have : p ∣ 1 := by
      rw [← mul_dvd_mul_iff_right hg0, one_mul]
      exact hpg
    exact isUnit_of_dvd_one this
  · rw [h_le_hyp_14450]
    exact h_eq_hyp_7768.mul_left_dvd.mpr h_eq_hyp_5366

theorem coeff_norm_eq_of_poly_lem (p : Polynomial ℤ) (i : ℕ) :
    ((p.coeff i).natAbs : ℝ) = ‖(p.map (Int.castRingHom ℂ)).coeff i‖ := by
  rw [Polynomial.coeff_map, eq_intCast, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]

theorem supp_coeff_le_of_poly_lem_6 (h : Polynomial ℤ) :
    (h.map (Int.castRingHom ℂ)).mahlerMeasure ≤ ∑ i ∈ h.support, ((h.coeff i).natAbs : ℝ) := by
  refine (Polynomial.mahlerMeasure_le_sum_norm_coeff _).trans_eq ?_
  rw [Polynomial.sum_def, Polynomial.support_map_of_injective _ (RingHom.injective_int _)]
  exact Finset.sum_congr rfl fun i _ => (coeff_norm_eq_of_poly_lem h i).symm

theorem supp_coeff_le_of_poly_lem_4 (g h : Polynomial ℤ) (hg : g.IsPrimitive) (hh : h ≠ 0)
    (hd : g.map (Int.castRingHom ℚ) ∣ h.map (Int.castRingHom ℚ)) :
    ∑ i ∈ g.support, (g.coeff i).natAbs ≤
      2 ^ h.natDegree * ∑ i ∈ h.support, (h.coeff i).natAbs := by
  have hd' : g.map (algebraMap ℤ ℚ) ∣ h.map (algebraMap ℤ ℚ) := by
    simpa [algebraMap_int_eq] using hd
  have hgh : g ∣ h := hg.dvd_of_fraction_map_dvd_fraction_map hd'
  have IsPolyCoeffNatDegLePred6 : g.natDegree ≤ h.natDegree := Polynomial.natDegree_le_of_dvd hgh hh
  obtain ⟨q, rfl⟩ := hgh
  have hq : q ≠ 0 := by rintro rfl; exact hh (by simp)
  set M := ((g * q).map (Int.castRingHom ℂ)).mahlerMeasure with hM
  have prop_fld_1538 : 0 ≤ M := Polynomial.mahlerMeasure_nonneg _
  have h_supp_le_hyp_2 : (g.map (Int.castRingHom ℂ)).natDegree = g.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) _
  have h_step_hyp_40776 : ∀ i, ((g.coeff i).natAbs : ℝ) ≤ (g.natDegree.choose i : ℝ) * M := by
    intro i
    rw [coeff_norm_eq_of_poly_lem, ← h_supp_le_hyp_2, hM, Polynomial.map_mul]
    exact Polynomial.norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure i _ _
      (Polynomial.one_le_mahlerMeasure_of_ne_zero hq)
  have hsub : g.support ⊆ Finset.range (g.natDegree + 1) := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi))
  have key : (∑ i ∈ g.support, ((g.coeff i).natAbs : ℝ)) ≤
      (2 : ℝ) ^ (g * q).natDegree * ∑ i ∈ (g * q).support, (((g * q).coeff i).natAbs : ℝ) := by
    calc (∑ i ∈ g.support, ((g.coeff i).natAbs : ℝ))
        ≤ ∑ i ∈ Finset.range (g.natDegree + 1), ((g.coeff i).natAbs : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ i ∈ Finset.range (g.natDegree + 1), (g.natDegree.choose i : ℝ) * M :=
          Finset.sum_le_sum fun i _ => h_step_hyp_40776 i
      _ = (2 : ℝ) ^ g.natDegree * M := by
          rw [← Finset.sum_mul]
          congr 1
          exact_mod_cast Nat.sum_range_choose g.natDegree
      _ ≤ (2 : ℝ) ^ (g * q).natDegree * M :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) IsPolyCoeffNatDegLePred6) prop_fld_1538
      _ ≤ _ := mul_le_mul_of_nonneg_left (supp_coeff_le_of_poly_lem_6 _) (by positivity)
  exact_mod_cast key

theorem poly_supp_mem_of_mvpoly_lem_22 (m : ℕ) (P : MvPolynomial (Fin 3) ℤ) :
    aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] P =
      ∑ a ∈ P.support, Polynomial.monomial (a 1 + (m + 1) * a 2) (P.coeff a) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three,
    ← Polynomial.C_mul_X_pow_eq_monomial]
  change algebraMap ℤ (Polynomial ℤ) (P.coeff a) *
    (1 ^ a 0 * Polynomial.X ^ a 1 * (Polynomial.X ^ (m + 1)) ^ a 2) = _
  rw [one_pow, one_mul, ← pow_mul, pow_add, Polynomial.algebraMap_eq]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1268 (P : MvPolynomial (Fin 3) ℤ) (d : ℕ) (hP : P.IsHomogeneous d)
    (a : Fin 3 →₀ ℕ) (ha : a ∈ P.support) : a 0 + a 1 + a 2 = d := by
  have h := hP (MvPolynomial.mem_support_iff.mp ha)
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using h

theorem polynomial_rings_eq_lem_3116 (m d : ℕ) (hdm : d ≤ m) (a b : Fin 3 →₀ ℕ) (ha : a 0 + a 1 + a 2 = d)
    (hb : b 0 + b 1 + b 2 = d) (h : a 1 + (m + 1) * a 2 = b 1 + (m + 1) * b 2) : a = b := by
  have h2 : a 2 = b 2 := by
    have h' := congrArg (· / (m + 1)) h
    rw [Nat.add_mul_div_left _ _ (Nat.succ_pos m), Nat.add_mul_div_left _ _ (Nat.succ_pos m),
      Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)] at h'
    simpa using h'
  rw [h2] at h
  have h1 : a 1 = b 1 := Nat.add_right_cancel h
  ext i
  fin_cases i
  · show a 0 = b 0
    omega
  · exact h1
  · exact h2

theorem poly_coeff_eq_of_mvpoly_lem_4 (m d : ℕ) (hdm : d ≤ m) (P : MvPolynomial (Fin 3) ℤ)
    (hP : P.IsHomogeneous d) (a : Fin 3 →₀ ℕ) (ha : a ∈ P.support) :
    (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] P).coeff
      (a 1 + (m + 1) * a 2) = P.coeff a := by
  rw [poly_supp_mem_of_mvpoly_lem_22, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b hb hba
    rw [if_neg]
    intro h
    exact hba (polynomial_rings_eq_lem_3116 m d hdm b a (polynomial_rings_eq_of_mvpoly_poly_lem_1268 P d hP b hb)
      (polynomial_rings_eq_of_mvpoly_poly_lem_1268 P d hP a ha) h)
  · intro h
    exact absurd ha h

theorem poly_supp_mem_of_mvpoly_lem_24 (m d : ℕ) (hdm : d ≤ m) (P : MvPolynomial (Fin 3) ℤ)
    (hP : P.IsHomogeneous d) :
    ∑ i ∈ (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] P).support,
      ((aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] P).coeff i).natAbs =
      sum_le_lem_8 P := by
  set f : (Fin 3 →₀ ℕ) → ℕ := fun a => a 1 + (m + 1) * a 2 with hf
  have hsub : (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] P).support ⊆
      P.support.image f := by
    intro i hi
    by_contra hni
    apply (Polynomial.mem_support_iff.mp hi)
    rw [poly_supp_mem_of_mvpoly_lem_22, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [Polynomial.coeff_monomial, if_neg]
    intro h
    exact hni (Finset.mem_image.mpr ⟨b, hb, h⟩)
  rw [Finset.sum_subset hsub fun i _ hi => by rw [Polynomial.notMem_support_iff.mp hi]; rfl]
  rw [Finset.sum_image fun a ha b hb h => polynomial_rings_eq_lem_3116 m d hdm a b (polynomial_rings_eq_of_mvpoly_poly_lem_1268 P d hP a ha)
    (polynomial_rings_eq_of_mvpoly_poly_lem_1268 P d hP b hb) h]
  unfold sum_le_lem_8
  exact Finset.sum_congr rfl fun a ha => by rw [poly_coeff_eq_of_mvpoly_lem_4 m d hdm P hP a ha]

theorem poly_eq_of_mvpoly_lem_160 (m : ℕ) (P : MvPolynomial (Fin 3) ℤ) :
    aeval ![(1 : Polynomial ℚ), Polynomial.X, Polynomial.X ^ (m + 1)]
        (map (Int.castRingHom ℚ) P) =
      (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] P).map
        (Int.castRingHom ℚ) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, map_X, hp, Polynomial.map_mul]
    fin_cases i <;> simp


theorem polynomial_rings_le_of_mvpoly_poly_lem_104 (m e k : ℕ) (G H : MvPolynomial (Fin 3) ℤ) (he : G.IsHomogeneous e)
    (hk : H.IsHomogeneous k) (artin_galois_eq_lem_8704 : k ≤ m) (hH : H ≠ 0)
    (hG : ∀ p : ℤ, (∀ a, p ∣ G.coeff a) → IsUnit p)
    (hd : map (Int.castRingHom ℚ) G ∣ map (Int.castRingHom ℚ) H) :
    sum_le_lem_8 G ≤ 2 ^ (m * (m + 1)) * sum_le_lem_8 H := by
  have h_ne_zero_hyp_1506 : G ≠ 0 := by
    rintro rfl
    have h2 := hG 2 (by simp)
    simp [Int.isUnit_iff] at h2
  have hinj : Function.Injective (map (Int.castRingHom ℚ) : MvPolynomial (Fin 3) ℤ → _) :=
    map_injective _ Int.cast_injective
  have h_le_hyp_11988 : map (Int.castRingHom ℚ) G ≠ 0 := fun h => h_ne_zero_hyp_1506 (hinj (by rw [h, map_zero]))
  have h_log_height_le_hyp_20 : map (Int.castRingHom ℚ) H ≠ 0 := fun h => hH (hinj (by rw [h, map_zero]))
  have h_le_hyp_12408 : e ≤ k := by
    obtain ⟨Q, hQ⟩ := hd
    have h_ne_zero_hyp_604 : Q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hQ
      exact h_log_height_le_hyp_20 hQ
    have h := congrArg totalDegree hQ
    rw [totalDegree_mul_of_isDomain h_le_hyp_11988 h_ne_zero_hyp_604, (hk.map _).totalDegree h_log_height_le_hyp_20,
      (he.map _).totalDegree h_le_hyp_11988] at h
    omega
  have hem : e ≤ m := h_le_hyp_12408.trans artin_galois_eq_lem_8704
  have hprim :
      (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] G).IsPrimitive := by
    intro r hr
    rw [Polynomial.C_dvd_iff_dvd_coeff] at hr
    refine hG r fun a => ?_
    by_cases ha : a ∈ G.support
    · rw [← poly_coeff_eq_of_mvpoly_lem_4 m e hem G he a ha]
      exact hr _
    · rw [MvPolynomial.mem_support_iff, not_not] at ha
      rw [ha]
      exact dvd_zero r
  have h_ne_zero_hyp_280 : aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] H ≠ 0 := by
    obtain ⟨a, ha0⟩ := ne_zero_iff.mp hH
    have ha : a ∈ H.support := MvPolynomial.mem_support_iff.mpr ha0
    intro h0
    have h := poly_coeff_eq_of_mvpoly_lem_4 m k artin_galois_eq_lem_8704 H hk a ha
    rw [h0, Polynomial.coeff_zero] at h
    exact ha0 h.symm
  have hdvd : (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] G).map
      (Int.castRingHom ℚ) ∣
      (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] H).map
        (Int.castRingHom ℚ) := by
    rw [← poly_eq_of_mvpoly_lem_160, ← poly_eq_of_mvpoly_lem_160]
    exact map_dvd _ hd
  have IsPolyCoeffNatDegLePred6 : (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] H).natDegree ≤
      m * (m + 1) := by
    rw [poly_supp_mem_of_mvpoly_lem_22]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a ha => ?_
    refine (Polynomial.natDegree_monomial_le _).trans ?_
    have h := polynomial_rings_eq_of_mvpoly_poly_lem_1268 H k hk a ha
    nlinarith
  have hB := supp_coeff_le_of_poly_lem_4 _ _ hprim h_ne_zero_hyp_280 hdvd
  rw [poly_supp_mem_of_mvpoly_lem_24 m e hem G he, poly_supp_mem_of_mvpoly_lem_24 m k artin_galois_eq_lem_8704 H hk] at hB
  exact hB.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) IsPolyCoeffNatDegLePred6))

theorem mvpolyPolyDef_6 {K : Type} [Field K] [CharZero K] (m k : ℕ) (H : MvPolynomial (Fin 3) ℤ)
    (v : Fin 3 → K) (hH : H ≠ 0) (hk : H.IsHomogeneous k) (hb : Bounded2 m H)
    (core_arithmetic_eq_lem_15176 : aeval v H = 0) :
    ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ), Irreducible (map (Int.castRingHom ℚ) G) ∧
      G.IsHomogeneous e ∧ 1 ≤ e ∧ e ≤ m ∧ aeval v G = 0 ∧ sum_le_lem_8 G ≤ 2 ^ (m * (m + 3)) := by
  obtain ⟨G, e, hirr, he, he1, h_le_hyp_12408, h_step_hyp_7080, hprim, hdvd⟩ := mvpoly_poly_irred_exists_lem k H v hH hk core_arithmetic_eq_lem_15176
  have artin_galois_eq_lem_8704 : k ≤ m := by
    have h := hb.1
    rwa [hk.totalDegree hH] at h
  refine ⟨G, e, hirr, he, he1, h_le_hyp_12408.trans artin_galois_eq_lem_8704, h_step_hyp_7080, ?_⟩
  have h1 := polynomial_rings_le_of_mvpoly_poly_lem_104 m e k G H he hk artin_galois_eq_lem_8704 hH hprim hdvd
  have h2 : sum_le_lem_8 H ≤ 2 ^ m := hb.2
  calc sum_le_lem_8 G ≤ 2 ^ (m * (m + 1)) * sum_le_lem_8 H := h1
    _ ≤ 2 ^ (m * (m + 1)) * 2 ^ m := Nat.mul_le_mul_left _ h2
    _ = 2 ^ (m * (m + 1) + m) := by rw [pow_add]
    _ ≤ 2 ^ (m * (m + 3)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

def IsDegLePred (d : ℕ) (a : Fin 2 →₀ ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![d - (a 0 + a 1), a 0, a 1]

theorem deg_eq_lem_66 (d : ℕ) (a : Fin 2 →₀ ℕ) (h : a 0 + a 1 ≤ d) :
    (IsDegLePred d a).degree = d := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
  simp only [IsDegLePred, Finsupp.coe_equivFunOnFinite_symm]
  simp
  omega

theorem mvpoly_poly_eq_lem_2508 (d : ℕ) (a : Fin 2 →₀ ℕ) (c : ℚ) :
    (aeval ![1, X 0, X 1] (monomial (IsDegLePred d a) c) : MvPolynomial (Fin 2) ℚ) =
      monomial a c := by
  rw [aeval_monomial, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three, Fin.prod_univ_two]
  simp [IsDegLePred, algebraMap_eq]

theorem mvpoly_poly_tot_deg_eq_lem_8 (P : MvPolynomial (Fin 2) ℚ) :
    ∃ Q : MvPolynomial (Fin 3) ℚ, Q.IsHomogeneous P.totalDegree ∧
      (aeval ![1, X 0, X 1] Q : MvPolynomial (Fin 2) ℚ) = P := by
  refine ⟨∑ a ∈ P.support, monomial (IsDegLePred P.totalDegree a) (P.coeff a), ?_, ?_⟩
  · refine IsHomogeneous.sum _ _ _ fun a ha => isHomogeneous_monomial _ ?_
    refine deg_eq_lem_66 _ _ ?_
    have h := le_totalDegree ha
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
  · rw [map_sum]
    simp_rw [mvpoly_poly_eq_lem_2508]
    exact (as_sum P).symm

theorem mvpoly_poly_eq_lem_462 (P : MvPolynomial (Fin 3) ℚ) :
    (aeval ![1, X 0, X 1] P : MvPolynomial (Fin 2) ℚ) =
      Polynomial.eval 1 (finSuccEquiv ℚ 2 P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    simp [Polynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.eval_mul, hp, aeval_X]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [finSuccEquiv_X_zero]
    · rw [finSuccEquiv_X_succ]
      simp only [Polynomial.eval_C, Matrix.cons_val_succ]
      congr 1
      fin_cases j <;> rfl

theorem nat_deg_le_of_mvpoly_poly_lem_4 (P : MvPolynomial (Fin 3) ℚ) (e : ℕ) (hP : P.IsHomogeneous e) :
    (finSuccEquiv ℚ 2 P).natDegree ≤ e := by
  rw [natDegree_finSuccEquiv]
  exact (degreeOf_le_totalDegree P 0).trans hP.totalDegree_le

theorem mvpoly_poly_coeff_mem_lem_78 (P : MvPolynomial (Fin 3) ℚ) :
    (aeval ![1, X 0, X 1] P : MvPolynomial (Fin 2) ℚ) =
      ∑ i ∈ Finset.range ((finSuccEquiv ℚ 2 P).natDegree + 1),
        (finSuccEquiv ℚ 2 P).coeff i := by
  rw [mvpoly_poly_eq_lem_462, Polynomial.eval_eq_sum_range]
  simp

theorem mvpoly_poly_coeff_eq_lem_100 (P : MvPolynomial (Fin 3) ℚ) (e k : ℕ) (hP : P.IsHomogeneous e)
    (hk : k ≤ e) :
    homogeneousComponent (e - k) (aeval ![1, X 0, X 1] P : MvPolynomial (Fin 2) ℚ) =
      (finSuccEquiv ℚ 2 P).coeff k := by
  have hn := nat_deg_le_of_mvpoly_poly_lem_4 P e hP
  rw [mvpoly_poly_coeff_mem_lem_78, map_sum]
  have h : ∀ i ∈ Finset.range ((finSuccEquiv ℚ 2 P).natDegree + 1),
      homogeneousComponent (e - k) ((finSuccEquiv ℚ 2 P).coeff i) =
        if k = i then (finSuccEquiv ℚ 2 P).coeff i else 0 := by
    intro i hi
    have hi' : i ≤ e := by rw [Finset.mem_range] at hi; omega
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr
      (hP.finSuccEquiv_coeff_isHomogeneous i (e - i) (by omega)))]
    by_cases hki : k = i
    · subst hki
      simp
    · simp [hki, show e - k ≠ e - i by omega]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq]
  split_ifs with hk'
  · rfl
  · rw [Finset.mem_range, not_lt] at hk'
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem polynomial_rings_eq_of_mvpoly_poly_lem_682 (P Q : MvPolynomial (Fin 3) ℚ) (e : ℕ) (hP : P.IsHomogeneous e)
    (hQ : Q.IsHomogeneous e)
    (h : (aeval ![1, X 0, X 1] P : MvPolynomial (Fin 2) ℚ) = aeval ![1, X 0, X 1] Q) :
    P = Q := by
  apply (finSuccEquiv ℚ 2).injective
  ext1 k
  by_cases hk : k ≤ e
  · rw [← mvpoly_poly_coeff_eq_lem_100 P e k hP hk, ← mvpoly_poly_coeff_eq_lem_100 Q e k hQ hk, h]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        ((nat_deg_le_of_mvpoly_poly_lem_4 P e hP).trans_lt (by omega)),
      Polynomial.coeff_eq_zero_of_natDegree_lt
        ((nat_deg_le_of_mvpoly_poly_lem_4 Q e hQ).trans_lt (by omega))]

theorem mvpoly_poly_tot_deg_eq_lem_24 (G : MvPolynomial (Fin 3) ℚ) (e : ℕ) (he : G.IsHomogeneous e)
    (hX : ¬ X 0 ∣ G) :
    (aeval ![1, X 0, X 1] G : MvPolynomial (Fin 2) ℚ).totalDegree = e := by
  apply le_antisymm
  · rw [mvpoly_poly_coeff_mem_lem_78]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
    have hi' : i ≤ e := by
      have := nat_deg_le_of_mvpoly_poly_lem_4 G e he
      rw [Finset.mem_range] at hi
      omega
    exact ((he.finSuccEquiv_coeff_isHomogeneous i (e - i) (by omega)).totalDegree_le).trans
      (Nat.sub_le e i)
  · by_contra hlt
    rw [not_le] at hlt
    have h0 := mvpoly_poly_coeff_eq_lem_100 G e 0 he (Nat.zero_le e)
    rw [Nat.sub_zero, homogeneousComponent_eq_zero _ _ hlt] at h0
    apply hX
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr h0.symm
    refine ⟨(finSuccEquiv ℚ 2).symm q, ?_⟩
    apply (finSuccEquiv ℚ 2).injective
    rw [map_mul, AlgEquiv.apply_symm_apply, finSuccEquiv_X_zero, hq]

theorem mvpoly_poly_irred_prop_lem_4 (G : MvPolynomial (Fin 3) ℚ) (e : ℕ) (hirr : Irreducible G)
    (he : G.IsHomogeneous e) (hX : ¬ X 0 ∣ G) :
    Irreducible (aeval ![1, X 0, X 1] G : MvPolynomial (Fin 2) ℚ) := by
  have hD := mvpoly_poly_tot_deg_eq_lem_24 G e he hX
  have h_ne_zero_hyp_1506 : G ≠ 0 := by
    rintro rfl
    exact hX (dvd_zero _)
  have hD0 : (aeval ![1, X 0, X 1] G : MvPolynomial (Fin 2) ℚ) ≠ 0 := fun h =>
    h_ne_zero_hyp_1506 (polynomial_rings_eq_of_mvpoly_poly_lem_682 G 0 e he (isHomogeneous_zero _ _ _) (by rw [h, map_zero]))
  refine ⟨fun hu => ?_, fun A B hAB => ?_⟩
  · obtain ⟨r, hr, h_le_hyp_5952⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    have he0 : e = 0 := by rw [← hD, h_le_hyp_5952, totalDegree_C]
    subst he0
    have val_fld_656 : G = C r :=
      polynomial_rings_eq_of_mvpoly_poly_lem_682 G (C r) 0 he (isHomogeneous_C (σ := Fin 3) r) (by rw [h_le_hyp_5952]; simp)
    rw [val_fld_656] at hirr
    exact hirr.not_isUnit (hr.map C)
  · have h_ne_zero_hyp_1368 : A ≠ 0 := by
      rintro rfl
      exact hD0 (by rw [hAB, zero_mul])
    have hB0 : B ≠ 0 := by
      rintro rfl
      exact hD0 (by rw [hAB, mul_zero])
    obtain ⟨A', hA', h_step_hyp_16604⟩ := mvpoly_poly_tot_deg_eq_lem_8 A
    obtain ⟨B', hB', h_step_hyp_28454⟩ := mvpoly_poly_tot_deg_eq_lem_8 B
    have mvpoly_poly_tot_deg_le_lem_206 : (A' * B').IsHomogeneous e := by
      rw [← hD, hAB, totalDegree_mul_of_isDomain h_ne_zero_hyp_1368 hB0]
      exact hA'.mul hB'
    have hG' : G = A' * B' := polynomial_rings_eq_of_mvpoly_poly_lem_682 G (A' * B') e he mvpoly_poly_tot_deg_le_lem_206 (by
      rw [map_mul, h_step_hyp_16604, h_step_hyp_28454]
      exact hAB)
    rcases hirr.isUnit_or_isUnit hG' with h | h
    · left
      rw [← h_step_hyp_16604]
      exact h.map _
    · right
      rw [← h_step_hyp_28454]
      exact h.map _

theorem mvpoly_poly_eq_lem_1900 (G : MvPolynomial (Fin 3) ℤ) (al x0 x1 : ℤ) :
    map (Int.castRingHom ℚ) (mvpolyPolyMvpolyDef_196 G al x0 x1) =
      aeval ![(1 : MvPolynomial (Fin 2) ℚ), X 0, X 1]
        (aeval (![X 0 - C (al : ℚ) * X 1 + C (x0 : ℚ) * X 2, X 1 + C (x1 : ℚ) * X 2, X 2] :
          Fin 3 → MvPolynomial (Fin 3) ℚ) (map (Int.castRingHom ℚ) G)) := by
  unfold mvpolyPolyMvpolyDef_196
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, aeval_X, map_X]
    congr 1
    fin_cases i <;> (simp [matrix_linear_prop_of_mvpoly_poly_lem_16, mvpolyPolyDef_508]; try ring)

theorem mvpoly_poly_eq_lem_918 (al x0 x1 : ℤ) :
    (aeval (![X 0 - C (al : ℚ) * X 1 + C (x0 : ℚ) * X 2, X 1 + C (x1 : ℚ) * X 2, X 2] :
          Fin 3 → MvPolynomial (Fin 3) ℚ)).comp
      (aeval (![X 0 + C (al : ℚ) * X 1 - C ((x0 : ℚ) + al * x1) * X 2, X 1 - C (x1 : ℚ) * X 2,
          X 2] : Fin 3 → MvPolynomial (Fin 3) ℚ)) = AlgHom.id ℚ _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> (simp; try ring)

theorem mvpoly_poly_eq_lem_1930 (al x0 x1 : ℤ) :
    (aeval (![X 0 + C (al : ℚ) * X 1 - C ((x0 : ℚ) + al * x1) * X 2, X 1 - C (x1 : ℚ) * X 2,
          X 2] : Fin 3 → MvPolynomial (Fin 3) ℚ)).comp
      (aeval (![X 0 - C (al : ℚ) * X 1 + C (x0 : ℚ) * X 2, X 1 + C (x1 : ℚ) * X 2, X 2] :
          Fin 3 → MvPolynomial (Fin 3) ℚ)) = AlgHom.id ℚ _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> (simp; try ring)

theorem mvpoly_poly_prop_lem_248 (al x0 x1 : ℤ) (i : Fin 3) :
    ((![X 0 - C (al : ℚ) * X 1 + C (x0 : ℚ) * X 2, X 1 + C (x1 : ℚ) * X 2, X 2] :
          Fin 3 → MvPolynomial (Fin 3) ℚ) i).IsHomogeneous 1 := by
  fin_cases i
  · exact ((isHomogeneous_X ℚ 0).sub (isHomogeneous_C_mul_X _ 1)).add (isHomogeneous_C_mul_X _ 2)
  · exact (isHomogeneous_X ℚ 1).add (isHomogeneous_C_mul_X _ 2)
  · exact isHomogeneous_X ℚ 2

theorem mvpoly_poly_eq_lem_780 (G : MvPolynomial (Fin 3) ℤ) (al x0 x1 : ℤ) :
    eval ![(0 : ℚ), 0, 1]
        (aeval (![X 0 - C (al : ℚ) * X 1 + C (x0 : ℚ) * X 2, X 1 + C (x1 : ℚ) * X 2, X 2] :
          Fin 3 → MvPolynomial (Fin 3) ℚ) (map (Int.castRingHom ℚ) G)) =
      ((eval ![x0, x1, 1] G : ℤ) : ℚ) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]; push_cast; ring
  | mul_X p i hp =>
    simp only [map_mul, hp, aeval_X, map_X, eval_X]
    push_cast
    congr 1
    fin_cases i <;> simp

theorem irred_prop_of_mvpoly_poly_lem_4 (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e) (he1 : 1 ≤ e)
    (al x0 x1 : ℤ) (hc : eval ![x0, x1, 1] G ≠ 0) :
    Irreducible (map (Int.castRingHom ℚ) (mvpolyPolyMvpolyDef_196 G al x0 x1)) := by
  let E := AlgEquiv.ofAlgHom _ _ (mvpoly_poly_eq_lem_918 al x0 x1) (mvpoly_poly_eq_lem_1930 al x0 x1)
  have hF : Irreducible (E (map (Int.castRingHom ℚ) G)) := (MulEquiv.irreducible_iff E).mpr hirr
  have h_eq_hyp_8116 := (he.map (Int.castRingHom ℚ)).aeval _ (mvpoly_poly_prop_lem_248 al x0 x1)
  rw [one_mul] at h_eq_hyp_8116
  rw [mvpoly_poly_eq_lem_1900]
  refine mvpoly_poly_irred_prop_lem_4 _ e hF h_eq_hyp_8116 ?_
  rintro ⟨Q, hQ⟩
  have h0 := congrArg (eval ![(0 : ℚ), 0, 1]) hQ
  change eval ![(0 : ℚ), 0, 1] (aeval (![X 0 - C (al : ℚ) * X 1 + C (x0 : ℚ) * X 2,
    X 1 + C (x1 : ℚ) * X 2, X 2] : Fin 3 → MvPolynomial (Fin 3) ℚ) (map (Int.castRingHom ℚ) G)) =
    eval ![(0 : ℚ), 0, 1] (X 0 * Q) at h0
  rw [mvpoly_poly_eq_lem_780, map_mul, eval_X] at h0
  simp at h0
  exact hc h0

theorem supp_deg_lt_of_mvpoly_poly_lem {σ : Type} (Q R : MvPolynomial σ ℤ) (n m : ℕ)
    (hQ : ∀ d ∈ Q.support, d.degree < n) (hR : R.totalDegree ≤ m) :
    ∀ d ∈ (Q * R).support, d.degree < n + m := by
  classical
  intro d hd
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul Q R hd)
  have hb' : b.degree ≤ m := le_trans (le_of_eq rfl) ((le_totalDegree hb).trans hR)
  rw [map_add]
  exact Nat.add_lt_add_of_lt_of_le (hQ a ha) hb'

theorem supp_deg_lt_of_mvpoly_poly_lem_8 {σ : Type} (P Q : MvPolynomial σ ℤ) (n : ℕ)
    (hP : ∀ d ∈ P.support, d.degree < n) (hQ : ∀ d ∈ Q.support, d.degree < n) :
    ∀ d ∈ (P + Q).support, d.degree < n := by
  classical
  intro d hd
  rcases Finset.mem_union.mp (support_add hd) with h | h
  exacts [hP d h, hQ d h]

theorem supp_deg_lt_of_mvpoly_poly_lem_4 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (n : ℕ)
    (hf : ∀ i ∈ s, ∀ d ∈ (f i).support, d.degree < n) :
    ∀ d ∈ (∑ i ∈ s, f i).support, d.degree < n := by
  classical
  intro d hd
  obtain ⟨i, hi, hd'⟩ := Finset.mem_biUnion.mp (support_sum hd)
  exact hf i hi d hd'

theorem supp_deg_lt_of_mvpoly_poly_lem_2 {σ ι : Type} (s : Finset ι) (a b : ι → MvPolynomial σ ℤ)
    (k : ι → ℕ) (hab : ∀ i ∈ s, ∀ d ∈ (a i - b i).support, d.degree < k i)
    (ha : ∀ i ∈ s, (a i).totalDegree ≤ k i) (hb : ∀ i ∈ s, (b i).totalDegree ≤ k i) :
    ∀ d ∈ (∏ i ∈ s, a i - ∏ i ∈ s, b i).support, d.degree < ∑ i ∈ s, k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have hs := Finset.mem_insert_self i s
    have hsub : ∀ j ∈ s, j ∈ insert i s := fun j hj => Finset.mem_insert_of_mem hj
    have e1 : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
        (a i - b i) * ∏ j ∈ s, a j + (∏ j ∈ s, a j - ∏ j ∈ s, b j) * b i := by ring
    rw [e1]
    refine supp_deg_lt_of_mvpoly_poly_lem_8 _ _ _ (supp_deg_lt_of_mvpoly_poly_lem _ _ _ _ (hab i hs) ?_) ?_
    · exact (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun j hj => ha j (hsub j hj))
    · rw [add_comm]
      exact supp_deg_lt_of_mvpoly_poly_lem _ _ _ _ (ih (fun j hj => hab j (hsub j hj))
        (fun j hj => ha j (hsub j hj)) (fun j hj => hb j (hsub j hj))) (hb i hs)

theorem supp_deg_lt_of_mvpoly_poly_lem_6 {σ : Type} (a b : MvPolynomial σ ℤ) (n : ℕ)
    (hab : ∀ d ∈ (a - b).support, d.degree < 1) (ha : a.totalDegree ≤ 1)
    (hb : b.totalDegree ≤ 1) : ∀ d ∈ (a ^ n - b ^ n).support, d.degree < n := by
  have h := supp_deg_lt_of_mvpoly_poly_lem_2 (Finset.range n) (fun _ => a) (fun _ => b) (fun _ => 1)
    (fun _ _ => hab) (fun _ _ => ha) (fun _ _ => hb)
  simpa using h

theorem supp_deg_lt_of_mvpoly_poly_lem_10 {σ τ : Type} (G : MvPolynomial σ ℤ) (e : ℕ)
    (he : G.IsHomogeneous e) (a b : σ → MvPolynomial τ ℤ)
    (hab : ∀ i, ∀ d ∈ (a i - b i).support, d.degree < 1)
    (ha : ∀ i, (a i).totalDegree ≤ 1) (hb : ∀ i, (b i).totalDegree ≤ 1) :
    ∀ d ∈ (aeval a G - aeval b G).support, d.degree < e := by
  classical
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, ← Finset.sum_sub_distrib]
  refine supp_deg_lt_of_mvpoly_poly_lem_4 _ _ _ fun c hc => ?_
  rw [← mul_sub, mul_comm]
  have hce : c.degree = e := (he.degree_eq_sum_deg_support hc).symm
  have deriv_coeff_nat_deg_le_lem_6 : ∀ (p : MvPolynomial τ ℤ) (n : ℕ), p.totalDegree ≤ 1 → (p ^ n).totalDegree ≤ n :=
    fun p n hp => (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left n hp)
  have h := supp_deg_lt_of_mvpoly_poly_lem _ (algebraMap ℤ (MvPolynomial τ ℤ) (G.coeff c)) _ 0
    (supp_deg_lt_of_mvpoly_poly_lem_2 c.support (fun i => a i ^ c i) (fun i => b i ^ c i) (fun i => c i)
      (fun i _ => supp_deg_lt_of_mvpoly_poly_lem_6 _ _ _ (hab i) (ha i) (hb i))
      (fun i _ => deriv_coeff_nat_deg_le_lem_6 _ _ (ha i)) (fun i _ => deriv_coeff_nat_deg_le_lem_6 _ _ (hb i)))
    (by rw [algebraMap_eq, totalDegree_C])
  rw [add_zero, ← Finsupp.degree_apply, hce] at h
  exact h

theorem mvpoly_poly_prop_lem_52 (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4) :
    (matrix_linear_prop_of_mvpoly_poly_lem_16 c 0 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) i).IsHomogeneous 1 := by
  unfold matrix_linear_prop_of_mvpoly_poly_lem_16
  rw [mul_zero, zero_add, ← eq_intCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ) (c i 1),
    ← eq_intCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ) (c i 2)]
  exact (isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)

theorem mvpoly_poly_supp_lt_lem_6 (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4) :
    ∀ d ∈ (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) i -
      matrix_linear_prop_of_mvpoly_poly_lem_16 c 0 (X 0) (X 1) i).support, d.degree < 1 := by
  have h : matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) i - matrix_linear_prop_of_mvpoly_poly_lem_16 c 0 (X 0) (X 1) i =
      C (c i 0) := by
    unfold matrix_linear_prop_of_mvpoly_poly_lem_16
    rw [eq_intCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ)]
    ring
  rw [h]
  intro d hd
  rw [MvPolynomial.mem_support_iff, coeff_C] at hd
  split_ifs at hd with h0
  · subst h0; simp
  · exact absurd rfl hd

theorem polynomial_rings_eq_of_mvpoly_poly_lem_802 {σ τ S : Type} [CommSemiring S] [Algebra ℤ S] (f : τ → S)
    (g : σ → MvPolynomial τ ℤ) (φ : MvPolynomial σ ℤ) :
    aeval f (aeval g φ) = aeval (fun i => aeval f (g i)) φ := by
  rw [aeval_eq_bind₁ g, aeval_bind₁]

theorem polynomial_rings_eq_of_deg_lem (e : ℕ) (d : Fin 2 →₀ ℕ) (hd : d.degree = e)
    (h : d 0 = 0 ∨ d 1 = e) : d = Finsupp.single 1 e := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hd
  ext i
  fin_cases i <;> simp <;> omega

theorem poly_coeff_le_of_mvpoly_lem_2 (L : MvPolynomial (Fin 2) ℤ) (e : ℕ) (hL : L.IsHomogeneous e) :
    (aeval ![1, Polynomial.X] L : Polynomial ℚ).natDegree ≤ e ∧
      (aeval ![1, Polynomial.X] L : Polynomial ℚ).coeff e = ((eval ![0, 1] L : ℤ) : ℚ) := by
  classical
  have hsum : (aeval ![1, Polynomial.X] L : Polynomial ℚ) =
      ∑ d ∈ L.support, Polynomial.C ((L.coeff d : ℤ) : ℚ) * Polynomial.X ^ d 1 := by
    rw [aeval_def, eval₂_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [Fin.prod_univ_two]
  have IsPolyCoeffNatDegLePred6 : ∀ d ∈ L.support, d.degree = e := fun d hd =>
    (hL.degree_eq_sum_deg_support hd).symm
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : eval ![0, 1] L = L.coeff (Finsupp.single 1 e) := by
    rw [eval_eq']
    rw [Finset.sum_eq_single (Finsupp.single 1 e)]
    · simp [Fin.prod_univ_two]
    · intro b hb coeff_ne_zero_of_val_lem
      have h0 : b 0 ≠ 0 := fun h0 => coeff_ne_zero_of_val_lem (polynomial_rings_eq_of_deg_lem e b (IsPolyCoeffNatDegLePred6 b hb) (Or.inl h0))
      simp [Fin.prod_univ_two, zero_pow h0]
    · intro hn
      rw [notMem_support_iff.mp hn, zero_mul]
  refine ⟨?_, ?_⟩
  · rw [hsum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have := Finsupp.le_degree 1 d
    rwa [IsPolyCoeffNatDegLePred6 d hd] at this
  · rw [hsum, Polynomial.finsetSum_coeff, matrix_linear_eq_of_mvpoly_poly_lem_12]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (Finsupp.single 1 e)]
    · simp
    · intro b hb coeff_ne_zero_of_val_lem
      split_ifs with h
      · exact absurd (polynomial_rings_eq_of_deg_lem e b (IsPolyCoeffNatDegLePred6 b hb) (Or.inr h.symm)) coeff_ne_zero_of_val_lem
      · rfl
    · intro hn
      simp [notMem_support_iff.mp hn]


theorem poly_nat_deg_eq_of_mvpoly_lem_2 (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (he : G.IsHomogeneous e) (al x0 x1 : ℤ)
    (hc : eval ![x0, x1, 1] G ≠ 0) :
    (mvpolyPolyMvpolyDef_196 G al x0 x1).totalDegree = e ∧
      top (mvpolyPolyMvpolyDef_196 G al x0 x1) = aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G ∧
      (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G : Polynomial ℚ).natDegree =
        e := by
  have h_ne_zero_hyp_1506 : G ≠ 0 := by
    rintro rfl
    simp at hc
  obtain ⟨L, h_log_abs_hyp_20⟩ : ∃ L, L = aeval (fun j : Fin 3 =>
      matrix_linear_prop_of_mvpoly_poly_lem_16 (mvpolyPolyDef_508 al x0 x1) 0 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) j.castSucc) G := ⟨_, rfl⟩
  have h_step_hyp_63388 : L.IsHomogeneous e := by
    rw [h_log_abs_hyp_20]
    simpa using he.aeval _ (fun j => mvpoly_poly_prop_lem_52 (mvpolyPolyDef_508 al x0 x1) j.castSucc)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ d ∈ (mvpolyPolyMvpolyDef_196 G al x0 x1 - L).support, d.degree < e := by
    rw [h_log_abs_hyp_20]
    exact supp_deg_lt_of_mvpoly_poly_lem_10 G e he _ _ (fun i => mvpoly_poly_supp_lt_lem_6 _ _)
      (fun i => mvpoly_poly_tot_deg_le_lem_118 _ _) (fun i => (mvpoly_poly_prop_lem_52 _ _).totalDegree_le)
  have hcomp : homogeneousComponent e (mvpolyPolyMvpolyDef_196 G al x0 x1) = L := by
    have h : mvpolyPolyMvpolyDef_196 G al x0 x1 = L + (mvpolyPolyMvpolyDef_196 G al x0 x1 - L) := by ring
    rw [h, map_add, homogeneousComponent_eq_self h_step_hyp_63388,
      homogeneousComponent_eq_zero' e _ fun d hd => (polynomial_rings_le_of_mvpoly_poly_lem_152 d hd).ne, add_zero]
  have zmodDef_48 : eval ![0, 1] L = eval ![x0, x1, 1] G := by
    have hk : ∀ {σ : Type} (f : σ → ℤ) (p : MvPolynomial σ ℤ), eval f p = aeval f p :=
      fun f p => by rw [aeval_eq_eval₂Hom, Algebra.algebraMap_self]; rfl
    rw [hk, hk, h_log_abs_hyp_20, polynomial_rings_eq_of_mvpoly_poly_lem_802]
    refine congrArg (fun f => aeval f G) (funext fun j => ?_)
    fin_cases j <;> simp [matrix_linear_prop_of_mvpoly_poly_lem_16, mvpolyPolyDef_508]
  have h_le_hyp_4022 : L ≠ 0 := by
    rintro rfl
    rw [map_zero] at zmodDef_48
    exact hc zmodDef_48.symm
  have h_le_hyp_7034 : (mvpolyPolyMvpolyDef_196 G al x0 x1).totalDegree = e := by
    refine le_antisymm ?_ ?_
    · exact (tot_deg_le_of_mvpoly_poly_lem_124 G _ fun i => mvpoly_poly_tot_deg_le_lem_118 _ _).trans
        (he.totalDegree h_ne_zero_hyp_1506).le
    · by_contra h
      have h0 := homogeneousComponent_eq_zero e _ (not_le.mp h)
      rw [hcomp] at h0
      exact h_le_hyp_4022 h0
  have hT : (aeval ![1, Polynomial.X] L : Polynomial ℚ) =
      aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G := by
    rw [h_log_abs_hyp_20, polynomial_rings_eq_of_mvpoly_poly_lem_802]
    refine congrArg (fun f => aeval f G) (funext fun j => ?_)
    fin_cases j <;> simp [matrix_linear_prop_of_mvpoly_poly_lem_16, mvpolyPolyDef_508] <;> ring
  refine ⟨h_le_hyp_7034, ?_, ?_⟩
  · unfold top
    rw [h_le_hyp_7034, hcomp, hT]
  · rw [← hT]
    have h := poly_coeff_le_of_mvpoly_lem_2 L e h_step_hyp_63388
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero h.1 ?_
    rw [h.2, zmodDef_48]
    exact_mod_cast hc

theorem poly_coeff_nat_deg_le_lem_10 {R : Type} [CommRing R] (c d : R) :
    (Polynomial.C c + Polynomial.C d * Polynomial.X : Polynomial R).natDegree ≤ 1 ∧
      (Polynomial.C c + Polynomial.C d * Polynomial.X : Polynomial R).coeff 1 = d := by
  constructor
  · rw [add_comm]; exact Polynomial.natDegree_linear_le
  · simp [Polynomial.coeff_C]

theorem poly_coeff_nat_deg_le_lem_24 {R : Type} [CommRing R] (c d : Fin 3 → R) (m : Fin 3 →₀ ℕ) :
    (∏ i, (Polynomial.C (c i) + Polynomial.C (d i) * Polynomial.X) ^ m i).natDegree ≤
        m 0 + m 1 + m 2 ∧
      (∏ i, (Polynomial.C (c i) + Polynomial.C (d i) * Polynomial.X) ^ m i).coeff
        (m 0 + m 1 + m 2) = ∏ i, d i ^ m i := by
  have hd : ∀ i, ((Polynomial.C (c i) + Polynomial.C (d i) * Polynomial.X) ^ m i).natDegree
      ≤ m i := fun i =>
    (Polynomial.natDegree_pow_le_of_le (m i) (poly_coeff_nat_deg_le_lem_10 (c i) (d i)).1).trans (by simp)
  have hc : ∀ i, ((Polynomial.C (c i) + Polynomial.C (d i) * Polynomial.X) ^ m i).coeff (m i)
      = d i ^ m i := fun i => by
    have h := Polynomial.coeff_pow_of_natDegree_le (m := m i) (poly_coeff_nat_deg_le_lem_10 (c i) (d i)).1
    rwa [mul_one, (poly_coeff_nat_deg_le_lem_10 (c i) (d i)).2] at h
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  have matrix_linear_le_lem_662 := Polynomial.natDegree_mul_le.trans (add_le_add (hd 0) (hd 1))
  refine ⟨Polynomial.natDegree_mul_le.trans (add_le_add matrix_linear_le_lem_662 (hd 2)), ?_⟩
  rw [Polynomial.coeff_mul_add_eq_of_natDegree_le matrix_linear_le_lem_662 (hd 2),
    Polynomial.coeff_mul_add_eq_of_natDegree_le (hd 0) (hd 1), hc, hc, hc]

theorem coeff_nat_deg_le_of_poly_lem_36 (p q : Polynomial (Polynomial ℚ)) (n k : ℕ)
    (hp : ∀ i, (p.coeff i).natDegree ≤ n) (hq : ∀ i, (q.coeff i).natDegree ≤ k) :
    ∀ i, ((p * q).coeff i).natDegree ≤ n + k := by
  intro i
  rw [Polynomial.coeff_mul]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun x _ =>
    Polynomial.natDegree_mul_le.trans (add_le_add (hp _) (hq _))

theorem coeff_nat_deg_le_of_poly_lem_22 (p : Polynomial (Polynomial ℚ)) (n : ℕ)
    (hp : ∀ i, (p.coeff i).natDegree ≤ n) : ∀ k i, ((p ^ k).coeff i).natDegree ≤ k * n := by
  intro k
  induction k with
  | zero =>
    intro i
    rw [pow_zero, zero_mul, Nat.le_zero, Polynomial.coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    intro i
    rw [pow_succ]
    exact (coeff_nat_deg_le_of_poly_lem_36 _ _ _ _ ih hp i).trans (Nat.succ_mul k n).ge

theorem poly_coeff_nat_deg_le_lem_20 (c d : Polynomial ℚ) (hc : c.natDegree ≤ 1) (hd : d.natDegree ≤ 1) :
    ∀ i, ((Polynomial.C c + Polynomial.C d * Polynomial.X).coeff i).natDegree ≤ 1 := by
  intro i
  have h1 : ((Polynomial.C c).coeff i).natDegree ≤ 1 := by
    rw [Polynomial.coeff_C]; split_ifs <;> simp [hc]
  have h2 : ((Polynomial.C d * Polynomial.X).coeff i).natDegree ≤ 1 := by
    rw [Polynomial.coeff_C_mul_X]; split_ifs <;> simp [hd]
  rw [Polynomial.coeff_add]
  exact (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)

theorem poly_coeff_nat_deg_le_lem_30 (c d : Fin 3 → Polynomial ℚ) (hc : ∀ j, (c j).natDegree ≤ 1)
    (hd : ∀ j, (d j).natDegree ≤ 1) (m : Fin 3 →₀ ℕ) (i : ℕ) :
    ((∏ j, (Polynomial.C (c j) + Polynomial.C (d j) * Polynomial.X) ^ m j).coeff i).natDegree
      ≤ m 0 + m 1 + m 2 := by
  have h := fun j => coeff_nat_deg_le_of_poly_lem_22 _ 1 (poly_coeff_nat_deg_le_lem_20 (c j) (d j) (hc j) (hd j)) (m j)
  rw [Fin.prod_univ_three]
  simpa using coeff_nat_deg_le_of_poly_lem_36 _ _ _ _ (coeff_nat_deg_le_of_poly_lem_36 _ _ _ _ (h 0) (h 1)) (h 2) i

theorem poly_coeff_le_of_mvpoly_lem_22 (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (he : G.IsHomogeneous e)
    (c d : Fin 3 → Polynomial ℚ) :
    (aeval (fun j => Polynomial.C (c j) + Polynomial.C (d j) * Polynomial.X) G :
        Polynomial (Polynomial ℚ)).natDegree ≤ e ∧
      (aeval (fun j => Polynomial.C (c j) + Polynomial.C (d j) * Polynomial.X) G :
        Polynomial (Polynomial ℚ)).coeff e = aeval d G ∧
      ((∀ j, (c j).natDegree ≤ 1) → (∀ j, (d j).natDegree ≤ 1) →
        ∀ i, ((aeval (fun j => Polynomial.C (c j) + Polynomial.C (d j) * Polynomial.X) G :
          Polynomial (Polynomial ℚ)).coeff i).natDegree ≤ e) := by
  have hsum : ∀ m ∈ G.support, m 0 + m 1 + m 2 = e := fun m hm => by
    have h := he (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using h
  have hz : ∀ z : ℤ, algebraMap ℤ (Polynomial (Polynomial ℚ)) z =
      Polynomial.C (algebraMap ℤ (Polynomial ℚ) z) := fun z => by simp
  have h_step_hyp_21172 : ∀ z : ℤ, (algebraMap ℤ (Polynomial ℚ) z).natDegree = 0 := fun z => by simp
  rw [aeval_def, eval₂_eq', aeval_def, eval₂_eq']
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_, ?_, fun hc hd i => ?_⟩
  · rw [hz]
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      (((poly_coeff_nat_deg_le_lem_24 c d m).1).trans (hsum m hm).le)
  · rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hz, Polynomial.coeff_C_mul, ← hsum m hm, (poly_coeff_nat_deg_le_lem_24 c d m).2]
  · rw [Polynomial.finsetSum_coeff]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    rw [hz, Polynomial.coeff_C_mul]
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [h_step_hyp_21172, zero_add, ← hsum m hm]
    exact poly_coeff_nat_deg_le_lem_30 c d hc hd m i

theorem poly_irred_prop_of_mvpoly_lem_2 (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e)
    (x0 x1 : ℤ) (hc : eval ![x0, x1, 1] G ≠ 0) :
    Irreducible (aeval ![Polynomial.C (Polynomial.C (x0 : ℚ)) * Polynomial.X -
        Polynomial.C Polynomial.X, 1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X,
        Polynomial.X] G : Polynomial (Polynomial ℚ)) := by
  set IsSubmoduleCardProdLePred := map (Int.castRingHom ℚ) G with h_card_hyp_48
  set w : Fin 3 → MvPolynomial (Fin 3) ℚ :=
    ![C (x0 : ℚ) * X 2 - X 1, X 0 + C (x1 : ℚ) * X 2, X 2] with hw
  let φ : MvPolynomial (Fin 3) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 3) ℚ :=
    AlgEquiv.ofAlgHom (aeval w) (aeval ![X 1 - C (x1 : ℚ) * X 2, C (x0 : ℚ) * X 2 - X 0, X 2])
      (algHom_ext fun i => by fin_cases i <;> simp [hw])
      (algHom_ext fun i => by fin_cases i <;> simp [hw])
  have hF : Irreducible (aeval w IsSubmoduleCardProdLePred) := (MulEquiv.irreducible_iff φ).mpr hirr
  have hw1 : ∀ i, (w i).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · exact (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_X _ _)
    · exact (isHomogeneous_X _ _).add (isHomogeneous_C_mul_X _ _)
    · exact isHomogeneous_X _ _
  have h_eq_hyp_198 : (aeval w IsSubmoduleCardProdLePred).IsHomogeneous e := by
    simpa using (he.map (Int.castRingHom ℚ)).aeval w hw1
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : (eval ![(0 : ℚ), 0, 1]).comp ((aeval w).toRingHom.comp
      (map (Int.castRingHom ℚ))) = (Int.castRingHom ℚ).comp (eval ![x0, x1, 1]) :=
    ringHom_ext (fun r => by simp) (fun i => by fin_cases i <;> simp [hw])
  have hX : ¬ X 0 ∣ aeval w IsSubmoduleCardProdLePred := by
    rintro ⟨q, hq⟩
    have h := RingHom.congr_fun matrix_linear_eq_of_mvpoly_poly_lem_12 G
    change (eval ![(0 : ℚ), 0, 1]) (aeval w IsSubmoduleCardProdLePred) =
      (Int.castRingHom ℚ) (eval ![x0, x1, 1] G) at h
    rw [hq, eval_mul, eval_X] at h
    simp at h
    exact hc (by exact_mod_cast h.symm)
  have hQ := mvpoly_poly_irred_prop_lem_4 (aeval w IsSubmoduleCardProdLePred) e hF h_eq_hyp_198 hX
  let f : MvPolynomial (Fin 2) ℚ →+* Polynomial (Polynomial ℚ) :=
    (aeval (R := ℚ) (![Polynomial.C Polynomial.X, Polynomial.X] :
      Fin 2 → Polynomial (Polynomial ℚ))).toRingHom
  let g : Polynomial (Polynomial ℚ) →+* MvPolynomial (Fin 2) ℚ :=
    Polynomial.eval₂RingHom
      (Polynomial.eval₂RingHom (C : ℚ →+* MvPolynomial (Fin 2) ℚ) (X 0)) (X 1)
  let ψ : MvPolynomial (Fin 2) ℚ ≃+* Polynomial (Polynomial ℚ) :=
    RingEquiv.ofRingHom f g
      (Polynomial.ringHom_ext' (Polynomial.ringHom_ext (fun q => by simp [f, g]) (by simp [f, g]))
        (by simp [f, g]))
      (ringHom_ext (fun r => by simp [f, g]) (fun i => by fin_cases i <;> simp [f, g]))
  have key : f.comp ((aeval ![1, X 0, X 1]).toRingHom.comp ((aeval w).toRingHom.comp
      (map (Int.castRingHom ℚ)))) = (aeval ![Polynomial.C (Polynomial.C (x0 : ℚ)) *
        Polynomial.X - Polynomial.C Polynomial.X,
        1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X, Polynomial.X]).toRingHom :=
    ringHom_ext (fun r => by simp [f]) (fun i => by fin_cases i <;> simp [f, hw])
  have h := (MulEquiv.irreducible_iff ψ).mpr hQ
  have h2 : ψ (aeval ![1, X 0, X 1] (aeval w IsSubmoduleCardProdLePred)) = aeval ![Polynomial.C (Polynomial.C
      (x0 : ℚ)) * Polynomial.X - Polynomial.C Polynomial.X,
      1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X, Polynomial.X] G :=
    RingHom.congr_fun key G
  rwa [h2] at h

theorem poly_irred_prop_of_mvpoly_lem (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e) (he1 : 1 ≤ e)
    (x0 x1 : ℤ) (hc : eval ![x0, x1, 1] G ≠ 0) :
    Irreducible (aeval ![Polynomial.C (Polynomial.C (x0 : ℚ)) * Polynomial.X -
        Polynomial.C Polynomial.X, 1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X,
        Polynomial.X] G : Polynomial (Polynomial ℚ)) ∧
      (aeval ![Polynomial.C (Polynomial.C (x0 : ℚ)) * Polynomial.X -
        Polynomial.C Polynomial.X, 1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X,
        Polynomial.X] G : Polynomial (Polynomial ℚ)).natDegree = e ∧
      (aeval ![Polynomial.C (Polynomial.C (x0 : ℚ)) * Polynomial.X -
        Polynomial.C Polynomial.X, 1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X,
        Polynomial.X] G : Polynomial (Polynomial ℚ)).leadingCoeff =
        Polynomial.C ((eval ![x0, x1, 1] G : ℤ) : ℚ) ∧
      (∀ i, ((aeval ![Polynomial.C (Polynomial.C (x0 : ℚ)) * Polynomial.X -
        Polynomial.C Polynomial.X, 1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X,
        Polynomial.X] G : Polynomial (Polynomial ℚ)).coeff i).natDegree ≤ e) ∧
      ∀ al : ℤ, (aeval ![Polynomial.C (Polynomial.C (x0 : ℚ)) * Polynomial.X -
        Polynomial.C Polynomial.X, 1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X,
        Polynomial.X] G : Polynomial (Polynomial ℚ)).map (Polynomial.evalRingHom (al : ℚ)) =
        aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
          1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G := by
  have h_eq_hyp_3980 := poly_irred_prop_of_mvpoly_lem_2 G e hirr he x0 x1 hc
  set v : Fin 3 → Polynomial (Polynomial ℚ) := ![Polynomial.C (Polynomial.C (x0 : ℚ)) *
    Polynomial.X - Polynomial.C Polynomial.X,
    1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X, Polynomial.X] with h_step_hyp_52626
  set c : Fin 3 → Polynomial ℚ := ![-Polynomial.X, 1, 0] with h_step_hyp_53444
  set d : Fin 3 → Polynomial ℚ := ![Polynomial.C (x0 : ℚ), Polynomial.C (x1 : ℚ), 1]
    with h_step_hyp_16406
  have core_arithmetic_eq_lem_15176 : v = fun j => Polynomial.C (c j) + Polynomial.C (d j) * Polynomial.X := by
    funext j
    fin_cases j <;> simp [h_step_hyp_52626, h_step_hyp_53444, h_step_hyp_16406] <;> ring
  have h_le_hyp_6002 : aeval d G = Polynomial.C ((eval ![x0, x1, 1] G : ℤ) : ℚ) := by
    have key : (aeval d).toRingHom = (Polynomial.C : ℚ →+* Polynomial ℚ).comp
        ((Int.castRingHom ℚ).comp (eval ![x0, x1, 1])) :=
      ringHom_ext (fun r => by simp) (fun i => by fin_cases i <;> simp [h_step_hyp_16406])
    exact RingHom.congr_fun key G
  obtain ⟨h1, h2, h3⟩ := poly_coeff_le_of_mvpoly_lem_22 G e he c d
  rw [← core_arithmetic_eq_lem_15176] at h1 h2 h3
  have coeff_ne_zero_of_val_lem : (aeval v G).coeff e ≠ 0 := by
    rw [h2, h_le_hyp_6002, Ne, Polynomial.C_eq_zero]
    exact_mod_cast hc
  have IsPolyCoeffNatDegLePred6 : (aeval v G).natDegree = e := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero h1 coeff_ne_zero_of_val_lem
  refine ⟨h_eq_hyp_3980, IsPolyCoeffNatDegLePred6, ?_, h3 (fun j => by fin_cases j <;> simp [h_step_hyp_53444])
    (fun j => by fin_cases j <;> simp [h_step_hyp_16406]), fun al => ?_⟩
  · rw [Polynomial.leadingCoeff, IsPolyCoeffNatDegLePred6, h2, h_le_hyp_6002]
  · have key : (Polynomial.mapRingHom (Polynomial.evalRingHom (al : ℚ))).comp
        (aeval v).toRingHom = (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X -
          Polynomial.C (al : ℚ), 1 + Polynomial.C (x1 : ℚ) * Polynomial.X,
          Polynomial.X]).toRingHom :=
      ringHom_ext (R := ℤ) (fun r => by simp) (fun i => by fin_cases i <;> simp [h_step_hyp_52626])
    exact RingHom.congr_fun key G

theorem det_nat_deg_le_of_poly_matrix_lem {n : ℕ} (M : Matrix (Fin n) (Fin n) (Polynomial ℚ)) (d : ℕ)
    (hM : ∀ i j, (M i j).natDegree ≤ d) : M.det.natDegree ≤ n * d := by
  rw [Matrix.det_apply']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_intCast, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : Fin n, d := Finset.sum_le_sum fun i _ => hM _ _
    _ = n * d := by simp

theorem poly_deriv_iff_of_nat_deg_lem_2 {K : Type} [Field K] [CharZero K] (f : Polynomial K) (e : ℕ)
    (he : 1 ≤ e) (hf : f.natDegree = e) :
    f.Separable ↔ Polynomial.resultant f (Polynomial.derivative f) e (e - 1) ≠ 0 := by
  have h1 : (Polynomial.derivative f).natDegree = e - 1 := by
    rw [Polynomial.natDegree_derivative, hf]
  have key : Polynomial.resultant f (Polynomial.derivative f) e (e - 1) =
      Polynomial.resultant f (Polynomial.derivative f) := by
    rw [h1, hf]
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    rintro rfl
    simp at hf
    omega
  rw [key, Ne, Polynomial.resultant_eq_zero_iff, Polynomial.separable_def]
  constructor
  · rintro hs ⟨_, hn⟩
    exact hn hs
  · intro h
    by_contra hn
    exact h ⟨Or.inl core_arithmetic_eq_zero_lem_46, hn⟩

theorem poly_separable_le_of_irred_lem (P : Polynomial (Polynomial ℚ)) (e : ℕ) (c : ℚ) (hc : c ≠ 0)
    (hirr : Irreducible P) (IsPolyCoeffNatDegLePred6 : P.natDegree = e) (he : 1 ≤ e)
    (hlc : P.leadingCoeff = Polynomial.C c) (matrix_linear_eq_lem_10524 : ∀ i, (P.coeff i).natDegree ≤ e) :
    ∃ B : Finset ℚ, B.card ≤ 2 * e ^ 2 ∧
      ∀ a ∉ B, (P.map (Polynomial.evalRingHom a)).Separable := by
  classical
  set R := Polynomial.resultant P (Polynomial.derivative P) e (e - 1) with hR
  have hprim : P.IsPrimitive := by
    intro r hr
    rw [Polynomial.C_dvd_iff_dvd_coeff] at hr
    have h := hr P.natDegree
    rw [Polynomial.coeff_natDegree, hlc] at h
    exact isUnit_of_dvd_unit h (Polynomial.isUnit_C.mpr hc.isUnit)
  have h_irred_hyp_78 : Irreducible (P.map (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)))) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
      (K := FractionRing (Polynomial ℚ)) hprim).mp hirr
  have hinj : Function.Injective (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))) :=
    IsFractionRing.injective _ _
  have h_deg_hyp_8 : (P.map (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)))).natDegree = e := by
    rw [Polynomial.natDegree_map_eq_of_injective hinj, IsPolyCoeffNatDegLePred6]
  have hRK : algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) R ≠ 0 := by
    rw [hR, ← Polynomial.resultant_map_map, ← Polynomial.derivative_map]
    exact (poly_deriv_iff_of_nat_deg_lem_2 _ e he h_deg_hyp_8).mp h_irred_hyp_78.separable
  have h_step_hyp_14068 : R ≠ 0 := fun h => hRK (by rw [h, map_zero])
  have h_step_hyp_1538 : ∀ i j, ((Polynomial.sylvester P (Polynomial.derivative P) e (e - 1)) i j).natDegree
      ≤ e := by
    intro i j
    refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
    · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · rw [Polynomial.coeff_derivative]
        refine Polynomial.natDegree_mul_le.trans ?_
        have h2 : ((↑(↑i - ↑j₁ : ℕ) : Polynomial ℚ) + 1).natDegree = 0 := by
          rw [← Nat.cast_succ, Polynomial.natDegree_natCast]
        rw [h2, add_zero]
        exact matrix_linear_eq_lem_10524 _
      · simp
    · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact matrix_linear_eq_lem_10524 _
      · simp
  have h_deg_hyp_20 : R.natDegree ≤ 2 * e ^ 2 := by
    have h1 : R.natDegree ≤ (e + (e - 1)) * e := det_nat_deg_le_of_poly_matrix_lem _ e h_step_hyp_1538
    have h2 : e + (e - 1) ≤ 2 * e := by omega
    calc R.natDegree ≤ (e + (e - 1)) * e := h1
      _ ≤ 2 * e * e := Nat.mul_le_mul_right _ h2
      _ = 2 * e ^ 2 := by ring
  refine ⟨R.roots.toFinset, ?_, fun a ha => ?_⟩
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' R).trans h_deg_hyp_20)
  · have h_eq_hyp_5188 : R.eval a ≠ 0 := by
      intro h0
      apply ha
      rw [Multiset.mem_toFinset, Polynomial.mem_roots h_step_hyp_14068]
      exact h0
    have h_poly_ne_zero_hyp_6 : Polynomial.evalRingHom a P.leadingCoeff ≠ 0 := by
      rw [hlc, Polynomial.coe_evalRingHom, Polynomial.eval_C]
      exact hc
    have h_nat_deg_lt_hyp_20 : (P.map (Polynomial.evalRingHom a)).natDegree = e := by
      rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ h_poly_ne_zero_hyp_6, IsPolyCoeffNatDegLePred6]
    rw [poly_deriv_iff_of_nat_deg_lem_2 _ e he h_nat_deg_lt_hyp_20, Polynomial.derivative_map,
      Polynomial.resultant_map_map, Polynomial.coe_evalRingHom]
    exact h_eq_hyp_5188

theorem polynomial_rings_eq_of_mvpoly_poly_lem_984 {A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B]
    (φ : A →+* B) (f : Fin 3 → A) (G : MvPolynomial (Fin 3) ℤ) :
    φ (aeval f G) = aeval (fun j => φ (f j)) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp only [eq_intCast, map_intCast]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, aeval_X]

theorem mvpoly_poly_dvd_lem_32 (F : MvPolynomial (Fin 3) ℚ) :
    X 0 ∣ F - aeval (![0, X 1, X 2] : Fin 3 → MvPolynomial (Fin 3) ℚ) F := by
  set z : Fin 3 → MvPolynomial (Fin 3) ℚ := ![0, X 1, X 2] with hz
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, add_sub_add_comm]; exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X, show p * X i - aeval z p * z i =
      (p - aeval z p) * X i + aeval z p * (X i - z i) by ring]
    refine dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right ?_ _)
    fin_cases i <;> simp [hz]

theorem polynomial_rings_not_of_mvpoly_poly_lem_12 {K : Type} [Field K] [CharZero K] (F : MvPolynomial (Fin 3) ℚ)
    (hF : Irreducible F) (v : Fin 3 → K) (core_arithmetic_eq_lem_15176 : aeval v F = 0)
    (f g : Fin 3 → MvPolynomial (Fin 3) ℚ) (hfg : ∀ j, aeval g (f j) = X j)
    (hz : aeval (fun j => aeval (![0, X 1, X 2] : Fin 3 → MvPolynomial (Fin 3) ℚ) (f j)) F = 0)
    (hl : aeval v (g 0) ≠ 0)
    (h_ne_zero_hyp_608 : eval 0 (g 0) = 0) : False := by
  have coreArithmeticDef_2274 : aeval g (aeval f F) = F := by
    rw [comp_aeval_apply, show (fun j => aeval g (f j)) = X from funext hfg, aeval_X_left_apply]
  have hz' : aeval (![0, X 1, X 2] : Fin 3 → MvPolynomial (Fin 3) ℚ) (aeval f F) = 0 := by
    rw [comp_aeval_apply]; exact hz
  obtain ⟨U, hU⟩ : X 0 ∣ aeval f F := by
    have := mvpoly_poly_dvd_lem_32 (aeval f F)
    rwa [hz', sub_zero] at this
  have h_step_hyp_61286 : F = g 0 * aeval g U := by rw [← coreArithmeticDef_2274, hU, map_mul, aeval_X]
  rcases hF.isUnit_or_isUnit h_step_hyp_61286 with h | h
  · have := h.map (eval 0)
    rw [h_ne_zero_hyp_608] at this
    exact not_isUnit_zero this
  · have h2 := (h.map (aeval v)).ne_zero
    rw [h_step_hyp_61286, map_mul] at core_arithmetic_eq_lem_15176
    exact mul_ne_zero hl h2 core_arithmetic_eq_lem_15176

theorem mvpoly_poly_eq_zero_lem_46 (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (he : G.IsHomogeneous e)
    (p q : Fin 3 → ℚ)
    (hQ : aeval (fun j => Polynomial.C (p j) + Polynomial.C (q j) * Polynomial.X) G = 0) :
    aeval (fun j => C (p j) * X 1 + C (q j) * X 2 : Fin 3 → MvPolynomial (Fin 3) ℚ) G = 0 := by
  set K : MvPolynomial (Fin 3) ℚ := aeval (fun j => C (p j) * X 1 + C (q j) * X 2) G with hK
  have h0 : K * X 1 = 0 := by
    refine MvPolynomial.funext fun y => ?_
    rw [map_mul, eval_X, map_zero]
    by_cases hy : y 1 = 0
    · rw [hy, mul_zero]
    · apply mul_eq_zero_of_left
      have h1 : eval y K = aeval (fun j => y 1 * (p j + q j * (y 2 / y 1))) G := by
        rw [hK, polynomial_rings_eq_of_mvpoly_poly_lem_984]
        refine congrArg (fun w => aeval w G) (funext fun j => ?_)
        simp only [map_add, map_mul, eval_C, eval_X]
        field_simp
      have h2 : aeval (fun j => p j + q j * (y 2 / y 1)) G = 0 := by
        have := congrArg (Polynomial.evalRingHom (y 2 / y 1)) hQ
        rw [polynomial_rings_eq_of_mvpoly_poly_lem_984, map_zero] at this
        rw [← this]
        refine congrArg (fun w => aeval w G) (funext fun j => ?_)
        simp
      rw [h1, complex_analytic_eq_of_mvpoly_poly_lem_38 G e he, h2, mul_zero]
  exact (mul_eq_zero.mp h0).resolve_right (X_ne_zero _)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_986 {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e) (v : Fin 3 → K)
    (core_arithmetic_eq_lem_15176 : aeval v G = 0) (p q : Fin 3 → ℚ) (f g : Fin 3 → MvPolynomial (Fin 3) ℚ)
    (hfg : ∀ j, aeval g (f j) = X j)
    (hpq : ∀ j, aeval (![0, X 1, X 2] : Fin 3 → MvPolynomial (Fin 3) ℚ) (f j) =
      C (p j) * X 1 + C (q j) * X 2)
    (hl : aeval v (g 0) ≠ 0) (h_ne_zero_hyp_608 : eval 0 (g 0) = 0) :
    aeval (fun j => Polynomial.C (p j) + Polynomial.C (q j) * Polynomial.X) G ≠ 0 := by
  intro hQ
  refine polynomial_rings_not_of_mvpoly_poly_lem_12 _ hirr v ?_ f g hfg ?_ hl h_ne_zero_hyp_608
  · rw [polynomial_rings_eq_of_mvpoly_poly_lem_598]; exact core_arithmetic_eq_lem_15176
  · rw [← algebraMap_int_eq, aeval_map_algebraMap]
    simp_rw [hpq]
    exact mvpoly_poly_eq_zero_lem_46 G e he p q hQ

theorem nat_deg_le_of_mvpoly_poly_lem_36 (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (hG : G.totalDegree ≤ e)
    (f : Fin 3 → Polynomial ℚ) (hf : ∀ j, (f j).natDegree ≤ 1) : (aeval f G).natDegree ≤ e := by
  rw [aeval_def, eval₂_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [eq_intCast (algebraMap ℤ (Polynomial ℚ)), Polynomial.natDegree_intCast, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun j _ =>
    Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (d j) (hf j))).trans ?_)
  refine le_trans ?_ ((le_totalDegree hd).trans hG)
  rw [Finsupp.sum]

theorem polynomial_rings_ne_zero_of_poly_card_lem (Q : Polynomial ℚ) (hQ : Q ≠ 0) :
    ∃ B : Finset ℤ, B.card ≤ Q.natDegree ∧ ∀ al : ℤ, al ∉ B → Q.eval (al : ℚ) ≠ 0 := by
  refine ⟨Q.roots.toFinset.image Int.floor, ?_, fun al matrix_linear_ne_zero_lem_686 h0 => matrix_linear_ne_zero_lem_686 ?_⟩
  · exact Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans
      (Polynomial.card_roots' Q))
  · refine Finset.mem_image.mpr ⟨al, ?_, Int.floor_intCast al⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ]
    exact h0

theorem poly_coprime_ne_zero_lem (P : Polynomial ℚ) (c : ℚ) (hc : c ≠ 0) : IsCoprime P (Polynomial.C c) :=
  ⟨0, Polynomial.C c⁻¹, by rw [zero_mul, zero_add, ← Polynomial.C_mul, inv_mul_cancel₀ hc,
    Polynomial.C_1]⟩

theorem poly_coprime_prop_lem (P : Polynomial ℚ) (u w : ℚ) (hw : w ≠ 0) (h : P.eval (-u / w) ≠ 0) :
    IsCoprime P (Polynomial.C u + Polynomial.C w * Polynomial.X) := by
  have hw' : w * (-u / w) = -u := by field_simp
  have he : Polynomial.C u + Polynomial.C w * Polynomial.X =
      Polynomial.C w * (Polynomial.X - Polynomial.C (-u / w)) := by
    rw [mul_sub, ← Polynomial.C_mul, hw', Polynomial.C_neg]
    ring
  rw [he]
  refine IsCoprime.mul_right (poly_coprime_ne_zero_lem P w hw) ?_
  refine ((Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr ?_).symm
  rw [Polynomial.dvd_iff_isRoot]
  exact h

theorem polynomial_rings_prop_of_mvpoly_poly_lem_56 (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (he : G.IsHomogeneous e)
    (x0 x1 : ℤ) (i : Fin 4) (p q : Fin 3 → ℚ)
    (hQ : aeval (fun j => Polynomial.C (p j) + Polynomial.C (q j) * Polynomial.X) G ≠ 0)
    (u w : ℤ → ℚ) (hw : ∀ al, w al ≠ 0)
    (matrixLinearDef_1242 : ∀ al : ℤ, matrix_linear_prop_of_mvpoly_poly_lem_16 (mvpolyPolyDef_508 al x0 x1) 0 1 Polynomial.X i =
      Polynomial.C (u al) + Polynomial.C (w al) * Polynomial.X)
    (matrix_linear_exists_lem_288 : ∀ (al : ℤ) (j : Fin 3), Polynomial.eval (-u al / w al)
      (![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] j) = p j + q j * al) :
    ∃ Q : Polynomial ℚ, Q ≠ 0 ∧ Q.natDegree ≤ e ∧ ∀ al : ℤ, Q.eval (al : ℚ) ≠ 0 →
      IsCoprime (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G : Polynomial ℚ)
        (matrix_linear_prop_of_mvpoly_poly_lem_16 (mvpolyPolyDef_508 al x0 x1) 0 1 Polynomial.X i) := by
  refine ⟨_, hQ, nat_deg_le_of_mvpoly_poly_lem_36 G e he.totalDegree_le _ fun j => ?_, fun al matrix_linear_ne_zero_lem_686 => ?_⟩
  · rw [add_comm]
    exact Polynomial.natDegree_linear_le
  · rw [matrixLinearDef_1242]
    refine poly_coprime_prop_lem _ _ _ (hw al) ?_
    rw [← Polynomial.coe_evalRingHom, polynomial_rings_eq_of_mvpoly_poly_lem_984]
    rw [← Polynomial.coe_evalRingHom, polynomial_rings_eq_of_mvpoly_poly_lem_984] at matrix_linear_ne_zero_lem_686
    convert matrix_linear_ne_zero_lem_686 using 3
    funext j
    rw [Polynomial.coe_evalRingHom, matrix_linear_exists_lem_288]
    simp

theorem poly_coprime_ne_zero_of_mvpoly_lem_8 {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e)
    (x0 x1 : ℤ) (v : Fin 3 → K) (core_arithmetic_eq_lem_15176 : aeval v G = 0) (matrix_linear_eq_lem_4296 : v 2 ≠ 0) :
    ∃ Q : Polynomial ℚ, Q ≠ 0 ∧ Q.natDegree ≤ e ∧ ∀ al : ℤ, Q.eval (al : ℚ) ≠ 0 →
      IsCoprime (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G : Polynomial ℚ)
        (matrix_linear_prop_of_mvpoly_poly_lem_16 (mvpolyPolyDef_508 al x0 x1) 0 1 Polynomial.X 2) := by
  refine polynomial_rings_prop_of_mvpoly_poly_lem_56 G e he x0 x1 2 ![0, 1, 0] ![-1, 0, 0] ?_ (fun _ => 0) (fun _ => 1)
    (fun _ => one_ne_zero) (fun al => ?_) (fun al j => ?_)
  · refine polynomial_rings_eq_of_mvpoly_poly_lem_986 G e hirr he v core_arithmetic_eq_lem_15176 _ _ ![-X 2, X 1, X 0] ![X 2, X 1, -X 0] (fun j => ?_)
      (fun j => ?_) (by simpa using matrix_linear_eq_lem_4296) (by simp)
    · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
    · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
  · (refine Polynomial.funext fun t => ?_; simp [matrix_linear_prop_of_mvpoly_poly_lem_16, mvpolyPolyDef_508] <;> ring)
  · fin_cases j <;> (simp <;> field_simp <;> ring)

theorem poly_coprime_ne_zero_of_mvpoly_lem {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e)
    (x0 x1 : ℤ) (v : Fin 3 → K) (core_arithmetic_eq_lem_15176 : aeval v G = 0) (hv1 : v 1 ≠ 0) :
    ∃ Q : Polynomial ℚ, Q ≠ 0 ∧ Q.natDegree ≤ e ∧ ∀ al : ℤ, Q.eval (al : ℚ) ≠ 0 →
      IsCoprime (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G : Polynomial ℚ)
        (matrix_linear_prop_of_mvpoly_poly_lem_16 (mvpolyPolyDef_508 al x0 x1) 0 1 Polynomial.X 1) := by
  by_cases hx : x1 = 0
  · refine ⟨1, one_ne_zero, by simp, fun al _ => ?_⟩
    have : matrix_linear_prop_of_mvpoly_poly_lem_16 (mvpolyPolyDef_508 al x0 x1) 0 1 Polynomial.X 1 = Polynomial.C (1 : ℚ) := by
      subst hx; (refine Polynomial.funext fun t => ?_; simp [matrix_linear_prop_of_mvpoly_poly_lem_16, mvpolyPolyDef_508] <;> ring)
    rw [this]
    exact poly_coprime_ne_zero_lem _ 1 one_ne_zero
  · have hx' : (x1 : ℚ) ≠ 0 := by exact_mod_cast hx
    refine polynomial_rings_prop_of_mvpoly_poly_lem_56 G e he x0       x1 1 ![-(x0 : ℚ) / x1, 0, -1 / x1] ![-1, 0, 0] ?_
      (fun _ => 1) (fun _ => x1) (fun _ => hx') (fun al => ?_) (fun al j => ?_)
    · refine polynomial_rings_eq_of_mvpoly_poly_lem_986 G e hirr      he v core_arithmetic_eq_lem_15176 _ _
        ![C (-(x0 : ℚ) / x1) * X 1 - X 2, X 0, C (-1 / (x1 : ℚ)) * X 1]
        ![X 1, C (-(x1 : ℚ)) * X 2, C (x0 : ℚ) * X 2 - X 0] (fun j => ?_) (fun j => ?_)
        (by simpa using hv1) (by simp)
      · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
      · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
    · (refine Polynomial.funext fun t => ?_; simp [matrix_linear_prop_of_mvpoly_poly_lem_16, mvpolyPolyDef_508] <;> ring)
    · fin_cases j <;> (simp <;> field_simp <;> ring)

theorem poly_coprime_ne_zero_of_mvpoly_lem_2 {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e) (he1 : 1 ≤ e)
    (x0 x1 : ℤ) (v : Fin 3 → K) (core_arithmetic_eq_lem_15176 : aeval v G = 0) (abs_sum_le_lem_246 : v 0 ≠ 0) :
    ∃ Q : Polynomial ℚ, Q ≠ 0 ∧ Q.natDegree ≤ e ∧ ∀ al : ℤ, Q.eval (al : ℚ) ≠ 0 →
      IsCoprime (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G : Polynomial ℚ)
        (matrix_linear_prop_of_mvpoly_poly_lem_16 (mvpolyPolyDef_508 al x0 x1) 0 1 Polynomial.X 0) := by
  by_cases hx : x0 = 0
  · refine ⟨Polynomial.X, Polynomial.X_ne_zero, by simpa using he1, fun al matrix_linear_ne_zero_lem_686 => ?_⟩
    have : matrix_linear_prop_of_mvpoly_poly_lem_16 (mvpolyPolyDef_508 al x0 x1) 0 1 Polynomial.X 0 = Polynomial.C (-(al : ℚ)) := by
      subst hx; (refine Polynomial.funext fun t => ?_; simp [matrix_linear_prop_of_mvpoly_poly_lem_16, mvpolyPolyDef_508] <;> ring)
    rw [this]
    exact poly_coprime_ne_zero_lem _ _ (by simpa using matrix_linear_ne_zero_lem_686)
  · have hx' : (x0 : ℚ) ≠ 0 := by exact_mod_cast hx
    refine polynomial_rings_prop_of_mvpoly_poly_lem_56 G e he x0       x1 0 ![0, 1, 0] ![0, (x1 : ℚ) / x0, 1 / x0] ?_
      (fun al => -(al : ℚ)) (fun _ => x0) (fun _ => hx') (fun al => ?_) (fun al j => ?_)
    · refine polynomial_rings_eq_of_mvpoly_poly_lem_986 G e hirr      he v core_arithmetic_eq_lem_15176 _ _
        ![X 0, X 1 + C ((x1 : ℚ) / x0) * X 2, C (1 / (x0 : ℚ)) * X 2]
        ![X 0, X 1 - C (x1 : ℚ) * X 2, C (x0 : ℚ) * X 2] (fun j => ?_) (fun j => ?_)
        (by simpa using abs_sum_le_lem_246) (by simp)
      · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
      · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
    · (refine Polynomial.funext fun t => ?_; simp [matrix_linear_prop_of_mvpoly_poly_lem_16, mvpolyPolyDef_508] <;> ring)
    · fin_cases j <;> (simp <;> field_simp <;> ring)

theorem poly_coprime_ne_zero_of_mvpoly_lem_4 {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e)
    (x0 x1 : ℤ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (v : Fin 3 → K) (core_arithmetic_eq_lem_15176 : aeval v G = 0)
    (h_log_le_hyp_782 : v 0 + v 1 + v 2 ≠ 0) :
    ∃ Q : Polynomial ℚ, Q ≠ 0 ∧ Q.natDegree ≤ e ∧ ∀ al : ℤ, Q.eval (al : ℚ) ≠ 0 →
      IsCoprime (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G : Polynomial ℚ)
        (matrix_linear_prop_of_mvpoly_poly_lem_16 (mvpolyPolyDef_508 al x0 x1) 0 1 Polynomial.X 3) := by
  have hm : ((x0 : ℚ) + x1 + 1) ≠ 0 := by
    have : (0 : ℚ) ≤ x0 := by exact_mod_cast h0
    have : (0 : ℚ) ≤ x1 := by exact_mod_cast h1
    linarith
  have hm' : -((x0 : ℚ) + x1 + 1) ≠ 0 := neg_ne_zero.mpr hm
  refine polynomial_rings_prop_of_mvpoly_poly_lem_56 G e he x0 x1 3
    ![-(x0 : ℚ) / (x0 + x1 + 1), 1 - x1 / (x0 + x1 + 1), -1 / (x0 + x1 + 1)]
    ![(x0 : ℚ) / (x0 + x1 + 1) - 1, x1 / (x0 + x1 + 1), 1 / (x0 + x1 + 1)] ?_
    (fun al => (al : ℚ) - 1) (fun _ => -((x0 : ℚ) + x1 + 1)) (fun _ => hm') (fun al => ?_)
    (fun al j => ?_)
  · refine polynomial_rings_eq_of_mvpoly_poly_lem_986 G e hirr he v core_arithmetic_eq_lem_15176 _ _
      ![X 0 + C (-(x0 : ℚ) / (x0 + x1 + 1)) * X 1 + C ((x0 : ℚ) / (x0 + x1 + 1) - 1) * X 2,
        C (1 - (x1 : ℚ) / (x0 + x1 + 1)) * X 1 + C ((x1 : ℚ) / (x0 + x1 + 1)) * X 2,
        C (-1 / ((x0 : ℚ) + x1 + 1)) * X 1 + C (1 / ((x0 : ℚ) + x1 + 1)) * X 2]
      ![X 0 + X 1 + X 2, X 1 - C (x1 : ℚ) * X 2, X 1 + C ((x0 : ℚ) + 1) * X 2]
      (fun j => ?_) (fun j => ?_) (by simpa using h_log_le_hyp_782) (by simp)
    · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
    · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
  · (refine Polynomial.funext fun t => ?_; simp [matrix_linear_prop_of_mvpoly_poly_lem_16, mvpolyPolyDef_508] <;> ring)
  · rw [neg_div_neg_eq]
    fin_cases j <;> (simp <;> field_simp <;> ring)

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_62 {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (he : G.IsHomogeneous e) (x0 x1 : ℤ) (hc : eval ![x0, x1, 1] G ≠ 0) (s : Fin 4 → K)
    (hs : IsPolynomialRingsPropPred2 s) (hsG : aeval (Fin.init s) G = 0) :
    ∃ B : Finset ℤ, B.card ≤ 1 ∧ ∀ al : ℤ, al ∉ B →
      s 0 - x0 * s 2 + al * (s 1 - x1 * s 2) ≠ 0 := by
  set Q : Polynomial K := Polynomial.C (s 1 - x1 * s 2) * Polynomial.X +
    Polynomial.C (s 0 - x0 * s 2) with h_step_hyp_55996
  have hQ : Q ≠ 0 := by
    intro hQ
    have ha := congrArg (Polynomial.eval 0) hQ
    have hb := congrArg (Polynomial.eval 1) hQ
    simp only [h_step_hyp_55996, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_zero, mul_zero, zero_add, mul_one] at ha hb
    rw [ha, add_zero] at hb
    have hs0 : s 0 = x0 * s 2 := by linear_combination ha
    have hs1 : s 1 = x1 * s 2 := by linear_combination hb
    have key : aeval (Fin.init s) G = s 2 ^ e * ((eval ![x0, x1, 1] G : ℤ) : K) := by
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_116, ← polynomial_rings_eq_of_mvpoly_poly_lem_918 G e he]
      refine congrArg (fun w => aeval w G) (funext fun j => ?_)
      fin_cases j <;> (simp [Fin.init, hs0, hs1]; try ring)
    have h2 : s 2 ≠ 0 := hs.2.1 2
    have hc' : ((eval ![x0, x1, 1] G : ℤ) : K) ≠ 0 := by exact_mod_cast hc
    rw [hsG] at key
    exact mul_ne_zero (pow_ne_zero _ h2) hc' key.symm
  refine ⟨Q.roots.toFinset.preimage (fun a : ℤ => (a : K)) Int.cast_injective.injOn, ?_,
    fun al matrix_linear_ne_zero_lem_686 h => matrix_linear_ne_zero_lem_686 ?_⟩
  · refine (Finset.card_le_card_of_injOn (fun a : ℤ => (a : K)) (fun a ha => ?_)
      Int.cast_injective.injOn).trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' Q).trans ?_))
    · simpa using ha
    · rw [h_step_hyp_55996]
      exact Polynomial.natDegree_linear_le
  · rw [Finset.mem_preimage, Multiset.mem_toFinset, Polynomial.mem_roots hQ,
      Polynomial.IsRoot.def]
    simp only [h_step_hyp_55996, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    linear_combination h

theorem poly_coprime_ne_zero_of_mvpoly_lem_6 {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e) (he1 : 1 ≤ e)
    (x0 x1 : ℤ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (hc : eval ![x0, x1, 1] G ≠ 0)
    (s : Fin 4 → K) (hs : IsPolynomialRingsPropPred2 s) (hsG : aeval (Fin.init s) G = 0) :
    ∃ B : Finset ℤ, B.card ≤ 4 * e + 1 ∧ ∀ al ∉ B,
      s 0 - x0 * s 2 + al * (s 1 - x1 * s 2) ≠ 0 ∧
      ∀ i, IsCoprime (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G : Polynomial ℚ)
        (matrix_linear_prop_of_mvpoly_poly_lem_16 (mvpolyPolyDef_508 al x0 x1) 0 1 Polynomial.X i) := by
  have core_arithmetic_eq_lem_15176 : aeval (Fin.init s) G = 0 := hsG
  have hsum : s 0 + s 1 + s 2 + s 3 = 0 := by simpa [Fin.sum_univ_four] using hs.1
  have hq : ∀ i, s i ≠ 0 := hs.2.1
  have hq3 : s 0 + s 1 + s 2 ≠ 0 := by
    rw [show s 0 + s 1 + s 2 = -s 3 by linear_combination hsum]
    exact neg_ne_zero.mpr (hq 3)
  obtain ⟨matrixDetMatrixDef_18, h_step_hyp_18248, hb⟩ := polynomial_rings_ne_zero_of_mvpoly_poly_lem_62 G e he x0 x1 hc s hs hsG
  obtain ⟨CoreArithmeticNs3418, h_ne_zero_hyp_604, core_arithmetic_exists_lem_828, hr0⟩ :=
    poly_coprime_ne_zero_of_mvpoly_lem_2 G e hirr he he1 x0 x1 _ core_arithmetic_eq_lem_15176 (by simpa [Fin.init] using hq 0)
  obtain ⟨CoreArithmeticNs1878, h_step_hyp_9322, core_arithmetic_eq_lem_3242, hr1⟩ :=
    poly_coprime_ne_zero_of_mvpoly_lem G e hirr he x0 x1 _ core_arithmetic_eq_lem_15176 (by simpa [Fin.init] using hq 1)
  obtain ⟨IsValProdExistsPred, h_le_hyp_5894, has_deriv_eq_lem_62, norm_le_lem_480⟩ :=
    poly_coprime_ne_zero_of_mvpoly_lem_8 G e hirr he x0 x1 _ core_arithmetic_eq_lem_15176 (by simpa [Fin.init] using hq 2)
  obtain ⟨CoreArithmeticNs3668, h_le_hyp_13352, h_poly_hyp_102, h_le_hyp_5428⟩ :=
    poly_coprime_ne_zero_of_mvpoly_lem_4 G e hirr he x0 x1 h0 h1 _ core_arithmetic_eq_lem_15176 (by simpa [Fin.init] using hq3)
  obtain ⟨constantZero, hB0, h_deg_ne_hyp⟩ := polynomial_rings_ne_zero_of_poly_card_lem CoreArithmeticNs3418 h_ne_zero_hyp_604
  obtain ⟨WittSubspaceNs1172, hB1, h_eq_hyp_8044⟩ := polynomial_rings_ne_zero_of_poly_card_lem CoreArithmeticNs1878 h_step_hyp_9322
  obtain ⟨SchemesCurvesNs650, val_fld_2436, h_step_hyp_57020⟩ := polynomial_rings_ne_zero_of_poly_card_lem IsValProdExistsPred h_le_hyp_5894
  obtain ⟨CoreArithmeticNs626, val_fld_5392, h_step_hyp_3280⟩ := polynomial_rings_ne_zero_of_poly_card_lem CoreArithmeticNs3668 h_le_hyp_13352
  refine ⟨matrixDetMatrixDef_18 ∪ constantZero ∪ WittSubspaceNs1172 ∪ SchemesCurvesNs650 ∪ CoreArithmeticNs626, ?_, fun al matrix_linear_ne_zero_lem_686 => ?_⟩
  · have := Finset.card_union_le (matrixDetMatrixDef_18 ∪ constantZero ∪ WittSubspaceNs1172 ∪ SchemesCurvesNs650) CoreArithmeticNs626
    have := Finset.card_union_le (matrixDetMatrixDef_18 ∪ constantZero ∪ WittSubspaceNs1172) SchemesCurvesNs650
    have := Finset.card_union_le (matrixDetMatrixDef_18 ∪ constantZero) WittSubspaceNs1172
    have := Finset.card_union_le matrixDetMatrixDef_18 constantZero
    omega
  · simp only [Finset.mem_union, not_or] at matrix_linear_ne_zero_lem_686
    obtain ⟨⟨⟨⟨hab, ha0⟩, polynomial_rings_lt_lem_106⟩, matrix_linear_eq_lem_2406⟩, polynomial_rings_eq_lem_5864⟩ := matrix_linear_ne_zero_lem_686
    refine ⟨hb al hab, fun i => ?_⟩
    fin_cases i
    · exact hr0 al (h_deg_ne_hyp al ha0)
    · exact hr1 al (h_eq_hyp_8044 al polynomial_rings_lt_lem_106)
    · exact norm_le_lem_480 al (h_step_hyp_57020 al matrix_linear_eq_lem_2406)
    · exact h_le_hyp_5428 al (h_step_hyp_3280 al polynomial_rings_eq_lem_5864)

theorem nat_deg_tot_deg_ne_zero_of_mvpoly_poly_lem {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e) (he1 : 1 ≤ e)
    (x0 x1 : ℤ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (hc : eval ![x0, x1, 1] G ≠ 0)
    (s : Fin 4 → K) (hs : IsPolynomialRingsPropPred2 s) (hsG : aeval (Fin.init s) G = 0) :
    ∃ al : ℤ, 0 ≤ al ∧ al ≤ 3 * (e + 1) ^ 2 ∧ s 0 - x0 * s 2 + al * (s 1 - x1 * s 2) ≠ 0 ∧
      (top (mvpolyPolyMvpolyDef_196 G al x0 x1)).natDegree = (mvpolyPolyMvpolyDef_196 G al x0 x1).totalDegree ∧
      (top (mvpolyPolyMvpolyDef_196 G al x0 x1)).Separable ∧
      ∀ i, IsCoprime (top (mvpolyPolyMvpolyDef_196 G al x0 x1)) (matrix_linear_prop_of_mvpoly_poly_lem_16 (mvpolyPolyDef_508 al x0 x1) 0 1 Polynomial.X i) := by
  obtain ⟨h_eq_hyp_3980, h_eq_hyp_6742, h_step_hyp_21350, h_step_hyp_1668, hspec⟩ := poly_irred_prop_of_mvpoly_lem G e hirr he he1 x0 x1 hc
  have hc' : ((eval ![x0, x1, 1] G : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hc
  obtain ⟨ComplexAnalyticStruct22, hBI, h_step_hyp_63430⟩ := poly_separable_le_of_irred_lem _ e _ hc' h_eq_hyp_3980 h_eq_hyp_6742 he1 h_step_hyp_21350 h_step_hyp_1668
  obtain ⟨h_step_hyp_60010, h_le_hyp_8136, h_step_hyp_12110⟩ := poly_coprime_ne_zero_of_mvpoly_lem_6 G e hirr he he1 x0 x1 h0 h1 hc s hs hsG
  set T : Finset ℤ := Finset.Icc 0 (3 * ((e : ℤ) + 1) ^ 2) with hT
  set S : Finset ℤ := Finset.filter (fun a : ℤ => ((a : ℤ) : ℚ) ∈ ComplexAnalyticStruct22) T with hS
  set ArtinGaloisNs2700 : Finset ℤ := h_step_hyp_60010 ∪ S with h_step_hyp_61488
  have h_eq_hyp_1016 : S.card ≤ ComplexAnalyticStruct22.card :=
    Finset.card_le_card_of_injOn (fun a : ℤ => (a : ℚ))
      (fun a ha => (Finset.mem_filter.mp ha).2) (fun a _ b _ h => by simpa using h)
  have h_card_le_hyp_348 : ArtinGaloisNs2700.card ≤ 4 * e + 1 + 2 * e ^ 2 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add h_le_hyp_8136 (h_eq_hyp_1016.trans hBI))
  have h_mem_hyp_1064 : T.card = 3 * (e + 1) ^ 2 + 1 := by
    rw [hT, Int.card_Icc]
    have : (3 * ((e : ℤ) + 1) ^ 2 + 1 - 0) = ((3 * (e + 1) ^ 2 + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  have hlt : ArtinGaloisNs2700.card < T.card := by
    rw [h_mem_hyp_1064]
    nlinarith
  obtain ⟨al, h_step_hyp_26722, h_step_hyp_8938⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have matrix_eq_zero_lem_168 : al ∉ h_step_hyp_60010 := fun h => h_step_hyp_8938 (Finset.mem_union_left _ h)
  have hI : (al : ℚ) ∉ ComplexAnalyticStruct22 := fun h =>
    h_step_hyp_8938 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h_step_hyp_26722, h⟩))
  obtain ⟨h_le_hyp_2918, h_step_hyp_37720⟩ := Finset.mem_Icc.mp h_step_hyp_26722
  obtain ⟨h_eq_hyp_898, htop, log_height_abs_le_lem⟩ := poly_nat_deg_eq_of_mvpoly_lem_2 G e he al x0 x1 hc
  obtain ⟨hb, hcop⟩ := h_step_hyp_12110 al matrix_eq_zero_lem_168
  refine ⟨al, h_le_hyp_2918, h_step_hyp_37720, hb, ?_, ?_, ?_⟩
  · rw [htop, log_height_abs_le_lem, h_eq_hyp_898]
  · rw [htop, ← hspec al]
    exact h_step_hyp_63430 _ hI
  · intro i
    rw [htop]
    exact hcop i

theorem mvpoly_poly_eq_lem_346 (d : ℕ) (a : Fin 2 →₀ ℕ) (c : ℤ) :
    (aeval ![1, X 0, X 1] (monomial (IsDegLePred d a) c) : MvPolynomial (Fin 2) ℤ) =
      monomial a c := by
  rw [aeval_monomial, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three, Fin.prod_univ_two]
  simp [IsDegLePred, algebraMap_eq]

def IsMvpolyPolySuppLePred16 (H : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 3) ℤ :=
  ∑ a ∈ H.support, monomial (IsDegLePred H.totalDegree a) (H.coeff a)

theorem tot_deg_eq_of_mvpoly_poly_lem_44 (H : MvPolynomial (Fin 2) ℤ) : (IsMvpolyPolySuppLePred16 H).IsHomogeneous H.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun a ha => isHomogeneous_monomial _ ?_
  refine deg_eq_lem_66 _ _ ?_
  have h := le_totalDegree ha
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h

theorem mvpoly_poly_eq_lem_510 (H : MvPolynomial (Fin 2) ℤ) :
    (aeval ![1, X 0, X 1] (IsMvpolyPolySuppLePred16 H) : MvPolynomial (Fin 2) ℤ) = H := by
  rw [IsMvpolyPolySuppLePred16, map_sum]
  simp_rw [mvpoly_poly_eq_lem_346]
  exact (as_sum H).symm

theorem mvpoly_poly_ne_zero_lem_268 (H : MvPolynomial (Fin 2) ℤ) : sum_le_lem_8 (IsMvpolyPolySuppLePred16 H) ≤ sum_le_lem_8 H := by
  refine (sum_le_lem_106 _ _).trans (le_of_eq ?_)
  simp_rw [mvpoly_poly_supp_le_lem_18]
  rfl

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_82 {K : Type} [Field K] (H : MvPolynomial (Fin 2) ℤ) (s : Fin 4 → K)
    (hs0 : s 0 ≠ 0) (hz : aeval ![s 1 / s 0, s 2 / s 0] H = 0) :
    aeval (Fin.init s) (IsMvpolyPolySuppLePred16 H) = 0 := by
  have h1 : aeval ![s 1 / s 0, s 2 / s 0]
      (aeval ![1, X 0, X 1] (IsMvpolyPolySuppLePred16 H) : MvPolynomial (Fin 2) ℤ) = 0 := by
    rw [mvpoly_poly_eq_lem_510]; exact hz
  rw [comp_aeval_apply] at h1
  have h2 : aeval (Fin.init s) (IsMvpolyPolySuppLePred16 H) = s 0 ^ H.totalDegree *
      aeval (fun j => aeval ![s 1 / s 0, s 2 / s 0]
        ((![1, X 0, X 1] : Fin 3 → MvPolynomial (Fin 2) ℤ) j)) (IsMvpolyPolySuppLePred16 H) := by
    rw [← polynomial_rings_eq_of_mvpoly_poly_lem_918 _ _ (tot_deg_eq_of_mvpoly_poly_lem_44 H)]
    refine congrArg (fun w => aeval w (IsMvpolyPolySuppLePred16 H)) (funext fun j => ?_)
    fin_cases j <;> simp [Fin.init] <;> field_simp
  rw [h2, h1, mul_zero]

end CombinatoricsGraphNs856

theorem CombinatoricsGraphNs856 : CoreArithmeticNs502 := by
  intro F _ _ m H s hH hb hz hs
  have hs0 : s 0 ≠ 0 := hs.2.1 0
  have h_ne_zero_hyp_1506 : CombinatoricsGraphNs856.IsMvpolyPolySuppLePred16 H ≠ 0 := by
    intro h0
    apply hH
    rw [← CombinatoricsGraphNs856.mvpoly_poly_eq_lem_510 H, h0, map_zero]
  have h_eq_hyp_696 : Bounded2 m (CombinatoricsGraphNs856.IsMvpolyPolySuppLePred16 H) :=
    ⟨(CombinatoricsGraphNs856.tot_deg_eq_of_mvpoly_poly_lem_44 H).totalDegree_le.trans hb.1,
      (CombinatoricsGraphNs856.mvpoly_poly_ne_zero_lem_268 H).trans hb.2⟩
  obtain ⟨G, e, hirr, he, he1, hem, h_le_hyp_6126, val_fld_1682⟩ := CombinatoricsGraphNs856.mvpolyPolyDef_6 m H.totalDegree
    (CombinatoricsGraphNs856.IsMvpolyPolySuppLePred16 H) (Fin.init s) h_ne_zero_hyp_1506 (CombinatoricsGraphNs856.tot_deg_eq_of_mvpoly_poly_lem_44 H) h_eq_hyp_696
    (CombinatoricsGraphNs856.polynomial_rings_eq_zero_of_mvpoly_poly_lem_82 H s hs0 hz)
  have h_ne_zero_hyp_1506 : G ≠ 0 := by rintro rfl; simp at hirr
  obtain ⟨x0, x1, h0, h_ne_zero_hyp_652, h1, h_step_hyp_19634, hc⟩ := CombinatoricsGraphNs856.polynomial_rings_prop_lem_22 G e h_ne_zero_hyp_1506 he
  obtain ⟨al, h_le_hyp_2918, hale, polynomial_rings_eq_lem_496, IsPolyCoeffNatDegLePred6, hsep, hcop⟩ :=
    CombinatoricsGraphNs856.nat_deg_tot_deg_ne_zero_of_mvpoly_poly_lem G e hirr he he1 x0 x1 h0 h1 hc s hs h_le_hyp_6126
  obtain ⟨hsum, h_eq_hyp_158, matrix_linear_exists_lem_288, witt_subspace_eq_zero_lem_174⟩ := CombinatoricsGraphNs856.polynomialRingsDef_18 G e he al x0 x1 s hs h_le_hyp_6126 polynomial_rings_eq_lem_496
  obtain ⟨log_height_finrank_log_le_lem_8, hcz⟩ := CombinatoricsGraphNs856.size m e G he hem val_fld_1682 al x0 x1 ⟨h_le_hyp_2918, hale⟩ ⟨h0, h_ne_zero_hyp_652, h1, h_step_hyp_19634⟩
  exact ⟨CombinatoricsGraphNs856.mvpolyPolyMvpolyDef_196 G al x0 x1, CombinatoricsGraphNs856.mvpolyPolyDef_508 al x0 x1,
    s 0 - x0 * s 2 + al * (s 1 - x1 * s 2),
    (s 1 - x1 * s 2) / (s 0 - x0 * s 2 + al * (s 1 - x1 * s 2)),
    s 2 / (s 0 - x0 * s 2 + al * (s 1 - x1 * s 2)), ⟨⟨log_height_finrank_log_le_lem_8, hcz⟩,
    CombinatoricsGraphNs856.irred_prop_of_mvpoly_poly_lem_4 G e hirr he he1 al x0 x1 hc, ⟨IsPolyCoeffNatDegLePred6, hsep, hcop⟩, hsum, h_eq_hyp_158,
    ⟨hs, matrix_linear_exists_lem_288, witt_subspace_eq_zero_lem_174⟩⟩⟩

end Arithmetic2.LevelSeven.Field
