import Proofs.PolynomialRings.DRingCoreArithmeticDeriv

noncomputable section
namespace Arithmetic2.D
open Polynomial NumberField

variable {F : Type} [Field F] [NumberField F]

private theorem polynomial_rings_eq_zero_lem_422 (x : 𝓞 F) : 0 ≤ house (x : F) := by
  unfold house
  exact norm_nonneg _

private theorem polynomial_rings_eq_zero_lem_124 : house ((0 : 𝓞 F) : F) = 0 := by
  rw [show ((0 : 𝓞 F) : F) = 0 from map_zero (algebraMap (𝓞 F) F)]
  unfold house
  simp

private theorem polynomial_rings_le_lem_1902 : house ((1 : 𝓞 F) : F) ≤ 1 := by
  rw [show ((1 : 𝓞 F) : F) = 1 from map_one (algebraMap (𝓞 F) F)]
  unfold house
  rw [map_one]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => ?_)
  simp

private theorem polynomial_rings_le_lem_1858 (x y : 𝓞 F) : house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
  rw [show ((x + y : 𝓞 F) : F) = (x : F) + (y : F) from map_add (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_add]
  exact norm_add_le _ _

private theorem polynomial_rings_le_lem_1528 (x y : 𝓞 F) : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
  rw [show ((x * y : 𝓞 F) : F) = (x : F) * (y : F) from map_mul (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

private theorem sum_le_lem_158 (x : 𝓞 F) : house ((-x : 𝓞 F) : F) = house (x : F) := by
  rw [show ((-x : 𝓞 F) : F) = -(x : F) from map_neg (algebraMap (𝓞 F) F) x]
  unfold house
  rw [map_neg, norm_neg]

private theorem sum_le_lem_706 {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) :
    house (((∑ i ∈ s, f i : 𝓞 F)) : F) ≤ ∑ i ∈ s, house ((f i : 𝓞 F) : F) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rw [polynomial_rings_eq_zero_lem_124]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (polynomial_rings_le_lem_1858 _ _).trans (by linarith)

private theorem abs_le_lem_1642 (n : ℕ) (x : 𝓞 F) : house (((n • x : 𝓞 F)) : F) ≤ n * house (x : F) := by
  induction n with
  | zero => rw [zero_nsmul, polynomial_rings_eq_zero_lem_124]; simp
  | succ n ih =>
    rw [succ_nsmul]
    refine (polynomial_rings_le_lem_1858 _ _).trans ?_
    rw [Nat.cast_succ]
    linarith

def PolynomialRingsBoxNs (P : (𝓞 F)[X][X]) (B : ℝ) : Prop := ∀ e : ℕ × ℕ, house ((polynomialRingsDef_182 P e : 𝓞 F) : F) ≤ B

theorem PolynomialRingsBoxNs.mono {P : (𝓞 F)[X][X]} {B B' : ℝ} (h : PolynomialRingsBoxNs P B) (hB : B ≤ B') : PolynomialRingsBoxNs P B' :=
  fun e => (h e).trans hB

theorem PolynomialRingsBoxNs.tensor_liouville_le_lem_6 {P : (𝓞 F)[X][X]} {B : ℝ} (h : PolynomialRingsBoxNs P B) : 0 ≤ B :=
  (polynomial_rings_eq_zero_lem_422 _).trans (h (0, 0))

theorem PolynomialRingsBoxNs.add {P Q : (𝓞 F)[X][X]} {B C : ℝ} (hP : PolynomialRingsBoxNs P B) (hQ : PolynomialRingsBoxNs Q C) :
    PolynomialRingsBoxNs (P + Q) (B + C) := fun e => by
  unfold polynomialRingsDef_182
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  exact (polynomial_rings_le_lem_1858 _ _).trans (add_le_add (hP e) (hQ e))

theorem PolynomialRingsBoxNs.mvpoly_poly_eq_lem_14 {P : (𝓞 F)[X][X]} {B : ℝ} (hP : PolynomialRingsBoxNs P B) : PolynomialRingsBoxNs (-P) B := fun e => by
  unfold polynomialRingsDef_182
  rw [Polynomial.coeff_neg, Polynomial.coeff_neg, sum_le_lem_158]
  exact hP e

theorem PolynomialRingsBoxNs.core_arithmetic_prop_lem_12 {P Q : (𝓞 F)[X][X]} {B C : ℝ} (hP : PolynomialRingsBoxNs P B) (hQ : PolynomialRingsBoxNs Q C) :
    PolynomialRingsBoxNs (P - Q) (B + C) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.mvpoly_poly_eq_lem_14

private theorem sum_le_lem_318 (i A : ℕ) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, (if x.1 ≤ A then (1 : ℝ) else 0) ≤ A + 1 := by
  rw [Finset.sum_boole]
  have h : ((Finset.HasAntidiagonal.antidiagonal i).filter (fun x => x.1 ≤ A)).card ≤ (Finset.range (A + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun x => x.1) ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_range] at hx ⊢
      omega
    · intro x hx y hy hxy
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
      exact Prod.ext hxy (by simp only at hxy; omega)
  rw [Finset.card_range] at h
  exact_mod_cast h

private theorem sum_le_lem_936 (i A : ℕ) :
    0 ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, (if x.1 ≤ A then (1 : ℝ) else 0) :=
  Finset.sum_nonneg fun x _ => by split_ifs <;> norm_num

theorem PolynomialRingsBoxNs.mul {P Q : (𝓞 F)[X][X]} {A T : ℕ} {B C : ℝ} (prod_prop_lem : CoreArithmeticDerivNs A T P) (hP : PolynomialRingsBoxNs P B)
    (hQ : PolynomialRingsBoxNs Q C) : PolynomialRingsBoxNs (P * Q) ((A + 1) * (T + 1) * (B * C)) := by
  rintro ⟨i, j⟩
  have hB := hP.tensor_liouville_le_lem_6
  have hC := hQ.tensor_liouville_le_lem_6
  have h_abs_hyp_36 : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal i, ∀ y ∈ Finset.HasAntidiagonal.antidiagonal j,
      house ((((P.coeff x.1).coeff y.1 * (Q.coeff x.2).coeff y.2 : 𝓞 F)) : F) ≤
        (if x.1 ≤ A then (1 : ℝ) else 0) * (if y.1 ≤ T then (1 : ℝ) else 0) * (B * C) := by
    intro x _ y _
    by_cases hx : x.1 ≤ A
    · by_cases hy : y.1 ≤ T
      · rw [if_pos hx, if_pos hy, one_mul, one_mul]
        exact (polynomial_rings_le_lem_1528 _ _).trans
          (mul_le_mul (hP (x.1, y.1)) (hQ (x.2, y.2)) (polynomial_rings_eq_zero_lem_422 _) hB)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (prod_prop_lem.2 x.1) (not_le.1 hy)), zero_mul,
          polynomial_rings_eq_zero_lem_124, if_neg hy]
        simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt prod_prop_lem.1 (not_le.1 hx)), Polynomial.coeff_zero,
        zero_mul, polynomial_rings_eq_zero_lem_124, if_neg hx]
      simp
  unfold polynomialRingsDef_182
  simp only [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
  calc _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, ∑ y ∈ Finset.HasAntidiagonal.antidiagonal j,
        house ((((P.coeff x.1).coeff y.1 * (Q.coeff x.2).coeff y.2 : 𝓞 F)) : F) :=
        (sum_le_lem_706 _ _).trans (Finset.sum_le_sum fun x _ => sum_le_lem_706 _ _)
    _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, ∑ y ∈ Finset.HasAntidiagonal.antidiagonal j,
        (if x.1 ≤ A then (1 : ℝ) else 0) * (if y.1 ≤ T then (1 : ℝ) else 0) * (B * C) :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => h_abs_hyp_36 x hx y hy
    _ = (∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, (if x.1 ≤ A then (1 : ℝ) else 0)) *
        (∑ y ∈ Finset.HasAntidiagonal.antidiagonal j, (if y.1 ≤ T then (1 : ℝ) else 0)) * (B * C) := by
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul (mul_le_mul (sum_le_lem_318 i A) (sum_le_lem_318 j T)
          (sum_le_lem_936 j T) (by positivity)) le_rfl (mul_nonneg hB hC) (by positivity)

theorem poly_deriv_supp_eq_lem_4 {R : Type} [CommRing R] (u : R[X][X]) (i : ℕ) : (polynomial_rings_prop_lem_1318 u).coeff i = derivative (u.coeff i) := by
  classical
  simp only [polynomial_rings_prop_lem_1318, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Polynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · push_neg at h
    rw [h, derivative_zero]

theorem PolynomialRingsBoxNs.mvpoly_poly_deriv_mem_lem {P : (𝓞 F)[X][X]} {A T : ℕ} {B : ℝ} (prod_prop_lem : CoreArithmeticDerivNs A T P) (hP : PolynomialRingsBoxNs P B) :
    PolynomialRingsBoxNs (Polynomial.derivative P) (A * B) := by
  rintro ⟨i, j⟩
  have hB := hP.tensor_liouville_le_lem_6
  unfold polynomialRingsDef_182
  simp only
  rw [Polynomial.coeff_derivative]
  by_cases hi : i + 1 ≤ A
  · rw [show P.coeff (i + 1) * ((i : (𝓞 F)[X]) + 1) = (i + 1) • P.coeff (i + 1) by
      rw [nsmul_eq_mul]; push_cast; ring, Polynomial.coeff_smul]
    exact (abs_le_lem_1642 _ _).trans
      (mul_le_mul (by exact_mod_cast hi) (hP (i + 1, j)) (polynomial_rings_eq_zero_lem_422 _) (Nat.cast_nonneg _))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt prod_prop_lem.1 (by omega)), zero_mul,
      Polynomial.coeff_zero, polynomial_rings_eq_zero_lem_124]
    exact mul_nonneg (Nat.cast_nonneg _) hB

theorem PolynomialRingsBoxNs.polynomial_rings_prop_lem_1318 {P : (𝓞 F)[X][X]} {A T : ℕ} {B : ℝ} (prod_prop_lem : CoreArithmeticDerivNs A T P) (hP : PolynomialRingsBoxNs P B) :
    PolynomialRingsBoxNs (polynomial_rings_prop_lem_1318 P) (T * B) := by
  rintro ⟨i, j⟩
  have hB := hP.tensor_liouville_le_lem_6
  unfold polynomialRingsDef_182
  simp only
  rw [poly_deriv_supp_eq_lem_4, Polynomial.coeff_derivative]
  by_cases hj : j + 1 ≤ T
  · rw [show (P.coeff i).coeff (j + 1) * ((j : 𝓞 F) + 1) = (j + 1) • (P.coeff i).coeff (j + 1) by
      rw [nsmul_eq_mul]; push_cast; ring]
    exact (abs_le_lem_1642 _ _).trans
      (mul_le_mul (by exact_mod_cast hj) (hP (i, j + 1)) (polynomial_rings_eq_zero_lem_422 _) (Nat.cast_nonneg _))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (prod_prop_lem.2 i) (by omega)), zero_mul,
      polynomial_rings_eq_zero_lem_124]
    exact mul_nonneg (Nat.cast_nonneg _) hB

section Box
variable {R : Type} [CommRing R]

theorem CoreArithmeticDerivNs.mono {A T A' T' : ℕ} {u : R[X][X]} (h : CoreArithmeticDerivNs A T u) (hA : A ≤ A') (hT : T ≤ T') :
    CoreArithmeticDerivNs A' T' u :=
  ⟨h.1.trans hA, fun i => (h.2 i).trans hT⟩

theorem CoreArithmeticDerivNs.mvpoly_poly_deriv_mem_lem {A T : ℕ} {u : R[X][X]} (h : CoreArithmeticDerivNs A T u) : CoreArithmeticDerivNs A T (Polynomial.derivative u) := by
  refine ⟨(Polynomial.natDegree_derivative_le u).trans (by have := h.1; omega), fun i => ?_⟩
  rw [Polynomial.coeff_derivative, show u.coeff (i + 1) * ((i : R[X]) + 1) = (i + 1) • u.coeff (i + 1) by
    rw [nsmul_eq_mul]; push_cast; ring]
  exact (Polynomial.natDegree_smul_le _ _).trans (h.2 _)

theorem CoreArithmeticDerivNs.polynomial_rings_prop_lem_1318 {A T : ℕ} {u : R[X][X]} (h : CoreArithmeticDerivNs A T u) : CoreArithmeticDerivNs A T (polynomial_rings_prop_lem_1318 u) := by
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_, fun i => ?_⟩
  · rw [poly_deriv_supp_eq_lem_4, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h.1 (by exact_mod_cast hi)),
      Polynomial.derivative_zero]
  · rw [poly_deriv_supp_eq_lem_4]
    exact (Polynomial.natDegree_derivative_le _).trans (by have := h.2 i; omega)

theorem poly_coeff_nat_deg_le_lem_36 (e : ℕ × ℕ) : CoreArithmeticDerivNs e.1 e.2 (polynomialRingsDef_1028 e : R[X][X]) := by
  refine ⟨Polynomial.natDegree_monomial_le _, fun i => ?_⟩
  simp only [polynomialRingsDef_1028, Polynomial.coeff_monomial]
  split_ifs
  · exact Polynomial.natDegree_monomial_le _
  · simp

theorem mvpoly_poly_supp_le_lem_14 {A T : ℕ} (k : Fin ((A + 1) * (T + 1))) : (polynomialRingsDef_730 A T k).1 ≤ A ∧ (polynomialRingsDef_730 A T k).2 ≤ T :=
  ⟨Nat.lt_succ_iff.1 (finProdFinEquiv.symm k).1.isLt, Nat.lt_succ_iff.1 (finProdFinEquiv.symm k).2.isLt⟩

theorem supp_coeff_mem_of_mvpoly_poly_lem_114 (G : (MvPolynomial (Fin 2) R)[X]) (i j : ℕ) :
    polynomialRingsDef_182 (mvpolyPolyMvpolyDef_310 G) (i, j) = ∑ m ∈ (G.coeff i).support, if j = m 1 then (G.coeff i).coeff m else 0 := by
  simp only [polynomialRingsDef_182, mvpolyPolyMvpolyDef_310, Polynomial.coeff_map]
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two, Polynomial.coeff_C_mul_X_pow, Polynomial.algebraMap_eq]

theorem PolynomialRingsBoxNs2.core_arithmetic_eq_lem_7336 {a N i : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : PolynomialRingsBoxNs2 a N G) {m : Fin 2 →₀ ℕ}
    (hm : m ∈ (G.coeff i).support) : i ≤ N ∧ m 0 + m 1 = a * (N - i) := by
  by_cases hi : i ≤ N
  · refine ⟨hi, ?_⟩
    have h1 := hG.hom i hi (MvPolynomial.mem_support_iff.1 hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h1
    simpa [Fin.sum_univ_two] using h1
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)] at hm
    simp at hm

theorem PolynomialRingsBoxNs2.polynomial_rings_prop_of_mvpoly_poly_lem_748 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : PolynomialRingsBoxNs2 a N G) :
    CoreArithmeticDerivNs N (a * N) (mvpolyPolyMvpolyDef_310 G) := by
  refine ⟨(Polynomial.natDegree_map_le).trans hG.deg.le, fun i => ?_⟩
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_
  have := supp_coeff_mem_of_mvpoly_poly_lem_114 G i j
  simp only [polynomialRingsDef_182] at this
  rw [this]
  refine Finset.sum_eq_zero fun m hm => if_neg fun hjm => ?_
  obtain ⟨-, h⟩ := hG.core_arithmetic_eq_lem_7336 hm
  have : a * (N - i) ≤ a * N := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have : (a * N : ℕ) < j := by exact_mod_cast hj
  omega

end Box

theorem mvpoly_poly_log_eq_lem (e : ℕ × ℕ) : PolynomialRingsBoxNs (polynomialRingsDef_1028 e : (𝓞 F)[X][X]) 1 := by
  rintro ⟨i, j⟩
  simp only [polynomialRingsDef_182, polynomialRingsDef_1028, Polynomial.coeff_monomial]
  by_cases h1 : e.1 = i
  · rw [if_pos h1, Polynomial.coeff_monomial]
    split_ifs
    · exact polynomial_rings_le_lem_1902
    · rw [polynomial_rings_eq_zero_lem_124]
      norm_num
  · rw [if_neg h1, Polynomial.coeff_zero, polynomial_rings_eq_zero_lem_124]
    norm_num

theorem PolynomialRingsBoxNs2.exp_prop_of_mvpoly_poly_lem_2 {a N : ℕ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} {Λ : ℝ} (hG : PolynomialRingsBoxNs2 a N G)
    (hΛ : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) :
    PolynomialRingsBoxNs (mvpolyPolyMvpolyDef_310 G) (Real.exp Λ) := by
  classical
  rintro ⟨i, j⟩
  rw [supp_coeff_mem_of_mvpoly_poly_lem_114]
  refine (sum_le_lem_706 _ _).trans ?_
  have hle : ∀ m, house ((((G.coeff i).coeff m : 𝓞 F)) : F) ≤ Real.exp Λ := fun m =>
    (le_max_right _ _).trans
      ((Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).1 (hΛ i m))
  have hcard : ((G.coeff i).support.filter (fun m => j = m 1)).card ≤ 1 := by
    refine Finset.card_le_one.2 fun m hm m' hm' => ?_
    rw [Finset.mem_filter] at hm hm'
    have h1 := (hG.core_arithmetic_eq_lem_7336 hm.1).2
    have h2 := (hG.core_arithmetic_eq_lem_7336 hm'.1).2
    have h3 := hm.2
    have h4 := hm'.2
    ext k
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue]
      omega
    · simp only [Fin.mk_one, Fin.isValue]
      omega
  calc ∑ m ∈ (G.coeff i).support, house (((if j = m 1 then (G.coeff i).coeff m else 0 : 𝓞 F)) : F)
      = ∑ m ∈ (G.coeff i).support.filter (fun m => j = m 1), house ((((G.coeff i).coeff m : 𝓞 F)) : F) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs
        · rfl
        · exact polynomial_rings_eq_zero_lem_124
    _ ≤ ∑ _m ∈ (G.coeff i).support.filter (fun m => j = m 1), Real.exp Λ := Finset.sum_le_sum fun m _ => hle m
    _ = ((G.coeff i).support.filter (fun m => j = m 1)).card * Real.exp Λ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 * Real.exp Λ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.exp_pos _).le
    _ = Real.exp Λ := one_mul _

private theorem polynomial_rings_le_lem_322 {n m B K : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m) (hK : K = 64 * (n + 1) ^ 6 * (m + 1) ^ 4) :
    4 * ((n + 1) * (m + 1)) ^ 2 * n ^ 2 * m * B ^ 2 ≤ K * B ^ 2 := by
  have hx : 1 ≤ n + 1 := by linarith
  have hy : 1 ≤ m + 1 := by linarith
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg B)
  calc 4 * ((n + 1) * (m + 1)) ^ 2 * n ^ 2 * m ≤ 4 * ((n + 1) * (m + 1)) ^ 2 * (n + 1) ^ 2 * (m + 1) := by
        gcongr <;> linarith
    _ = 4 * ((n + 1) ^ 4 * (m + 1) ^ 3) := by ring
    _ ≤ 64 * ((n + 1) ^ 6 * (m + 1) ^ 4) :=
        mul_le_mul (by norm_num) (mul_le_mul (pow_le_pow_right₀ hx (by norm_num))
          (pow_le_pow_right₀ hy (by norm_num)) (by positivity) (by positivity)) (by positivity) (by norm_num)
    _ = K := by rw [hK]; ring

private theorem polynomial_rings_le_lem_46 {n m B K : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m) (hB : 1 ≤ B)
    (hK : K = 64 * (n + 1) ^ 6 * (m + 1) ^ 4) : (n + 1) * (m + 1) * ((n + 1) * B) ≤ K * B ^ 2 := by
  have hx : 1 ≤ n + 1 := by linarith
  have hy : 1 ≤ m + 1 := by linarith
  calc (n + 1) * (m + 1) * ((n + 1) * B) = (n + 1) ^ 2 * (m + 1) * B := by ring
    _ ≤ 64 * (n + 1) ^ 6 * (m + 1) ^ 4 * B ^ 2 := by
        have h1 : (n + 1) ^ 2 ≤ (n + 1) ^ 6 := pow_le_pow_right₀ hx (by norm_num)
        have h2 : m + 1 ≤ (m + 1) ^ 4 := by
          calc m + 1 = (m + 1) ^ 1 := (pow_one _).symm
            _ ≤ (m + 1) ^ 4 := pow_le_pow_right₀ hy (by norm_num)
        have h3 : B ≤ B ^ 2 := by nlinarith
        have h4 : (n + 1) ^ 2 * (m + 1) * B ≤ (n + 1) ^ 6 * (m + 1) ^ 4 * B ^ 2 :=
          mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by linarith) (by positivity)
        nlinarith [h4, show (0 : ℝ) ≤ (n + 1) ^ 6 * (m + 1) ^ 4 * B ^ 2 by positivity]
    _ = K * B ^ 2 := by rw [hK]

private theorem log_le_of_exp_lem_18 {h K Λ : ℝ} (hK : 1 ≤ K) (hΛ : 0 ≤ Λ) (hh : h ≤ K * Real.exp Λ ^ 2) :
    Real.log (max 1 h) ≤ 2 * Λ + Real.log K := by
  have hE : 1 ≤ Real.exp Λ ^ 2 := one_le_pow₀ (Real.one_le_exp hΛ)
  have h1 : 1 ≤ K * Real.exp Λ ^ 2 := one_le_mul_of_one_le_of_one_le hK hE
  calc Real.log (max 1 h) ≤ Real.log (K * Real.exp Λ ^ 2) :=
        Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (max_le h1 hh)
    _ = 2 * Λ + Real.log K := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
        push_cast
        ring

theorem exp_le_lem_616 : IsMvpolyPolyLogLePred := by
  intro a N F _ _ ArtinGaloisNs1534 Λ hΛ hG h_step_hyp_40776
  have hB : 1 ≤ Real.exp Λ := Real.one_le_exp hΛ
  have hK1 : (1 : ℝ) ≤ (polynomialRingsDef_518 a N : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (by unfold polynomialRingsDef_518; positivity)
  have hK : (polynomialRingsDef_518 a N : ℝ) = 64 * ((N : ℝ) + 1) ^ 6 * (((a * N : ℕ) : ℝ) + 1) ^ 4 := by
    unfold polynomialRingsDef_518
    push_cast
    ring
  have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ ((a * N : ℕ) : ℝ) := Nat.cast_nonneg _
  have hnn : (N : ℝ) ≤ N + 1 := by linarith
  have prod_prop_lem : CoreArithmeticDerivNs N (a * N) (mvpolyPolyMvpolyDef_310 ArtinGaloisNs1534) := hG.polynomial_rings_prop_of_mvpoly_poly_lem_748
  have h_ne_zero_hyp_1506 : PolynomialRingsBoxNs (mvpolyPolyMvpolyDef_310 ArtinGaloisNs1534) (Real.exp Λ) := hG.exp_prop_of_mvpoly_poly_lem_2 h_step_hyp_40776
  have h_eq_hyp_2066 := prod_prop_lem.mvpoly_poly_deriv_mem_lem
  have hg := h_ne_zero_hyp_1506.mvpoly_poly_deriv_mem_lem prod_prop_lem
  have h_eq_hyp_8796 := prod_prop_lem.polynomial_rings_prop_lem_1318
  have ht := h_ne_zero_hyp_1506.polynomial_rings_prop_lem_1318 prod_prop_lem
  have h_le_hyp_13458 : ∀ A k, A ≤ N → CoreArithmeticDerivNs N (a * N) (polynomialRingsDef_1028 (polynomialRingsDef_730 A (a * N) k) : (𝓞 F)[X][X]) := fun A k hA =>
    (poly_coeff_nat_deg_le_lem_36 _).mono ((mvpoly_poly_supp_le_lem_14 k).1.trans hA) (mvpoly_poly_supp_le_lem_14 k).2
  have matrixLinearDef_1242 : (N + 1 : ℝ) * (((a * N : ℕ) : ℝ) + 1) * ((N + 1) * Real.exp Λ) ≤
      (polynomialRingsDef_518 a N : ℝ) * Real.exp Λ ^ 2 := polynomial_rings_le_lem_46 hn hm hB hK
  have core_arithmetic_exists_lem_630 : ∀ c : ℝ, 0 ≤ c → c ≤ N + 1 →
      (N + 1 : ℝ) * (((a * N : ℕ) : ℝ) + 1) * (c * Real.exp Λ) ≤ (polynomialRingsDef_518 a N : ℝ) * Real.exp Λ ^ 2 :=
    fun c hc0 hc => le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by linarith))
      (by positivity)) matrixLinearDef_1242
  have hR : ∀ k, PolynomialRingsBoxNs (derivDef_120 (mvpolyPolyMvpolyDef_310 ArtinGaloisNs1534) (polynomialRingsDef_1028 (polynomialRingsDef_730 (N - 1) (a * N) k)))
      ((polynomialRingsDef_518 a N : ℝ) * Real.exp Λ ^ 2) := by
    intro k
    have hu := mvpoly_poly_log_eq_lem (F := F) (polynomialRingsDef_730 (N - 1) (a * N) k)
    have hk := h_le_hyp_13458 (N - 1) k (Nat.sub_le _ _)
    have h1 : PolynomialRingsBoxNs (mvpolyPolyDerivDef_34 (mvpolyPolyMvpolyDef_310 ArtinGaloisNs1534) (polynomialRingsDef_1028 (polynomialRingsDef_730 (N - 1) (a * N) k))) _ :=
      (PolynomialRingsBoxNs.mul h_eq_hyp_2066 hg (hu.polynomial_rings_prop_lem_1318 hk)).core_arithmetic_prop_lem_12 (PolynomialRingsBoxNs.mul h_eq_hyp_8796 ht (hu.mvpoly_poly_deriv_mem_lem hk))
    have h2 : PolynomialRingsBoxNs (mvpolyPolyDerivDef_34 (mvpolyPolyMvpolyDef_310 ArtinGaloisNs1534) (derivative (mvpolyPolyMvpolyDef_310 ArtinGaloisNs1534))) _ :=
      (PolynomialRingsBoxNs.mul h_eq_hyp_2066 hg (hg.polynomial_rings_prop_lem_1318 h_eq_hyp_2066)).core_arithmetic_prop_lem_12 (PolynomialRingsBoxNs.mul h_eq_hyp_8796 ht (hg.mvpoly_poly_deriv_mem_lem h_eq_hyp_2066))
    exact ((PolynomialRingsBoxNs.mul h_eq_hyp_2066 hg h1).core_arithmetic_prop_lem_12 (PolynomialRingsBoxNs.mul hk hu h2)).mono
      ((le_of_eq (by ring)).trans (polynomial_rings_le_lem_322 hn hm hK))
  refine ⟨fun o c => log_le_of_exp_lem_18 hK1 hΛ ?_, fun o c => log_le_of_exp_lem_18 hK1 hΛ ?_⟩
  · induction c using Fin.addCases with
    | left matrix_linear_eq_lem_2250 =>
      simp only [matrixDef_396, Fin.addCases_left]
      exact hR matrix_linear_eq_lem_2250 _
    | right mvpolyPolyDef_574 =>
      simp only [matrixDef_396, Fin.addCases_right]
      exact (PolynomialRingsBoxNs.mul prod_prop_lem h_ne_zero_hyp_1506 (mvpoly_poly_log_eq_lem _)).mvpoly_poly_eq_lem_14.mono
        ((le_of_eq (by ring)).trans (core_arithmetic_exists_lem_630 1 zero_le_one (by linarith))) _
  · induction c using Fin.addCases with
    | left artinGaloisDef_132 =>
      simp only [matrixDef_508, Fin.addCases_left]
      exact (PolynomialRingsBoxNs.mul (h_le_hyp_13458 (N - 1) artinGaloisDef_132 (Nat.sub_le _ _)) (mvpoly_poly_log_eq_lem _) h_ne_zero_hyp_1506).mono
        ((le_of_eq (by ring)).trans (core_arithmetic_exists_lem_630 1 zero_le_one (by linarith))) _
    | right ideal_norm_ideal_iff_lem =>
      simp only [matrixDef_508, Fin.addCases_right]
      exact (PolynomialRingsBoxNs.mul (h_le_hyp_13458 (N - 1) ideal_norm_ideal_iff_lem (Nat.sub_le _ _)) (mvpoly_poly_log_eq_lem _) hg).mono
        ((le_of_eq (by ring)).trans (core_arithmetic_exists_lem_630 N hn hnn)) _

end Arithmetic2.D
