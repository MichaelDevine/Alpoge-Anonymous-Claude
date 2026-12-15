import Proofs.PolynomialRings.PolynomialRingsNs410PolynomialRingsStruct384
import Proofs.ComplexAnalytic.KMvpolyPolyStruct30
import Proofs.CoreArithmetic.KArtinGaloisEq
import Proofs.ComplexAnalytic.KAbsNeZero

namespace PolynomialRingsNs410

open Matrix MvPolynomial CoreArithmeticNs1168.K
variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ}

def AbelianHeightsNs112 {k : Type} [NormedField k] (r : ℕ) (θ : PolynomialRingsStruct384 n → k) : Prop :=
  ∃ (j : ℕ) (C : ℝ), ∀ a b, r ^ (j + 1) • b ∈ MatrixLinearNs2444 n →
    ∃ b', r ^ j • b' ∈ MatrixLinearNs2444 n ∧ θ (a + b') ≠ 0 ∧ ‖θ (a + b)‖ ≤ C * ‖θ (a + b')‖

theorem norm_le_of_mvpoly_poly_lem_30 {σ F k : Type} [Field F] [NormedField k] (e : F →+* k) (Q : MvPolynomial σ F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : σ → F, (∀ i, ‖e (x i)‖ ≤ 1) → ‖e (aeval x Q)‖ ≤ C := by
  refine ⟨∑ d ∈ Q.support, ‖e (Q.coeff d)‖, Finset.sum_nonneg fun _ _ => norm_nonneg _,
    fun x hx => ?_⟩
  rw [aeval_def, eval₂_eq, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [map_mul, norm_mul, map_prod, norm_prod]
  refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun i _ => ?_)
  rw [map_pow, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hx i)

theorem norm_exists_of_mvpoly_poly_lem_8 {σ A F k : Type} [Fintype σ] [CommRing A] [Field F] [IsAlgClosed F]
    [NormedField k] (e : F →+* k) (e₀ : A →+* F) (S : Finset (MvPolynomial σ A)) (J : σ → Prop)
    (h : ∀ x : σ → F, (∀ c : F, ∀ m ∈ S, eval₂ e₀ (fun i => c * x i) m = 0) →
      (∀ j, J j → x j = 0) → x = 0) :
    ∃ C : ℝ, ∀ x : σ → F, (∀ c : F, ∀ m ∈ S, eval₂ e₀ (fun i => c * x i) m = 0) → x ≠ 0 →
      ∀ i, ∃ j, J j ∧ x j ≠ 0 ∧ ‖e (x i)‖ ≤ C * ‖e (x j)‖ := by
  classical
  let Z : Set (σ → F) := {x | ∀ c : F, ∀ m ∈ S, eval₂ e₀ (fun i => c * x i) m = 0}
  let g : σ → MvPolynomial σ F := fun j => if J j then X j else 0
  have key : ∀ i, ∃ (E : ℕ) (Q : σ → MvPolynomial σ F), ∀ x ∈ Z,
      x i ^ E = ∑ j, aeval x (Q j) * if J j then x j else 0 := fun i => by
    have : (X i : MvPolynomial σ F) ∈ (vanishingIdeal F Z ⊔ Ideal.span (Set.range g)).radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := F)]
      intro x hx
      rw [h x (fun c m hm => ?_) fun j hj => ?_]
      · simp
      · have e1 : ∀ (m : MvPolynomial σ A) (y : σ → F), aeval y (eval₂ (C.comp e₀) (fun i => C c * X i) m :
            MvPolynomial σ F) = eval₂ e₀ (fun i => c * y i) m := fun m y => by
          induction m using MvPolynomial.induction_on with
          | C a => simp
          | add p q a b => simp only [eval₂_add, map_add, a, b]
          | mul_X p i a => simp only [eval₂_mul, eval₂_X, map_mul, a, aeval_C, aeval_X,
              Algebra.algebraMap_self, RingHom.id_apply]
        rw [← e1]
        exact hx _ (Ideal.mem_sup_left fun y hy => (e1 m y).trans (hy c m hm))
      · simpa [g, hj] using hx _ (Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩))
    obtain ⟨E, hE⟩ := this
    obtain ⟨β, hβ, y, hy, e1⟩ := Submodule.mem_sup.1 hE
    obtain ⟨Q, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hy
    refine ⟨E, Q, fun x hx => ?_⟩
    have := congrArg (aeval x) e1
    rw [map_add, hβ x hx, zero_add, map_sum, map_pow, aeval_X] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, g]
    split_ifs <;> simp
  choose E Q hQ using key
  choose c c0 hc using fun i j => norm_le_of_mvpoly_poly_lem_30 e (Q i j)
  refine ⟨∑ i, ∑ j, c i j, fun x hx x0 i => ?_⟩
  have : Nonempty σ := ⟨i⟩
  obtain ⟨i₀, hi⟩ := Finite.exists_max fun i => ‖e (x i)‖
  obtain ⟨j₀, hj⟩ := Finite.exists_max fun j => ‖e (if J j then x j else 0)‖
  have n0 : 0 < ‖e (x i₀)‖ := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 x0
    exact (norm_pos_iff.2 ((map_ne_zero e).2 ha)).trans_le (hi a)
  have x1 : x i₀ ≠ 0 := (map_ne_zero e).1 (norm_pos_iff.1 n0)
  have h1 := hQ i₀ (fun a => (x i₀)⁻¹ * x a) fun c m hm => by
    simpa only [mul_assoc] using hx (c * (x i₀)⁻¹) m hm
  simp only [inv_mul_cancel₀ x1, one_pow] at h1
  have h2 : ‖e (x i₀)‖ ≤ (∑ j, c i₀ j) * ‖e (if J j₀ then x j₀ else 0)‖ := by
    have := congrArg (fun z => ‖e (x i₀ * z)‖) h1
    simp only [mul_one, Finset.mul_sum, map_sum] at this
    rw [this, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [mul_left_comm, map_mul, norm_mul]
    refine mul_le_mul (hc _ _ _ fun a => ?_) (le_trans (le_of_eq ?_) (hj j)) (norm_nonneg _) (c0 _ _)
    · rw [map_mul, norm_mul, map_inv₀, norm_inv, inv_mul_le_iff₀ n0, mul_one]
      exact hi a
    · split_ifs
      · rw [mul_inv_cancel_left₀ x1]
      · rw [mul_zero]
  by_cases matrix_eq_zero_lem_168 : J j₀
  · rw [if_pos matrix_eq_zero_lem_168] at h2
    refine ⟨j₀, matrix_eq_zero_lem_168, fun k => ?_, (hi i).trans (h2.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun i => ∑ j, c i j)
        (fun a _ => Finset.sum_nonneg fun b _ => c0 a b) (Finset.mem_univ i₀)) (norm_nonneg _)))⟩
    rw [k, map_zero, norm_zero, mul_zero] at h2
    exact h2.not_gt n0
  · rw [if_neg matrix_eq_zero_lem_168, map_zero, norm_zero, mul_zero] at h2
    exact absurd n0 h2.not_gt

def IsComplexAnalyticIffPred8 (l : (n → ℤ) × (n → ℤ)) : PolynomialRingsStruct384 n := (fun i => l.1 i, fun i => l.2 i)

omit [Fintype n] [DecidableEq n] in
theorem complex_analytic_iff_lem_32 {a : PolynomialRingsStruct384 n} : a ∈ MatrixLinearNs2444 n ↔ ∃ l, a = IsComplexAnalyticIffPred8 l := by
  constructor
  · rintro ⟨h1, h2⟩
    choose u hu using fun i => AddSubgroup.mem_zmultiples_iff.1 (h1 i trivial)
    choose v core_arithmetic_eq_lem_15176 using fun i => AddSubgroup.mem_zmultiples_iff.1 (h2 i trivial)
    exact ⟨(u, v), Prod.ext (funext fun i => by simp [IsComplexAnalyticIffPred8, ← hu])
      (funext fun i => by simp [IsComplexAnalyticIffPred8, ← core_arithmetic_eq_lem_15176])⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp [IsComplexAnalyticIffPred8]⟩, fun i _ => ⟨l.2 i, by simp [IsComplexAnalyticIffPred8]⟩⟩

omit [Fintype n] [DecidableEq n] in
theorem complex_analytic_lt_lem_44 (a b : PolynomialRingsStruct384 n) : linear_recurrence_eq_of_computable_lem (a + b) = linear_recurrence_eq_of_computable_lem a + linear_recurrence_eq_of_computable_lem b := by
  ext i <;> simp [linear_recurrence_eq_of_computable_lem]

omit [Fintype n] [DecidableEq n] in
theorem complex_analytic_lt_lem_2 (m : ℕ) (a : PolynomialRingsStruct384 n) : linear_recurrence_eq_of_computable_lem (m • a) = (m : ℝ) • linear_recurrence_eq_of_computable_lem a := by
  ext i <;> simp [linear_recurrence_eq_of_computable_lem]

omit [Fintype n] [DecidableEq n] in
theorem complex_analytic_lt_lem_48 (l : (n → ℤ) × (n → ℤ)) : linear_recurrence_eq_of_computable_lem (IsComplexAnalyticIffPred8 l) = polynomial_rings_ne_zero_of_matrix_abs_lem l := by
  ext i <;> simp [linear_recurrence_eq_of_computable_lem, IsComplexAnalyticIffPred8, polynomial_rings_ne_zero_of_matrix_abs_lem]

omit [Fintype n] [DecidableEq n] in
theorem complex_analytic_lt_lem_6 {m : ℕ} (b : MatrixLinearNs1568 n m) : linear_recurrence_eq_of_computable_lem (polynomialRingsDef_1072 b) = IsConvexMeasureExistsPred2 b := by
  ext i <;> simp [linear_recurrence_eq_of_computable_lem, polynomialRingsDef_1072, IsConvexMeasureExistsPred2]

omit [DecidableEq n] in
theorem complex_analytic_exists_lem_10 (a b : PolynomialRingsStruct384 n) : sym (linear_recurrence_eq_of_computable_lem a) (linear_recurrence_eq_of_computable_lem b) = IsMatrixSumEqPred2 a b := by
  simp [sym, IsMatrixSumEqPred2, linear_recurrence_eq_of_computable_lem, dotProduct]

omit [Fintype n] [DecidableEq n] in
theorem complex_analytic_exists_lem_42 {m : ℕ} (hm : m ≠ 0) {b : PolynomialRingsStruct384 n} (h : m • b ∈ MatrixLinearNs2444 n) :
    ∃ (i : MatrixLinearNs1568 n m) (l : (n → ℤ) × (n → ℤ)), b = polynomialRingsDef_1072 i + IsComplexAnalyticIffPred8 l := by
  obtain ⟨l, hl⟩ := complex_analytic_iff_lem_32.1 h
  have m0 : (0 : ℤ) < m := by omega
  have m1 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have key : ∀ (q : ℚ) (z : ℤ), m * q = z → ∃ (i : Fin m) (w : ℤ), q = (i : ℚ) / m + w := by
    intro q z e
    have h1 := Int.emod_nonneg z m0.ne'
    have h2 := Int.emod_lt_of_pos z m0
    refine ⟨⟨(z % m).toNat, by omega⟩, z / m, ?_⟩
    have h3 : (((z % m).toNat : ℕ) : ℚ) = (z % m : ℤ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h1]
    have h4 : ((z % m : ℤ) : ℚ) + m * (z / m : ℤ) = z := by exact_mod_cast Int.emod_add_mul_ediv z m
    simp only [h3]
    field_simp
    linear_combination e - h4
  choose u u' hu using fun i => key (b.1 i) (l.1 i) (by
    simpa [IsComplexAnalyticIffPred8] using congrFun (congrArg Prod.fst hl) i)
  choose v v' core_arithmetic_eq_lem_15176 using fun i => key (b.2 i) (l.2 i) (by
    simpa [IsComplexAnalyticIffPred8] using congrFun (congrArg Prod.snd hl) i)
  exact ⟨(u, v), (u', v'), Prod.ext (funext hu) (funext core_arithmetic_eq_lem_15176)⟩

theorem complex_analytic_eq_lem_16 (h : MatrixLinearNs1282 Ω) (x : V n) (l : (n → ℤ) × (n → ℤ)) :
    CoreArithmeticNs1748 Ω (x + polynomial_rings_ne_zero_of_matrix_abs_lem l) = ex ((l.1 ⬝ᵥ l.2 : ℤ) - sym (polynomial_rings_ne_zero_of_matrix_abs_lem l) x) * CoreArithmeticNs1748 Ω x := by
  have := congrFun (h.complex_analytic_eq_lem_544 l) x
  simp only [mvpoly_poly_eq_lem_4, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one, one_mul] at this
  refine mul_left_cancel₀ (matrix_linear_ne_zero_lem_362 (sym (polynomial_rings_ne_zero_of_matrix_abs_lem l) x)) ?_
  rw [this, ← mul_assoc, ← matrix_linear_eq_lem_4958, add_sub_cancel, matrix_linear_eq_lem_3028]

theorem norm_exists_lem_122 (ι : ArtinGaloisNs790.AlgebraicNumbers →+* ℂ) {k : Type} [NormedField k] (e : ArtinGaloisNs790.AlgebraicNumbers →+* k) (q : ℚ) :
    ∃ w, ι w = ex q ∧ ‖e w‖ = 1 := by
  have n0 : 2 * q.den ≠ 0 := mul_ne_zero two_ne_zero q.den_nz
  have h1 : ex q ^ (2 * q.den) = 1 := by
    rw [← sum_prod_mem_lem_78 q.num, ex, ex, ← Complex.exp_nat_mul]
    congr 1
    have : (q.num : ℂ) = q * q.den := by exact_mod_cast (Rat.mul_den_eq_num q).symm
    rw [this]; push_cast; ring
  obtain ⟨w, hw⟩ := PolynomialRingsNs96.artin_galois_eq_lem_84 ι (IsAlgebraic.of_pow (Nat.pos_of_ne_zero n0)
    (h1 ▸ isAlgebraic_one) : IsAlgebraic ℚ (ex q))
  refine ⟨w, hw, (pow_eq_one_iff_of_nonneg (norm_nonneg _) n0).1 ?_⟩
  rw [← norm_pow, ← map_pow, show w ^ (2 * q.den) = 1 from ι.injective (by rw [map_pow, hw, h1, map_one]), map_one,
    norm_one]

omit [DecidableEq n] in
theorem compact_norm_exists_lem_6 : ∃ K : Set (V n), IsCompact K ∧ ∀ a, ∃ x ∈ K, ∃ l, a = x + polynomial_rings_ne_zero_of_matrix_abs_lem l := by
  refine ⟨Metric.closedBall 0 1, isCompact_closedBall _ _, fun a =>
    ⟨(fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)), ?_,
      (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋), by ext i <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem]⟩⟩
  have k : ∀ x : ℝ, ‖Int.fract x‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg (Int.fract_nonneg x)]; exact (Int.fract_lt_one x).le
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  exact ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _,
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _⟩

omit [DecidableEq n] in
theorem abs_exists_lem_124 {r : ℕ} (hr : 2 ≤ r) : Dense (linear_recurrence_eq_of_computable_lem '' {b : PolynomialRingsStruct384 n | ∃ j, r ^ j • b ∈ MatrixLinearNs2444 n}) := by
  rw [Metric.dense_iff]
  intro a ε ε0
  have r1 : (1 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ε⁻¹ r1
  have m0 : (0 : ℝ) < (r : ℝ) ^ j := by positivity
  have abelianHeightsDef_526 : (r : ℚ) ≠ 0 := by positivity
  have key : ∀ x : ℝ, dist ((((⌊(r : ℝ) ^ j * x⌋ : ℚ) / r ^ j : ℚ) : ℝ)) x < ε := by
    intro x
    have h1 := Int.floor_le ((r : ℝ) ^ j * x)
    have h2 := Int.lt_floor_add_one ((r : ℝ) ^ j * x)
    push_cast
    rw [Real.dist_eq, show (⌊(r : ℝ) ^ j * x⌋ : ℝ) / r ^ j - x =
      (⌊(r : ℝ) ^ j * x⌋ - r ^ j * x) / r ^ j by field_simp, abs_div, abs_of_pos m0, div_lt_iff₀ m0]
    have := (inv_lt_iff_one_lt_mul₀' ε0).1 hj
    refine lt_of_le_of_lt (abs_le.2 ⟨?_, ?_⟩) this <;> linarith
  refine ⟨_, ?_, (fun i => (⌊(r : ℝ) ^ j * a.1 i⌋ : ℚ) / r ^ j,
    fun i => (⌊(r : ℝ) ^ j * a.2 i⌋ : ℚ) / r ^ j), ⟨j, complex_analytic_iff_lem_32.2
      ⟨(fun i => ⌊(r : ℝ) ^ j * a.1 i⌋, fun i => ⌊(r : ℝ) ^ j * a.2 i⌋), ?_⟩⟩, rfl⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(dist_pi_lt_iff ε0).2 fun i => key _, (dist_pi_lt_iff ε0).2 fun i => key _⟩
  · ext i <;> simp [IsComplexAnalyticIffPred8] <;> field_simp

theorem complex_analytic_ne_zero_lem_56 (h : MatrixLinearNs1282 Ω) {r : ℕ} (hr : 2 ≤ r) :
    ∃ j, ∀ a : V n, ∃ b : PolynomialRingsStruct384 n, r ^ j • b ∈ MatrixLinearNs2444 n ∧ CoreArithmeticNs1748 Ω (a + linear_recurrence_eq_of_computable_lem b) ≠ 0 := by
  obtain ⟨K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := compact_norm_exists_lem_6 (n := n)
  have matrix_linear_le_lem_368 := h.artin_galois_prop_lem_1672.cont_eq_lem_16
  have up : ∀ {i j : ℕ} {b : PolynomialRingsStruct384 n}, i ≤ j → r ^ i • b ∈ MatrixLinearNs2444 n → r ^ j • b ∈ MatrixLinearNs2444 n := by
    intro i j b e hb
    rw [← Nat.sub_add_cancel e, pow_add, mul_smul]
    exact nsmul_mem hb _
  obtain ⟨j, hj⟩ := linear_recurrence_eq_lem_486.elim_directed_family_closed
    (fun j : ℕ => {a | ∀ b : PolynomialRingsStruct384 n, r ^ j • b ∈ MatrixLinearNs2444 n → CoreArithmeticNs1748 Ω (a + linear_recurrence_eq_of_computable_lem b) = 0})
    (fun j => by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun b => isClosed_iInter fun _ =>
        isClosed_eq (matrix_linear_le_lem_368.comp (continuous_id.add continuous_const)) continuous_const)
    (Set.disjoint_left.2 fun a _ ha => h.complex_analytic_ne_zero_lem_26 (by
      have := Continuous.ext_on (abs_exists_lem_124 (n := n) hr) (matrix_linear_le_lem_368.comp (continuous_const_add a))
        (continuous_const (y := 0)) (by
          rintro _ ⟨b, ⟨j, hb⟩, rfl⟩
          exact Set.mem_iInter.1 ha j b hb)
      funext x
      simpa using congrFun this (x - a)))
    (directed_of_isDirected_le fun i j e a ha b hb => ha b (up e hb))
  refine ⟨j, fun a => ?_⟩
  obtain ⟨x, hx, l, rfl⟩ := linear_recurrence_eq_lem_500 a
  by_contra! H
  refine Set.disjoint_left.1 hj hx fun b hb => ?_
  have := H b hb
  rw [add_right_comm, complex_analytic_eq_lem_16 h] at this
  exact (mul_eq_zero.1 this).resolve_left (matrix_linear_ne_zero_lem_362 _)

theorem complex_analytic_eq_lem_820 (h : MatrixLinearNs1282 Ω) (m : ℕ) (a : V n) :
    abelianHeightsDef_556 m Ω (convex_measure_exists_lem_240 Ω a) = (ex (m ^ 2 * (artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a)))⁻¹ • CoreArithmeticNs1168.K.suppCoeffDef m Ω a := by
  rw [h.complex_analytic_eq_lem_190, smul_smul, inv_mul_cancel₀ (matrix_linear_ne_zero_lem_362 _), one_smul]

theorem complex_analytic_iff_of_mvpoly_poly_lem_14 (h : MatrixLinearNs1282 Ω) {m : ℕ} (hm : Even m) (m0 : m ≠ 0) (ι : ArtinGaloisNs790.AlgebraicNumbers →+* ℂ)
    (ha : ∀ a : PolynomialRingsStruct384 n, ∃ (c : ℂ) (w : MatrixLinearNs1568 n m → ArtinGaloisNs790.AlgebraicNumbers),
      abelianHeightsDef_556 m Ω (convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem a)) = c • fun i => ι (w i)) :
    ∃ S : Finset (MvPolynomial (Σ _ : Unit, MatrixLinearNs1568 n m) MvpolyPolyStruct30), ∀ P : Unit → MatrixLinearNs1568 n m → ℂ, (∀ j, P j ≠ 0) →
      (PolynomialRingsNs1530 (ι.comp (algebraMap MvpolyPolyStruct30 ArtinGaloisNs790.AlgebraicNumbers)) S P ↔
        ∃ u ∈ Set.univ, ∀ j, ∃ c : ℂ, P j = c • abelianHeightsDef_556 m Ω u) := by
  obtain ⟨P, hP⟩ := h.polynomial_rings_prop_lem_1754
  obtain ⟨K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := compact_norm_exists_lem_6 (n := n)
  have matrix_linear_eq_lem_6810 : ∀ m, AnalyticOnNhd ℂ (abelianHeightsDef_556 m Ω) Set.univ := fun m =>
    analytic_eq_of_diff_on_diff_lem_10 (Ω := fun _ => Ω) (z := fun z => z) isOpen_univ (fun _ _ => differentiableOn_const _)
      differentiableOn_id (fun _ _ => h) m
  have ne : ∀ m, Even m → m ≠ 0 → ∀ u, abelianHeightsDef_556 m Ω u ≠ 0 := fun m e e0 u => by
    obtain ⟨a, rfl⟩ := P.surjective u
    rw [hP, complex_analytic_eq_lem_820 h]
    exact smul_ne_zero (inv_ne_zero (matrix_linear_ne_zero_lem_362 _)) (h.abelian_heights_ne_zero_lem_360 e e0 a)
  have combinatorics_graph_eq_lem_5482 : ∀ m, Even m → ∀ x l, ∃ c : ℂ, abelianHeightsDef_556 m Ω (P (x + polynomial_rings_ne_zero_of_matrix_abs_lem l)) = c • abelianHeightsDef_556 m Ω (P x) :=
    fun m e x l => ⟨_, by rw [hP, complex_analytic_eq_lem_820 h, h.complex_analytic_eq_lem_546 e, h.complex_analytic_eq_lem_190, smul_smul, smul_smul]⟩
  have cp : ∃ C, IsCompact C ∧ C ⊆ Set.univ ∧ ∀ u ∈ Set.univ, ∃ x ∈ C,
      (∀ _ : Unit, ∃ c : ℂ, abelianHeightsDef_556 m Ω u = c • abelianHeightsDef_556 m Ω x) ∧
        ∀ _ : Unit, ∃ c : ℂ, abelianHeightsDef_556 2 Ω u = c • abelianHeightsDef_556 2 Ω x :=
    ⟨P '' K, linear_recurrence_eq_lem_486.image P.continuous, Set.subset_univ _, fun u _ => by
      obtain ⟨a, rfl⟩ := P.surjective u
      obtain ⟨x, hx, l, rfl⟩ := linear_recurrence_eq_lem_500 a
      exact ⟨_, ⟨x, hx, rfl⟩, fun _ => combinatorics_graph_eq_lem_5482 m hm x l, fun _ => combinatorics_graph_eq_lem_5482 2 even_two x l⟩⟩
  obtain ⟨S, hS⟩ := ComplexAnalyticNs.complex_analytic_iff_of_mvpoly_poly_lem_16 (K := Unit) (J := Unit) (g := fun _ => abelianHeightsDef_556 2 Ω)
    (f := fun _ => abelianHeightsDef_556 m Ω) ⟨isOpen_univ, isPreconnected_univ, fun _ => matrix_linear_eq_lem_6810 2,
      fun u _ _ => ne 2 even_two two_ne_zero u,
      cp.imp fun C k => ⟨k.1, k.2.1, fun u hu => (k.2.2 u hu).imp fun x hx => ⟨hx.1, hx.2.2⟩⟩,
      fun u _ t k => (k ()).elim fun c hc => h.complex_analytic_eq_zero_of_deriv_lem hc⟩ (fun _ => matrix_linear_eq_lem_6810 m)
    (fun u _ _ => ne m hm m0 u) cp
  exact PolynomialRingsNs1530.mvpoly_poly_exists_of_ideal_prime_lem (fun _ => matrix_linear_eq_lem_6810 m) (fun u _ _ => ne m hm m0 u) hS ι
    (T := P '' (linear_recurrence_eq_of_computable_lem '' {b : PolynomialRingsStruct384 n | ∃ j, 2 ^ j • b ∈ MatrixLinearNs2444 n})) (Set.subset_univ _)
    (fun g hg z y _ => congrFun (Continuous.ext_on
      (P.surjective.denseRange.dense_image P.continuous (abs_exists_lem_124 le_rfl))
      (continuousOn_univ.1 hg.continuousOn) continuous_const z) y) (by
      rintro _ ⟨_, ⟨a, -, rfl⟩, rfl⟩ _
      rw [hP]
      exact ha a)

theorem complex_analytic_iff_of_mvpoly_poly_lem {I : Type} (ι : ArtinGaloisNs790.AlgebraicNumbers →+* ℂ) (S : Finset (MvPolynomial (Σ _ : Unit, I) MvpolyPolyStruct30))
    (x : (Σ _ : Unit, I) → ArtinGaloisNs790.AlgebraicNumbers) : (∀ c : ArtinGaloisNs790.AlgebraicNumbers, ∀ p ∈ S,
      eval₂ (algebraMap MvpolyPolyStruct30 ArtinGaloisNs790.AlgebraicNumbers) (fun i => c * x i) p = 0) ↔
      PolynomialRingsNs1530 (ι.comp (algebraMap MvpolyPolyStruct30 ArtinGaloisNs790.AlgebraicNumbers)) S fun u i => ι (x ⟨u, i⟩) := by
  rw [PolynomialRingsNs1530.map ι (P := fun u i => x ⟨u, i⟩)]
  exact ⟨fun k c => k (c ()), fun k c => k fun _ => c⟩

theorem complex_analytic_eq_lem_204 (h : MatrixLinearNs1282 Ω) {r : ℕ} (hr : 2 ≤ r) (ι : ArtinGaloisNs790.AlgebraicNumbers →+* ℂ) {θ : PolynomialRingsStruct384 n → ArtinGaloisNs790.AlgebraicNumbers} {c : ℂ}
    (hθ : ∀ a, CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem a) = c * ι (θ a)) {k : Type} [NormedField k] (e : ArtinGaloisNs790.AlgebraicNumbers →+* k) :
    AbelianHeightsNs112 r fun a => e (θ a) := by
  obtain ⟨j, hj⟩ := complex_analytic_ne_zero_lem_56 h hr
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * r ^ (j + 1) := ⟨_, rfl⟩
  have m0 : m ≠ 0 := hm ▸ mul_ne_zero two_ne_zero (pow_ne_zero _ (by omega))
  have polynomial_rings_mem_lem_312 : Even m := hm ▸ even_two_mul _
  have c0 : c ≠ 0 := by
    obtain ⟨b, -, hb⟩ := hj 0
    rw [zero_add, hθ] at hb
    exact left_ne_zero_of_mul hb
  have up : ∀ b : PolynomialRingsStruct384 n, r ^ (j + 1) • b ∈ MatrixLinearNs2444 n → m • b ∈ MatrixLinearNs2444 n := fun b hb => by
    rw [hm, mul_smul]; exact nsmul_mem hb _
  have matrix_linear_nonempty_lem_12 : ∀ a : PolynomialRingsStruct384 n, ∃ (d : ℂ) (w : MatrixLinearNs1568 n m → ArtinGaloisNs790.AlgebraicNumbers), d ≠ 0 ∧ (∀ i, ‖e (w i)‖ = 1) ∧
      abelianHeightsDef_556 m Ω (convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem a)) = d • fun i => ι (w i * θ (m • a + polynomialRingsDef_1072 i)) := fun a => by
    choose w abelianHeightsDef_260 complexAnalyticDef_38 using fun i : MatrixLinearNs1568 n m => norm_exists_lem_122 ι e (IsMatrixSumEqPred2 (polynomialRingsDef_1072 i) (m • a))
    refine ⟨_, w, mul_ne_zero (inv_ne_zero (matrix_linear_ne_zero_lem_362
      (m ^ 2 * (artinGaloisDef_132 (linear_recurrence_eq_of_computable_lem a).1 ⬝ᵥ convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem a))))) c0, complexAnalyticDef_38, ?_⟩
    rw [complex_analytic_eq_lem_820 h, mul_smul]
    congr 1
    funext i
    simp only [CoreArithmeticNs1168.K.suppCoeffDef, mvpoly_poly_eq_lem_4, Pi.smul_apply, smul_eq_mul]
    rw [← complex_analytic_lt_lem_2, ← complex_analytic_lt_lem_6, ← complex_analytic_lt_lem_44, hθ, complex_analytic_exists_lem_10, map_mul, abelianHeightsDef_260]
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_ratCast]
    ring
  obtain ⟨S, hS⟩ := complex_analytic_iff_of_mvpoly_poly_lem_14 h polynomial_rings_mem_lem_312 m0 ι fun a => by
    obtain ⟨d, w, -, -, k⟩ := matrix_linear_nonempty_lem_12 a
    exact ⟨d, _, k⟩
  have witt_subspace_eq_lem_2366 : ∀ x : (Σ _ : Unit, MatrixLinearNs1568 n m) → ArtinGaloisNs790.AlgebraicNumbers, (∀ c : ArtinGaloisNs790.AlgebraicNumbers, ∀ p ∈ S,
      eval₂ (algebraMap MvpolyPolyStruct30 ArtinGaloisNs790.AlgebraicNumbers) (fun i => c * x i) p = 0) ↔
      PolynomialRingsNs1530 (ι.comp (algebraMap MvpolyPolyStruct30 ArtinGaloisNs790.AlgebraicNumbers)) S fun u i => ι (x ⟨u, i⟩) := complex_analytic_iff_of_mvpoly_poly_lem ι S
  have nz : ∀ x : (Σ _ : Unit, MatrixLinearNs1568 n m) → ArtinGaloisNs790.AlgebraicNumbers, x ≠ 0 →
      ∀ u : Unit, (fun i => ι (x ⟨u, i⟩)) ≠ 0 := fun x x0 u k =>
    x0 (funext fun i => (map_eq_zero ι).1 (congrFun k i.2))
  obtain ⟨C, hC⟩ := norm_exists_of_mvpoly_poly_lem_8 e (algebraMap MvpolyPolyStruct30 ArtinGaloisNs790.AlgebraicNumbers) S (fun i => r ^ j • polynomialRingsDef_1072 i.2 ∈ MatrixLinearNs2444 n)
    fun x hx matrix_eq_zero_lem_168 => by_contra fun x0 => by
      obtain ⟨u, -, k⟩ := (hS _ (nz x x0)).1 ((witt_subspace_eq_lem_2366 x).1 hx)
      obtain ⟨d, hd⟩ := k ()
      obtain ⟨P, hP⟩ := h.polynomial_rings_prop_lem_1754
      obtain ⟨a, rfl⟩ := P.surjective u
      obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := hj ((m : ℝ) • a)
      obtain ⟨i, l, rfl⟩ := complex_analytic_exists_lem_42 m0 (up b (by rw [pow_succ', mul_smul]; exact nsmul_mem mvpoly_poly_eq_lem_1986 _))
      rw [complex_analytic_lt_lem_44, complex_analytic_lt_lem_48, complex_analytic_lt_lem_6, ← add_assoc, complex_analytic_eq_lem_16 h] at polynomial_rings_eq_lem_4406
      rw [smul_add] at mvpoly_poly_eq_lem_1986
      have linear_recurrence_eq_lem_486 := congrFun hd i
      rw [matrix_eq_zero_lem_168 ⟨(), i⟩ ((add_mem_cancel_right (nsmul_mem (complex_analytic_iff_lem_32.2 ⟨l, rfl⟩) _)).1 mvpoly_poly_eq_lem_1986), map_zero, hP,
        complex_analytic_eq_lem_820 h] at linear_recurrence_eq_lem_486
      simp only [Pi.smul_apply, smul_eq_mul, CoreArithmeticNs1168.K.suppCoeffDef, mvpoly_poly_eq_lem_4, zero_eq_mul, mul_eq_zero, inv_eq_zero,
        matrix_linear_ne_zero_lem_362, right_ne_zero_of_mul polynomial_rings_eq_lem_4406, or_false] at linear_recurrence_eq_lem_486
      exact nz x x0 () (by rw [hd, linear_recurrence_eq_lem_486, zero_smul])
  refine ⟨j, C, fun a b hb => ?_⟩
  obtain ⟨i, l, rfl⟩ := complex_analytic_exists_lem_42 m0 (up b hb)
  obtain ⟨d, w, d0, abelianHeightsDef_260, k⟩ := matrix_linear_nonempty_lem_12 ((m : ℚ)⁻¹ • a)
  rw [← Nat.cast_smul_eq_nsmul ℚ m, smul_inv_smul₀ (Nat.cast_ne_zero.2 m0)] at k
  have x0 : (fun i : Σ _ : Unit, MatrixLinearNs1568 n m => w i.2 * θ (a + polynomialRingsDef_1072 i.2)) ≠ 0 := fun z => by
    have linear_recurrence_eq_lem_486 := h.abelian_heights_ne_zero_lem_360 polynomial_rings_mem_lem_312 m0 (linear_recurrence_eq_of_computable_lem ((m : ℚ)⁻¹ • a))
    rw [h.complex_analytic_eq_lem_190, k] at linear_recurrence_eq_lem_486
    refine linear_recurrence_eq_lem_486 (funext fun i => ?_)
    have : w i * θ (a + polynomialRingsDef_1072 i) = 0 := congrFun z ⟨(), i⟩
    simp only [Pi.smul_apply, this, map_zero, smul_zero, Pi.zero_apply]
  have x1 := (hS _ (nz _ x0)).2 ⟨convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem ((m : ℚ)⁻¹ • a)), trivial, fun _ =>
    ⟨d⁻¹, by rw [k, inv_smul_smul₀ d0]⟩⟩
  obtain ⟨i', h1, h2, h3⟩ := hC (fun i : Σ _ : Unit, MatrixLinearNs1568 n m => w i.2 * θ (a + polynomialRingsDef_1072 i.2))
    ((witt_subspace_eq_lem_2366 _).2 x1) x0 ⟨(), i⟩
  refine ⟨polynomialRingsDef_1072 i'.2, h1, (map_ne_zero e).2 (right_ne_zero_of_mul h2), ?_⟩
  simp only [map_mul, norm_mul, abelianHeightsDef_260, one_mul] at h3
  obtain ⟨v, v1, v2⟩ := norm_exists_lem_122 ι e ((l.1 ⬝ᵥ l.2 : ℤ) - IsMatrixSumEqPred2 (IsComplexAnalyticIffPred8 l) (a + polynomialRingsDef_1072 i))
  have : θ (a + (polynomialRingsDef_1072 i + IsComplexAnalyticIffPred8 l)) = v * θ (a + polynomialRingsDef_1072 i) := ι.injective (mul_left_cancel₀ c0 (by
    rw [← hθ, ← add_assoc, complex_analytic_lt_lem_44, complex_analytic_lt_lem_48, complex_analytic_eq_lem_16 h, hθ, map_mul, v1, ← complex_analytic_lt_lem_48, complex_analytic_exists_lem_10]
    push_cast
    ring))
  simpa only [this, map_mul, norm_mul, v2, one_mul] using h3

end PolynomialRingsNs410
