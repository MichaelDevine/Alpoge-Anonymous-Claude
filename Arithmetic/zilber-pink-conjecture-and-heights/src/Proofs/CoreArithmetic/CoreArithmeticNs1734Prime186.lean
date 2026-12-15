import Proofs.ArtinGalois.CoreArithmeticNs1734MatrixLinearNs956

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix PolynomialRingsNs280
open PolynomialRingsNs1684 (ConvexMeasureSitesNs Eqv matrixMatrixDef_106 CoreArithmeticNs3878)
variable {p n : ℕ}
abbrev primeDef_186 (p : ℕ) := {q : Nat.Primes // q.1 ≠ p}
def coeff_sum_mem_lem_80 (p : ℕ) : ℚ →+* PolynomialRingsNs402 p := Pi.ringHom fun _ => Rat.castHom _
theorem matrix_eq_lem_796 (α : CoreArithmeticNs1920 n ℚ) : matrix_linear_prop_lem_860 p α = (coeff_sum_mem_lem_80 p).mapMatrix α := rfl
theorem matrix_eq_lem_1392 (α β : CoreArithmeticNs1920 n ℚ) : matrix_linear_prop_lem_860 p (α * β) = matrix_linear_prop_lem_860 p α * matrix_linear_prop_lem_860 p β := map_mul (coeff_sum_mem_lem_80 p).mapMatrix α β
theorem convex_measure_eq_lem_3208 : matrix_linear_prop_lem_860 p (1 : CoreArithmeticNs1920 n ℚ) = 1 := map_one (coeff_sum_mem_lem_80 p).mapMatrix
theorem matrix_eq_lem_2774 (α : CoreArithmeticNs1920 n ℚ) (k : ℕ) : matrix_linear_prop_lem_860 p (α ^ k) = matrix_linear_prop_lem_860 p α ^ k := map_pow (coeff_sum_mem_lem_80 p).mapMatrix α k
theorem matrix_eq_lem_1244 (α β : CoreArithmeticNs1920 n ℚ) : matrix_linear_prop_lem_860 p (α - β) = matrix_linear_prop_lem_860 p α - matrix_linear_prop_lem_860 p β := map_sub (coeff_sum_mem_lem_80 p).mapMatrix α β
theorem core_arithmetic_eq_lem_22026 (α : CoreArithmeticNs1920 n ℚ) (x : IsPolynomialRingsEqPred490 n ℚ) : matrix_linear_prop_lem_860 p α *ᵥ coreArithmeticDef_2748 p x = coreArithmeticDef_2748 p (α *ᵥ x) :=
  funext fun i => (RingHom.map_mulVec (coeff_sum_mem_lem_80 p) α x i).symm
theorem matrix_eq_lem_888 (p : ℕ) : Nonempty (primeDef_186 p) := by
  obtain ⟨q, h, hq⟩ := Nat.exists_infinite_primes (p + 1)
  exact ⟨⟨⟨q, hq⟩, fun e => by simp only at e; omega⟩⟩
theorem inj_eq_lem_568 : Function.Injective (coeff_sum_mem_lem_80 p) := fun _ _ h => (matrix_eq_lem_888 p).elim fun q => Rat.cast_injective (congrFun h q)
theorem core_arithmetic_eq_lem_23236 : Function.Injective (matrix_linear_prop_lem_860 p : CoreArithmeticNs1920 n ℚ → _) := Matrix.map_injective inj_eq_lem_568
theorem inj_eq_lem_356 : Function.Injective (coreArithmeticDef_2748 p : IsPolynomialRingsEqPred490 n ℚ → _) := fun _ _ h => funext fun i => inj_eq_lem_568 (congrFun h i)
theorem matrix_eq_lem_1324 (A B : CoreArithmeticNs1920 n ℤ) : matrixMatrixDef_106 (A * B) = matrixMatrixDef_106 A * matrixMatrixDef_106 B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem matrix_eq_lem_1064 (A : CoreArithmeticNs1920 n ℤ) (k : ℕ) : matrixMatrixDef_106 (A ^ k) = matrixMatrixDef_106 A ^ k := map_pow (Int.castRingHom ℚ).mapMatrix A k
def CoreArithmeticNs816 (q : primeDef_186 p) (r : ℝ) (a : CoreArithmeticNs1920 n (PolynomialRingsNs402 p)) : Prop := ∀ i j, ‖a i j q‖ ≤ r
variable {q : primeDef_186 p} {r s : ℝ} {a b a' b' : CoreArithmeticNs1920 n (PolynomialRingsNs402 p)} {M : ℕ}
theorem CoreArithmeticNs816.mul (h : CoreArithmeticNs816 q r a) (h' : CoreArithmeticNs816 q s b) (hr : 0 ≤ r) (hs : 0 ≤ s) : CoreArithmeticNs816 q (r * s) (a * b) := fun i j => by
  rw [Matrix.mul_apply, Finset.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr hs) fun k _ =>
    (norm_mul _ _).trans_le (mul_le_mul (h i k) (h' k j) (norm_nonneg _) hr)
theorem CoreArithmeticNs816.add (h : CoreArithmeticNs816 q r a) (h' : CoreArithmeticNs816 q r b) : CoreArithmeticNs816 q r (a + b) := fun i j =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i j) (h' i j))
theorem CoreArithmeticNs816.mvpoly_poly_eq_lem_14 (h : CoreArithmeticNs816 q r a) : CoreArithmeticNs816 q r (-a) := fun i j => (norm_neg _).trans_le (h i j)
theorem CoreArithmeticNs816.mono (h : CoreArithmeticNs816 q r a) (e : r ≤ s) : CoreArithmeticNs816 q s a := fun i j => (h i j).trans e
theorem CoreArithmeticNs816.symm (h : CoreArithmeticNs816 q r (a - b)) : CoreArithmeticNs816 q r (b - a) := neg_sub a b ▸ h.mvpoly_poly_eq_lem_14
theorem CoreArithmeticNs816.trans (h : CoreArithmeticNs816 q r (a - b)) (h' : CoreArithmeticNs816 q r (b - b')) : CoreArithmeticNs816 q r (a - b') := sub_add_sub_cancel a b b' ▸ h.add h'
theorem core_arithmetic_eq_lem_18032 (A : CoreArithmeticNs1920 n ℤ) : CoreArithmeticNs816 q 1 (matrix_linear_prop_lem_860 p (matrixMatrixDef_106 A)) := fun i j =>
  (congrArg norm (Rat.cast_intCast (A i j))).trans_le (IsUltrametricDist.norm_intCast_le_one _ _)
theorem matrix_linear_mem_lem_1998 : CoreArithmeticNs816 q 1 (1 : CoreArithmeticNs1920 n (PolynomialRingsNs402 p)) := by
  have := core_arithmetic_eq_lem_18032 (q := q) (1 : CoreArithmeticNs1920 n ℤ)
  rwa [matrixMatrixDef_106, Matrix.map_one _ Int.cast_zero Int.cast_one, convex_measure_eq_lem_3208] at this
theorem CoreArithmeticNs816.polynomial_rings_eq_of_matrix_lem_20 (h : CoreArithmeticNs816 q 1 a) (h' : CoreArithmeticNs816 q 1 b) : CoreArithmeticNs816 q 1 (a * b) := one_mul (1 : ℝ) ▸ h.mul h' one_pos.le one_pos.le
theorem CoreArithmeticNs816.pow (h : CoreArithmeticNs816 q 1 a) (k : ℕ) : CoreArithmeticNs816 q 1 (a ^ k) := by
  induction k with
  | zero => exact pow_zero a ▸ matrix_linear_mem_lem_1998
  | succ k ih => exact pow_succ a k ▸ ih.polynomial_rings_eq_of_matrix_lem_20 h
theorem CoreArithmeticNs816.matrix_det_eq_zero_lem_2 (h : CoreArithmeticNs816 q r (a - a')) (h' : CoreArithmeticNs816 q r (b - b')) (hr : 0 ≤ r) (ha : CoreArithmeticNs816 q 1 a) (hb : CoreArithmeticNs816 q 1 b') :
    CoreArithmeticNs816 q r (a * b - a' * b') := by
  rw [show a * b - a' * b' = a * (b - b') + (a - a') * b' by noncomm_ring]
  exact (one_mul r ▸ ha.mul h' one_pos.le hr).add (mul_one r ▸ h.mul hb hr one_pos.le)
theorem core_arithmetic_le_lem_1774 (hr : 0 ≤ r) : CoreArithmeticNs816 q r (a - a) := fun i j => by simpa using hr
theorem CoreArithmeticNs816.computable_eq_lem (h : CoreArithmeticNs816 q r (a - a')) (hr : 0 ≤ r) (ha : CoreArithmeticNs816 q 1 a) (ha' : CoreArithmeticNs816 q 1 a') (k : ℕ) : CoreArithmeticNs816 q r (a ^ k - a' ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact core_arithmetic_le_lem_1774 hr
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.matrix_det_eq_zero_lem_2 h hr (ha.pow k) ha'
theorem norm_le_lem_270 : IsNormLePred52 M a b ↔ ∀ q : primeDef_186 p, CoreArithmeticNs816 q ‖(M : ℚ_[q.1.1])‖ (a - b) := ⟨fun h q i j => h i j q, fun h i j q => h q i j⟩
theorem norm_le_lem_1184 (q : primeDef_186 p) (M : ℕ) : ‖(M : ℚ_[q.1.1])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ M
theorem ideal_dvd_lem_2 (q : primeDef_186 p) {M' : ℕ} (h : M ∣ M') : ‖(M' : ℚ_[q.1.1])‖ ≤ ‖(M : ℚ_[q.1.1])‖ := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_le_lem_1184 q k)
theorem CoreArithmeticNs816.core_arithmetic_eq_lem_12460 (h : CoreArithmeticNs816 q r (a - b)) (hr : r ≤ 1) (hb : CoreArithmeticNs816 q 1 b) : CoreArithmeticNs816 q 1 a := sub_add_cancel a b ▸ (h.mono hr).add hb
theorem MatrixLinearNs2860.int {u : ℕ → CoreArithmeticNs1920 n ℤ} (h : MatrixLinearNs2860 u a) : CoreArithmeticNs816 q 1 a :=
  (norm_le_lem_270.1 (h 1 one_pos (Nat.coprime_one_left p)) q).symm.core_arithmetic_eq_lem_12460 (norm_le_lem_1184 q 1) (core_arithmetic_eq_lem_18032 _)
theorem norm_lt_lem_68 {x : ℚ} (h : ‖(x : ℚ_[q.1.1])‖ ≤ 1) : ¬ q.1.1 ∣ x.den := fun e => by
  have h1 : ‖((x.num : ℤ) : ℚ_[q.1.1])‖ < 1 := by
    rw [← Rat.cast_intCast, ← Rat.mul_den_eq_num, Rat.cast_mul, norm_mul, Rat.cast_natCast]
    refine (mul_le_of_le_one_left (norm_nonneg _) h).trans_lt ?_
    exact_mod_cast (Padic.norm_intCast_lt_one_iff (k := (x.den : ℤ))).2 (Int.natCast_dvd_natCast.2 e)
  exact q.1.2.one_lt.ne' (Nat.eq_one_of_dvd_coprimes x.reduced
    (Int.natCast_dvd.1 (Padic.norm_intCast_lt_one_iff.1 h1)) e)
theorem core_arithmetic_ne_zero_lem_692 (S : Set (primeDef_186 p)) (hM : 0 < M) {α : CoreArithmeticNs1920 n ℚ} (h : ∀ q ∈ S, CoreArithmeticNs816 q ‖(M : ℚ_[q.1.1])‖ (matrix_linear_prop_lem_860 p α)) :
    ∃ (d : ℕ) (A : CoreArithmeticNs1920 n ℤ), 0 < d ∧ (∀ q ∈ S, ¬ q.1.1 ∣ d) ∧ (d : ℚ) • α = (M : ℚ) • matrixMatrixDef_106 A := by
  have h0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have h1 : ∀ i : Fin n × Fin n, ∃ k, ∏ j : Fin n × Fin n, (α j.1 j.2 / M).den = (α i.1 i.2 / M).den * k := fun i =>
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose k hk using h1
  refine ⟨_, .of fun i j => (α i j / M).num * k (i, j), Finset.prod_pos fun (j : Fin n × Fin n) (_ : j ∈ Finset.univ) => (α j.1 j.2 / M).den_pos, fun q hq e => ?_,
    Matrix.ext fun i j => ?_⟩
  · obtain ⟨j, -, e⟩ := (Prime.dvd_finset_prod_iff q.1.2.prime _).1 e
    refine norm_lt_lem_68 ?_ e
    rw [Rat.cast_div, norm_div, Rat.cast_natCast]
    exact div_le_one_of_le₀ (h q hq j.1 j.2) (norm_nonneg _)
  · rw [hk (i, j)]
    simp only [matrixMatrixDef_106, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, of_apply, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
      ← Rat.mul_den_eq_num]
    field_simp
theorem polynomial_rings_prop_of_abs_lem_30 {α β : CoreArithmeticNs1920 n ℚ} (hM : 0 < M) (h : IsNormLePred52 M (matrix_linear_prop_lem_860 p α) (matrix_linear_prop_lem_860 p β)) : Eqv p M α β := by
  obtain ⟨d, A, h0, h1, h2⟩ := core_arithmetic_ne_zero_lem_692 Set.univ hM (α := α - β) fun q _ => matrix_eq_lem_1244 α β ▸ norm_le_lem_270.1 h q
  refine ⟨d.primeFactorsList.length, A, ?_⟩
  rw [← Nat.cast_pow, ← Nat.eq_prime_pow_of_unique_prime_dvd h0.ne' fun {l} hl e => by_contra fun e' =>
    h1 ⟨⟨l, hl⟩, e'⟩ trivial e, h2]
theorem polynomial_rings_exists_of_coeff_lem_6 (hp : p.Prime) (q : primeDef_186 p) : ‖(p : ℚ_[q.1.1])‖ = 1 := (norm_le_lem_1184 q p).antisymm (not_lt.1 fun h => q.2
  ((Nat.prime_dvd_prime_iff_eq q.1.2 hp).1 (Int.natCast_dvd_natCast.1 (Padic.norm_intCast_lt_one_iff.1 (by exact_mod_cast h)))))
theorem core_arithmetic_eq_of_prime_lem_62 (hp : p.Prime) {α β : CoreArithmeticNs1920 n ℚ} (h : Eqv p M α β) : IsNormLePred52 M (matrix_linear_prop_lem_860 p α) (matrix_linear_prop_lem_860 p β) := fun i j q => by
  obtain ⟨k, A, e⟩ := h
  have := congrArg (fun x : ℚ => ‖(x : ℚ_[q.1.1])‖) (congrFun (congrFun e i) j)
  simp only [matrixMatrixDef_106, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, norm_mul, norm_pow, polynomial_rings_exists_of_coeff_lem_6 hp q,
    one_pow, one_mul, Rat.cast_intCast] at this
  rw [← matrix_eq_lem_1244]
  exact this.trans_le (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _))
theorem combinatorics_graph_eq_of_coprime_lem_2 {A B : CoreArithmeticNs1920 n ℤ} (hM : 0 < M) (hc : M.Coprime p) (h : IsNormLePred52 M (matrix_linear_prop_lem_860 p (matrixMatrixDef_106 A)) (matrix_linear_prop_lem_860 p (matrixMatrixDef_106 B))) : MatrixLinearNs774 M A B := fun i j => by
  obtain ⟨k, Z, e⟩ := polynomial_rings_prop_of_abs_lem_30 hM h
  have := congrFun (congrFun e i) j
  simp only [matrixMatrixDef_106, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.sub_apply] at this
  refine (Nat.isCoprime_iff_coprime.2 (hc.pow_right k)).dvd_of_dvd_mul_left ⟨Z i j, ?_⟩
  rw [Matrix.sub_apply]
  exact_mod_cast this
theorem matrix_eq_of_prime_lem_26 (hp : p.Prime) (h3 : 3 < p) (h : ∀ M, ConvexMeasureSitesNs p M → IsNormLePred52 M a b) : a = b := by
  refine sub_eq_zero.1 (Matrix.ext fun i j => funext fun q => norm_le_zero_iff.1 ?_)
  refine ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := q.1.1))) fun k => ?_
  refine (h (3 * q.1.1 ^ k) ⟨Nat.mul_pos three_pos (pow_pos q.1.2.pos k), dvd_mul_right _ _,
    Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three hp).2 h3.ne) (((Nat.coprime_primes q.1.2 hp).2 q.2).pow_left k)⟩
    i j q).trans ((ideal_dvd_lem_2 q (dvd_mul_left _ 3)).trans_eq ?_)
  rw [Nat.cast_pow, norm_pow]

end PureShimura.CoreArithmeticNs1734
