import Proofs.CoreArithmetic.CoreArithmeticNs1376CoreArithmetic422

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticNs1376
open Matrix Complex MatrixLinearNs2372.PolynomialRingsNs244
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open MatrixLinearNs2372.ComplexAnalyticNs108 MatrixLinearNs2372.CoreArithmeticInjNs

theorem linear_recurrence_dvd_of_matrix_prime_lem {κ : Type} [Fintype κ] [DecidableEq κ] {l : ℕ} (lp : l.Prime) (hc : Fintype.card κ ≤ l)
    {H : Matrix κ κ (ZMod l)} (hH : IsUnit H) : ∃ m : ℕ, ¬ l ∣ m ∧ H ^ (m * l) = 1 := by
  have := Fact.mk lp
  rcases isEmpty_or_nonempty κ with _ | _
  · exact ⟨1, lp.not_dvd_one, Subsingleton.elim _ _⟩
  obtain ⟨H, rfl⟩ := hH
  obtain ⟨r, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos H).ne' l lp.ne_one
  have e1 : ((H : Matrix κ κ (ZMod l)) ^ m - 1) ^ l ^ r = 0 := by
    rw [sub_pow_char_pow_of_commute _ _ (Commute.one_right _), one_pow, ← pow_mul, mul_comm, ← e,
      ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, sub_self]
  have e2 := Matrix.aeval_self_charpoly ((H : Matrix κ κ (ZMod l)) ^ m - 1)
  rw [sub_eq_zero.1 (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent ⟨_, e1⟩).eq_zero, map_pow,
    Polynomial.aeval_X] at e2
  have matrix_linear_eq_lem_9940 := pow_eq_zero_of_le hc e2
  rw [sub_pow_char_of_commute _ (Commute.one_right _), one_pow, ← pow_mul, sub_eq_zero] at matrix_linear_eq_lem_9940
  exact ⟨m, hm, matrix_linear_eq_lem_9940⟩

def PolynomialRingsNs2078 (K : ℕ) (h : AbelianHeightsNs14 g ℤ) : Prop := TensorLiouvilleNs68 K (hᵀ * J (Fin g) ℤ * h) (J (Fin g) ℤ)
def CoreArithmeticNs782 (K : ℕ) (v : PlacedSiteTensor g ℤ) (h : AbelianHeightsNs14 g ℤ) : Prop :=
  ∀ A B, TensorLiouvilleNs68 K (h * A) (B * h) → TensorLiouvilleNs68 K (h * matrix_linear_exists_lem_20 v A) (matrix_linear_exists_lem_20 v B * h)

theorem linear_recurrence_exists_lem_16 {K : ℕ} {h : AbelianHeightsNs14 g ℤ} (s : PolynomialRingsNs2078 K h) : ∃ h', matrix_linear_exists_lem_470 K h' * matrix_linear_exists_lem_470 K h = 1 ∧ matrix_linear_exists_lem_470 K h * matrix_linear_exists_lem_470 K h' = 1 := by
  have : matrix_linear_exists_lem_470 K (-(J (Fin g) ℤ * hᵀ * J (Fin g) ℤ)) * matrix_linear_exists_lem_470 K h = 1 := by
    rw [← map_mul, neg_mul, mul_assoc, mul_assoc, map_neg, map_mul, ← mul_assoc hᵀ, PolynomialRingsNs244.matrix_eq_lem_1104.1 s, ← map_mul,
      J_squared, map_neg, neg_neg, map_one]
  exact ⟨_, this, mul_eq_one_comm.1 this⟩
theorem abs_eq_lem_894 {K : ℕ} {h : AbelianHeightsNs14 g ℤ} (s : PolynomialRingsNs2078 K h) (n : ℕ) : PolynomialRingsNs2078 K (h ^ n) := by
  induction n with
  | zero => simpa [PolynomialRingsNs2078] using polynomial_rings_eq_lem_5264 K _
  | succ n ih =>
    have := polynomial_rings_dvd_lem_58 (matrix_linear_prop_of_matrix_lem_262 (matrix_linear_prop_of_matrix_lem_262 (polynomial_rings_eq_lem_5264 K hᵀ) ih) (polynomial_rings_eq_lem_5264 K h)) s
    rw [PolynomialRingsNs2078, pow_succ, transpose_mul]
    simpa only [mul_assoc] using this
theorem linear_recurrence_eq_lem_282 {K : ℕ} {v : PlacedSiteTensor g ℤ} {h h' : AbelianHeightsNs14 g ℤ} (c : TensorLiouvilleNs68 K h h') (m : CoreArithmeticNs782 K v h) : CoreArithmeticNs782 K v h' := by
  simp only [CoreArithmeticNs782, PolynomialRingsNs244.matrix_eq_lem_1104, map_mul] at *
  rwa [← c]
theorem linear_recurrence_eq_lem_892 {K : ℕ} {v : PlacedSiteTensor g ℤ} {h : AbelianHeightsNs14 g ℤ} (s : PolynomialRingsNs2078 K h) (m : CoreArithmeticNs782 K v h) (n : ℕ) : CoreArithmeticNs782 K v (h ^ n) := by
  obtain ⟨h', core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := linear_recurrence_exists_lem_16 s
  induction n with
  | zero => intro A B c; simp only [pow_zero, one_mul, mul_one] at *; exact matrix_lt_lem_136 v c
  | succ n ih =>
    intro A B c
    have a := m A (h * A * h')
    have b := ih (h * A * h') B
    simp only [PolynomialRingsNs244.matrix_eq_lem_1104, map_mul, pow_succ] at a b c ⊢
    rw [mul_assoc, a (by rw [mul_assoc _ (matrix_linear_exists_lem_470 K h'), core_arithmetic_le_lem_4728, mul_one]), ← mul_assoc, b, mul_assoc]
    rw [← mul_assoc, ← mul_assoc, c, mul_assoc, mul_assoc, core_arithmetic_le_lem_2850, mul_one]
theorem abelian_heights_eq_lem_1074 (v : PlacedSiteTensor g ℤ) (A B : AbelianHeightsNs14 g ℤ) (e : ℤ) : matrix_linear_exists_lem_20 v (A + e • B) = matrix_linear_exists_lem_20 v A + e • matrix_linear_exists_lem_20 v B := by
  ext i j
  simp only [matrix_linear_exists_lem_20, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem core_arithmetic_eq_lem_22550 (x A : AbelianHeightsNs14 g ℤ) : matrix_linear_exists_lem_20 (complexAnalyticDef_68 x) A = x * A - A * x := by
  have k : ∀ a b : AbelianHeightsNs14 g ℤ, matrix_linear_exists_lem_20 (kroneckerMap (· * ·) a bᵀ) A = a * A * b := fun a b => by
    ext i j
    simp only [matrix_linear_exists_lem_20, of_apply, kroneckerMap_apply, transpose_apply, mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have linear_recurrence_eq_lem_486 := k x 1
  have linear_recurrence_eq_lem_500 := k 1 x
  rw [transpose_one, mul_one] at linear_recurrence_eq_lem_486
  rw [one_mul] at linear_recurrence_eq_lem_500
  rw [← linear_recurrence_eq_lem_486, ← linear_recurrence_eq_lem_500]
  ext i j
  simp only [matrix_linear_exists_lem_20, complexAnalyticDef_68, of_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
theorem matrix_linear_prop_of_mvpoly_poly_lem_16 {l : ℕ} (convexMeasureDef_642 : 0 < l) {P Q X Y : AbelianHeightsNs14 g ℤ} (c : TensorLiouvilleNs68 (2 * l * l) P Q)
    (e : P - Q = (2 * l : ℤ) • X + (2 * l : ℤ) • (2 * l : ℤ) • Y) : CoreArithmeticNs1746 l X := fun i j => by
  have := c i j
  rw [e, ← smul_add, Matrix.smul_apply, smul_eq_mul] at this
  push_cast at this
  have := Int.dvd_of_mul_dvd_mul_left (by positivity) this
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this
  exact (dvd_add_left ⟨2 * Y i j, by ring⟩).1 this
theorem linear_recurrence_prop_lem_156 {l : ℕ} (convexMeasureDef_642 : 0 < l) {v : PlacedSiteTensor g ℤ} {N : AbelianHeightsNs14 g ℤ} (s : PolynomialRingsNs2078 (2 * l * l) (1 + (2 * l : ℤ) • N))
    (m : CoreArithmeticNs782 (2 * l * l) v (1 + (2 * l : ℤ) • N)) : ArtinGaloisNs2240 l v N := by
  refine ⟨matrix_linear_prop_of_mvpoly_poly_lem_16 convexMeasureDef_642 s (Y := Nᵀ * J (Fin g) ℤ * N) ?_, core_arithmetic_eq_lem_24756 fun A => ?_⟩
  · simp only [transpose_add, transpose_one, transpose_smul, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm, smul_add]
    module
  · have := m A (A + (2 * l : ℤ) • (N * A - A * N)) fun i j => by
      rw [show (1 + (2 * l : ℤ) • N) * A - (A + (2 * l : ℤ) • (N * A - A * N)) * (1 + (2 * l : ℤ) • N) =
        (2 * l : ℤ) • (2 * l : ℤ) • -((N * A - A * N) * N) by
          simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_neg]
          module]
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact ⟨2 * (-((N * A - A * N) * N)) i j, by push_cast; ring⟩
    rw [matrix_linear_eq_lem_12602, matrix_linear_eq_lem_12602, core_arithmetic_eq_lem_22550, core_arithmetic_eq_lem_22550]
    refine matrix_linear_prop_of_mvpoly_poly_lem_16 convexMeasureDef_642 this (Y := -(matrix_linear_exists_lem_20 v (N * A - A * N) * N)) ?_
    rw [abelian_heights_eq_lem_1074]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_neg,
      smul_sub]
    module

theorem val_lt_lem_238 {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : ArtinGaloisNs1728 O σ) {b : ℂ} (a : IsAlgebraic ℚ b) (m : b ∈ O)
    (n : ℕ) : IsAlgebraic ℚ (σ^[n] b) ∧ O.valuation (σ^[n] b - b) < 1 := by
  induction n with
  | zero => exact ⟨a, by simp⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨ih.1.algHom σ.toRingHom.toRatAlgHom, ?_⟩
    have := O.valuation.map_add_lt (h _ ih.1 (by
      simpa using add_mem ((O.valuation_le_one_iff _).1 ih.2.le) m)) ih.2
    rwa [sub_add_sub_cancel] at this
theorem prime_val_abs_ne_zero_lem {σ : ℂ ≃+* ℂ} {μ r : ℂ} (h : σ μ = μ) (e : σ r = μ * r) (n : ℕ) : σ^[n] r = μ ^ n * r := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_mul, map_pow, h, e]; ring

theorem core_arithmetic_prop_of_prime_lem_8 {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : ArtinGaloisNs1728 O σ) {l : ℕ} (lp : l.Prime)
    (polynomial_rings_eq_lem_1228 : O.valuation (l : ℂ) = 1) {t U ω : ℂ} {i n D c : ℕ} {q : ℤ} (t0 : t ≠ 0) (ta : IsAlgebraic ℚ t)
    (MatrixLinearNs1944 : IsAlgebraic ℚ U) (hω : ω ^ l = 1) (hi : ω ^ i ≠ 1) (ht : σ t = ω ^ i * t) (hU : σ^[n] U = ω ^ q * U)
    (CoreArithmeticNs646 : 0 < D) (core_arithmetic_eq_lem_15176 : O.valuation U ^ D = O.valuation t ^ c) :
    ∃ b s : ℤ, ¬ (l : ℤ) ∣ s ∧ s * (i * n * c - D * q) = D * l * b := by
  have := Fact.mk lp
  obtain ⟨e, s, hs, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd CoreArithmeticNs646.ne' l lp.ne_one
  have combinatorics_graph_eq_lem_5482 : 0 < l ^ e := pow_pos lp.pos e
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq t combinatorics_graph_eq_lem_5482
  have abelianHeightsDef_526 : r ≠ 0 := by rintro rfl; exact t0 (zero_pow combinatorics_graph_eq_lem_5482.ne')
  obtain ⟨μ, hμ⟩ : ∃ μ, σ r = μ * r := ⟨σ r / r, (div_mul_cancel₀ _ abelianHeightsDef_526).symm⟩
  have m1 : μ ^ l ^ e = ω ^ i := mul_right_cancel₀ t0 (by rw [← ht, map_pow, hμ, mul_pow])
  have log_sum_prod_exists_lem : μ ^ l ^ (e + 1) = 1 := by rw [pow_succ, pow_mul, m1, ← pow_mul, mul_comm, pow_mul, hω, one_pow]
  have core_arithmetic_ne_zero_lem_264 : μ ≠ 0 := by rintro rfl; simp [lp.ne_zero] at log_sum_prod_exists_lem
  have abs_ne_zero_lem_124 : O.valuation ((l ^ (e + 1) : ℕ) : ℂ) = 1 := by rw [Nat.cast_pow, map_pow, polynomial_rings_eq_lem_1228, one_pow]
  have v1 : O.valuation (U ^ s / r ^ c) = 1 := by
    rw [map_div₀, div_eq_one_iff_eq (by simp [abelianHeightsDef_526]), ← pow_left_inj₀ zero_le' zero_le' combinatorics_graph_eq_lem_5482.ne', map_pow, map_pow,
      ← pow_mul, mul_comm, core_arithmetic_eq_lem_15176, map_pow, ← pow_mul, ← pow_mul, mul_comm]
  have core_arithmetic_le_lem_4728 := (val_lt_lem_238 h ((MatrixLinearNs1944.pow s).mul ((ta.of_pow combinatorics_graph_eq_lem_5482).pow c).inv)
    ((O.valuation_le_one_iff _).1 (div_eq_mul_inv (U ^ s) _ ▸ v1.le)) n).2
  have hm : σ^[n] (U ^ s * (r ^ c)⁻¹) = σ^[n] U ^ s * (σ^[n] r ^ c)⁻¹ := by
    clear hU core_arithmetic_le_lem_4728
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, map_mul, map_inv₀, map_pow]
  rw [hm, hU, prime_val_abs_ne_zero_lem (core_arithmetic_eq_of_val_lem_6 h abs_ne_zero_lem_124 log_sum_prod_exists_lem) hμ, show (ω ^ q * U) ^ s * ((μ ^ n * r) ^ c)⁻¹ - U ^ s * (r ^ c)⁻¹ =
    ((ω ^ q) ^ s / (μ ^ n) ^ c - 1) * (U ^ s / r ^ c) by rw [mul_pow, mul_pow]; field_simp, map_mul, v1,
    mul_one] at core_arithmetic_le_lem_4728
  have core_arithmetic_le_lem_2850 := core_arithmetic_ne_zero_lem_206 O.valuation abs_ne_zero_lem_124 (by
    rw [div_pow, pow_right_comm (μ ^ n), pow_right_comm μ, log_sum_prod_exists_lem, pow_right_comm (ω ^ q), ← zpow_natCast (ω ^ q),
      ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, pow_succ' l, pow_mul, hω]
    simp) core_arithmetic_le_lem_4728
  rw [div_eq_one_iff_eq (by simp [core_arithmetic_ne_zero_lem_264])] at core_arithmetic_le_lem_2850
  have pr : IsPrimitiveRoot μ (l ^ (e + 1)) := orderOf_eq_prime_pow (m1 ▸ hi) log_sum_prod_exists_lem ▸ IsPrimitiveRoot.orderOf μ
  obtain ⟨b, hb⟩ := (pr.zpow_eq_one_iff_dvd (i * n * c - (l ^ e * s : ℕ) * q)).1 (by
    rw [zpow_sub₀ core_arithmetic_ne_zero_lem_264, div_eq_one_iff_eq (zpow_ne_zero _ core_arithmetic_ne_zero_lem_264), Nat.cast_mul, mul_assoc ((l ^ e : ℕ) : ℤ),
      _root_.zpow_mul _ ((l ^ e : ℕ) : ℤ), zpow_natCast, m1, mul_assoc, mul_comm, _root_.zpow_mul, _root_.zpow_mul, zpow_natCast,
      zpow_natCast, zpow_natCast, ← core_arithmetic_le_lem_2850]
    simp only [← zpow_natCast, ← _root_.zpow_mul]
    congr 1; ring)
  exact ⟨b, s, fun d => hs (Int.natCast_dvd_natCast.1 d), by rw [hb]; push_cast; ring⟩

end MatrixLinearNs2372.CoreArithmeticNs1376
