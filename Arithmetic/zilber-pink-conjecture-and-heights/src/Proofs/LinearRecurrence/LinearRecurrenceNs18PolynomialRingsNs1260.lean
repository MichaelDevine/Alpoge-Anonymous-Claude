import Proofs.CoreArithmetic.LinearRecurrenceNs18CoreArithmeticNs96
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.LinearRecurrenceNs18
open Matrix Finset Polynomial

def PolynomialRingsNs1260 (f : ℕ → ℕ) : Prop := ∃ c, ∀ Y, 2 ≤ Y → f Y ≤ Y ^ c
theorem PolynomialRingsNs1260.const (n : ℕ) : PolynomialRingsNs1260 fun _ => n := ⟨n, fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)⟩
theorem PolynomialRingsNs1260.polynomial_rings_eq_lem_6 : PolynomialRingsNs1260 fun Y => Y := ⟨1, fun _ _ => (pow_one _).ge⟩
theorem PolynomialRingsNs1260.mul {f g : ℕ → ℕ} : PolynomialRingsNs1260 f → PolynomialRingsNs1260 g → PolynomialRingsNs1260 fun Y => f Y * g Y := fun ⟨a, ha⟩ ⟨b, hb⟩ =>
  ⟨a + b, fun Y h => pow_add Y a b ▸ Nat.mul_le_mul (ha Y h) (hb Y h)⟩
theorem PolynomialRingsNs1260.add {f g : ℕ → ℕ} : PolynomialRingsNs1260 f → PolynomialRingsNs1260 g → PolynomialRingsNs1260 fun Y => f Y + g Y := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b + 1, fun Y h => by
  have := (ha Y h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have := (hb Y h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  have := Nat.mul_le_mul_left (Y ^ (a + b)) h
  simp only [pow_succ]
  omega⟩
theorem PolynomialRingsNs1260.pow {f : ℕ → ℕ} (n : ℕ) : PolynomialRingsNs1260 f → PolynomialRingsNs1260 fun Y => f Y ^ n := fun ⟨a, ha⟩ => ⟨a * n, fun Y h => pow_mul Y a n ▸ Nat.pow_le_pow_left (ha Y h) n⟩

theorem prod_mem_of_submodule_lem_12 {a b c d e : ℕ} (h : a + b + (c + d) ≤ e) : a ≤ e ∧ b ≤ e ∧ c ≤ e ∧ d ≤ e := by omega
def PolynomialRingsNs988 {g d : ℕ} (V : ℕ) (C : Matrix (Fin d) (Fin d) ℚ) (σ : Matrix (Fin g ⊕ Fin g) (Fin d) ℚ) (σ' : Matrix (Fin d) (Fin g ⊕ Fin g) ℚ) :
    Set (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) := {A | ∃ (N : ℕ) (l : Fin d), N ≤ V * V ∧ A.map (algebraMap ℤ ℚ) = (N : ℚ) • (σ * CoreArithmeticNs16 C l * σ')}
theorem ideal_prime_exists_lem_20 {g d T V : ℕ} [NeZero d] {C : Matrix (Fin d) (Fin d) ℚ} {G u : Matrix (Fin d) (Fin d) ℝ} {σ : Matrix (Fin g ⊕ Fin g) (Fin d) ℚ}
    {σ' : Matrix (Fin d) (Fin g ⊕ Fin g) ℚ} (discrDef_14 : AbelianHeightsNs490 1 C) (ideal_norm_ideal_iff_lem : CombinatoricsGraphNs194 (R C)) (hG : MatrixLinearNs1610 G) (b : MatrixLinearNs1012 G (R C) (-R C)) (t : -(R C * R C).trace ≤ T)
    (T1 : 1 ≤ T) (MatrixLinearNs1474 : 2 ≤ V) (IsMvpolyPolyDerivEqPred2 : d ≤ V) (IsPolynomialRingsEqPred1002 : T ^ d ≤ V) (hp : Commute u (R C) ∧ u * u = -1) (y : CoreArithmeticNs1946 V (-J (Fin g) ℚ) 1 σ σ')
    (log_sum_prod_exists_lem : MatrixLinearNs1610 (-(J (Fin g) ℝ * (R σ * u * R σ')))) (abelian_heights_eq_lem_2914 : ∀ k, MatrixLinearNs1012 (J (Fin g) ℚ) (σ * CoreArithmeticNs16 C k * σ') (-(σ * CoreArithmeticNs16 C k * σ'))) :
    (R σ * u * R σ' * (R σ * u * R σ') = -1 ∧ MatrixLinearNs1610 (-(J (Fin g) ℝ * (R σ * u * R σ')))) ∧
      R σ * u * R σ' ∈ Submodule.span ℝ ((·.map (Int.cast : ℤ → ℝ)) '' PolynomialRingsNs988 V C σ σ') ∧ ∀ A ∈ PolynomialRingsNs988 V C σ σ',
        -(J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ * A).trace ≤ V ^ 8 ∧ Aᵀ * J (Fin g) ℤ + J (Fin g) ℤ * A = 0 ∧ ∀ A' ∈ PolynomialRingsNs988 V C σ σ', A * A' = A' * A := by
  obtain ⟨-, w, hw⟩ := ideal_norm_ideal_iff_lem.matrix_linear_mem_lem_8 hG b hp.1 hp.2
  have s := hp.2
  have mm : ∀ A B : Matrix (Fin d) (Fin d) ℚ, σ * A * σ' * (σ * B * σ') = σ * (A * B) * σ' := fun A B => by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc σ' σ, y.coreArithmeticDef_1940, Matrix.one_mul]
  refine ⟨⟨by simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (R σ') (R σ), ArtinGaloisNs1956 y.coreArithmeticDef_1940, Matrix.one_mul, ← Matrix.mul_assoc u, s]
              simp [ArtinGaloisNs1956 y.matrix_linear_eventually_of_submodule_lem_4], log_sum_prod_exists_lem⟩, ?_, ?_⟩
  · rw [hw, Matrix.mul_sum, Matrix.sum_mul]
    refine sum_mem fun l _ => ?_
    obtain ⟨N, n0, n1, polynomial_rings_not_lem_24⟩ := ((y.IsHasSumEqPred.mul (matrix_le_lem_30 discrDef_14 l)).mul y.matrix_exists_lem_224).matrix_eq_lem_1402
    obtain ⟨A, hA⟩ := polynomial_rings_not_lem_24.int
    have : R σ * w l • CoreArithmeticNs16 (R C) l * R σ' = (w l / N) • A.map (Int.cast : ℤ → ℝ) := by
      rw [show A.map (Int.cast : ℤ → ℝ) = R (A.map (algebraMap ℤ ℚ)) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, hA]
      simp [matrix_lt_lem_106, smul_smul, n0.ne']
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, ⟨N, l, by rwa [mul_one] at n1, hA⟩, rfl⟩)
  rintro A ⟨N, l, n1, hA⟩
  have inj := Matrix.map_injective (m := Fin g ⊕ Fin g) (n := Fin g ⊕ Fin g) (algebraMap ℤ ℚ).injective_int
  have derivMvpolyPolyDef_2 : Aᵀ * J (Fin g) ℤ = J (Fin g) ℤ * -A := inj (by
    simpa only [Matrix.map_mul, map_J, transpose_map, Matrix.map_neg _ (map_neg (algebraMap ℤ ℚ)), hA, smul_neg, MatrixLinearNs1012] using (abelian_heights_eq_lem_2914 l).smul (N : ℚ))
  refine ⟨?_, by rw [derivMvpolyPolyDef_2, mul_neg, neg_add_cancel], ?_⟩
  · have z := abs_le_lem_2452 hG b (by exact_mod_cast (by omega : 1 ≤ T)) t l
    have z' := (neg_le_abs _).trans (hG.matrix_sum_eq_zero_lem (z.mul z (by positivity)))
    have e : (((A * A).trace : ℤ) : ℚ) = N * N * (CoreArithmeticNs16 C l * CoreArithmeticNs16 C l).trace := by
      rw [show (((A * A).trace : ℤ) : ℚ) = ((A * A).map (algebraMap ℤ ℚ)).trace by simp [trace], Matrix.map_mul, hA, smul_mul_smul_comm, mm,
        trace_smul, trace_mul_cycle, y.coreArithmeticDef_1940, one_mul]; rfl
    rw [← matrix_lt_lem_106, ← artin_galois_mem_lem_16, linear_recurrence_eq_lem_42, Fintype.card_fin] at z'
    rw [mul_assoc _ Aᵀ, derivMvpolyPolyDef_2, ← mul_assoc, J_squared, neg_mul_neg, one_mul]
    have l1 : N * N * (d * (1 + T ^ d * T ^ d)) ≤ V ^ 8 := by
      calc _ ≤ V * V * (V * V) * (V * (V * V + V * V)) := by gcongr <;> first | omega | nlinarith
        _ = 2 * V ^ 7 := by ring
        _ ≤ _ := by rw [pow_succ' V 7]; gcongr
    have sqrtNormIntegralDef : -(CoreArithmeticNs16 C l * CoreArithmeticNs16 C l).trace ≤ (d * (1 + T ^ d * T ^ d) : ℕ) := by exact_mod_cast z'
    have core_arithmetic_le_lem_1308 : (-((A * A).trace : ℤ) : ℚ) ≤ (V ^ 8 : ℕ) := by
      rw [e, ← mul_neg]; exact (mul_le_mul_of_nonneg_left sqrtNormIntegralDef (by positivity)).trans (by exact_mod_cast l1)
    exact_mod_cast core_arithmetic_le_lem_1308
  · rintro A' ⟨N', l', -, hA'⟩
    exact inj (by simp only [Matrix.map_mul, hA, hA', smul_mul_smul_comm, mm, mul_comm (N : ℚ), (matrix_eq_lem_1426 (matrix_eq_lem_1426 (Commute.refl C) l).symm l').eq])

theorem matrix_det_irred_exists_lem_2 (IsMatrixSumEqPred2 : ∀ m, ∃ c, IsAbsExistsPred162 m c) (m d : ℕ) : ∃ c₀, ∀ c ≥ c₀, ∀ (ψ a : Matrix (Fin m) (Fin m) ℚ) (X : ℕ) (u : Fin 2 → Matrix (Fin m) (Fin m) ℝ),
    matrix_linear_le_lem_12 a = d → ψᵀ = -ψ → ψ.det ≠ 0 → MatrixLinearNs1012 ψ a (-a) → Irreducible (minpoly ℚ a) → AbelianHeightsNs490 X ψ → AbelianHeightsNs490 X ψ⁻¹ → AbelianHeightsNs490 1 a → -(a * a).trace ≤ X →
    (∀ i, u i ∈ Algebra.adjoin ℝ {R a} ∧ u i ^ 2 = -1) → (∃ Q, MatrixLinearNs1610 Q ∧ MatrixLinearNs1012 Q (R a) (-R a)) →
    ∃ g ≤ m, ∃ (U : Fin 2 → Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) (Z : Fin 2 → Set (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)),
      (∀ i, (U i * U i = -1 ∧ MatrixLinearNs1610 (-(J (Fin g) ℝ * U i))) ∧ U i ∈ Submodule.span ℝ ((·.map (Int.cast : ℤ → ℝ)) '' Z i) ∧ ∀ A ∈ Z i,
        -(J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ * A).trace ≤ (X + 2) ^ c ∧ Aᵀ * J (Fin g) ℤ + J (Fin g) ℤ * A = 0 ∧ ∀ A' ∈ Z i, A * A' = A' * A) ∧
      ∀ Q j (e : Fin 2 → Matrix (Fin m) (Fin m) ℚ) (B : ℕ), MatrixLinearNs1610 Q → j * R a = R a * j → MatrixLinearNs1012 (R ψ) j (-j) → (∀ i, CoreArithmeticNs90 ψ a Q j B (e i)) →
        (e 0).rank = (e 1).rank → (e 0).rank ≤ (e 1 * e 0).rank + matrix_linear_le_lem_12 a →
        ((u 0 = u 1 ∧ ∀ b ∈ Algebra.adjoin ℚ {a}, (R (b * (e 0 - e 1)) * j).trace = 0) ∨ (e 1 * e 0).rank < (e 0).rank ∧
          ∀ i v, R (e i) *ᵥ v = v → R (e (i + 1)) *ᵥ v = 0 → j *ᵥ v = u (i + 1) *ᵥ v) →
        CoreArithmeticNs96 ((X + B + 2) ^ c) ψ (e 0) (e 1) (-J (Fin g) ℚ) j (U 0) (U 1) := by
  obtain ⟨c₁, s1⟩ := IsMatrixSumEqPred2 d
  obtain ⟨c₂, s2⟩ := IsMatrixSumEqPred2 m
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℕ, t = fun Y => (m.factorial + 4 * m) * (Y * Y) := ⟨_, rfl⟩
  have pt : PolynomialRingsNs1260 t := ht ▸ (PolynomialRingsNs1260.const _).mul (PolynomialRingsNs1260.polynomial_rings_eq_lem_6.mul PolynomialRingsNs1260.polynomial_rings_eq_lem_6)
  obtain ⟨k, hk⟩ := (((((((pt.pow d).pow 7).pow (2 * d + 2)).add (.const 2)).pow (c₁ + 1)).pow (6 * d + 8)).add (pt.pow d)).add
    (((((((pt.pow 2).mul (.const 2)).pow m).add (.const 2)).pow (c₂ + (d + 2))).pow (6 * d + 8)).add pt)
  replace hk := fun Y h => prod_mem_of_submodule_lem_12 (hk Y h)
  refine ⟨k * 5 * 4, ?_⟩
  rintro c hc ψ a X u rfl hψ u0 polynomialRingsDef_692 ir h_eq_hyp_6418 h_step_hyp_3778 artin_galois_eq_lem_276 ta hu ⟨Q₀, q0, witt_subspace_eq_lem_336⟩
  have d0 : 0 < matrix_linear_le_lem_12 a := ir.natDegree_pos
  have : NeZero (matrix_linear_le_lem_12 a) := ⟨d0.ne'⟩
  have matrixLinearDef_510 : matrix_linear_le_lem_12 a ≤ m := (natDegree_le_of_dvd (minpoly_dvd_charpoly a) a.charpoly_monic.ne_zero).trans_eq (by simp)
  have linear_recurrence_eq_lem_96 := m.factorial_pos
  have tb : ∀ Y, X + 2 ≤ Y → m.factorial + 4 * m ≤ t Y ∧ Y * Y ≤ t Y ∧ m * (1 + X * X) ≤ t Y := fun Y h => ht ▸
    ⟨Nat.le_mul_of_pos_right _ (by nlinarith), Nat.le_mul_of_pos_left _ (by omega), Nat.mul_le_mul (by omega) (by nlinarith)⟩
  have polynomial_rings_prop_lem_664 := Nat.factorial_le matrixLinearDef_510
  obtain ⟨C, discrDef_14, IsNormNormLePred⟩ := comp ir artin_galois_eq_lem_276
  obtain ⟨Y₀, sumDef_200, -⟩ := mvpoly_poly_abs_eq_lem_20 ir (mul_one 1) (Commute.one_right a) (v := 1) (fun z => one_ne_zero (congrFun z ⟨0, by omega⟩)) (one_mulVec _)
  have tensorKronecker : R a * R (IsMatrixCoeffNatDegLtPred a 1) = R (IsMatrixCoeffNatDegLtPred a 1) * R C := by simpa using congrArg R (IsNormNormLePred 1)
  have ideal_norm_ideal_iff_lem : CombinatoricsGraphNs194 (R C) := fun l => by
    have e : ∀ l : Fin (matrix_linear_le_lem_12 a), R (IsMatrixCoeffNatDegLtPred a 1) *ᵥ Pi.single l 1 = R a ^ l.1 *ᵥ 1 := fun l => funext fun i => by
      rw [mulVec_single_one, ← combinatorics_graph_prop_lem_1304]; simp [R, IsMatrixCoeffNatDegLtPred, mulVec, dotProduct]
    rw [← one_mulVec (Pi.single l 1), ← ArtinGaloisNs1956 sumDef_200, ← mulVec_mulVec, e, ← show _ = (1 : Fin m → ℝ) from (e 0).trans (one_mulVec _),
      mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, show R a ^ l.1 * R (IsMatrixCoeffNatDegLtPred a 1) = R (IsMatrixCoeffNatDegLtPred a 1) * R C ^ l.1 by
        simpa using mvpoly_poly_eq_lem_416 tensorKronecker (Polynomial.X ^ l.1), ← Matrix.mul_assoc,
      ArtinGaloisNs1956 sumDef_200, Matrix.one_mul]
  have hG := q0.pull (ArtinGaloisNs1956 sumDef_200)
  have b := witt_subspace_eq_lem_336.polynomialRingsDef_2 tensorKronecker
  have o : CoreArithmeticNs112 ((R (IsMatrixCoeffNatDegLtPred a 1))ᵀ * Q₀ * R (IsMatrixCoeffNatDegLtPred a 1)) (R C) X := fun x => by
    rw [q, q, pull, pull, mulVec_mulVec x, ← tensorKronecker, ← mulVec_mulVec]
    exact (q0.mvpoly_poly_lin_indep_le_lem witt_subspace_eq_lem_336).2.mono q0 (by rw [neg_mul, trace_neg, ← artin_galois_mem_lem_16, linear_recurrence_eq_lem_42]; exact_mod_cast ta) _
  have prod_eq_of_matrix_sum_lem : ∀ T, m * (1 + X * X) ≤ T → -(R C * R C).trace ≤ T := fun T l => (neg_le_abs _).trans ((hG.matrix_sum_eq_zero_lem (o.mul o X.cast_nonneg)).trans (by
    rw [Fintype.card_fin]; exact_mod_cast (Nat.mul_le_mul_right _ matrixLinearDef_510).trans l))
  choose P hP using fun i => (Algebra.adjoin_singleton_eq_range_aeval ℝ (R a)).le (hu i).1
  have det_eq_lem_170 : ∀ i, u i * R (IsMatrixCoeffNatDegLtPred a 1) = R (IsMatrixCoeffNatDegLtPred a 1) * aeval (R C) (P i) := fun i => hP i ▸ mvpoly_poly_eq_lem_416 tensorKronecker _
  have hp : ∀ i, Commute (aeval (R C) (P i)) (R C) ∧ aeval (R C) (P i) * aeval (R C) (P i) = -1 := fun i => ⟨mvpoly_poly_eq_lem_416 rfl _, matrix_linear_eq_of_ideal_lem (ArtinGaloisNs1956 sumDef_200) (by
    rw [← Matrix.mul_assoc, ← det_eq_lem_170, Matrix.mul_assoc, ← det_eq_lem_170, ← Matrix.mul_assoc, ← sq, (hu i).2]; simp)⟩
  obtain ⟨g, g2⟩ : Even (matrix_linear_le_lem_12 a) := Nat.not_odd_iff_even.1 fun z => by
    have := congrArg det (hp 0).2
    rw [det_mul, det_neg, Fintype.card_fin, z.neg_one_pow, det_one] at this
    nlinarith [mul_self_nonneg (aeval (R C) (P 0)).det]
  obtain ⟨t1, t2, matrix_linear_le_lem_2088⟩ := tb _ le_rfl
  have linear_recurrence_eq_lem_476 := (hk (X + 2) (by omega)).2.2.2
  choose! σ σ' m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 using convexMeasureDef_26 s1 (g2.trans (two_mul g).symm) discrDef_14 ideal_norm_ideal_iff_lem hG b (prod_eq_of_matrix_sum_lem _ matrix_linear_le_lem_2088) (by omega) (by omega)
  refine ⟨g, by omega, fun i => R (σ (aeval (R C) (P i))) * aeval (R C) (P i) * R (σ' (aeval (R C) (P i))), 
    fun i => PolynomialRingsNs988 ((X + 2) ^ k) C (σ (aeval (R C) (P i))) (σ' (aeval (R C) (P i))), fun i => ?_,
    fun Q j e B h ja sj x r r' ty => ?_⟩
  · exact (ideal_prime_exists_lem_20 discrDef_14 ideal_norm_ideal_iff_lem hG b (prod_eq_of_matrix_sum_lem _ matrix_linear_le_lem_2088) (by omega) (by omega) (by omega) (hk _ (by omega)).2.1 (hp i) ((m1 _ (hp i)).mono (hk _ (by omega)).1) (log_sum_prod_exists_lem _ (hp i))
      (abelian_heights_eq_lem_2914 _ (hp i))).imp_right (.imp_right fun z A m => (z A m).imp_left (·.trans (by
        exact_mod_cast (pow_mul (X + 2) k 8).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))))
  obtain ⟨matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402, matrix_linear_prop_lem_1706⟩ := tb (X + B + 2) (by omega)
  have linear_recurrence_eq_lem_486 := (hk (X + B + 2) (by omega)).2.2.2
  have linear_recurrence_eq_lem_500 := Nat.pow_le_pow_left (by omega : X + 2 ≤ X + B + 2) k
  have matrix_linear_eq_lem_1684 : t (X + B + 2) ≤ (t (X + B + 2) ^ 2 * 2) ^ m := le_trans (by nlinarith) (Nat.le_self_pow (by omega) _)
  have t8 : X ≤ t (X + B + 2) := le_trans (by nlinarith) matrix_linear_eq_lem_12402
  obtain ⟨φ, φ', a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := matrix_linear_prop_of_matrix_lem (W := (X + B + 2) ^ k) (T := t (X + B + 2)) ideal_norm_ideal_iff_lem hG b hψ u0.isUnit
    ((isUnit_iff_isUnit_det _).1 ((isUnit_iff_isUnit_det _).2 (isUnit_det_J (Fin g) ℚ)).neg) (by omega) (P 0) (P 1) ((m1 _ (hp 0)).mono ((hk _ (by omega)).1.trans linear_recurrence_eq_lem_500))
    ((m1 _ (hp 1)).mono ((hk _ (by omega)).1.trans linear_recurrence_eq_lem_500)) (by simp; omega) (le_trans (by nlinarith) matrix_linear_eq_lem_12402) (by omega) (by omega) (by omega) (by simp; omega) h sj (x 0) (x 1)
    (fun π y p0 p1 => by
      rw [Fintype.card_fin] at y
      obtain ⟨K, Y, s, z, z'⟩ := poly_eq_lem_2 s2 ir artin_galois_eq_lem_276 hψ u0 polynomialRingsDef_692 (g2.trans (two_mul g).symm) IsNormNormLePred ideal_norm_ideal_iff_lem (prod_eq_of_matrix_sum_lem _ (matrix_linear_prop_lem_1706.trans matrix_linear_eq_lem_1684)) (h_eq_hyp_6418.mono (t8.trans matrix_linear_eq_lem_1684))
        (h_step_hyp_3778.mono (t8.trans matrix_linear_eq_lem_1684)) (by omega) (by omega) ja h y p0 p1
      exact ⟨K, Y, s, z.mono (hk _ (by omega)).2.2.1, z'⟩) r r' (ty.imp (fun z => ⟨by rw [matrix_linear_eq_of_ideal_lem (ArtinGaloisNs1956 sumDef_200) ((det_eq_lem_170 0).symm.trans (z.1 ▸ det_eq_lem_170 1))],
        fun l => z.2 _ (pow_mem (Algebra.self_mem_adjoin_singleton ℚ a) l)⟩) fun z => ⟨z.1, fun v a b => (z.2 0 v a b).trans (congrArg (· *ᵥ v) (hP 1).symm),
          fun v a b => (z.2 1 v a b).trans (congrArg (· *ᵥ v) (hP 0).symm)⟩) rfl rfl
  have l : (((X + B + 2) ^ k) ^ 5) ^ 4 ≤ (X + B + 2) ^ c := by rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨φ, φ', a1.mono l, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056.trans (Nat.cast_le.2 l)⟩
end PureShimura.MatrixLinearNs1676.LinearRecurrenceNs18
