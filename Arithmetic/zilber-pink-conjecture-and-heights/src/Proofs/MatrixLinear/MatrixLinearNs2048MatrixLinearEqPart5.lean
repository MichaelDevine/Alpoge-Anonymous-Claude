import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2048MatrixLinearNs186

set_option autoImplicit false
noncomputable section

namespace PureShimura.MatrixLinearNs2048
open Matrix

section h_step_hyp_5270
variable {M : Type} [AddCommGroup M]

theorem matrix_linear_eq_zero_lem_230 (sep : ∀ x : M, (∀ k : ℕ, ∃ y : M, x = ((3 : ℤ) ^ k) • y) → x = 0)
    (P : M → Prop) (h : ∀ x, P x → ∃ x', x = (3 : ℤ) • x' ∧ P x') : ∀ x, P x → x = 0 := by
  intro x hx
  apply sep
  intro k
  induction k generalizing x with
  | zero => exact ⟨x, by simp⟩
  | succ k ih =>
    obtain ⟨x', rfl, hx'⟩ := h x hx
    obtain ⟨y, rfl⟩ := ih x' hx'
    exact ⟨y, by rw [smul_smul, ← pow_succ']⟩

variable (T : Module.End ℤ M) (hT : ∀ x, ∃ y, T x = x + (3 : ℤ) • y)
include hT

theorem abs_exists_lem_444 (i : ℕ) : ∀ x, ∃ y, (T ^ i) x = x + (3 : ℤ) • y := by
  induction i with
  | zero => intro x; exact ⟨0, by simp⟩
  | succ i ih =>
    intro x
    obtain ⟨y, hy⟩ := hT x
    obtain ⟨z, hz⟩ := ih x
    refine ⟨z + (T ^ i) y, ?_⟩
    rw [pow_succ, Module.End.mul_apply, hy, map_add, map_zsmul, hz]
    module
omit hT

def sumDef_448 (m : ℕ) : Module.End ℤ M := ∑ i ∈ Finset.range m, T ^ i

theorem abs_exists_lem_460 (m : ℕ) (x : M) : sumDef_448 T m (T x - x) = (T ^ m) x - x := by
  induction m with
  | zero => simp [sumDef_448]
  | succ m ih =>
    rw [sumDef_448, Finset.sum_range_succ, LinearMap.add_apply, ← sumDef_448, ih, map_sub, pow_succ,
      Module.End.mul_apply]
    abel
include hT

theorem matrix_linear_eq_zero_lem_476 (matrix_linear_eq_zero_of_norm_lem_2 : ∀ x : M, (3 : ℤ) • x = 0 → x = 0)
    (sep : ∀ x : M, (∀ k : ℕ, ∃ y : M, x = ((3 : ℤ) ^ k) • y) → x = 0)
    (m : ℕ) (hm : ¬ 3 ∣ m) : ∀ x, sumDef_448 T m x = 0 → x = 0 := by
  apply matrix_linear_eq_zero_lem_230 sep
  intro x hx
  choose y hy using abs_exists_lem_444 T hT
  have e : sumDef_448 T m x = (m : ℤ) • x + (3 : ℤ) • ∑ i ∈ Finset.range m, y i x := by
    rw [sumDef_448, LinearMap.sum_apply]
    simp only [hy, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Finset.smul_sum,
      natCast_zsmul]
  rw [hx] at e
  have core_arithmetic_eq_of_prime_lem_4 : Nat.Coprime 3 m := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hm
  have g : Int.gcd (m : ℤ) 3 = 1 := by
    have := Int.gcd_natCast_natCast m 3
    rw [Nat.Coprime.gcd_eq_one core_arithmetic_eq_of_prime_lem_4.symm] at this
    exact_mod_cast this
  have ncard_eq_lem_16 := Int.gcd_eq_gcd_ab (m : ℤ) 3
  rw [g] at ncard_eq_lem_16
  set z := ∑ i ∈ Finset.range m, y i x
  have hx' : x = (3 : ℤ) • (Int.gcdB (m : ℤ) 3 • x - Int.gcdA (m : ℤ) 3 • z) := by
    have h2 : (m : ℤ) • x = -((3 : ℤ) • z) := by rw [eq_neg_iff_add_eq_zero]; exact e.symm
    calc x = ((m : ℤ) * Int.gcdA (m : ℤ) 3 + 3 * Int.gcdB (m : ℤ) 3 : ℤ) • x := by rw [← ncard_eq_lem_16]; simp
      _ = Int.gcdA (m : ℤ) 3 • ((m : ℤ) • x) + (3 * Int.gcdB (m : ℤ) 3) • x := by
        rw [add_smul, mul_comm (m : ℤ), mul_smul]
      _ = _ := by rw [h2]; module
  refine ⟨_, hx', ?_⟩
  apply matrix_linear_eq_zero_of_norm_lem_2
  rw [← map_zsmul, ← hx', hx]

theorem matrix_linear_eq_zero_lem_1280 (matrix_linear_eq_zero_of_norm_lem_2 : ∀ x : M, (3 : ℤ) • x = 0 → x = 0)
    (sep : ∀ x : M, (∀ k : ℕ, ∃ y : M, x = ((3 : ℤ) ^ k) • y) → x = 0) :
    ∀ x, sumDef_448 T 3 x = 0 → x = 0 := by
  apply matrix_linear_eq_zero_lem_230 sep
  intro x hx
  obtain ⟨y, hy⟩ := hT x
  obtain ⟨w, hw⟩ := hT y
  have e : sumDef_448 T 3 x = (3 : ℤ) • (x + (3 : ℤ) • y + (3 : ℤ) • w) := by
    simp only [sumDef_448, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, LinearMap.add_apply,
      pow_zero, pow_one, pow_two, Module.End.mul_apply, Module.End.one_apply]
    rw [hy, map_add, map_zsmul, hy, hw]
    module
  rw [hx] at e
  have h0 := matrix_linear_eq_zero_of_norm_lem_2 _ e.symm
  refine ⟨-(y + w), ?_, ?_⟩
  · rw [← sub_eq_zero]; rw [← h0]; module
  · apply matrix_linear_eq_zero_of_norm_lem_2
    rw [← map_zsmul]
    have : (3 : ℤ) • -(y + w) = x := by rw [← sub_eq_zero, ← neg_eq_zero, ← h0]; module
    rw [this, hx]
omit hT

theorem matrix_linear_eq_lem_7614 (matrix_linear_eq_zero_of_norm_lem_2 : ∀ x : M, (3 : ℤ) • x = 0 → x = 0)
    (sep : ∀ x : M, (∀ k : ℕ, ∃ y : M, x = ((3 : ℤ) ^ k) • y) → x = 0)
    (j : ℕ) (hj : 0 < j) (T : Module.End ℤ M) (hT : ∀ x, ∃ y, T x = x + (3 : ℤ) • y)
    (x : M) (hx : (T ^ j) x = x) : T x = x := by
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hj.ne' 3 (by norm_num)
  clear hj
  induction e generalizing T with
  | zero =>
    rw [pow_zero, one_mul] at hx
    have := matrix_linear_eq_zero_lem_476 T hT matrix_linear_eq_zero_of_norm_lem_2 sep m hm (T x - x) (by rw [abs_exists_lem_460, hx, sub_self])
    exact sub_eq_zero.mp this
  | succ e ih =>
    have h3 : ((T ^ 3) ^ (3 ^ e * m)) x = x := by
      rw [← pow_mul]; convert hx using 3; ring
    have val_fld_5644 := ih (T ^ 3) (abs_exists_lem_444 T hT 3) h3
    have := matrix_linear_eq_zero_lem_1280 T hT matrix_linear_eq_zero_of_norm_lem_2 sep (T x - x) (by rw [abs_exists_lem_460, val_fld_5644, sub_self])
    exact sub_eq_zero.mp this

end h_step_hyp_5270

section h_step_hyp_59166
open MvPolynomial
variable {n : ℕ}

def mvpolyPolyMatrixDef_124 (R : Type) [CommRing R] (g : Matrix (Fin n) (Fin n) ℤ) :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
  aeval fun i => ∑ j, C ((g i j : ℤ) : R) * X j

theorem matrix_linear_eq_of_mvpoly_poly_lem_370 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : Matrix (Fin n) (Fin n) ℤ)
    (p : MvPolynomial (Fin n) R) : map f (mvpolyPolyMatrixDef_124 R g p) = mvpolyPolyMatrixDef_124 S g (map f p) := by
  have : (map f).comp (mvpolyPolyMatrixDef_124 R g).toRingHom = (mvpolyPolyMatrixDef_124 S g).toRingHom.comp (map f) := by
    apply ringHom_ext
    · intro r; simp [mvpolyPolyMatrixDef_124]
    · intro i; simp [mvpolyPolyMatrixDef_124, map_sum]
  exact RingHom.congr_fun this p

theorem matrix_linear_eq_of_mvpoly_poly_lem_16 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : Matrix (Fin n) (Fin n) ℤ)
    (k : ℕ) (p : MvPolynomial (Fin n) R) : map f ((mvpolyPolyMatrixDef_124 R g)^[k] p) = (mvpolyPolyMatrixDef_124 S g)^[k] (map f p) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, matrix_linear_eq_of_mvpoly_poly_lem_370]

theorem matrix_linear_eq_of_matrix_lem_334 {R : Type} [CommRing R] (g : Matrix (Fin n) (Fin n) ℤ) (a : R) :
    mvpolyPolyMatrixDef_124 R g (C a) = C a := by simp [mvpolyPolyMatrixDef_124]

theorem matrix_linear_eq_of_mvpoly_poly_lem_172 (γ : Matrix (Fin n) (Fin n) ℤ) (h3 : ∀ i j, (3 : ℤ) ∣ (γ - 1) i j) (j : ℕ) (hj : 0 < j)
    (p : MvPolynomial (Fin n) ℤ) (hp : (mvpolyPolyMatrixDef_124 ℤ γ)^[j] p = p) : mvpolyPolyMatrixDef_124 ℤ γ p = p := by
  choose c hc using h3
  have e : ∀ i k, γ i k = (if i = k then 1 else 0) + 3 * c i k := by
    intro i k; have := hc i k; rw [Matrix.sub_apply, Matrix.one_apply] at this; linarith
  have hX : ∀ i, mvpolyPolyMatrixDef_124 ℤ γ (X i) = X i + (3 : ℤ) • ∑ k, C (c i k) * X k := by
    intro i
    simp only [mvpolyPolyMatrixDef_124, aeval_X, e, Int.cast_id, map_add, map_mul, add_mul, Finset.sum_add_distrib,
      apply_ite C, map_one, map_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, zsmul_eq_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_assoc]
  have hT : ∀ p : MvPolynomial (Fin n) ℤ, ∃ q, mvpolyPolyMatrixDef_124 ℤ γ p = p + (3 : ℤ) • q := by
    intro p
    refine MvPolynomial.induction_on (motive := fun p => ∃ q, mvpolyPolyMatrixDef_124 ℤ γ p = p + (3 : ℤ) • q) p ?_ ?_ ?_
    · intro a; exact ⟨0, by simp [matrix_linear_eq_of_matrix_lem_334]⟩
    · intro p q hp hq
      obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq
      exact ⟨a + b, by rw [map_add, ha, hb]; module⟩
    · intro p i hp
      obtain ⟨a, ha⟩ := hp
      refine ⟨a * X i + p * ∑ k, C (c i k) * X k + (3 : ℤ) • (a * ∑ k, C (c i k) * X k), ?_⟩
      rw [map_mul, ha, hX]
      simp only [zsmul_eq_mul]
      push_cast
      ring
  have matrix_linear_eq_zero_of_norm_lem_2 : ∀ x : MvPolynomial (Fin n) ℤ, (3 : ℤ) • x = 0 → x = 0 := by
    intro x hx; ext m
    have h := congrArg (fun p => p.coeff m) hx
    simp only [coeff_smul, smul_eq_mul, MvPolynomial.coeff_zero] at h
    rw [MvPolynomial.coeff_zero]
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have sep : ∀ x : MvPolynomial (Fin n) ℤ, (∀ k : ℕ, ∃ y, x = ((3 : ℤ) ^ k) • y) → x = 0 := by
    intro x hx; ext m
    rw [MvPolynomial.coeff_zero]
    by_contra coeff_ne_zero_of_val_lem
    have key : ∀ k : ℕ, (3 : ℤ) ^ k ∣ x.coeff m := fun k => by
      obtain ⟨y, hy⟩ := hx k
      exact ⟨y.coeff m, by rw [hy, coeff_smul, smul_eq_mul]⟩
    have h1 := Int.natAbs_dvd_natAbs.mpr (key (x.coeff m).natAbs)
    rw [Int.natAbs_pow] at h1
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.mpr coeff_ne_zero_of_val_lem) h1
    have h4 : (x.coeff m).natAbs < 3 ^ (x.coeff m).natAbs := Nat.lt_pow_self (by norm_num)
    exact absurd h2 (not_le.mpr (by simpa using h4))
  have := matrix_linear_eq_lem_7614 matrix_linear_eq_zero_of_norm_lem_2 sep j hj (mvpolyPolyMatrixDef_124 ℤ γ).toLinearMap
    (fun x => by obtain ⟨q, hq⟩ := hT x; exact ⟨q, by simpa using hq⟩) p
    (by rw [Module.End.pow_apply]; simpa using hp)
  simpa using this

theorem mvpoly_poly_eq_lem_546 (p : MvPolynomial (Fin n) ℚ) : ∃ N : ℕ, 0 < N ∧ ∃ q : MvPolynomial (Fin n) ℤ,
    map (Int.castRingHom ℚ) q = C (N : ℚ) * p := by
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    exact ⟨a.den, a.den_pos, monomial u a.num, by
      rw [map_monomial, C_mul_monomial, eq_intCast, mul_comm, Rat.mul_den_eq_num]⟩
  | add p q hp hq =>
    obtain ⟨WittSubspaceWeightNs10, h1, witt_subspace_eq_lem_336, e1⟩ := hp
    obtain ⟨N2, h2, core_arithmetic_exists_lem_182, e2⟩ := hq
    refine ⟨WittSubspaceWeightNs10 * N2, Nat.mul_pos h1 h2, C (N2 : ℤ) * witt_subspace_eq_lem_336 + C (WittSubspaceWeightNs10 : ℤ) * core_arithmetic_exists_lem_182, ?_⟩
    rw [map_add, map_mul, map_mul, e1, e2]
    simp only [map_C, map_mul, map_natCast, Nat.cast_mul]
    ring

theorem matrix_linear_eq_of_mvpoly_poly_lem_300 (γ : Matrix (Fin n) (Fin n) ℤ) (h3 : ∀ i j, (3 : ℤ) ∣ (γ - 1) i j) (j : ℕ) (hj : 0 < j)
    (p : MvPolynomial (Fin n) ℚ) (hp : (mvpolyPolyMatrixDef_124 ℚ γ)^[j] p = p) : mvpolyPolyMatrixDef_124 ℚ γ p = p := by
  obtain ⟨N, hN, q, hq⟩ := mvpoly_poly_eq_lem_546 p
  have hC : ∀ k (r : MvPolynomial (Fin n) ℚ),
      (mvpolyPolyMatrixDef_124 ℚ γ)^[k] (C (N : ℚ) * r) = C (N : ℚ) * (mvpolyPolyMatrixDef_124 ℚ γ)^[k] r := by
    intro k; induction k with
    | zero => intro r; rfl
    | succ k ih =>
      intro r
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, map_mul, matrix_linear_eq_of_matrix_lem_334, ih]
  have hq' : (mvpolyPolyMatrixDef_124 ℤ γ)^[j] q = q := by
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [matrix_linear_eq_of_mvpoly_poly_lem_16, hq, hC, hp]
  have e2 := congrArg (map (Int.castRingHom ℚ)) (matrix_linear_eq_of_mvpoly_poly_lem_172 γ h3 j hj q hq')
  rw [matrix_linear_eq_of_mvpoly_poly_lem_370, hq, map_mul, matrix_linear_eq_of_matrix_lem_334] at e2
  exact mul_left_cancel₀ (by simp [hN.ne'] : (C (N : ℚ) : MvPolynomial (Fin n) ℚ) ≠ 0) e2

noncomputable def mvpolyPolyCoeffDef_4 (convexMeasureDef_642 : Module.Dual ℚ ℂ) (P : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℚ :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange convexMeasureDef_642 (map_zero convexMeasureDef_642) P.coeff)

theorem coeff_eq_of_mvpoly_poly_lem_22 (convexMeasureDef_642 : Module.Dual ℚ ℂ) (P : MvPolynomial (Fin n) ℂ) (m : Fin n →₀ ℕ) :
    (mvpolyPolyCoeffDef_4 convexMeasureDef_642 P).coeff m = convexMeasureDef_642 (P.coeff m) := rfl

theorem matrix_linear_eq_of_mvpoly_poly_lem_194 (convexMeasureDef_642 : Module.Dual ℚ ℂ) (P Q : MvPolynomial (Fin n) ℂ) :
    mvpolyPolyCoeffDef_4 convexMeasureDef_642 (P + Q) = mvpolyPolyCoeffDef_4 convexMeasureDef_642 P + mvpolyPolyCoeffDef_4 convexMeasureDef_642 Q := by
  ext m; rw [coeff_eq_of_mvpoly_poly_lem_22, MvPolynomial.coeff_add, MvPolynomial.coeff_add, coeff_eq_of_mvpoly_poly_lem_22, coeff_eq_of_mvpoly_poly_lem_22, map_add]

theorem matrix_linear_eq_of_mvpoly_poly_lem_44 (convexMeasureDef_642 : Module.Dual ℚ ℂ) (γ : Matrix (Fin n) (Fin n) ℤ) (P : MvPolynomial (Fin n) ℂ) :
    mvpolyPolyCoeffDef_4 convexMeasureDef_642 (mvpolyPolyMatrixDef_124 ℂ γ P) = mvpolyPolyMatrixDef_124 ℚ γ (mvpolyPolyCoeffDef_4 convexMeasureDef_642 P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    have key : ∀ (R : Type) [CommRing R] (b : R), mvpolyPolyMatrixDef_124 R γ (monomial u b) =
        C b * map (Int.castRingHom R) (mvpolyPolyMatrixDef_124 ℤ γ (monomial u 1)) := by
      intro R _ b
      rw [matrix_linear_eq_of_mvpoly_poly_lem_370, map_monomial, map_one, ← matrix_linear_eq_of_matrix_lem_334 γ b, ← map_mul, C_mul_monomial, mul_one]
    have hm : mvpolyPolyCoeffDef_4 convexMeasureDef_642 (monomial u a) = monomial u (convexMeasureDef_642 a) := by
      ext m; rw [coeff_eq_of_mvpoly_poly_lem_22, coeff_monomial, coeff_monomial]; split_ifs <;> simp
    rw [hm, key ℂ, key ℚ]
    ext m
    rw [coeff_eq_of_mvpoly_poly_lem_22, coeff_C_mul, coeff_C_mul, coeff_map, coeff_map]
    simp only [eq_intCast]
    rw [mul_comm, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_comm]
  | add p q hp hq => rw [map_add, matrix_linear_eq_of_mvpoly_poly_lem_194, matrix_linear_eq_of_mvpoly_poly_lem_194, hp, hq, map_add]

theorem matrix_linear_eq_of_mvpoly_poly_lem_564 (γ : Matrix (Fin n) (Fin n) ℤ) (h3 : ∀ i j, (3 : ℤ) ∣ (γ - 1) i j) (j : ℕ) (hj : 0 < j)
    (P : MvPolynomial (Fin n) ℂ) (hP : (mvpolyPolyMatrixDef_124 ℂ γ)^[j] P = P) : mvpolyPolyMatrixDef_124 ℂ γ P = P := by
  have hi : ∀ (convexMeasureDef_642 : Module.Dual ℚ ℂ) (k : ℕ) (P : MvPolynomial (Fin n) ℂ),
      mvpolyPolyCoeffDef_4 convexMeasureDef_642 ((mvpolyPolyMatrixDef_124 ℂ γ)^[k] P) = (mvpolyPolyMatrixDef_124 ℚ γ)^[k] (mvpolyPolyCoeffDef_4 convexMeasureDef_642 P) := by
    intro convexMeasureDef_642 k; induction k with
    | zero => intro P; rfl
    | succ k ih => intro P; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, matrix_linear_eq_of_mvpoly_poly_lem_44]
  ext m
  rw [← sub_eq_zero]
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro convexMeasureDef_642
  have h1 := matrix_linear_eq_of_mvpoly_poly_lem_300 γ h3 j hj (mvpolyPolyCoeffDef_4 convexMeasureDef_642 P) (by rw [← hi, hP])
  rw [← matrix_linear_eq_of_mvpoly_poly_lem_44] at h1
  have h2 := congrArg (fun p => p.coeff m) h1
  simp only [coeff_eq_of_mvpoly_poly_lem_22] at h2
  rw [map_sub, h2, sub_self]

end h_step_hyp_59166

section h_step_hyp_32536
open MvPolynomial
variable {n : ℕ}

def mvpolyPolyMatrixDef_104 {a b : ℕ} (g : Matrix (Fin a) (Fin b) ℂ) :
    MvPolynomial (Fin a) ℂ →ₐ[ℂ] MvPolynomial (Fin b) ℂ :=
  aeval fun i => ∑ j, C (g i j) * X j

theorem matrix_linear_eq_of_mvpoly_poly_lem_496 {a b : ℕ} (g : Matrix (Fin a) (Fin b) ℂ) (Q : MvPolynomial (Fin a) ℤ) :
    artin_galois_le_lem_2234 (Int.castRingHom ℂ) g Q = mvpolyPolyMatrixDef_104 g (map (Int.castRingHom ℂ) Q) := by
  unfold artin_galois_le_lem_2234
  rw [mvpolyPolyMatrixDef_104, aeval_def, eval₂_map, algebraMap_eq]
  congr 1

theorem matrix_linear_eq_of_mvpoly_poly_lem_462 {a b c : ℕ} (g : Matrix (Fin a) (Fin b) ℂ) (h : Matrix (Fin b) (Fin c) ℂ)
    (p : MvPolynomial (Fin a) ℂ) : mvpolyPolyMatrixDef_104 (g * h) p = mvpolyPolyMatrixDef_104 h (mvpolyPolyMatrixDef_104 g p) := by
  have : mvpolyPolyMatrixDef_104 (g * h) = (mvpolyPolyMatrixDef_104 h).comp (mvpolyPolyMatrixDef_104 g) := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [mvpolyPolyMatrixDef_104, aeval_X, AlgHom.comp_apply, map_sum, map_mul, aeval_C, algebraMap_eq,
      Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [this, AlgHom.comp_apply]

theorem matrix_eq_of_mvpoly_poly_lem_2 {a : ℕ} (p : MvPolynomial (Fin a) ℂ) : mvpolyPolyMatrixDef_104 (1 : Matrix (Fin a) (Fin a) ℂ) p = p := by
  have : mvpolyPolyMatrixDef_104 (1 : Matrix (Fin a) (Fin a) ℂ) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext; intro i
    simp [mvpolyPolyMatrixDef_104, Matrix.one_apply]
  rw [this, AlgHom.id_apply]

theorem matrix_linear_eq_of_mvpoly_poly_lem_392 {a : ℕ} (A : Matrix (Fin a) (Fin a) ℂ) (j : ℕ) (p : MvPolynomial (Fin a) ℂ) :
    (mvpolyPolyMatrixDef_104 A)^[j] p = mvpolyPolyMatrixDef_104 (A ^ j) p := by
  induction j with
  | zero => rw [pow_zero, matrix_eq_of_mvpoly_poly_lem_2]; rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, pow_succ, matrix_linear_eq_of_mvpoly_poly_lem_462]

theorem matrix_linear_eq_of_mvpoly_poly_lem_292 {a : ℕ} (M : Matrix (Fin a) (Fin a) ℂ) (hM : IsUnit M) {p p' : MvPolynomial (Fin a) ℂ}
    (h : mvpolyPolyMatrixDef_104 M p = mvpolyPolyMatrixDef_104 M p') : p = p' := by
  have e : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  have := congrArg (mvpolyPolyMatrixDef_104 M⁻¹) h
  rwa [← matrix_linear_eq_of_mvpoly_poly_lem_462, ← matrix_linear_eq_of_mvpoly_poly_lem_462, e, matrix_eq_of_mvpoly_poly_lem_2, matrix_eq_of_mvpoly_poly_lem_2] at this

theorem matrix_eq_lem_626 {N m : ℕ} {E : Matrix (Fin N) (Fin m) ℂ} (h : E.rank = N) :
    ∃ F : Matrix (Fin m) (Fin N) ℂ, E * F = 1 := by
  have hs : LinearMap.range E.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank, h, Module.finrank_fin_fun]
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective E.mulVecLin hs
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one, Matrix.toLin'_apply', hg]

theorem matrix_linear_eq_lem_12314 {m : ℕ} (L : MatrixMatrixSumStruct m) (v : IsPolynomialRingsEqPred490 m ℤ) :
    ad L ℂ (fun k => (v k : ℂ)) = (ad L ℤ v).map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp only [PureShimura.ad, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum,
    Int.cast_mul, Int.cast_id]

def matrixLinearDef_1068 {m : ℕ} (L : MatrixMatrixSumStruct m) : IsPolynomialRingsEqPred490 m ℂ →ₗ[ℂ] CoreArithmeticNs1920 m ℂ where
  toFun := ad L ℂ
  map_add' x y := by simp [PureShimura.ad, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [PureShimura.ad, Finset.smul_sum, smul_smul]

theorem matrix_linear_eq_of_matrix_lem_1210 {m : ℕ} (L : MatrixMatrixSumStruct m) (γ : Matrix (Fin m) (Fin m) ℤ)
    (h : ∀ x, γ * ad L ℤ x = ad L ℤ (γ *ᵥ x) * γ) (x : IsPolynomialRingsEqPred490 m ℂ) :
    γ.map (Int.cast : ℤ → ℂ) * ad L ℂ x = ad L ℂ (γ.map (Int.cast : ℤ → ℂ) *ᵥ x) * γ.map (Int.cast : ℤ → ℂ) := by
  set A := γ.map (Int.cast : ℤ → ℂ)
  have key : (LinearMap.mulLeft ℂ A).comp (matrixLinearDef_1068 L) =
      (LinearMap.mulRight ℂ A).comp ((matrixLinearDef_1068 L).comp A.mulVecLin) := by
    apply (Pi.basisFun ℂ (Fin m)).ext
    intro i
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      Matrix.mulVecLin_apply, Pi.basisFun_apply]
    have e1 : (Pi.single i (1 : ℂ) : IsPolynomialRingsEqPred490 m ℂ) = fun k => ((Pi.single i (1 : ℤ) : IsPolynomialRingsEqPred490 m ℤ) k : ℂ) := by
      funext k; by_cases hk : k = i <;> simp [Pi.single_apply, hk]
    have e2 : A *ᵥ (fun k => ((Pi.single i (1 : ℤ) : IsPolynomialRingsEqPred490 m ℤ) k : ℂ)) =
        fun k => ((γ *ᵥ (Pi.single i (1 : ℤ))) k : ℂ) := by
      funext k; simp [A, Matrix.mulVec, dotProduct]
    show A * ad L ℂ _ = ad L ℂ (A *ᵥ _) * A
    rw [e1, e2, matrix_linear_eq_lem_12314, matrix_linear_eq_lem_12314]
    have matrix_linear_eq_lem_9940 : ∀ M N : Matrix (Fin m) (Fin m) ℤ, (M * N).map (Int.cast : ℤ → ℂ) = M.map Int.cast * N.map Int.cast :=
      fun M N => Matrix.map_mul (f := Int.castRingHom ℂ)
    show γ.map (Int.cast : ℤ → ℂ) * _ = _ * γ.map (Int.cast : ℤ → ℂ)
    rw [← matrix_linear_eq_lem_9940, ← matrix_linear_eq_lem_9940, h]
  exact LinearMap.congr_fun key x

end h_step_hyp_32536

section h_step_hyp_37820
open MvPolynomial
open CoreArithmeticNs3762 (WittSubspaceNs8 Frame)

theorem matrix_eq_lem_674 (D : PolynomialRingsNs280) (g h : matrixLinearDef_768 D.n) : CombinatoricsGraphNs1064.IsAbsPropPred2 D (g * h) = CombinatoricsGraphNs1064.IsAbsPropPred2 D g * CombinatoricsGraphNs1064.IsAbsPropPred2 D h := by
  ext i j; simp [CombinatoricsGraphNs1064.IsAbsPropPred2, Matrix.mul_apply]

theorem matrix_lt_lem_28 (D : PolynomialRingsNs280) : CombinatoricsGraphNs1064.IsAbsPropPred2 D 1 = 1 := by
  ext i j; by_cases h : i = j <;> simp [CombinatoricsGraphNs1064.IsAbsPropPred2, Matrix.one_apply, h]

theorem mvpoly_poly_matrix_mem_lem_2 (D : PolynomialRingsNs280) (γ : matrixLinearDef_768 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) : mvpoly_poly_eq_lem_10 (arithmeticAction γ y) = CombinatoricsGraphNs1064.IsAbsPropPred2 D γ *ᵥ mvpoly_poly_eq_lem_10 y := by
  funext i; simp [mvpoly_poly_eq_lem_10, arithmeticAction, CombinatoricsGraphNs1064.IsAbsPropPred2, Matrix.mulVec, dotProduct]

theorem matrix_linear_eq_of_mvpoly_poly_lem_144 {D : PolynomialRingsNs280} {s : WittSubspaceNs8} {l : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l} {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)}
    {E₀ : Matrix (Fin s.N) (Fin D.n) ℂ} (hL : s.L = H.L) (hInv : MatrixLinearNs92 H 𝒬) (h_step_hyp_39358 : Frame s D.y₀ E₀)
    {Q : MvPolynomial (Fin s.N) ℤ} (hQ : Q ∈ 𝒬) (γ : matrixLinearDef_768 D.n) (hA : IsMatrixLinearEqPred634 D.L D.y₀ γ) (h3 : MatrixLinearNs774 3 γ.1 1) :
    mvpolyPolyMatrixDef_104 (CombinatoricsGraphNs1064.IsAbsPropPred2 D γ) (mvpolyPolyMatrixDef_104 E₀ (map (Int.castRingHom ℂ) Q)) = mvpolyPolyMatrixDef_104 E₀ (map (Int.castRingHom ℂ) Q) := by
  obtain ⟨hrk, h_lin_indep_hyp_32, det_exists_lem_30, -⟩ := h_step_hyp_39358
  obtain ⟨⟨c, hc⟩, ⟨S, hS⟩, -⟩ := hInv
  obtain ⟨F, hEF⟩ := matrix_eq_lem_626 hrk
  set q := map (Int.castRingHom ℂ) Q
  set A := CombinatoricsGraphNs1064.IsAbsPropPred2 D γ with h_step_hyp_60346
  set A' := CombinatoricsGraphNs1064.IsAbsPropPred2 D γ⁻¹
  have h_le_hyp_2876 : A * A' = 1 := by rw [← matrix_eq_lem_674, mul_inv_cancel, matrix_lt_lem_28]
  have combinatoricsGraphDef_90 : ∀ x, A * ad D.L ℂ x = ad D.L ℂ (A *ᵥ x) * A := matrix_linear_eq_of_matrix_lem_1210 D.L γ.1 hA.1
  have h_step_hyp_57924 : ∀ y, E₀ *ᵥ (F *ᵥ y) = y := fun y => by
    rw [Matrix.mulVec_mulVec, hEF, Matrix.one_mulVec]
  have h_step_hyp_3196 : ∀ x, E₀ *ᵥ x = 0 → E₀ *ᵥ (A *ᵥ x) = 0 := by
    intro x hx
    rw [det_exists_lem_30] at hx ⊢
    intro y' hy'
    have hm : y' ∈ arithmeticAction γ '' matrix_linear_prop_of_mvpoly_poly_lem_2 D.L D.y₀ := by rw [hA.2]; exact hy'
    obtain ⟨y'', h_step_hyp_26576, rfl⟩ := hm
    have e : ad D.L ℂ (mvpoly_poly_eq_lem_10 (arithmeticAction γ y'')) * A = A * ad D.L ℂ (mvpoly_poly_eq_lem_10 y'') := by
      rw [mvpoly_poly_matrix_mem_lem_2]; exact (combinatoricsGraphDef_90 _).symm
    show ad D.L ℂ (mvpoly_poly_eq_lem_10 (arithmeticAction γ y'')) *ᵥ (A *ᵥ x) = 0
    rw [Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec]
    have := hx y'' h_step_hyp_26576
    show A *ᵥ (ad D.L ℂ (mvpoly_poly_eq_lem_10 y'') *ᵥ x) = 0
    rw [show ad D.L ℂ (mvpoly_poly_eq_lem_10 y'') *ᵥ x = 0 from this, Matrix.mulVec_zero]
  set G := E₀ * A * F with hG
  have hGE : G * E₀ = E₀ * A := by
    apply Matrix.toLin'.injective; apply LinearMap.ext; intro x
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
    have h0 : E₀ *ᵥ (F *ᵥ (E₀ *ᵥ x) - x) = 0 := by rw [Matrix.mulVec_sub, h_step_hyp_57924, sub_self]
    have h1 := h_step_hyp_3196 _ h0
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, sub_eq_zero] at h1
    rw [hG]; simp only [← Matrix.mulVec_mulVec]; exact h1
  have deriv_coeff_nat_deg_le_lem_6 : ∀ i : ℕ, G ^ i * E₀ = E₀ * A ^ i := by
    intro i; induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, Matrix.mul_assoc, hGE, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
  have h_step_hyp_31352 : ∀ y, G * ad s.L ℂ y = ad s.L ℂ (G *ᵥ y) * G := by
    intro y
    have hy := h_step_hyp_57924 y
    have core_arithmetic_eq_lem_15176 : E₀ *ᵥ (A *ᵥ (F *ᵥ y)) = G *ᵥ y := by
      rw [Matrix.mulVec_mulVec, ← hGE, ← Matrix.mulVec_mulVec, hy]
    have e : (G * ad s.L ℂ y) * E₀ = (ad s.L ℂ (G *ᵥ y) * G) * E₀ := by
      calc (G * ad s.L ℂ y) * E₀ = G * (ad s.L ℂ (E₀ *ᵥ (F *ᵥ y)) * E₀) := by rw [hy, Matrix.mul_assoc]
        _ = G * E₀ * ad D.L ℂ (F *ᵥ y) := by rw [← h_lin_indep_hyp_32, ← Matrix.mul_assoc]
        _ = E₀ * (ad D.L ℂ (A *ᵥ (F *ᵥ y)) * A) := by rw [hGE, Matrix.mul_assoc, combinatoricsGraphDef_90]
        _ = ad s.L ℂ (E₀ *ᵥ (A *ᵥ (F *ᵥ y))) * (E₀ * A) := by
          rw [← Matrix.mul_assoc, h_lin_indep_hyp_32, Matrix.mul_assoc]
        _ = (ad s.L ℂ (G *ᵥ y) * G) * E₀ := by rw [core_arithmetic_eq_lem_15176, ← hGE]; exact (Matrix.mul_assoc _ _ _).symm
    have := congrArg (fun M => M * F) e
    simp only [Matrix.mul_assoc, hEF, Matrix.mul_one] at this
    exact this
  have h_det_hyp_70 : IsUnit G := by
    have h1 : G * (E₀ * A' * F) = 1 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hGE, Matrix.mul_assoc E₀ A A', h_le_hyp_2876, Matrix.mul_one, hEF]
    exact (Matrix.isUnit_iff_isUnit_det G).mpr (Matrix.isUnit_det_of_right_inverse h1)
  have h_card_eq_hyp_70 : ∀ i : ℕ, Lie.MatrixLinearNs34 H.L (G ^ i) := by
    intro i
    refine ⟨h_det_hyp_70.pow i, ?_⟩
    rw [← hL]
    induction i with
    | zero => intro x; simp
    | succ i ih =>
      intro x
      rw [pow_succ, Matrix.mul_assoc, h_step_hyp_31352, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, Matrix.mulVec_mulVec]
  have h_step_hyp_2238 : MatrixLinearNs1452.ConvexMeasureSitesNs2 c (⊤ : Subring ℂ) :=
    ⟨(c.factorial : ℂ)⁻¹, trivial, inv_mul_cancel₀ (by exact_mod_cast c.factorial_ne_zero)⟩
  have h_mem_hyp_84 : ∀ k ∈ MatrixLinearNs1452.G H ⊤ (⊤ : Subring ℂ), mvpolyPolyMatrixDef_104 k q = q := by
    intro k hk
    have := (((hc ℂ h_step_hyp_2238 k).1).mp hk).2 Q hQ
    rwa [matrix_linear_eq_of_mvpoly_poly_lem_496] at this
  choose δ h_le_hyp_6056 k h_step_hyp_642 h_step_hyp_9222 using fun i : ℕ => hS (G ^ i) (h_card_eq_hyp_70 i)
  have h_step_hyp_18170 : ∀ a b : ℕ, a < b → mvpolyPolyMatrixDef_104 (G ^ a) q = mvpolyPolyMatrixDef_104 (G ^ b) q → ∃ j, 0 < j ∧ mvpolyPolyMatrixDef_104 (G ^ j) q = q := by
    intro a b hlt e
    refine ⟨b - a, by omega, ?_⟩
    have hb : G ^ b = G ^ (b - a) * G ^ a := by rw [← pow_add, Nat.sub_add_cancel hlt.le]
    rw [hb, matrix_linear_eq_of_mvpoly_poly_lem_462] at e
    exact (matrix_linear_eq_of_mvpoly_poly_lem_292 _ (h_det_hyp_70.pow a) e).symm
  obtain ⟨a, b, coeff_ne_zero_of_val_lem, hf⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => (⟨δ i, h_le_hyp_6056 i⟩ : S))
  have hδ : δ a = δ b := congrArg Subtype.val hf
  have h_step_hyp_23686 : mvpolyPolyMatrixDef_104 (G ^ a) q = mvpolyPolyMatrixDef_104 (G ^ b) q := by
    rw [h_step_hyp_9222 a, h_step_hyp_9222 b, matrix_linear_eq_of_mvpoly_poly_lem_462, matrix_linear_eq_of_mvpoly_poly_lem_462, h_mem_hyp_84 _ (h_step_hyp_642 a), h_mem_hyp_84 _ (h_step_hyp_642 b), hδ]
  obtain ⟨j, hj, h_mem_hyp_2638⟩ : ∃ j, 0 < j ∧ mvpolyPolyMatrixDef_104 (G ^ j) q = q := by
    rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h | h
    · exact h_step_hyp_18170 a b h h_step_hyp_23686
    · exact h_step_hyp_18170 b a h h_step_hyp_23686.symm
  have h_eq_hyp_9622 : ∀ i j, (3 : ℤ) ∣ (γ.1 - 1) i j := fun i j => by exact_mod_cast h3 i j
  have hsub : mvpolyPolyMatrixDef_124 ℂ γ.1 = mvpolyPolyMatrixDef_104 A := rfl
  have core_arithmetic_le_of_exp_norm_lem : (mvpolyPolyMatrixDef_124 ℂ γ.1)^[j] (mvpolyPolyMatrixDef_104 E₀ q) = mvpolyPolyMatrixDef_104 E₀ q := by
    rw [hsub, matrix_linear_eq_of_mvpoly_poly_lem_392, ← matrix_linear_eq_of_mvpoly_poly_lem_462, ← deriv_coeff_nat_deg_le_lem_6, matrix_linear_eq_of_mvpoly_poly_lem_462, h_mem_hyp_2638]
  have := matrix_linear_eq_of_mvpoly_poly_lem_564 γ.1 h_eq_hyp_9622 j hj _ core_arithmetic_le_of_exp_norm_lem
  rwa [hsub] at this

theorem matrix_linear_eq_lem_6156 : IsCoprimeMemPred4 := by
  intro D s l H ν 𝒬 E₀ h_eq_hyp_9522 hBf γ hγ Q hQ
  rw [matrix_linear_eq_of_mvpoly_poly_lem_496, matrix_linear_eq_of_mvpoly_poly_lem_496, matrix_linear_eq_of_mvpoly_poly_lem_462]
  set P := mvpolyPolyMatrixDef_104 E₀ (map (Int.castRingHom ℂ) Q)
  let SchemesCurvesNs450 : Subgroup (matrixLinearDef_768 D.n) :=
    { carrier := {g | mvpolyPolyMatrixDef_104 (CombinatoricsGraphNs1064.IsAbsPropPred2 D g) P = P}
      mul_mem' := fun {g h} hg hh => by
        have hg' : mvpolyPolyMatrixDef_104 (CombinatoricsGraphNs1064.IsAbsPropPred2 D g) P = P := hg
        have hh' : mvpolyPolyMatrixDef_104 (CombinatoricsGraphNs1064.IsAbsPropPred2 D h) P = P := hh
        show mvpolyPolyMatrixDef_104 (CombinatoricsGraphNs1064.IsAbsPropPred2 D (g * h)) P = P
        rw [matrix_eq_lem_674, matrix_linear_eq_of_mvpoly_poly_lem_462, hg', hh']
      one_mem' := by
        show mvpolyPolyMatrixDef_104 (CombinatoricsGraphNs1064.IsAbsPropPred2 D 1) P = P
        rw [matrix_lt_lem_28, matrix_eq_of_mvpoly_poly_lem_2]
      inv_mem' := fun {g} hg => by
        have hg' : mvpolyPolyMatrixDef_104 (CombinatoricsGraphNs1064.IsAbsPropPred2 D g) P = P := hg
        show mvpolyPolyMatrixDef_104 (CombinatoricsGraphNs1064.IsAbsPropPred2 D g⁻¹) P = P
        calc mvpolyPolyMatrixDef_104 (CombinatoricsGraphNs1064.IsAbsPropPred2 D g⁻¹) P = mvpolyPolyMatrixDef_104 (CombinatoricsGraphNs1064.IsAbsPropPred2 D g⁻¹) (mvpolyPolyMatrixDef_104 (CombinatoricsGraphNs1064.IsAbsPropPred2 D g) P) := by rw [hg']
          _ = P := by rw [← matrix_linear_eq_of_mvpoly_poly_lem_462, ← matrix_eq_lem_674, mul_inv_cancel, matrix_lt_lem_28, matrix_eq_of_mvpoly_poly_lem_2]                                         }
  have hle : D.core_arithmetic_eq_of_matrix_lem_476 3 ≤ SchemesCurvesNs450 := by
    show Subgroup.closure _ ≤ SchemesCurvesNs450
    rw [Subgroup.closure_le]
    rintro g ⟨hA, h3⟩
    exact matrix_linear_eq_of_mvpoly_poly_lem_144 h_eq_hyp_9522.submodule_eq_lem_354.1 h_eq_hyp_9522.inv hBf.2.1 hQ g hA h3
  exact hle hγ

end h_step_hyp_37820

end PureShimura.MatrixLinearNs2048
