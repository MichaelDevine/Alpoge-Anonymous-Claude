module

public import Proofs.PolynomialRings.PolynomialRingsNs1494SumEq32

@[expose] public section

open Polynomial
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.PolynomialRingsNs1494

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

def core_arithmetic_prop_lem_12 (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) : k[X] :=
  sum_eq_lem_32 D q (C (γ 0 0) * X + C (γ 0 1)) (C (γ 1 0) * X + C (γ 1 1))

variable (γ : GL (Fin 2) k)

theorem nat_deg_le_lem (D : ℕ) (q : k[X]) : (core_arithmetic_prop_lem_12 γ D q).natDegree ≤ D :=
  poly_nat_deg_sum_le_lem_2 D q natDegree_linear_le natDegree_linear_le

theorem matrix_linear_eq_lem_11826 (D : ℕ) (q : k[X]) (x y : A) : sum_eq_lem_32 D (core_arithmetic_prop_lem_12 γ D q) x y =
    sum_eq_lem_32 D q (algebraMap k A (γ 0 0) * x + algebraMap k A (γ 0 1) * y)
      (algebraMap k A (γ 1 0) * x + algebraMap k A (γ 1 1) * y) := by
  rw [core_arithmetic_prop_lem_12, polynomial_rings_eq_of_nat_deg_lem_8 D q natDegree_linear_le natDegree_linear_le, polynomial_rings_eq_lem_2658, polynomial_rings_eq_lem_2658]

theorem matrix_nat_deg_le_lem (γ' : GL (Fin 2) k) (D : ℕ) (q : k[X]) : core_arithmetic_prop_lem_12 γ' D (core_arithmetic_prop_lem_12 γ D q) = core_arithmetic_prop_lem_12 (γ * γ') D q := by
  rw [core_arithmetic_prop_lem_12, matrix_linear_eq_lem_11826, core_arithmetic_prop_lem_12]
  congr 1 <;> simp only [algebraMap_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, C_add, C_mul] <;> ring

theorem nat_deg_le_lem_132 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : core_arithmetic_prop_lem_12 1 D q = q := by
  simpa [core_arithmetic_prop_lem_12] using nat_deg_le_lem_156 hq

theorem matrix_linear_eq_zero_of_nat_deg_lem_2 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : core_arithmetic_prop_lem_12 γ⁻¹ D (core_arithmetic_prop_lem_12 γ D q) = q := by
  rw [matrix_nat_deg_le_lem, mul_inv_cancel, nat_deg_le_lem_132 hq]

theorem nat_deg_iff_lem (D : ℕ) : core_arithmetic_prop_lem_12 γ D 0 = 0 := by
  simp [core_arithmetic_prop_lem_12, sum_eq_lem_32]

theorem nat_deg_iff_lem_2 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : core_arithmetic_prop_lem_12 γ D q = 0 ↔ q = 0 :=
  ⟨fun h => by rw [← matrix_linear_eq_zero_of_nat_deg_lem_2 γ hq, h, nat_deg_iff_lem], fun h => h ▸ nat_deg_iff_lem γ D⟩

theorem matrix_linear_eq_of_nat_deg_lem_2 {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    core_arithmetic_prop_lem_12 γ (D + E) (p * q) = core_arithmetic_prop_lem_12 γ D p * core_arithmetic_prop_lem_12 γ E q := artin_galois_eq_lem_1156 hp hq _ _

theorem matrix_linear_eq_of_nat_deg_lem {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) : core_arithmetic_prop_lem_12 γ n (L ^ n) = core_arithmetic_prop_lem_12 γ 1 L ^ n := witt_subspace_prop_of_witt_prime_lem_14 hL n _ _

theorem core_arithmetic_eq_lem_23834 (D : ℕ) (l : OnePoint k) (f g : k[X]) :
    convexMeasureDef_430 l (core_arithmetic_prop_lem_12 γ D f) (core_arithmetic_prop_lem_12 γ D g) = core_arithmetic_prop_lem_12 γ D (convexMeasureDef_430 l f g) := by
  cases l with
  | infty => rfl
  | coe v => simp only [convexMeasureDef_430, OnePoint.elim_some, core_arithmetic_prop_lem_12, polynomial_rings_eq_lem_6952, polynomial_rings_eq_lem_2482, algebraMap_eq]

theorem matrix_linear_ne_zero_lem_428 {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    γ 0 0 * x + γ 0 1 * y ≠ 0 ∨ γ 1 0 * x + γ 1 1 * y ≠ 0 := by
  by_contra hc
  push Not at hc
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using γ.det_ne_zero
  rcases h with h | h
  · exact mul_ne_zero hd h (by linear_combination γ 1 1 * hc.1 - γ 0 1 * hc.2)
  · exact mul_ne_zero hd h (by linear_combination γ 0 0 * hc.2 - γ 1 0 * hc.1)

theorem matrix_linear_ne_zero_lem_498 (s : OnePoint k) : polynomialRingsDef_452 s ≠ 0 ∨ polynomial_rings_eq_of_mvpoly_poly_lem_1356 s ≠ 0 := by
  cases s <;> simp [polynomialRingsDef_452, polynomial_rings_eq_of_mvpoly_poly_lem_1356]

variable [DecidableEq k]

theorem matrix_linear_eq_lem_10904 (s : OnePoint k) :
    γ • s = artin_galois_eq_lem_56 (γ 1 0 * polynomialRingsDef_452 s + γ 1 1 * polynomial_rings_eq_of_mvpoly_poly_lem_1356 s) (γ 0 0 * polynomialRingsDef_452 s + γ 0 1 * polynomial_rings_eq_of_mvpoly_poly_lem_1356 s) := by
  cases s with
  | infty => rw [OnePoint.smul_infty_eq_ite]; simp [artin_galois_eq_lem_56, polynomialRingsDef_452, polynomial_rings_eq_of_mvpoly_poly_lem_1356]
  | coe v => rw [OnePoint.smul_some_eq_ite]; simp [artin_galois_eq_lem_56, polynomialRingsDef_452, polynomial_rings_eq_of_mvpoly_poly_lem_1356]

theorem matrix_linear_eq_lem_12452 {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    γ • artin_galois_eq_lem_56 x y = artin_galois_eq_lem_56 (γ 1 0 * y + γ 1 1 * x) (γ 0 0 * y + γ 0 1 * x) := by
  obtain ⟨c, hc, hy, hx⟩ := polynomial_rings_ne_zero_lem_280 h
  rw [matrix_linear_eq_lem_10904, ← core_arithmetic_ne_zero_lem_6 hc]
  congr 1
  · linear_combination -γ 1 0 * hy - γ 1 1 * hx
  · linear_combination -γ 0 0 * hy - γ 0 1 * hx

theorem matrix_linear_ne_zero_lem_264 (s : OnePoint k) :
    ∃ c : k, c ≠ 0 ∧ ∀ (D : ℕ) (q : k[X]), val D (core_arithmetic_prop_lem_12 γ D q) s = c ^ D * val D q (γ • s) := by
  obtain ⟨c, hc, hx, hy⟩ := polynomial_rings_ne_zero_lem_280 (matrix_linear_ne_zero_lem_428 γ (matrix_linear_ne_zero_lem_498 s)).symm
  rw [← matrix_linear_eq_lem_10904] at hx hy
  refine ⟨c, hc, fun D q => ?_⟩
  rw [val, matrix_linear_eq_lem_11826, val, ← polynomial_rings_eq_lem_6864, ← hx, ← hy]
  rfl

theorem matrix_linear_ne_zero_lem_86 (b : OnePoint k) : ∃ c : k, c ≠ 0 ∧ core_arithmetic_prop_lem_12 γ 1 (matrix_linear_prop_of_mvpoly_poly_lem_16 (γ • b)) = C c * matrix_linear_prop_of_mvpoly_poly_lem_16 b := by
  obtain ⟨c, -, hc⟩ := matrix_linear_ne_zero_lem_264 γ b
  obtain ⟨e, he⟩ := polynomial_rings_eq_of_nat_deg_lem_12 (nat_deg_le_lem γ 1 (matrix_linear_prop_of_mvpoly_poly_lem_16 (γ • b))) (by rw [hc, coeff_nat_deg_abs_exists_lem_2, mul_zero])
  refine ⟨e, ?_, he⟩
  rintro rfl
  rw [C_0, zero_mul, nat_deg_iff_lem_2 γ (matrix_nat_deg_le_lem_12 _)] at he
  exact polynomial_rings_ne_zero_lem_112 _ he

theorem matrix_linear_le_of_nat_deg_lem_8 (b : OnePoint k) {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    valPrimeSpectrumDef_6 (γ • b) D q ≤ valPrimeSpectrumDef_6 b D (core_arithmetic_prop_lem_12 γ D q) := by
  obtain ⟨E, r, hD, hr, hqr⟩ := (nat_deg_iff_lem_22 hq h₀).mp (le_refl (valPrimeSpectrumDef_6 (γ • b) D q))
  obtain ⟨c, -, hc⟩ := matrix_linear_ne_zero_lem_86 γ b
  generalize valPrimeSpectrumDef_6 (γ • b) D q = m at hD hqr
  rw [nat_deg_iff_lem_22 (nat_deg_le_lem γ D q) ((nat_deg_iff_lem_2 γ hq).not.mpr h₀)]
  refine ⟨E, C (c ^ m) * core_arithmetic_prop_lem_12 γ E r, hD, (natDegree_C_mul_le _ _).trans (nat_deg_le_lem γ E r), ?_⟩
  rw [hqr, hD, matrix_linear_eq_of_nat_deg_lem_2 γ (nat_deg_le_lem_26 (matrix_nat_deg_le_lem_12 _) m) hr, matrix_linear_eq_of_nat_deg_lem γ (matrix_nat_deg_le_lem_12 _), hc,
    C_pow]
  ring

theorem matrix_linear_eq_of_nat_deg_lem_14 (b : OnePoint k) {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    valPrimeSpectrumDef_6 b D (core_arithmetic_prop_lem_12 γ D q) = valPrimeSpectrumDef_6 (γ • b) D q := by
  refine le_antisymm ?_ (matrix_linear_le_of_nat_deg_lem_8 γ b hq h₀)
  have h := matrix_linear_le_of_nat_deg_lem_8 γ⁻¹ (γ • b) (nat_deg_le_lem γ D q) ((nat_deg_iff_lem_2 γ hq).not.mpr h₀)
  rwa [inv_smul_smul, matrix_linear_eq_zero_of_nat_deg_lem_2 γ hq] at h

theorem matrix_linear_ne_zero_of_coprime_lem {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    val (natDegDef_16 f g) (core_arithmetic_prop_lem_12 γ (natDegDef_16 f g) f) s ≠ 0 ∨ val (natDegDef_16 f g) (core_arithmetic_prop_lem_12 γ (natDegDef_16 f g) g) s ≠ 0 := by
  obtain ⟨c, hc, zmodDef_48⟩ := matrix_linear_ne_zero_lem_264 γ s
  rw [zmodDef_48, zmodDef_48]
  exact (polynomial_rings_ne_zero_of_coprime_lem_2 h (γ • s)).imp (mul_ne_zero (pow_ne_zero _ hc)) (mul_ne_zero (pow_ne_zero _ hc))

theorem matrix_linear_eq_of_coprime_lem_14 {f g : k[X]} (h : IsCoprime f g) :
    natDegDef_16 (core_arithmetic_prop_lem_12 γ (natDegDef_16 f g) f) (core_arithmetic_prop_lem_12 γ (natDegDef_16 f g) g) = natDegDef_16 f g :=
  polynomial_rings_eq_of_nat_deg_lem_14 (nat_deg_le_lem _ _ _) (nat_deg_le_lem _ _ _) (matrix_linear_ne_zero_of_coprime_lem γ h _)

theorem coprime_prop_of_prime_lem_2 {f g : k[X]} (h : IsCoprime f g) :
    IsCoprime (core_arithmetic_prop_lem_12 γ (natDegDef_16 f g) f) (core_arithmetic_prop_lem_12 γ (natDegDef_16 f g) g) := by
  obtain ⟨u, v, huv⟩ := id h
  obtain ⟨c, hc, matrixLinearDef_1242⟩ := matrix_linear_ne_zero_lem_86 γ (γ⁻¹ • OnePoint.infty)
  rw [smul_inv_smul] at matrixLinearDef_1242
  set s : OnePoint k := γ⁻¹ • OnePoint.infty
  set n := natDegDef_16 u v + natDegDef_16 f g
  have artin_galois_eq_lem_1140 : core_arithmetic_prop_lem_12 γ (natDegDef_16 u v) u * core_arithmetic_prop_lem_12 γ (natDegDef_16 f g) f + core_arithmetic_prop_lem_12 γ (natDegDef_16 u v) v * core_arithmetic_prop_lem_12 γ (natDegDef_16 f g) g =
      (C c * matrix_linear_prop_of_mvpoly_poly_lem_16 s) ^ n := by
    rw [← matrix_linear_eq_of_nat_deg_lem_2 γ (nat_deg_le_lem_150 u v) (nat_deg_le_lem_150 f g),
      ← matrix_linear_eq_of_nat_deg_lem_2 γ (coeff_nat_deg_le_lem_52 u v) (coeff_nat_deg_le_lem_52 f g), ← matrixLinearDef_1242,
      ← matrix_linear_eq_of_nat_deg_lem γ (matrix_nat_deg_le_lem_12 _), core_arithmetic_prop_lem_12, core_arithmetic_prop_lem_12, ← zmod_eq_lem_1160, huv]
    simp [core_arithmetic_prop_lem_12, matrix_linear_prop_of_mvpoly_poly_lem_16, n]
  have core_arithmetic_eq_of_prime_lem_4 : ∀ q : k[X], val (natDegDef_16 f g) (core_arithmetic_prop_lem_12 γ (natDegDef_16 f g) q) s ≠ 0 →
      IsCoprime ((C c * matrix_linear_prop_of_mvpoly_poly_lem_16 s) ^ n) (core_arithmetic_prop_lem_12 γ (natDegDef_16 f g) q) := fun q hq =>
    ((isCoprime_mul_unit_left_left (isUnit_C.mpr hc.isUnit) _ _).mpr
      (coprime_prop_of_nat_deg_lem (nat_deg_le_lem _ _ _) hq)).pow_left
  refine IsRelPrime.isCoprime fun z hf hg => ?_
  have hz : z ∣ (C c * matrix_linear_prop_of_mvpoly_poly_lem_16 s) ^ n := artin_galois_eq_lem_1140 ▸ dvd_add (hf.mul_left _) (hg.mul_left _)
  rcases matrix_linear_ne_zero_of_coprime_lem γ h s with hs | hs
  · exact (core_arithmetic_eq_of_prime_lem_4 f hs).isUnit_of_dvd' hz hf
  · exact (core_arithmetic_eq_of_prime_lem_4 g hs).isUnit_of_dvd' hz hg

omit [DecidableEq k] in
theorem poly_coprime_nat_deg_le_lem (l : OnePoint k) (f g : k[X]) : (convexMeasureDef_430 l f g).natDegree ≤ natDegDef_16 f g := by
  cases l with
  | infty => exact nat_deg_le_lem_150 f g
  | coe v =>
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le (coeff_nat_deg_le_lem_52 f g) ((natDegree_C_mul_le _ _).trans (nat_deg_le_lem_150 f g)))

theorem matrix_linear_eq_of_coprime_lem_8 (a : ℕ) (b l : OnePoint k) {f g : k[X]} (h : IsCoprime f g) :
    convex_measure_eq_lem_1400 a b l (core_arithmetic_prop_lem_12 γ (natDegDef_16 f g) f) (core_arithmetic_prop_lem_12 γ (natDegDef_16 f g) g) = convex_measure_eq_lem_1400 a (γ • b) l f g := by
  rw [convex_measure_eq_lem_1400, convex_measure_eq_lem_1400, matrix_linear_eq_of_coprime_lem_14 γ h, core_arithmetic_eq_lem_23834]
  by_cases h₀ : convexMeasureDef_430 l f g = 0
  · simp [nat_deg_iff_lem, h₀]
  · simp [nat_deg_iff_lem_2 γ (poly_coprime_nat_deg_le_lem l f g), h₀, matrix_linear_eq_of_nat_deg_lem_14 γ b (poly_coprime_nat_deg_le_lem l f g) h₀]

theorem matrix_linear_eq_of_coprime_lem_10 {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    coeffDef_78 (core_arithmetic_prop_lem_12 γ (natDegDef_16 f g) f) (core_arithmetic_prop_lem_12 γ (natDegDef_16 f g) g) s = coeffDef_78 f g (γ • s) := by
  obtain ⟨c, hc, zmodDef_48⟩ := matrix_linear_ne_zero_lem_264 γ s
  rw [polynomial_rings_eq_lem_2720, polynomial_rings_eq_lem_2720, matrix_linear_eq_of_coprime_lem_14 γ h, zmodDef_48, zmodDef_48, core_arithmetic_ne_zero_lem_6 (pow_ne_zero _ hc)]

omit [DecidableEq k] in
theorem sum_mem_lem_398 (D : ℕ) (a b : k) (f g : k[X]) (s : OnePoint k) :
    val D (C a * g + C b * f) s = a * val D g s + b * val D f s := by
  simp only [val, zmod_eq_lem_1160, polynomial_rings_eq_lem_2482, Algebra.algebraMap_self_apply]

omit [DecidableEq k] in
theorem coprime_deg_nat_deg_le_lem (a b : k) (f g : k[X]) : (C a * g + C b * f).natDegree ≤ natDegDef_16 f g :=
  natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (coeff_nat_deg_le_lem_52 f g))
    ((natDegree_C_mul_le _ _).trans (nat_deg_le_lem_150 f g))

omit [DecidableEq k] in
theorem matrix_linear_eq_of_coprime_lem_12 {f g : k[X]} (h : IsCoprime f g) :
    natDegDef_16 (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = natDegDef_16 f g := by
  refine polynomial_rings_eq_of_nat_deg_lem_14 (coprime_deg_nat_deg_le_lem _ _ f g) (coprime_deg_nat_deg_le_lem _ _ f g) ?_
  rw [sum_mem_lem_398, sum_mem_lem_398]
  exact (matrix_linear_ne_zero_lem_428 γ (polynomial_rings_ne_zero_of_coprime_lem_2 h _).symm).symm

omit [DecidableEq k] in
theorem coprime_prop_lem_4 {f g : k[X]} (h : IsCoprime f g) :
    IsCoprime (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) := by
  obtain ⟨u, v, huv⟩ := h
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using γ.det_ne_zero
  obtain ⟨e, he⟩ := hd.isUnit.exists_right_inv
  have matrix_linear_eq_zero_lem_1192 : (C (γ 0 0) * C (γ 1 1) - C (γ 0 1) * C (γ 1 0)) * C e = (1 : k[X]) := by
    rw [← C_mul, ← C_mul, ← C_sub, ← C_mul, he, C_1]
  exact ⟨C e * (C (γ 0 0) * u - C (γ 0 1) * v), C e * (C (γ 1 1) * v - C (γ 1 0) * u),
    by linear_combination huv + (u * f + v * g) * matrix_linear_eq_zero_lem_1192⟩

theorem matrix_linear_ne_zero_lem_282 (l : OnePoint k) (f g : k[X]) : ∃ c : k, c ≠ 0 ∧
    convexMeasureDef_430 (γ • l) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = C c * convexMeasureDef_430 l f g := by
  obtain ⟨c, hc, matrixLinearDef_1242⟩ := matrix_linear_ne_zero_lem_86 γ l
  refine ⟨c, hc, ?_⟩
  have h := matrix_linear_eq_lem_11826 γ 1 (matrix_linear_prop_of_mvpoly_poly_lem_16 (γ • l)) g f
  rw [matrixLinearDef_1242, polynomial_rings_eq_lem_2482, algebraMap_eq] at h
  rw [polynomial_rings_lt_lem_238, polynomial_rings_lt_lem_238, h]

theorem matrix_linear_eq_of_coprime_lem_2 (a : ℕ) (b l : OnePoint k) {f g : k[X]} (h : IsCoprime f g) :
    convex_measure_eq_lem_1400 a b (γ • l) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = convex_measure_eq_lem_1400 a b l f g := by
  obtain ⟨c, hc, hl⟩ := matrix_linear_ne_zero_lem_282 γ l f g
  by_cases h₀ : convexMeasureDef_430 l f g = 0 <;> simp [convex_measure_eq_lem_1400, matrix_linear_eq_of_coprime_lem_12 γ h, hl, polynomial_rings_eq_lem_2172 b _ hc, hc, h₀]

theorem matrix_linear_eq_of_coprime_lem {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    coeffDef_78 (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) s = γ • coeffDef_78 f g s := by
  rw [polynomial_rings_eq_lem_2720, polynomial_rings_eq_lem_2720, matrix_linear_eq_of_coprime_lem_12 γ h, sum_mem_lem_398, sum_mem_lem_398, matrix_linear_eq_lem_12452 γ (polynomial_rings_ne_zero_of_coprime_lem_2 h s)]

end PlacedTensorLiouville.MatrixLinearNs370.PolynomialRingsNs1494
