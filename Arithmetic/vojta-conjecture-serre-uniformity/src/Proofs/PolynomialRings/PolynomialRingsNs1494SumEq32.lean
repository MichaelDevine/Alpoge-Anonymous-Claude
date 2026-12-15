module

public import Proofs.ConvexMeasure.MatrixLinearNs370SplitNatDeg16

@[expose] public section

open Polynomial
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.PolynomialRingsNs1494

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

def sum_eq_lem_32 (D : ℕ) (q : k[X]) (x y : A) : A := MvPolynomial.aeval ![x, y] (q.homogenize D)

theorem coeff_sum_mem_lem_34 (D : ℕ) (q : k[X]) (x y : A) :
    sum_eq_lem_32 D q x y = ∑ i ∈ Finset.range (D + 1), algebraMap k A (q.coeff i) * x ^ i * y ^ (D - i) := by
  rw [sum_eq_lem_32, homogenize, map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, mul_assoc]

theorem zmod_eq_lem_1160 (D : ℕ) (p q : k[X]) (x y : A) : sum_eq_lem_32 D (p + q) x y = sum_eq_lem_32 D p x y + sum_eq_lem_32 D q x y := by
  simp [sum_eq_lem_32]

theorem polynomial_rings_eq_lem_6952 (D : ℕ) (p q : k[X]) (x y : A) : sum_eq_lem_32 D (p - q) x y = sum_eq_lem_32 D p x y - sum_eq_lem_32 D q x y := by
  simp [sum_eq_lem_32]

theorem polynomial_rings_eq_lem_2482 (D : ℕ) (c : k) (q : k[X]) (x y : A) :
    sum_eq_lem_32 D (C c * q) x y = algebraMap k A c * sum_eq_lem_32 D q x y := by
  simp [sum_eq_lem_32]

theorem sum_mem_lem_1086 {ι : Type} (s : Finset ι) (D : ℕ) (q : ι → k[X]) (x y : A) :
    sum_eq_lem_32 D (∑ i ∈ s, q i) x y = ∑ i ∈ s, sum_eq_lem_32 D (q i) x y := by
  simp [sum_eq_lem_32, homogenize_finsetSum]

theorem core_arithmetic_eq_zero_lem_866 (D : ℕ) (x y : A) : sum_eq_lem_32 D (1 : k[X]) x y = y ^ D := by
  simp [sum_eq_lem_32]

theorem artin_galois_eq_lem_1156 {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) (x y : A) :
    sum_eq_lem_32 (D + E) (p * q) x y = sum_eq_lem_32 D p x y * sum_eq_lem_32 E q x y := by
  simp [sum_eq_lem_32, homogenize_mul p q hp hq]

theorem nat_deg_le_lem_26 {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) : (L ^ n).natDegree ≤ n := by
  simpa using natDegree_pow_le_of_le n hL

theorem witt_subspace_prop_of_witt_prime_lem_14 {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) (x y : A) :
    sum_eq_lem_32 n (L ^ n) x y = sum_eq_lem_32 1 L x y ^ n := by
  induction n with
  | zero => simp [core_arithmetic_eq_zero_lem_866]
  | succ n ih => rw [pow_succ, artin_galois_eq_lem_1156 (nat_deg_le_lem_26 hL n) hL, ih, pow_succ]

theorem polynomial_rings_eq_lem_2658 (a b : k) (x y : A) :
    sum_eq_lem_32 1 (C a * X + C b) x y = algebraMap k A a * x + algebraMap k A b * y := by
  simp [sum_eq_lem_32]

theorem polynomial_rings_eq_lem_6864 (D : ℕ) (q : k[X]) (c x y : A) : sum_eq_lem_32 D q (c * x) (c * y) = c ^ D * sum_eq_lem_32 D q x y := by
  rw [coeff_sum_mem_lem_34, coeff_sum_mem_lem_34, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [Nat.add_sub_cancel_left]
  ring

theorem nat_deg_le_lem_156 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : sum_eq_lem_32 D q X 1 = q :=
  aeval_homogenize_X_one q hq

theorem coeff_eq_of_nat_deg_lem_56 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (v : k) : sum_eq_lem_32 D q v 1 = q.eval v := by
  rw [sum_eq_lem_32, aeval_homogenize_of_eq_one hq _ (by simp)]
  simp

theorem coeff_ne_zero_lem_24 (D : ℕ) (q : k[X]) : sum_eq_lem_32 D q (1 : k) 0 = q.coeff D := by
  rw [coeff_sum_mem_lem_34, Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp
  · intro i hi
    have : D - i ≠ 0 := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi)
    simp [this]

theorem poly_nat_deg_sum_le_lem_2 (D : ℕ) (q : k[X]) {L L' : k[X]} (hL : L.natDegree ≤ 1) (hL' : L'.natDegree ≤ 1) :
    (sum_eq_lem_32 D q L L').natDegree ≤ D := by
  rw [coeff_sum_mem_lem_34]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_assoc, algebraMap_eq]
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  have h₁ := nat_deg_le_lem_26 hL i
  have h₂ := nat_deg_le_lem_26 hL' (D - i)
  omega

theorem polynomial_rings_eq_of_nat_deg_lem_8 (D : ℕ) (q : k[X]) {L L' : k[X]} (hL : L.natDegree ≤ 1) (hL' : L'.natDegree ≤ 1) (x y : A) :
    sum_eq_lem_32 D (sum_eq_lem_32 D q L L') x y = sum_eq_lem_32 D q (sum_eq_lem_32 1 L x y) (sum_eq_lem_32 1 L' x y) := by
  rw [coeff_sum_mem_lem_34 D q L L', sum_mem_lem_1086, coeff_sum_mem_lem_34 D q]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [Nat.add_sub_cancel_left, mul_assoc, algebraMap_eq, polynomial_rings_eq_lem_2482,
    artin_galois_eq_lem_1156 (nat_deg_le_lem_26 hL i) (nat_deg_le_lem_26 hL' j), witt_subspace_prop_of_witt_prime_lem_14 hL, witt_subspace_prop_of_witt_prime_lem_14 hL',
    mul_assoc]

def polynomialRingsDef_452 (s : OnePoint k) : k := s.elim 1 id
def polynomial_rings_eq_of_mvpoly_poly_lem_1356 (s : OnePoint k) : k := s.elim 0 fun _ => 1
def val (D : ℕ) (q : k[X]) (s : OnePoint k) : k := sum_eq_lem_32 D q (polynomialRingsDef_452 s) (polynomial_rings_eq_of_mvpoly_poly_lem_1356 s)
def matrix_linear_prop_of_mvpoly_poly_lem_16 (s : OnePoint k) : k[X] := s.elim 1 fun v => X - C v

theorem nat_deg_le_lem_150 (f g : k[X]) : f.natDegree ≤ natDegDef_16 f g := le_max_left _ _

theorem coeff_nat_deg_le_lem_52 (f g : k[X]) : g.natDegree ≤ natDegDef_16 f g := le_max_right _ _

theorem coeff_nat_deg_le_lem_44 (D : ℕ) (q : k[X]) : val D q OnePoint.infty = q.coeff D := coeff_ne_zero_lem_24 D q

theorem matrix_linear_eq_lem_10 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (v : k) : val D q v = q.eval v := coeff_eq_of_nat_deg_lem_56 hq v

theorem matrix_nat_deg_le_lem_12 (s : OnePoint k) : (matrix_linear_prop_of_mvpoly_poly_lem_16 s).natDegree ≤ 1 := by
  cases s <;> simp [matrix_linear_prop_of_mvpoly_poly_lem_16]

theorem polynomial_rings_ne_zero_lem_112 (s : OnePoint k) : matrix_linear_prop_of_mvpoly_poly_lem_16 s ≠ 0 := by
  cases s <;> simp [matrix_linear_prop_of_mvpoly_poly_lem_16, X_sub_C_ne_zero]

theorem coeff_nat_deg_abs_exists_lem_2 (s : OnePoint k) : val 1 (matrix_linear_prop_of_mvpoly_poly_lem_16 s) s = 0 := by
  cases s with
  | infty => simp [coeff_nat_deg_le_lem_44, matrix_linear_prop_of_mvpoly_poly_lem_16, coeff_one]
  | coe v => rw [matrix_linear_eq_lem_10 (matrix_nat_deg_le_lem_12 _)]; simp [matrix_linear_prop_of_mvpoly_poly_lem_16]

theorem polynomial_rings_eq_of_nat_deg_lem_12 {L : k[X]} (hL : L.natDegree ≤ 1) {s : OnePoint k} (h : val 1 L s = 0) :
    ∃ c : k, L = C c * matrix_linear_prop_of_mvpoly_poly_lem_16 s := by
  obtain ⟨a, b, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hL
  cases s with
  | infty => exact ⟨b, by simpa [val, polynomial_rings_eq_lem_2658, polynomialRingsDef_452, polynomial_rings_eq_of_mvpoly_poly_lem_1356, matrix_linear_prop_of_mvpoly_poly_lem_16] using h⟩
  | coe v =>
    have hb : b = -(a * v) := by
      simp only [val, polynomial_rings_eq_lem_2658, polynomialRingsDef_452, polynomial_rings_eq_of_mvpoly_poly_lem_1356, OnePoint.elim_some, id, Algebra.algebraMap_self_apply] at h
      linear_combination h
    exact ⟨a, by simp [hb, matrix_linear_prop_of_mvpoly_poly_lem_16, sub_eq_add_neg, mul_add]⟩

theorem coprime_prop_of_nat_deg_lem {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) {s : OnePoint k} (h : val D q s ≠ 0) :
    IsCoprime (matrix_linear_prop_of_mvpoly_poly_lem_16 s) q := by
  cases s with
  | infty => exact isCoprime_one_left
  | coe v =>
    rw [matrix_linear_eq_lem_10 hq] at h
    exact (irreducible_X_sub_C v).coprime_iff_not_dvd.mpr fun hd => h (dvd_iff_isRoot.mp hd)

theorem polynomial_rings_lt_lem_238 (l : OnePoint k) (f g : k[X]) : convexMeasureDef_430 l f g = sum_eq_lem_32 1 (matrix_linear_prop_of_mvpoly_poly_lem_16 l) g f := by
  cases l <;> simp [convexMeasureDef_430, matrix_linear_prop_of_mvpoly_poly_lem_16, sum_eq_lem_32]

theorem polynomial_rings_eq_lem_2720 (f g : k[X]) (s : OnePoint k) :
    coeffDef_78 f g s = artin_galois_eq_lem_56 (val (natDegDef_16 f g) f s) (val (natDegDef_16 f g) g s) := by
  cases s with
  | infty => simp [coeffDef_78, coeff_nat_deg_le_lem_44]
  | coe v => rw [matrix_linear_eq_lem_10 (nat_deg_le_lem_150 f g), matrix_linear_eq_lem_10 (coeff_nat_deg_le_lem_52 f g)]; rfl

theorem nat_deg_iff_lem_22 {b : OnePoint k} {D m : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    m ≤ valPrimeSpectrumDef_6 b D q ↔ ∃ (E : ℕ) (r : k[X]), D = m + E ∧ r.natDegree ≤ E ∧ q = matrix_linear_prop_of_mvpoly_poly_lem_16 b ^ m * r := by
  cases b with
  | infty =>
    simp only [valPrimeSpectrumDef_6, matrix_linear_prop_of_mvpoly_poly_lem_16, OnePoint.elim_infty, one_pow, one_mul]
    constructor
    · intro h
      exact ⟨D - m, q, by omega, by omega, rfl⟩
    · rintro ⟨E, r, rfl, hr, rfl⟩
      omega
  | coe v =>
    simp only [valPrimeSpectrumDef_6, matrix_linear_prop_of_mvpoly_poly_lem_16, OnePoint.elim_some]
    rw [le_rootMultiplicity_iff h₀]
    constructor
    · rintro ⟨r, rfl⟩
      have hr : r ≠ 0 := right_ne_zero_of_mul h₀
      rw [natDegree_mul (left_ne_zero_of_mul h₀) hr, natDegree_pow, natDegree_X_sub_C, mul_one] at hq
      exact ⟨D - m, r, by omega, by omega, rfl⟩
    · rintro ⟨E, r, -, -, rfl⟩
      exact dvd_mul_right _ _

theorem polynomial_rings_eq_lem_2172 (b : OnePoint k) (D : ℕ) {c : k} (hc : c ≠ 0) (q : k[X]) :
    valPrimeSpectrumDef_6 b D (C c * q) = valPrimeSpectrumDef_6 b D q := by
  cases b with
  | infty => simp [valPrimeSpectrumDef_6, natDegree_C_mul hc]
  | coe v =>
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · simp [valPrimeSpectrumDef_6, rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc) hq)]

theorem polynomial_rings_ne_zero_of_coprime_lem_2 {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    val (natDegDef_16 f g) f s ≠ 0 ∨ val (natDegDef_16 f g) g s ≠ 0 := by
  cases s with
  | infty =>
    rw [coeff_nat_deg_le_lem_44, coeff_nat_deg_le_lem_44]
    by_contra hc
    push Not at hc
    have key : ∀ {p : k[X]} {D : ℕ}, p.natDegree ≤ D → p.coeff D = 0 → p = 0 ∨ p.natDegree < D :=
      fun {p D} hp h0 => hp.eq_or_lt.imp_left fun e => leadingCoeff_eq_zero.mp (by rw [leadingCoeff, e, h0])
    have coeff_ne_zero_of_val_lem := h.ne_zero_or_ne_zero
    rcases key (le_max_left _ _) hc.1 with hf | hf <;> rcases key (le_max_right _ _) hc.2 with hg | hg <;>
      simp_all [natDegDef_16]
    omega
  | coe v =>
    rw [matrix_linear_eq_lem_10 (nat_deg_le_lem_150 f g), matrix_linear_eq_lem_10 (coeff_nat_deg_le_lem_52 f g)]
    exact aeval_ne_zero_of_isCoprime h v

theorem polynomial_rings_eq_of_nat_deg_lem_14 {D : ℕ} {f g : k[X]} (hf : f.natDegree ≤ D) (hg : g.natDegree ≤ D)
    (h : val D f OnePoint.infty ≠ 0 ∨ val D g OnePoint.infty ≠ 0) : natDegDef_16 f g = D := by
  rw [coeff_nat_deg_le_lem_44, coeff_nat_deg_le_lem_44] at h
  refine le_antisymm (max_le hf hg) ?_
  rcases h with h | h
  · exact le_max_of_le_left (le_natDegree_of_ne_zero h)
  · exact le_max_of_le_right (le_natDegree_of_ne_zero h)

theorem core_arithmetic_ne_zero_lem_6 {c : k} (hc : c ≠ 0) (x y : k) : artin_galois_eq_lem_56 (c * x) (c * y) = artin_galois_eq_lem_56 x y := by
  by_cases hx : x = 0 <;> simp [artin_galois_eq_lem_56, hc, hx, mul_div_mul_left _ _ hc]

theorem polynomial_rings_ne_zero_lem_280 {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ y = c * polynomialRingsDef_452 (artin_galois_eq_lem_56 x y) ∧ x = c * polynomial_rings_eq_of_mvpoly_poly_lem_1356 (artin_galois_eq_lem_56 x y) := by
  by_cases hx : x = 0
  · exact ⟨y, h.resolve_left (not_not.mpr hx), by simp [artin_galois_eq_lem_56, hx, polynomialRingsDef_452], by simp [artin_galois_eq_lem_56, hx, polynomial_rings_eq_of_mvpoly_poly_lem_1356]⟩
  · exact ⟨x, hx, by simp [artin_galois_eq_lem_56, hx, polynomialRingsDef_452, mul_div_cancel₀], by simp [artin_galois_eq_lem_56, hx, polynomial_rings_eq_of_mvpoly_poly_lem_1356]⟩

end PlacedTensorLiouville.MatrixLinearNs370.PolynomialRingsNs1494
