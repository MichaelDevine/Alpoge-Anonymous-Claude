module
public import Proofs.ConvexMeasure.MatrixLinearNs370SplitNatDeg16Part2

@[expose] public section

open Polynomial
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.PolynomialRingsNs1494

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

def sum_eq_lem_32 (D : ℕ) (q : k[X]) (x y : A) : A := MvPolynomial.aeval ![x, y] (q.homogenize D)

theorem coeff_sum_mem_lem_34 (D : ℕ) (q : k[X]) (x y : A) :
    sum_eq_lem_32 D q x y = ∑ i ∈ Finset.range (D + 1), algebraMap k A (q.coeff i) * x ^ i * y ^ (D - i) := by
  simp only [sum_eq_lem_32, homogenize, map_sum, MvPolynomial.aeval_monomial,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [Fin.prod_univ_two, mul_assoc]

theorem zmod_eq_lem_1160 (D : ℕ) (p q : k[X]) (x y : A) : sum_eq_lem_32 D (p + q) x y = sum_eq_lem_32 D p x y + sum_eq_lem_32 D q x y := by
  simp [sum_eq_lem_32, homogenize_add]

theorem polynomial_rings_eq_lem_6952 (D : ℕ) (p q : k[X]) (x y : A) : sum_eq_lem_32 D (p - q) x y = sum_eq_lem_32 D p x y - sum_eq_lem_32 D q x y := by
  simp [sum_eq_lem_32, homogenize_sub]

theorem polynomial_rings_eq_lem_2482 (D : ℕ) (c : k) (q : k[X]) (x y : A) :
    sum_eq_lem_32 D (C c * q) x y = algebraMap k A c * sum_eq_lem_32 D q x y := by simp [sum_eq_lem_32, homogenize_C_mul]

theorem sum_mem_lem_1086 {ι : Type} (s : Finset ι) (D : ℕ) (q : ι → k[X]) (x y : A) :
    sum_eq_lem_32 D (∑ i ∈ s, q i) x y = ∑ i ∈ s, sum_eq_lem_32 D (q i) x y := by simp [sum_eq_lem_32, homogenize_finsetSum]

theorem core_arithmetic_eq_zero_lem_866 (D : ℕ) (x y : A) : sum_eq_lem_32 D (1 : k[X]) x y = y ^ D := by simp [sum_eq_lem_32, homogenize_one]

theorem artin_galois_eq_lem_1156 {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) (x y : A) :
    sum_eq_lem_32 (D + E) (p * q) x y = sum_eq_lem_32 D p x y * sum_eq_lem_32 E q x y := by
  rw [sum_eq_lem_32, homogenize_mul _ _ hp hq, map_mul]; rfl

theorem nat_deg_le_lem_26 {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) : (L ^ n).natDegree ≤ n :=
  natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left n hL)

theorem witt_subspace_prop_of_witt_prime_lem_14 {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) (x y : A) :
    sum_eq_lem_32 n (L ^ n) x y = sum_eq_lem_32 1 L x y ^ n := by
  induction n with
  | zero => simp [core_arithmetic_eq_zero_lem_866]
  | succ n ih => rw [pow_succ, artin_galois_eq_lem_1156 (nat_deg_le_lem_26 hL n) hL, ih, pow_succ]

theorem polynomial_rings_eq_lem_2658 (a b : k) (x y : A) :
    sum_eq_lem_32 1 (C a * X + C b) x y = algebraMap k A a * x + algebraMap k A b * y := by
  simp [coeff_sum_mem_lem_34, Finset.sum_range_succ, coeff_C, coeff_X]
  ring

theorem polynomial_rings_eq_lem_6864 (D : ℕ) (q : k[X]) (c x y : A) : sum_eq_lem_32 D q (c * x) (c * y) = c ^ D * sum_eq_lem_32 D q x y := by
  rw [coeff_sum_mem_lem_34, coeff_sum_mem_lem_34, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mul_pow, mul_pow, ← pow_mul_pow_sub c (Finset.mem_range_succ_iff.mp hi)]
  ring

theorem nat_deg_le_lem_156 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : sum_eq_lem_32 D q X 1 = q :=
  aeval_homogenize_X_one q hq

theorem coeff_eq_of_nat_deg_lem_56 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (v : k) : sum_eq_lem_32 D q v 1 = q.eval v := by
  rw [sum_eq_lem_32, aeval_homogenize_of_eq_one hq _ (by simp)]; simp

theorem coeff_ne_zero_lem_24 (D : ℕ) (q : k[X]) : sum_eq_lem_32 D q (1 : k) 0 = q.coeff D := by
  rw [coeff_sum_mem_lem_34, Finset.sum_eq_single D] <;> simp +contextual [Nat.sub_eq_zero_iff_le]
  exact fun _ _ _ => .inr (by omega)

theorem poly_nat_deg_sum_le_lem_2 (D : ℕ) (q : k[X]) {L L' : k[X]} (hL : L.natDegree ≤ 1) (hL' : L'.natDegree ≤ 1) :
    (sum_eq_lem_32 D q L L').natDegree ≤ D := by
  rw [coeff_sum_mem_lem_34]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  rw [Polynomial.algebraMap_eq, mul_assoc]
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  exact (add_le_add (nat_deg_le_lem_26 hL i) (nat_deg_le_lem_26 hL' _)).trans
    (Nat.add_sub_cancel' (Finset.mem_range_succ_iff.mp hi)).le

theorem polynomial_rings_eq_of_nat_deg_lem_8 (D : ℕ) (q : k[X]) {L L' : k[X]} (hL : L.natDegree ≤ 1) (hL' : L'.natDegree ≤ 1) (x y : A) :
    sum_eq_lem_32 D (sum_eq_lem_32 D q L L') x y = sum_eq_lem_32 D q (sum_eq_lem_32 1 L x y) (sum_eq_lem_32 1 L' x y) := by
  rw [coeff_sum_mem_lem_34 D q L L', sum_mem_lem_1086, coeff_sum_mem_lem_34]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hm := artin_galois_eq_lem_1156 (nat_deg_le_lem_26 hL i) (nat_deg_le_lem_26 hL' (D - i)) x y
  rw [Nat.add_sub_cancel' (Finset.mem_range_succ_iff.mp hi)] at hm
  rw [Polynomial.algebraMap_eq, mul_assoc, polynomial_rings_eq_lem_2482, hm, witt_subspace_prop_of_witt_prime_lem_14 hL, witt_subspace_prop_of_witt_prime_lem_14 hL', mul_assoc]

def polynomialRingsDef_452 (s : OnePoint k) : k := s.elim 1 id
def polynomial_rings_eq_of_mvpoly_poly_lem_1356 (s : OnePoint k) : k := s.elim 0 fun _ => 1
def val (D : ℕ) (q : k[X]) (s : OnePoint k) : k := sum_eq_lem_32 D q (polynomialRingsDef_452 s) (polynomial_rings_eq_of_mvpoly_poly_lem_1356 s)
def matrix_linear_prop_of_mvpoly_poly_lem_16 (s : OnePoint k) : k[X] := s.elim 1 fun v => X - C v

theorem nat_deg_le_lem_150 (f g : k[X]) : f.natDegree ≤ natDegDef_16 f g := le_max_left _ _

theorem coeff_nat_deg_le_lem_52 (f g : k[X]) : g.natDegree ≤ natDegDef_16 f g := le_max_right _ _

theorem coeff_nat_deg_le_lem_44 (D : ℕ) (q : k[X]) : val D q OnePoint.infty = q.coeff D := coeff_ne_zero_lem_24 D q

theorem matrix_linear_eq_lem_10 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (v : k) : val D q v = q.eval v := coeff_eq_of_nat_deg_lem_56 hq v

theorem matrix_nat_deg_le_lem_12 (s : OnePoint k) : (matrix_linear_prop_of_mvpoly_poly_lem_16 s).natDegree ≤ 1 := by
  cases s with | infty => simp [matrix_linear_prop_of_mvpoly_poly_lem_16] | coe v => exact natDegree_X_sub_C_le (r := v)

theorem polynomial_rings_ne_zero_lem_112 (s : OnePoint k) : matrix_linear_prop_of_mvpoly_poly_lem_16 s ≠ 0 := by
  cases s with | infty => exact one_ne_zero | coe v => exact X_sub_C_ne_zero v

theorem coeff_nat_deg_abs_exists_lem_2 (s : OnePoint k) : val 1 (matrix_linear_prop_of_mvpoly_poly_lem_16 s) s = 0 := by
  cases s with
  | infty => rw [coeff_nat_deg_le_lem_44]; simp [matrix_linear_prop_of_mvpoly_poly_lem_16, coeff_one]
  | coe v => rw [matrix_linear_eq_lem_10 (matrix_nat_deg_le_lem_12 _)]; simp [matrix_linear_prop_of_mvpoly_poly_lem_16]

theorem polynomial_rings_eq_of_nat_deg_lem_12 {L : k[X]} (hL : L.natDegree ≤ 1) {s : OnePoint k} (h : val 1 L s = 0) :
    ∃ c : k, L = C c * matrix_linear_prop_of_mvpoly_poly_lem_16 s := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, L = C a * X + C b := ⟨_, _, eq_X_add_C_of_natDegree_le_one hL⟩
  cases s with
  | infty =>
    exact ⟨b, by simp_all [coeff_nat_deg_le_lem_44, matrix_linear_prop_of_mvpoly_poly_lem_16]⟩
  | coe v =>
    rw [matrix_linear_eq_lem_10 hL] at h; simp at h
    refine ⟨a, ?_⟩
    rw [show b = -(a * v) by linear_combination h]
    simp [matrix_linear_prop_of_mvpoly_poly_lem_16]
    ring

theorem coprime_prop_of_nat_deg_lem {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) {s : OnePoint k} (h : val D q s ≠ 0) :
    IsCoprime (matrix_linear_prop_of_mvpoly_poly_lem_16 s) q := by
  cases s with
  | infty => exact isCoprime_one_left
  | coe v =>
    rw [matrix_linear_eq_lem_10 hq] at h
    exact (irreducible_X_sub_C v).coprime_iff_not_dvd.mpr fun hd => h (dvd_iff_isRoot.mp hd)

theorem polynomial_rings_lt_lem_238 (l : OnePoint k) (f g : k[X]) : convexMeasureDef_430 l f g = sum_eq_lem_32 1 (matrix_linear_prop_of_mvpoly_poly_lem_16 l) g f := by
  cases l with
  | infty => show f = sum_eq_lem_32 1 (1 : k[X]) g f; rw [core_arithmetic_eq_zero_lem_866, pow_one]
  | coe v =>
    rw [show matrix_linear_prop_of_mvpoly_poly_lem_16 (v : OnePoint k) = C 1 * X + C (-v) by simp [matrix_linear_prop_of_mvpoly_poly_lem_16, sub_eq_add_neg], polynomial_rings_eq_lem_2658]
    show g - C v * f = _; simp [Polynomial.algebraMap_eq]; ring

theorem polynomial_rings_eq_lem_2720 (f g : k[X]) (s : OnePoint k) :
    coeffDef_78 f g s = artin_galois_eq_lem_56 (val (natDegDef_16 f g) f s) (val (natDegDef_16 f g) g s) := by
  cases s with
  | infty => rw [coeff_nat_deg_le_lem_44, coeff_nat_deg_le_lem_44]; rfl
  | coe v => rw [matrix_linear_eq_lem_10 (nat_deg_le_lem_150 f g), matrix_linear_eq_lem_10 (coeff_nat_deg_le_lem_52 f g)]; rfl

theorem nat_deg_iff_lem_22 {b : OnePoint k} {D m : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    m ≤ valPrimeSpectrumDef_6 b D q ↔ ∃ (E : ℕ) (r : k[X]), D = m + E ∧ r.natDegree ≤ E ∧ q = matrix_linear_prop_of_mvpoly_poly_lem_16 b ^ m * r := by
  cases b with
  | infty =>
    show m ≤ D - q.natDegree ↔ ∃ E r, D = m + E ∧ r.natDegree ≤ E ∧ q = 1 ^ m * r
    simp only [one_pow, one_mul]
    exact ⟨fun h => ⟨D - m, q, by omega, by omega, rfl⟩, by rintro ⟨E, r, rfl, hr, rfl⟩; omega⟩
  | coe v =>
    show m ≤ rootMultiplicity v q ↔ ∃ E r, D = m + E ∧ r.natDegree ≤ E ∧ q = (X - C v) ^ m * r
    rw [le_rootMultiplicity_iff h₀]
    constructor
    · rintro ⟨r, rfl⟩
      have hr0 : r ≠ 0 := by rintro rfl; simp at h₀
      rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero v)) hr0, natDegree_pow, natDegree_X_sub_C] at hq
      exact ⟨D - m, r, by omega, by omega, rfl⟩
    · rintro ⟨E, r, -, -, hr⟩; exact ⟨r, hr⟩

theorem polynomial_rings_eq_lem_2172 (b : OnePoint k) (D : ℕ) {c : k} (hc : c ≠ 0) (q : k[X]) :
    valPrimeSpectrumDef_6 b D (C c * q) = valPrimeSpectrumDef_6 b D q := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  cases b with
  | infty => show D - (C c * q).natDegree = D - q.natDegree; rw [natDegree_C_mul hc]
  | coe v =>
    show rootMultiplicity v (C c * q) = rootMultiplicity v q
    rw [rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc) hq), rootMultiplicity_C, zero_add]

private theorem polynomial_rings_not_of_coprime_coeff_lem {f g : k[X]} (h : IsCoprime f g)
    (e : max f.natDegree g.natDegree = f.natDegree) (hf : f.coeff (natDegDef_16 f g) = 0)
    (hg : g.coeff (natDegDef_16 f g) = 0) : False := by
  obtain rfl : f = 0 := leadingCoeff_eq_zero.mp (by rw [leadingCoeff, ← e]; exact hf)
  have hgd : g.natDegree = 0 := by simpa using e
  obtain rfl : g = 0 := by rw [eq_C_of_natDegree_eq_zero hgd]; simpa [natDegDef_16, hgd] using hg
  exact not_isUnit_zero (isCoprime_zero_left.mp h)

theorem polynomial_rings_ne_zero_of_coprime_lem_2 {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    val (natDegDef_16 f g) f s ≠ 0 ∨ val (natDegDef_16 f g) g s ≠ 0 := by
  cases s with
  | infty =>
    rw [coeff_nat_deg_le_lem_44, coeff_nat_deg_le_lem_44]
    by_contra! hc
    rcases max_choice f.natDegree g.natDegree with e | e
    · exact polynomial_rings_not_of_coprime_coeff_lem h e hc.1 hc.2
    · have e' : natDegDef_16 g f = natDegDef_16 f g := max_comm _ _
      exact polynomial_rings_not_of_coprime_coeff_lem h.symm ((max_comm _ _).trans e) (e' ▸ hc.2) (e' ▸ hc.1)
  | coe v =>
    rw [matrix_linear_eq_lem_10 (nat_deg_le_lem_150 f g), matrix_linear_eq_lem_10 (coeff_nat_deg_le_lem_52 f g)]
    by_contra! hc
    exact not_isUnit_X_sub_C v (h.isUnit_of_dvd' (dvd_iff_isRoot.mpr hc.1) (dvd_iff_isRoot.mpr hc.2))

theorem polynomial_rings_eq_of_nat_deg_lem_14 {D : ℕ} {f g : k[X]} (hf : f.natDegree ≤ D) (hg : g.natDegree ≤ D)
    (h : val D f OnePoint.infty ≠ 0 ∨ val D g OnePoint.infty ≠ 0) : natDegDef_16 f g = D := by
  refine le_antisymm (max_le hf hg) ?_
  rcases h with h | h <;> rw [coeff_nat_deg_le_lem_44] at h <;> simp [natDegDef_16, le_natDegree_of_ne_zero h]

private theorem polynomial_rings_ne_zero_lem_506 (y : k) : artin_galois_eq_lem_56 0 y = OnePoint.infty := by simp [artin_galois_eq_lem_56]
private theorem polynomial_rings_ne_zero_lem_324 {x : k} (hx : x ≠ 0) (y : k) : artin_galois_eq_lem_56 x y = ((y / x : k) : OnePoint k) := by
  simp [artin_galois_eq_lem_56, hx]

theorem core_arithmetic_ne_zero_lem_6 {c : k} (hc : c ≠ 0) (x y : k) : artin_galois_eq_lem_56 (c * x) (c * y) = artin_galois_eq_lem_56 x y := by
  by_cases hx : x = 0 <;> simp [artin_galois_eq_lem_56, hx, hc, mul_div_mul_left]

theorem polynomial_rings_ne_zero_lem_280 {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ y = c * polynomialRingsDef_452 (artin_galois_eq_lem_56 x y) ∧ x = c * polynomial_rings_eq_of_mvpoly_poly_lem_1356 (artin_galois_eq_lem_56 x y) := by
  by_cases hx : x = 0
  · subst hx
    rw [polynomial_rings_ne_zero_lem_506]
    exact ⟨y, by simpa using h, (mul_one y).symm, (mul_zero y).symm⟩
  · rw [polynomial_rings_ne_zero_lem_324 hx]; exact ⟨x, hx, (mul_div_cancel₀ y hx).symm, (mul_one x).symm⟩

end PlacedTensorLiouville.MatrixLinearNs370.PolynomialRingsNs1494
