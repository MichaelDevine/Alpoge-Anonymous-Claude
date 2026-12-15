module

public import Proofs.ConvexMeasure.MatrixLinearNs370SplitNatDeg16

@[expose] public section

open Polynomial
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs3556

variable {k : Type} [Field k] {ι : Type}

def core_arithmetic_eq_lem_236 (b : OnePoint k) (D : ℕ) (q : k[X]) : k[X] := b.elim (reflect D q) fun c => q.comp (X + C c)
def matrix_linear_prop_of_mvpoly_poly_lem_16 (b : OnePoint k) : k[X] := b.elim 1 fun c => X - C c
def coreArithmeticDef_996 (b : OnePoint k) (e : ℕ) : k[X] := b.elim (X ^ e) fun _ => 1
def PolynomialRingsNs2168 (b : OnePoint k) (D m : ℕ) (q : k[X]) : Prop := X ^ m ∣ core_arithmetic_eq_lem_236 b D q

theorem core_arithmetic_eq_lem_14330 (D : ℕ) (q : k[X]) : core_arithmetic_eq_lem_236 OnePoint.infty D q = reflect D q := rfl
theorem core_arithmetic_eq_lem_13370 (c : k) (D : ℕ) (q : k[X]) : core_arithmetic_eq_lem_236 (c : OnePoint k) D q = q.comp (X + C c) := rfl
theorem core_arithmetic_eq_lem_4878 : matrix_linear_prop_of_mvpoly_poly_lem_16 (OnePoint.infty : OnePoint k) = 1 := rfl
theorem core_arithmetic_eq_zero_lem_1000 (c : k) : matrix_linear_prop_of_mvpoly_poly_lem_16 (c : OnePoint k) = X - C c := rfl

theorem abs_eq_zero_lem_226 (b : OnePoint k) (D : ℕ) : core_arithmetic_eq_lem_236 b D (0 : k[X]) = 0 := by
  induction b using OnePoint.rec with
  | infty => simp [core_arithmetic_eq_lem_14330]
  | coe c => simp [core_arithmetic_eq_lem_13370]

theorem abs_eq_lem_836 (b : OnePoint k) (D : ℕ) (p q : k[X]) : core_arithmetic_eq_lem_236 b D (p - q) = core_arithmetic_eq_lem_236 b D p - core_arithmetic_eq_lem_236 b D q := by
  induction b using OnePoint.rec with
  | infty => simp only [core_arithmetic_eq_lem_14330, reflect_sub]
  | coe c => simp only [core_arithmetic_eq_lem_13370, sub_comp]

theorem nat_deg_abs_le_lem_16 (b : OnePoint k) (D : ℕ) (a : k) (q : k[X]) : core_arithmetic_eq_lem_236 b D (C a * q) = C a * core_arithmetic_eq_lem_236 b D q := by
  induction b using OnePoint.rec with
  | infty => simp only [core_arithmetic_eq_lem_14330, reflect_C_mul]
  | coe c => simp only [core_arithmetic_eq_lem_13370, mul_comp, C_comp]

theorem core_arithmetic_eq_of_nat_deg_lem_12 (b : OnePoint k) {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    core_arithmetic_eq_lem_236 b (D + E) (p * q) = core_arithmetic_eq_lem_236 b D p * core_arithmetic_eq_lem_236 b E q := by
  induction b using OnePoint.rec with
  | infty => exact reflect_mul p q hp hq
  | coe c => simp only [core_arithmetic_eq_lem_13370, mul_comp]

theorem nat_deg_abs_le_lem_18 (b : OnePoint k) : core_arithmetic_eq_lem_236 b 0 (1 : k[X]) = 1 := by
  induction b using OnePoint.rec with
  | infty => simp [core_arithmetic_eq_lem_14330]
  | coe c => simp [core_arithmetic_eq_lem_13370]

theorem core_arithmetic_eq_of_nat_deg_lem_20 (b : OnePoint k) {p : k[X]} (hp : p.natDegree ≤ 1) (m : ℕ) :
    core_arithmetic_eq_lem_236 b m (p ^ m) = core_arithmetic_eq_lem_236 b 1 p ^ m := by
  induction m with
  | zero => simp [nat_deg_abs_le_lem_18]
  | succ m ih =>
    have hm : (p ^ m).natDegree ≤ m := natDegree_pow_le.trans (by nlinarith)
    rw [pow_succ, core_arithmetic_eq_of_nat_deg_lem_12 b hm hp, ih, pow_succ]

theorem nat_deg_abs_le_lem_20 (b : OnePoint k) : (matrix_linear_prop_of_mvpoly_poly_lem_16 b).Monic := by
  induction b using OnePoint.rec with
  | infty => exact monic_one
  | coe c => exact monic_X_sub_C c

theorem nat_deg_abs_le_lem_12 (b : OnePoint k) : (matrix_linear_prop_of_mvpoly_poly_lem_16 b).natDegree ≤ 1 := by
  induction b using OnePoint.rec with
  | infty => simp [core_arithmetic_eq_lem_4878]
  | coe c => simp [core_arithmetic_eq_zero_lem_1000]

theorem nat_deg_le_lem_10 (b : OnePoint k) (m : ℕ) : (matrix_linear_prop_of_mvpoly_poly_lem_16 b ^ m).natDegree ≤ m :=
  natDegree_pow_le.trans (by have := nat_deg_abs_le_lem_12 b; nlinarith)

theorem nat_deg_abs_le_lem_4 (b : OnePoint k) : core_arithmetic_eq_lem_236 b 1 (matrix_linear_prop_of_mvpoly_poly_lem_16 b) = X := by
  induction b using OnePoint.rec with
  | infty => simp [core_arithmetic_eq_lem_14330, core_arithmetic_eq_lem_4878]
  | coe c => simp [core_arithmetic_eq_lem_13370, core_arithmetic_eq_zero_lem_1000]

theorem nat_deg_abs_le_lem_8 (b : OnePoint k) (e : ℕ) : (coreArithmeticDef_996 b e).natDegree ≤ e := by
  induction b using OnePoint.rec with
  | infty => simp [coreArithmeticDef_996]
  | coe c => simp [coreArithmeticDef_996]

theorem coprime_abs_ne_lem (b : OnePoint k) (e : ℕ) : core_arithmetic_eq_lem_236 b e (coreArithmeticDef_996 b e) = 1 := by
  induction b using OnePoint.rec with
  | infty => simp [core_arithmetic_eq_lem_14330, coreArithmeticDef_996, reflect_monomial]
  | coe c => simp [core_arithmetic_eq_lem_13370, coreArithmeticDef_996]

theorem coprime_abs_ne_zero_lem {b b' : OnePoint k} (h : b ≠ b') : IsCoprime X (core_arithmetic_eq_lem_236 b' 1 (matrix_linear_prop_of_mvpoly_poly_lem_16 b)) := by
  rw [irreducible_X.coprime_iff_not_dvd, X_dvd_iff]
  induction b using OnePoint.rec with
  | infty =>
    induction b' using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe c' => simp [core_arithmetic_eq_lem_13370, core_arithmetic_eq_lem_4878]
  | coe c =>
    induction b' using OnePoint.rec with
    | infty => simp [core_arithmetic_eq_lem_14330, core_arithmetic_eq_zero_lem_1000]
    | coe c' =>
      have hc : c' - c ≠ 0 := sub_ne_zero.2 fun e => h (by rw [e])
      simpa [core_arithmetic_eq_lem_13370, core_arithmetic_eq_zero_lem_1000] using hc

theorem core_arithmetic_eq_lem_15982 (b : OnePoint k) (D : ℕ) (q : k[X]) : PolynomialRingsNs2168 b D 0 q := by simp [PolynomialRingsNs2168]

theorem polynomial_rings_le_of_mvpoly_poly_lem_182 (b : OnePoint k) (D m : ℕ) : PolynomialRingsNs2168 b D m (0 : k[X]) := by simp [PolynomialRingsNs2168, abs_eq_zero_lem_226]

theorem PolynomialRingsNs2168.mono {b : OnePoint k} {D m m' : ℕ} {q : k[X]} (h : PolynomialRingsNs2168 b D m q) (hm : m' ≤ m) : PolynomialRingsNs2168 b D m' q :=
  (pow_dvd_pow X hm).trans h

theorem PolynomialRingsNs2168.core_arithmetic_prop_lem_12 {b : OnePoint k} {D m : ℕ} {p q : k[X]} (hp : PolynomialRingsNs2168 b D m p) (hq : PolynomialRingsNs2168 b D m q) :
    PolynomialRingsNs2168 b D m (p - q) := by
  rw [PolynomialRingsNs2168, abs_eq_lem_836]
  exact dvd_sub hp hq

theorem PolynomialRingsNs2168.nat_deg_eq_lem {b : OnePoint k} {D m : ℕ} {q : k[X]} (a : k) (hq : PolynomialRingsNs2168 b D m q) : PolynomialRingsNs2168 b D m (C a * q) := by
  rw [PolynomialRingsNs2168, nat_deg_abs_le_lem_16]
  exact Dvd.dvd.mul_left hq _

theorem PolynomialRingsNs2168.mul {b : OnePoint k} {D E m m' : ℕ} {p q : k[X]} (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ E)
    (hp : PolynomialRingsNs2168 b D m p) (hq : PolynomialRingsNs2168 b E m' q) : PolynomialRingsNs2168 b (D + E) (m + m') (p * q) := by
  rw [PolynomialRingsNs2168, core_arithmetic_eq_of_nat_deg_lem_12 b dp dq, pow_add]
  exact mul_dvd_mul hp hq

theorem nat_deg_iff_lem_20 (b : OnePoint k) (m : ℕ) : PolynomialRingsNs2168 b m m (matrix_linear_prop_of_mvpoly_poly_lem_16 b ^ m) := by
  rw [PolynomialRingsNs2168, core_arithmetic_eq_of_nat_deg_lem_20 b (nat_deg_abs_le_lem_12 b), nat_deg_abs_le_lem_4]

theorem core_arithmetic_iff_of_nat_deg_lem {b : OnePoint k} {D m : ℕ} {q : k[X]} (h0 : q ≠ 0) (hq : q.natDegree ≤ D) :
    PolynomialRingsNs2168 b D m q ↔ m ≤ valPrimeSpectrumDef_6 b D q := by
  induction b using OnePoint.rec with
  | infty =>
    change X ^ m ∣ reflect D q ↔ m ≤ D - q.natDegree
    rw [X_pow_dvd_iff]
    constructor
    · intro h
      by_contra hm
      have hc := h (D - q.natDegree) (by omega)
      rw [coeff_reflect, revAt_le (by omega), Nat.sub_sub_self hq] at hc
      exact h0 (leadingCoeff_eq_zero.1 hc)
    · intro h j hj
      rw [coeff_reflect, revAt_le (by omega)]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  | coe c =>
    change X ^ m ∣ q.comp (X + C c) ↔ m ≤ rootMultiplicity c q
    rw [le_rootMultiplicity_iff h0, X_sub_C_pow_dvd_iff]

theorem polynomial_rings_iff_lem_258 {b : OnePoint k} {D m : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) :
    PolynomialRingsNs2168 b D m q ↔ q = 0 ∨ m ≤ valPrimeSpectrumDef_6 b D q := by
  by_cases h0 : q = 0
  · simp [h0, polynomial_rings_le_of_mvpoly_poly_lem_182]
  · simp [h0, core_arithmetic_iff_of_nat_deg_lem h0 hq]

theorem abelian_heights_eq_lem_828 (b : OnePoint k) {D E : ℕ} {p q : k[X]} (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ E)
    (hp : p ≠ 0) (hq : q ≠ 0) : valPrimeSpectrumDef_6 b (D + E) (p * q) = valPrimeSpectrumDef_6 b D p + valPrimeSpectrumDef_6 b E q := by
  induction b using OnePoint.rec with
  | infty =>
    change D + E - (p * q).natDegree = D - p.natDegree + (E - q.natDegree)
    rw [natDegree_mul hp hq]
    omega
  | coe c => exact rootMultiplicity_mul (mul_ne_zero hp hq)

theorem PolynomialRingsNs2168.core_arithmetic_prop_lem_16 {b : OnePoint k} {D m : ℕ} {p q : k[X]} (hp : PolynomialRingsNs2168 b D m p) (hq : PolynomialRingsNs2168 b D m q)
    (hp' : ¬ PolynomialRingsNs2168 b D (m + 1) p) : ∃ a : k, PolynomialRingsNs2168 b D (m + 1) (q - C a * p) := by
  obtain ⟨p₁, tensor_liouville_eq_lem⟩ := hp
  obtain ⟨q₁, eq⟩ := hq
  have h1 : p₁.coeff 0 ≠ 0 := fun h => hp' (by
    rw [PolynomialRingsNs2168, tensor_liouville_eq_lem, pow_succ]
    exact mul_dvd_mul_left _ (X_dvd_iff.2 h))
  refine ⟨q₁.coeff 0 / p₁.coeff 0, ?_⟩
  rw [PolynomialRingsNs2168, abs_eq_lem_836, nat_deg_abs_le_lem_16, tensor_liouville_eq_lem, eq, pow_succ, mul_left_comm, ← mul_sub]
  refine mul_dvd_mul_left _ (X_dvd_iff.2 ?_)
  rw [coeff_sub, coeff_C_mul, div_mul_cancel₀ _ h1, sub_self]

theorem PolynomialRingsNs2168.core_arithmetic_eq_lem_278 {b : OnePoint k} {D m : ℕ} {q : k[X]} (h : PolynomialRingsNs2168 b D m q) (h0 : q ≠ 0)
    (hq : q.natDegree ≤ D) : ∃ (e : ℕ) (r : k[X]), D = m + e ∧ r.natDegree ≤ e ∧ q = matrix_linear_prop_of_mvpoly_poly_lem_16 b ^ m * r := by
  rw [core_arithmetic_iff_of_nat_deg_lem h0 hq] at h
  induction b using OnePoint.rec with
  | infty =>
    change m ≤ D - q.natDegree at h
    exact ⟨D - m, q, by omega, by omega, by simp [core_arithmetic_eq_lem_4878]⟩
  | coe c =>
    obtain ⟨r, hr⟩ := (le_rootMultiplicity_iff h0).1 h
    have hr0 : r ≠ 0 := fun e => h0 (by rw [hr, e, mul_zero])
    have hd : q.natDegree = m + r.natDegree := by
      rw [hr, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero c)) hr0, natDegree_pow, natDegree_X_sub_C, mul_one]
    exact ⟨D - m, r, by omega, by omega, hr⟩

theorem PolynomialRingsNs2168.core_arithmetic_prop_of_nat_deg_lem_4 {b b' : OnePoint k} (hb : b ≠ b') {m e m' : ℕ} {r : k[X]} (hr : r.natDegree ≤ e)
    (h : PolynomialRingsNs2168 b' (m + e) m' (matrix_linear_prop_of_mvpoly_poly_lem_16 b ^ m * r)) : PolynomialRingsNs2168 b' e m' r := by
  rw [PolynomialRingsNs2168, core_arithmetic_eq_of_nat_deg_lem_12 b' (nat_deg_le_lem_10 b m) hr, core_arithmetic_eq_of_nat_deg_lem_20 b' (nat_deg_abs_le_lem_12 b)] at h
  exact (coprime_abs_ne_zero_lem hb).pow.dvd_of_dvd_mul_left h

def prodDef_8 (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : k[X] := ∏ v ∈ N, matrix_linear_prop_of_mvpoly_poly_lem_16 (b v) ^ m v

theorem nat_deg_sum_ne_zero_lem_8 (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : prodDef_8 m N b ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (nat_deg_abs_le_lem_20 (b v)).ne_zero

theorem nat_deg_sum_le_lem_20 (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    (prodDef_8 m N b).natDegree ≤ ∑ v ∈ N, m v :=
  (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => nat_deg_le_lem_10 (b v) (m v))

theorem core_arithmetic_eq_lem_24302 (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    prodDef_8 (fun v => 2 * n v) N b = prodZmodDef_2 n N b := by
  refine Finset.prod_congr rfl fun v _ => ?_
  induction b v using OnePoint.rec with
  | infty => simp [core_arithmetic_eq_lem_4878]
  | coe c => simp [core_arithmetic_eq_zero_lem_1000]

theorem sum_mem_lem_2040 (m : ι → ℕ) {N : Finset ι} (b : ι → OnePoint k) {v : ι} (core_arithmetic_eq_lem_15176 : v ∈ N) :
    PolynomialRingsNs2168 (b v) (∑ w ∈ N, m w) (m v) (prodDef_8 m N b) := by
  classical
  rw [prodDef_8, ← Finset.mul_prod_erase N _ core_arithmetic_eq_lem_15176, ← Finset.add_sum_erase N _ core_arithmetic_eq_lem_15176]
  exact PolynomialRingsNs2168.mul (m' := 0) (nat_deg_le_lem_10 _ _) (nat_deg_sum_le_lem_20 m (N.erase v) b) (nat_deg_iff_lem_20 _ _)
    (core_arithmetic_eq_lem_15982 _ _ _)

theorem nat_deg_sum_exists_lem_4 (m : ι → ℕ) (b : ι → OnePoint k) (N : Finset ι) (hb : Set.InjOn b N) {D : ℕ}
    {q : k[X]} (h0 : q ≠ 0) (hq : q.natDegree ≤ D) (h : ∀ v ∈ N, PolynomialRingsNs2168 (b v) D (m v) q) :
    ∃ (e : ℕ) (r : k[X]), D = ∑ v ∈ N, m v + e ∧ r.natDegree ≤ e ∧ q = prodDef_8 m N b * r := by
  classical
  induction N using Finset.induction_on generalizing D q with
  | empty => exact ⟨D, q, by simp, hq, by simp [prodDef_8]⟩
  | insert v N core_arithmetic_eq_lem_15176 ih =>
    obtain ⟨e, r, rfl, hr, rfl⟩ := (h v (Finset.mem_insert_self v N)).core_arithmetic_eq_lem_278 h0 hq
    have coeff_ne_zero_of_val_lem : ∀ w ∈ N, b v ≠ b w := fun w hw e =>
      core_arithmetic_eq_lem_15176 (hb (by simp) (by simp [hw]) e ▸ hw)
    obtain ⟨e', r', rfl, hr', rfl⟩ := ih (hb.mono (by simp)) (right_ne_zero_of_mul h0) hr
      fun w hw => (h w (Finset.mem_insert_of_mem hw)).core_arithmetic_prop_of_nat_deg_lem_4 (coeff_ne_zero_of_val_lem w hw) hr
    refine ⟨e', r', by rw [Finset.sum_insert core_arithmetic_eq_lem_15176, add_assoc], hr', ?_⟩
    rw [prodDef_8, prodDef_8, Finset.prod_insert core_arithmetic_eq_lem_15176, mul_assoc]

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs3556
