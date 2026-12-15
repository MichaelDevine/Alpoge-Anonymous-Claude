module
public import Proofs.ConvexMeasure.MatrixLinearNs370SplitNatDeg16Part2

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
  induction b using OnePoint.rec <;> simp only [core_arithmetic_eq_lem_14330, core_arithmetic_eq_lem_13370, reflect_zero, zero_comp]

theorem abs_eq_lem_836 (b : OnePoint k) (D : ℕ) (p q : k[X]) : core_arithmetic_eq_lem_236 b D (p - q) = core_arithmetic_eq_lem_236 b D p - core_arithmetic_eq_lem_236 b D q := by
  induction b using OnePoint.rec <;> simp only [core_arithmetic_eq_lem_14330, core_arithmetic_eq_lem_13370, reflect_sub, sub_comp]

theorem nat_deg_abs_le_lem_16 (b : OnePoint k) (D : ℕ) (a : k) (q : k[X]) : core_arithmetic_eq_lem_236 b D (C a * q) = C a * core_arithmetic_eq_lem_236 b D q := by
  induction b using OnePoint.rec <;>
    simp only [core_arithmetic_eq_lem_14330, core_arithmetic_eq_lem_13370, reflect_C_mul, mul_comp, C_comp]

theorem core_arithmetic_eq_of_nat_deg_lem_12 (b : OnePoint k) {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    core_arithmetic_eq_lem_236 b (D + E) (p * q) = core_arithmetic_eq_lem_236 b D p * core_arithmetic_eq_lem_236 b E q := by
  induction b using OnePoint.rec <;> simp only [core_arithmetic_eq_lem_14330, core_arithmetic_eq_lem_13370, reflect_mul p q hp hq, mul_comp]

theorem nat_deg_abs_le_lem_18 (b : OnePoint k) : core_arithmetic_eq_lem_236 b 0 (1 : k[X]) = 1 := by
  induction b using OnePoint.rec <;> simp only [core_arithmetic_eq_lem_14330, core_arithmetic_eq_lem_13370, reflect_one, pow_zero, one_comp]

theorem core_arithmetic_eq_of_nat_deg_lem_20 (b : OnePoint k) {p : k[X]} (hp : p.natDegree ≤ 1) (m : ℕ) :
    core_arithmetic_eq_lem_236 b m (p ^ m) = core_arithmetic_eq_lem_236 b 1 p ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, nat_deg_abs_le_lem_18]
  | succ m ih =>
    rw [pow_succ, pow_succ, core_arithmetic_eq_of_nat_deg_lem_12 b (natDegree_pow_le_of_le m hp |>.trans (by rw [mul_one])) hp, ih]

theorem nat_deg_abs_le_lem_20 (b : OnePoint k) : (matrix_linear_prop_of_mvpoly_poly_lem_16 b).Monic := by
  induction b using OnePoint.rec <;> [exact monic_one; exact monic_X_sub_C _]

theorem nat_deg_abs_le_lem_12 (b : OnePoint k) : (matrix_linear_prop_of_mvpoly_poly_lem_16 b).natDegree ≤ 1 := by
  induction b using OnePoint.rec <;>
    simp only [core_arithmetic_eq_lem_4878, core_arithmetic_eq_zero_lem_1000, natDegree_one, natDegree_X_sub_C, zero_le_one, le_refl]

theorem nat_deg_le_lem_10 (b : OnePoint k) (m : ℕ) : (matrix_linear_prop_of_mvpoly_poly_lem_16 b ^ m).natDegree ≤ m := by
  simpa using natDegree_pow_le_of_le m (nat_deg_abs_le_lem_12 b)

theorem nat_deg_abs_le_lem_4 (b : OnePoint k) : core_arithmetic_eq_lem_236 b 1 (matrix_linear_prop_of_mvpoly_poly_lem_16 b) = X := by
  induction b using OnePoint.rec <;>
    simp only [core_arithmetic_eq_lem_4878, core_arithmetic_eq_zero_lem_1000, core_arithmetic_eq_lem_14330, core_arithmetic_eq_lem_13370, reflect_one, pow_one, sub_comp, X_comp, C_comp,
      add_sub_cancel_right]

theorem nat_deg_abs_le_lem_8 (b : OnePoint k) (e : ℕ) : (coreArithmeticDef_996 b e).natDegree ≤ e := by
  induction b using OnePoint.rec <;>
    [exact natDegree_X_pow_le e; exact (natDegree_one (R := k)).trans_le (Nat.zero_le e)]

theorem coprime_abs_ne_lem (b : OnePoint k) (e : ℕ) : core_arithmetic_eq_lem_236 b e (coreArithmeticDef_996 b e) = 1 := by
  induction b using OnePoint.rec with
  | infty =>
    show reflect e (X ^ e) = 1
    rw [reflect_monomial, revAt_le le_rfl, Nat.sub_self, pow_zero]
  | coe c => exact one_comp

theorem coprime_abs_ne_zero_lem {b b' : OnePoint k} (h : b ≠ b') : IsCoprime X (core_arithmetic_eq_lem_236 b' 1 (matrix_linear_prop_of_mvpoly_poly_lem_16 b)) := by
  induction b using OnePoint.rec with
  | infty =>
    induction b' using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe c' => rw [core_arithmetic_eq_lem_4878, core_arithmetic_eq_lem_13370, one_comp]; exact isCoprime_one_right
  | coe c =>
    induction b' using OnePoint.rec with
    | infty =>
      have hX : reflect 1 (X : k[X]) = 1 := by
        rw [← pow_one (X : k[X]), reflect_monomial, revAt_le le_rfl, Nat.sub_self, pow_zero]
      rw [core_arithmetic_eq_zero_lem_1000, core_arithmetic_eq_lem_14330, reflect_sub, reflect_C, hX]
      exact ⟨C c, 1, by ring⟩
    | coe c' =>
      have hd : c' - c ≠ 0 := sub_ne_zero.2 fun e => h (by rw [e])
      rw [core_arithmetic_eq_zero_lem_1000, core_arithmetic_eq_lem_13370, sub_comp, X_comp, C_comp]
      refine ⟨-C (c' - c)⁻¹, C (c' - c)⁻¹, ?_⟩
      have e : -C (c' - c)⁻¹ * X + C (c' - c)⁻¹ * (X + C c' - C c) = C ((c' - c)⁻¹ * (c' - c)) := by
        simp only [C_mul, C_sub]; ring
      rw [e, inv_mul_cancel₀ hd, C_1]

theorem core_arithmetic_eq_lem_15982 (b : OnePoint k) (D : ℕ) (q : k[X]) : PolynomialRingsNs2168 b D 0 q := by
  rw [PolynomialRingsNs2168, pow_zero]; exact one_dvd _

theorem polynomial_rings_le_of_mvpoly_poly_lem_182 (b : OnePoint k) (D m : ℕ) : PolynomialRingsNs2168 b D m (0 : k[X]) := by
  rw [PolynomialRingsNs2168, abs_eq_zero_lem_226]; exact dvd_zero _

theorem PolynomialRingsNs2168.mono {b : OnePoint k} {D m m' : ℕ} {q : k[X]} (h : PolynomialRingsNs2168 b D m q) (hm : m' ≤ m) :
    PolynomialRingsNs2168 b D m' q :=
  (pow_dvd_pow X hm).trans h

theorem PolynomialRingsNs2168.core_arithmetic_prop_lem_12 {b : OnePoint k} {D m : ℕ} {p q : k[X]} (hp : PolynomialRingsNs2168 b D m p) (hq : PolynomialRingsNs2168 b D m q) :
    PolynomialRingsNs2168 b D m (p - q) := by
  rw [PolynomialRingsNs2168, abs_eq_lem_836]; exact dvd_sub hp hq

theorem PolynomialRingsNs2168.nat_deg_eq_lem {b : OnePoint k} {D m : ℕ} {q : k[X]} (a : k) (hq : PolynomialRingsNs2168 b D m q) : PolynomialRingsNs2168 b D m (C a * q) := by
  rw [PolynomialRingsNs2168, nat_deg_abs_le_lem_16]; exact hq.mul_left _

theorem PolynomialRingsNs2168.mul {b : OnePoint k} {D E m m' : ℕ} {p q : k[X]} (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ E)
    (hp : PolynomialRingsNs2168 b D m p) (hq : PolynomialRingsNs2168 b E m' q) : PolynomialRingsNs2168 b (D + E) (m + m') (p * q) := by
  rw [PolynomialRingsNs2168, core_arithmetic_eq_of_nat_deg_lem_12 b dp dq, pow_add]; exact mul_dvd_mul hp hq

theorem nat_deg_iff_lem_20 (b : OnePoint k) (m : ℕ) : PolynomialRingsNs2168 b m m (matrix_linear_prop_of_mvpoly_poly_lem_16 b ^ m) := by
  rw [PolynomialRingsNs2168, core_arithmetic_eq_of_nat_deg_lem_20 b (nat_deg_abs_le_lem_12 b), nat_deg_abs_le_lem_4]

private theorem nat_deg_eq_lem_180 (D : ℕ) (q : k[X]) : valPrimeSpectrumDef_6 OnePoint.infty D q = D - q.natDegree := rfl
private theorem core_arithmetic_dvd_lem_112 (c : k) (D : ℕ) (q : k[X]) : valPrimeSpectrumDef_6 (c : OnePoint k) D q = rootMultiplicity c q := rfl
private theorem core_arithmetic_dvd_lem_54 {p q : k[X]} (r : k[X]) (h : p ∣ q) : p.comp r ∣ q.comp r := by
  obtain ⟨s, rfl⟩ := h; exact ⟨s.comp r, mul_comp p s r⟩

theorem core_arithmetic_iff_of_nat_deg_lem {b : OnePoint k} {D m : ℕ} {q : k[X]} (h0 : q ≠ 0) (hq : q.natDegree ≤ D) :
    PolynomialRingsNs2168 b D m q ↔ m ≤ valPrimeSpectrumDef_6 b D q := by
  induction b using OnePoint.rec with
  | infty =>
    rw [PolynomialRingsNs2168, core_arithmetic_eq_lem_14330, nat_deg_eq_lem_180, X_pow_dvd_iff]
    constructor
    · intro H
      by_contra hlt
      have h1 := H (D - q.natDegree) (by omega)
      rw [coeff_reflect, revAt_le (by omega), Nat.sub_sub_self hq] at h1
      exact h0 (leadingCoeff_eq_zero.1 h1)
    · intro H d hd
      rw [coeff_reflect, revAt_le (by omega)]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  | coe c =>
    rw [PolynomialRingsNs2168, core_arithmetic_eq_lem_13370, core_arithmetic_dvd_lem_112, le_rootMultiplicity_iff h0]
    constructor
    · intro H
      have h1 := core_arithmetic_dvd_lem_54 (X - C c) H
      simpa [comp_assoc, X_pow_comp] using h1
    · intro H
      have h1 := core_arithmetic_dvd_lem_54 (X + C c) H
      simpa [pow_comp] using h1

theorem polynomial_rings_iff_lem_258 {b : OnePoint k} {D m : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) :
    PolynomialRingsNs2168 b D m q ↔ q = 0 ∨ m ≤ valPrimeSpectrumDef_6 b D q := by
  by_cases h0 : q = 0
  · subst h0; simp only [true_or, iff_true]; exact polynomial_rings_le_of_mvpoly_poly_lem_182 b D m
  · simp only [h0, false_or]; exact core_arithmetic_iff_of_nat_deg_lem h0 hq

theorem abelian_heights_eq_lem_828 (b : OnePoint k) {D E : ℕ} {p q : k[X]} (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ E)
    (hp : p ≠ 0) (hq : q ≠ 0) : valPrimeSpectrumDef_6 b (D + E) (p * q) = valPrimeSpectrumDef_6 b D p + valPrimeSpectrumDef_6 b E q := by
  induction b using OnePoint.rec <;>
    simp only [nat_deg_eq_lem_180, core_arithmetic_dvd_lem_112, natDegree_mul hp hq, rootMultiplicity_mul (mul_ne_zero hp hq)]
  omega

theorem PolynomialRingsNs2168.core_arithmetic_prop_lem_16 {b : OnePoint k} {D m : ℕ} {p q : k[X]} (hp : PolynomialRingsNs2168 b D m p) (hq : PolynomialRingsNs2168 b D m q)
    (hp' : ¬ PolynomialRingsNs2168 b D (m + 1) p) : ∃ a : k, PolynomialRingsNs2168 b D (m + 1) (q - C a * p) := by
  obtain ⟨p', tensor_liouville_eq_lem⟩ := hp
  obtain ⟨q', eq⟩ := hq
  have h0 : p'.coeff 0 ≠ 0 := fun h => hp' (by rw [PolynomialRingsNs2168, tensor_liouville_eq_lem, pow_succ]; exact mul_dvd_mul_left _ (X_dvd_iff.2 h))
  refine ⟨q'.coeff 0 / p'.coeff 0, ?_⟩
  have hx : X ∣ q' - C (q'.coeff 0 / p'.coeff 0) * p' := by
    rw [X_dvd_iff, coeff_sub, coeff_C_mul, div_mul_cancel₀ _ h0, sub_self]
  rw [PolynomialRingsNs2168, abs_eq_lem_836, nat_deg_abs_le_lem_16, tensor_liouville_eq_lem, eq, pow_succ,
    show X ^ m * q' - C (q'.coeff 0 / p'.coeff 0) * (X ^ m * p') =
      X ^ m * (q' - C (q'.coeff 0 / p'.coeff 0) * p') by ring]
  exact mul_dvd_mul_left _ hx

theorem PolynomialRingsNs2168.core_arithmetic_eq_lem_278 {b : OnePoint k} {D m : ℕ} {q : k[X]} (h : PolynomialRingsNs2168 b D m q) (h0 : q ≠ 0)
    (hq : q.natDegree ≤ D) : ∃ (e : ℕ) (r : k[X]), D = m + e ∧ r.natDegree ≤ e ∧ q = matrix_linear_prop_of_mvpoly_poly_lem_16 b ^ m * r := by
  have hm := (core_arithmetic_iff_of_nat_deg_lem h0 hq).1 h
  induction b using OnePoint.rec with
  | infty =>
    rw [nat_deg_eq_lem_180] at hm
    exact ⟨D - m, q, by omega, by omega, by rw [core_arithmetic_eq_lem_4878, one_pow, one_mul]⟩
  | coe c =>
    rw [core_arithmetic_dvd_lem_112, le_rootMultiplicity_iff h0] at hm
    obtain ⟨r, rfl⟩ := hm
    have hr : r ≠ 0 := right_ne_zero_of_mul h0
    have hd := natDegree_mul (pow_ne_zero m (X_sub_C_ne_zero c)) hr
    rw [natDegree_pow, natDegree_X_sub_C, mul_one] at hd
    exact ⟨D - m, r, by omega, by omega, by rw [core_arithmetic_eq_zero_lem_1000]⟩

theorem PolynomialRingsNs2168.core_arithmetic_prop_of_nat_deg_lem_4 {b b' : OnePoint k} (hb : b ≠ b') {m e m' : ℕ} {r : k[X]} (hr : r.natDegree ≤ e)
    (h : PolynomialRingsNs2168 b' (m + e) m' (matrix_linear_prop_of_mvpoly_poly_lem_16 b ^ m * r)) : PolynomialRingsNs2168 b' e m' r := by
  rw [PolynomialRingsNs2168, core_arithmetic_eq_of_nat_deg_lem_12 b' (nat_deg_le_lem_10 b m) hr, core_arithmetic_eq_of_nat_deg_lem_20 b' (nat_deg_abs_le_lem_12 b)] at h
  exact ((coprime_abs_ne_zero_lem hb).pow).dvd_of_dvd_mul_left h

def prodDef_8 (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : k[X] := ∏ v ∈ N, matrix_linear_prop_of_mvpoly_poly_lem_16 (b v) ^ m v

theorem nat_deg_sum_ne_zero_lem_8 (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : prodDef_8 m N b ≠ 0 := by
  exact Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (nat_deg_abs_le_lem_20 (b v)).ne_zero

theorem nat_deg_sum_le_lem_20 (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    (prodDef_8 m N b).natDegree ≤ ∑ v ∈ N, m v := by
  exact le_trans (natDegree_prod_le N _) (Finset.sum_le_sum fun v _ => nat_deg_le_lem_10 (b v) (m v))

theorem core_arithmetic_eq_lem_24302 (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    prodDef_8 (fun v => 2 * n v) N b = prodZmodDef_2 n N b := by
  refine Finset.prod_congr rfl fun v _ => ?_
  induction b v using OnePoint.rec with
  | infty => exact one_pow _
  | coe c => rfl

theorem sum_mem_lem_2040 (m : ι → ℕ) {N : Finset ι} (b : ι → OnePoint k) {v : ι} (core_arithmetic_eq_lem_15176 : v ∈ N) :
    PolynomialRingsNs2168 (b v) (∑ w ∈ N, m w) (m v) (prodDef_8 m N b) := by
  classical
  have h := PolynomialRingsNs2168.mul (nat_deg_le_lem_10 (b v) (m v)) (nat_deg_sum_le_lem_20 m (N.erase v) b) (nat_deg_iff_lem_20 (b v) (m v))
    (core_arithmetic_eq_lem_15982 (b v) _ (prodDef_8 m (N.erase v) b))
  rwa [add_zero, Finset.add_sum_erase N m core_arithmetic_eq_lem_15176, prodDef_8, Finset.mul_prod_erase N (fun w => matrix_linear_prop_of_mvpoly_poly_lem_16 (b w) ^ m w) core_arithmetic_eq_lem_15176] at h

theorem nat_deg_sum_exists_lem_4 (m : ι → ℕ) (b : ι → OnePoint k) (N : Finset ι) (hb : Set.InjOn b N) {D : ℕ}
    {q : k[X]} (h0 : q ≠ 0) (hq : q.natDegree ≤ D) (h : ∀ v ∈ N, PolynomialRingsNs2168 (b v) D (m v) q) :
    ∃ (e : ℕ) (r : k[X]), D = ∑ v ∈ N, m v + e ∧ r.natDegree ≤ e ∧ q = prodDef_8 m N b * r := by
  classical
  induction N using Finset.induction_on generalizing D q with
  | empty => exact ⟨D, q, by simp, hq, by simp [prodDef_8]⟩
  | insert a s ha ih =>
    obtain ⟨e1, r1, hD, hr1, rfl⟩ := (h a (Finset.mem_insert_self a s)).core_arithmetic_eq_lem_278 h0 hq
    have hb' : Set.InjOn b s := hb.mono (by simp)
    have h1 : ∀ w ∈ s, PolynomialRingsNs2168 (b w) e1 (m w) r1 := fun w hw => by
      have coeff_ne_zero_of_val_lem : b a ≠ b w := fun e => ha (by
        rw [hb (by simp) (by simp [hw]) e]; exact hw)
      have := h w (Finset.mem_insert_of_mem hw)
      rw [hD] at this
      exact PolynomialRingsNs2168.core_arithmetic_prop_of_nat_deg_lem_4 coeff_ne_zero_of_val_lem hr1 this
    obtain ⟨e, r, he, hr, rfl⟩ := ih hb' (right_ne_zero_of_mul h0) hr1 h1
    refine ⟨e, r, by rw [Finset.sum_insert ha]; omega, hr, ?_⟩
    simp only [prodDef_8, Finset.prod_insert ha, mul_assoc]

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs3556
