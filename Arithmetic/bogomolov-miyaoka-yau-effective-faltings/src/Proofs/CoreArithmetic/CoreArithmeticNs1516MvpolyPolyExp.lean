import Mathlib

noncomputable section

open PowerSeries Finset

namespace Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50.CoreArithmeticNs1516

section

variable {E : Type} [Field E] {v : AbsoluteValue E ℝ} {r : ℝ}

variable (v) in
private def mvpolyPolyExpDef (r : ℝ) (W : ℕ) (q : PowerSeries E) : ℝ :=
  ∑ k ∈ range (W + 1), v (coeff k q) * r ^ k

private theorem polynomial_rings_le_of_mvpoly_poly_lem_64 (hr : 0 ≤ r) (W : ℕ) (q : PowerSeries E) : 0 ≤ mvpolyPolyExpDef v r W q :=
  sum_nonneg fun k _ => mul_nonneg (v.nonneg _) (pow_nonneg hr k)

private theorem coeff_le_lem_8 (hr : 0 ≤ r) {W k : ℕ} (hk : k ≤ W) (q : PowerSeries E) :
    v (coeff k q) * r ^ k ≤ mvpolyPolyExpDef v r W q :=
  single_le_sum (f := fun k => v (coeff k q) * r ^ k) (fun k _ => mul_nonneg (v.nonneg _) (pow_nonneg hr k))
    (mem_range.mpr (by omega))

private theorem core_arithmetic_le_lem_3064 (hr : 0 ≤ r) {W W' : ℕ} (h : W ≤ W') (q : PowerSeries E) :
    mvpolyPolyExpDef v r W q ≤ mvpolyPolyExpDef v r W' q :=
  sum_le_sum_of_subset_of_nonneg (fun x hx => mem_range.mpr (by have := mem_range.mp hx; omega))
    fun k _ _ => mul_nonneg (v.nonneg _) (pow_nonneg hr k)

private theorem polynomial_rings_le_of_mvpoly_poly_lem_42 (hr : 0 ≤ r) (W : ℕ) (p q : PowerSeries E) :
    mvpolyPolyExpDef v r W (p + q) ≤ mvpolyPolyExpDef v r W p + mvpolyPolyExpDef v r W q := by
  unfold mvpolyPolyExpDef
  rw [← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (v.add_le _ _) (pow_nonneg hr k)

private theorem core_arithmetic_le_lem_4064 (W : ℕ) (q : PowerSeries E) : mvpolyPolyExpDef v r W (-q) = mvpolyPolyExpDef v r W q := by
  unfold mvpolyPolyExpDef
  simp only [map_neg, AbsoluteValue.map_neg]

private theorem core_arithmetic_le_lem_554 (hr : 0 ≤ r) (W : ℕ) (p q : PowerSeries E) :
    mvpolyPolyExpDef v r W (p - q) ≤ mvpolyPolyExpDef v r W p + mvpolyPolyExpDef v r W q := by
  rw [sub_eq_add_neg, ← core_arithmetic_le_lem_4064 (q := q)]
  exact polynomial_rings_le_of_mvpoly_poly_lem_42 hr W p (-q)

private theorem core_arithmetic_eq_lem_22748 (W : ℕ) (c : E) (q : PowerSeries E) :
    mvpolyPolyExpDef v r W (C c * q) = v c * mvpolyPolyExpDef v r W q := by
  unfold mvpolyPolyExpDef
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [coeff_C_mul, map_mul, mul_assoc]

private theorem sum_le_of_mvpoly_poly_lem_12 (hr : 0 ≤ r) (W : ℕ) {ι : Type} (s : Finset ι) (p : ι → PowerSeries E) :
    mvpolyPolyExpDef v r W (∑ i ∈ s, p i) ≤ ∑ i ∈ s, mvpolyPolyExpDef v r W (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpolyPolyExpDef]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (polynomial_rings_le_of_mvpoly_poly_lem_42 hr W _ _).trans (add_le_add_right ih _)

private theorem mvpoly_poly_supp_le_lem_122 (W : ℕ) : mvpolyPolyExpDef v r W 1 = 1 := by
  unfold mvpolyPolyExpDef
  rw [sum_range_succ']
  simp [coeff_one]

private theorem core_arithmetic_eq_lem_25204 (W : ℕ) (q : PowerSeries E) :
    mvpolyPolyExpDef v r (W + 1) (X * q) = r * mvpolyPolyExpDef v r W q := by
  unfold mvpolyPolyExpDef
  rw [sum_range_succ', mul_sum]
  simp only [coeff_succ_X_mul, coeff_zero_X_mul, map_zero, zero_mul, add_zero, pow_succ]
  exact sum_congr rfl fun k _ => by ring

private theorem coeff_eq_zero_lem_92 (q : PowerSeries E) : mvpolyPolyExpDef v r 0 (X * q) = 0 := by
  simp [mvpolyPolyExpDef, coeff_zero_X_mul]

private theorem core_arithmetic_le_lem_3510 (hr : 0 ≤ r) (W : ℕ) (q : PowerSeries E) :
    mvpolyPolyExpDef v r W (X * q) ≤ r * mvpolyPolyExpDef v r W q := by
  cases W with
  | zero => rw [coeff_eq_zero_lem_92]; exact mul_nonneg hr (polynomial_rings_le_of_mvpoly_poly_lem_64 hr _ _)
  | succ W =>
    rw [core_arithmetic_eq_lem_25204]
    exact mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_3064 hr (by omega) q) hr

private theorem core_arithmetic_le_lem_1624 (hr : 0 ≤ r) (W j : ℕ) (q : PowerSeries E) :
    mvpolyPolyExpDef v r W (X ^ j * q) ≤ r ^ j * mvpolyPolyExpDef v r W q := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
    exact (core_arithmetic_le_lem_3510 hr W _).trans (mul_le_mul_of_nonneg_left ih hr)

private theorem core_arithmetic_le_lem_1740 (hr : 0 ≤ r) (W : ℕ) {j : ℕ} (hj : 1 ≤ j) (q : PowerSeries E) :
    mvpolyPolyExpDef v r (W + 1) (X ^ j * q) ≤ r ^ j * mvpolyPolyExpDef v r W q := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [pow_succ', mul_assoc, core_arithmetic_eq_lem_25204, pow_succ', mul_assoc]
  exact mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_1624 hr W i q) hr

private theorem polynomial_rings_le_of_mvpoly_poly_lem_106 (hr : 0 ≤ r) (W : ℕ) (p q : PowerSeries E) :
    mvpolyPolyExpDef v r W (p * q) ≤ mvpolyPolyExpDef v r W p * mvpolyPolyExpDef v r W q := by
  unfold mvpolyPolyExpDef
  rw [sum_mul_sum]
  set g : ℕ → ℕ → ℝ := fun i j => (v (coeff i p) * r ^ i) * (v (coeff j q) * r ^ j) with hg
  have hg0 : ∀ i j, 0 ≤ g i j := fun i j =>
    mul_nonneg (mul_nonneg (v.nonneg _) (pow_nonneg hr i)) (mul_nonneg (v.nonneg _) (pow_nonneg hr j))
  calc ∑ k ∈ range (W + 1), v (coeff k (p * q)) * r ^ k
      ≤ ∑ k ∈ range (W + 1), ∑ i ∈ range (k + 1), g i (k - i) := by
        refine sum_le_sum fun k _ => ?_
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine (mul_le_mul_of_nonneg_right (v.sum_le _ _) (pow_nonneg hr k)).trans (le_of_eq ?_)
        rw [sum_mul]
        refine sum_congr rfl fun i hi => ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [hg, map_mul, show r ^ k = r ^ i * r ^ (k - i) by rw [← pow_add]; congr 1; omega]
        ring
    _ = ∑ i ∈ range (W + 1), ∑ k ∈ Ico i (W + 1), g i (k - i) := by
        simp only [range_eq_Ico]
        exact (sum_Ico_Ico_comm 0 (W + 1) fun i k => g i (k - i)).symm
    _ ≤ ∑ i ∈ range (W + 1), ∑ j ∈ range (W + 1), g i j := by
        refine sum_le_sum fun i hi => ?_
        rw [sum_Ico_eq_sum_range]
        simp only [Nat.add_sub_cancel_left]
        exact sum_le_sum_of_subset_of_nonneg (fun x hx => mem_range.mpr (by have := mem_range.mp hx; omega))
          fun j _ _ => hg0 i j

private theorem core_arithmetic_le_lem_4082 (hr : 0 ≤ r) (W : ℕ) {p q : PowerSeries E} (hp : constantCoeff p = 0)
    (hq : constantCoeff q = 0) : mvpolyPolyExpDef v r (W + 1) (p * q) ≤ mvpolyPolyExpDef v r W p * mvpolyPolyExpDef v r W q := by
  obtain ⟨p', rfl⟩ := X_dvd_iff.mpr hp
  obtain ⟨q', rfl⟩ := X_dvd_iff.mpr hq
  rw [show X * p' * (X * q') = X * (X * (p' * q')) by ring, core_arithmetic_eq_lem_25204]
  cases W with
  | zero => rw [coeff_eq_zero_lem_92, coeff_eq_zero_lem_92]; simp
  | succ W =>
    rw [core_arithmetic_eq_lem_25204, core_arithmetic_eq_lem_25204, core_arithmetic_eq_lem_25204]
    calc r * (r * mvpolyPolyExpDef v r W (p' * q'))
        ≤ r * (r * (mvpolyPolyExpDef v r W p' * mvpolyPolyExpDef v r W q')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (polynomial_rings_le_of_mvpoly_poly_lem_106 hr W p' q') hr) hr
      _ = r * mvpolyPolyExpDef v r W p' * (r * mvpolyPolyExpDef v r W q') := by ring

private theorem polynomial_rings_le_of_mvpoly_poly_lem_186 (hr : 0 ≤ r) (W n : ℕ) (p : PowerSeries E) :
    mvpolyPolyExpDef v r W (p ^ n) ≤ mvpolyPolyExpDef v r W p ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, mvpoly_poly_supp_le_lem_122]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (polynomial_rings_le_of_mvpoly_poly_lem_106 hr W _ _).trans
      (mul_le_mul_of_nonneg_right ih (polynomial_rings_le_of_mvpoly_poly_lem_64 hr W p))

private theorem core_arithmetic_le_lem_5588 (hr : 0 ≤ r) (W : ℕ) {p q : PowerSeries E} {x y : ℝ}
    (hp : mvpolyPolyExpDef v r W (p - 1) ≤ x) (hq : mvpolyPolyExpDef v r W (q - 1) ≤ y) :
    mvpolyPolyExpDef v r W (p * q - 1) ≤ (1 + x) * (1 + y) - 1 := by
  have h0p := polynomial_rings_le_of_mvpoly_poly_lem_64 (v := v) hr W (p - 1)
  have h0q := polynomial_rings_le_of_mvpoly_poly_lem_64 (v := v) hr W (q - 1)
  rw [show p * q - 1 = (p - 1) * (q - 1) + (p - 1) + (q - 1) by ring]
  calc mvpolyPolyExpDef v r W ((p - 1) * (q - 1) + (p - 1) + (q - 1))
      ≤ mvpolyPolyExpDef v r W (p - 1) * mvpolyPolyExpDef v r W (q - 1) + mvpolyPolyExpDef v r W (p - 1)
          + mvpolyPolyExpDef v r W (q - 1) :=
        (polynomial_rings_le_of_mvpoly_poly_lem_42 hr W _ _).trans (add_le_add_left ((polynomial_rings_le_of_mvpoly_poly_lem_42 hr W _ _).trans
          (add_le_add_left (polynomial_rings_le_of_mvpoly_poly_lem_106 hr W _ _) _)) _)
    _ ≤ x * y + x + y := by nlinarith
    _ = (1 + x) * (1 + y) - 1 := by ring

private theorem core_arithmetic_le_lem_660 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    (1 + x) ^ n - 1 ≤ x * (2 ^ n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ (1 + x) ^ n := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    rw [pow_succ, pow_succ]
    nlinarith

private theorem core_arithmetic_le_lem_4314 (hr : 0 ≤ r) (W : ℕ) {p : PowerSeries E} {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (hp : mvpolyPolyExpDef v r W (p - 1) ≤ x) (n : ℕ) : mvpolyPolyExpDef v r W (p ^ n - 1) ≤ x * 2 ^ n := by
  have key : mvpolyPolyExpDef v r W (p ^ n - 1) ≤ (1 + x) ^ n - 1 := by
    induction n with
    | zero => simp [mvpolyPolyExpDef]
    | succ n ih =>
      rw [pow_succ]
      exact (core_arithmetic_le_lem_5588 hr W ih hp).trans (le_of_eq (by ring))
  have := core_arithmetic_le_lem_660 hx0 hx1 n
  nlinarith

private theorem core_arithmetic_le_of_coeff_lem_8 {q : PowerSeries E} (hq : constantCoeff q = 1) {B c : ℝ}
    (hB : 0 < B) (hc : 2 ≤ c) (W : ℕ) (h_step_hyp_45578 : ∀ k ≤ W, v (coeff k q) ≤ B ^ k) :
    mvpolyPolyExpDef v (1 / (B * c)) W (q - 1) ≤ 2 / c := by
  have hc0 : 0 < c := by linarith
  unfold mvpolyPolyExpDef
  rw [sum_range_succ']
  have h0 : coeff 0 (q - 1) = 0 := by simp [hq]
  rw [h0, map_zero, zero_mul, add_zero]
  calc ∑ k ∈ range W, v (coeff (k + 1) (q - 1)) * (1 / (B * c)) ^ (k + 1)
      ≤ ∑ k ∈ range W, (1 / c) * (1 / 2) ^ k := by
        refine sum_le_sum fun k hk => ?_
        have hk' : k + 1 ≤ W := mem_range.mp hk
        simp only [map_sub, coeff_one, Nat.add_one_ne_zero, ↓reduceIte, sub_zero]
        calc v (coeff (k + 1) q) * (1 / (B * c)) ^ (k + 1) ≤ B ^ (k + 1) * (1 / (B * c)) ^ (k + 1) :=
              mul_le_mul_of_nonneg_right (h_step_hyp_45578 _ hk') (by positivity)
          _ = (1 / c) * (1 / c) ^ k := by rw [← mul_pow, ← pow_succ']; congr 1; field_simp
          _ ≤ (1 / c) * (1 / 2) ^ k := by
              gcongr
    _ = (1 / c) * ∑ k ∈ range W, (1 / 2 : ℝ) ^ k := by rw [mul_sum]
    _ ≤ (1 / c) * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le W) (by positivity)
    _ = 2 / c := by ring

end

private theorem core_arithmetic_prop_of_coeff_sum_lem_4 {E : Type} [Field E] (v : AbsoluteValue E ℝ) {ι : Type} (L : Finset ι) (h : ι → E) (w e f : ι → ℕ) (a b : ℕ)
    (Y Z : PowerSeries E) (B : ℝ) (h_mem_hyp_2608 : PowerSeries.constantCoeff Y = 1) (h_diff_hyp : PowerSeries.constantCoeff Z = 1)
    (hrel : Z ^ a - Y ^ b + ∑ i ∈ L, PowerSeries.C (h i) * PowerSeries.X ^ w i * Y ^ e i * Z ^ f i = 0)
    (hw : ∀ i ∈ L, 1 ≤ w i ∧ w i ≤ a * b) (hinj : Set.InjOn w L) (he : ∀ i ∈ L, e i ≤ b) (hf : ∀ i ∈ L, f i ≤ a)
    (hB : 0 < B) (hY : ∀ k, v (PowerSeries.coeff k Y) ≤ B ^ k) (IsConvexMeasureExistsPred82 : ∀ k ≤ a * b, v (PowerSeries.coeff k Z) ≤ B ^ k) (ha : 1 ≤ a) :
    ∑ i ∈ L, v (h i) * (1 / (B * (8 * 2 ^ a * 2 ^ b))) ^ w i ≤ 1 := by
  classical
  set t : ℝ := 2 ^ a with ht
  set u : ℝ := 2 ^ b with hu
  have polynomial_rings_eq_lem_2624 : 2 ≤ t := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
  have hu1 : 1 ≤ u := one_le_pow₀ (by norm_num)
  set c0 : ℝ := 8 * t * u with hc0
  have h_le_hyp_10988 : 2 ≤ c0 := by nlinarith
  set ρ : ℝ := 1 / (B * c0) with hρ
  have h_lt_hyp_894 : 0 ≤ ρ := by positivity
  have h_eq_zero_hyp_34 : mvpolyPolyExpDef v ρ (a * b) (Y - 1) ≤ 2 / c0 :=
    core_arithmetic_le_of_coeff_lem_8 h_mem_hyp_2608 hB h_le_hyp_10988 (a * b) fun k _ => hY k
  have h_step_hyp_50910 : mvpolyPolyExpDef v ρ (a * b) (Z - 1) ≤ 2 / c0 :=
    core_arithmetic_le_of_coeff_lem_8 h_diff_hyp hB h_le_hyp_10988 (a * b) IsConvexMeasureExistsPred82
  have nat_deg_lt_fld_2 : 0 ≤ 2 / c0 := by positivity
  have h_step_hyp_15080 : 2 / c0 ≤ 1 := by rw [div_le_one (by linarith)]; exact h_le_hyp_10988
  have hxu : 2 / c0 * u = 1 / (4 * t) := by rw [hc0]; field_simp; ring
  have hxt : 2 / c0 * t = 1 / (4 * u) := by rw [hc0]; field_simp; ring
  have h_step_hyp_27308 : 1 / (4 * t) ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h_step_hyp_22974 : 1 / (4 * u) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h_le_hyp_1480 : mvpolyPolyExpDef v ρ (a * b) (Y ^ b - 1) ≤ 2 / c0 * u :=
    core_arithmetic_le_lem_4314 h_lt_hyp_894 (a * b) nat_deg_lt_fld_2 h_step_hyp_15080 h_eq_zero_hyp_34 b
  have h_step_hyp_42240 : mvpolyPolyExpDef v ρ (a * b) (Z ^ a - 1) ≤ 2 / c0 * t :=
    core_arithmetic_le_lem_4314 h_lt_hyp_894 (a * b) nat_deg_lt_fld_2 h_step_hyp_15080 h_step_hyp_50910 a
  have hP : ∀ i ∈ L, mvpolyPolyExpDef v ρ (a * b) (Y ^ e i * Z ^ f i - 1) ≤ 1 / 2 := by
    intro i hi
    have h1 := core_arithmetic_le_lem_4314 h_lt_hyp_894 (a * b) nat_deg_lt_fld_2 h_step_hyp_15080 h_eq_zero_hyp_34 (e i)
    have h2 := core_arithmetic_le_lem_4314 h_lt_hyp_894 (a * b) nat_deg_lt_fld_2 h_step_hyp_15080 h_step_hyp_50910 (f i)
    have matrix_linear_eq_zero_lem_1192 : (2 : ℝ) ^ e i ≤ u := pow_le_pow_right₀ (by norm_num) (he i hi)
    have hf' : (2 : ℝ) ^ f i ≤ t := pow_le_pow_right₀ (by norm_num) (hf i hi)
    have hx1 : 2 / c0 * 2 ^ e i ≤ 1 / 8 := by
      calc 2 / c0 * 2 ^ e i ≤ 2 / c0 * u := mul_le_mul_of_nonneg_left matrix_linear_eq_zero_lem_1192 nat_deg_lt_fld_2
        _ ≤ 1 / 8 := by rw [hxu]; exact h_step_hyp_27308
    have hx2 : 2 / c0 * 2 ^ f i ≤ 1 / 4 := by
      calc 2 / c0 * 2 ^ f i ≤ 2 / c0 * t := mul_le_mul_of_nonneg_left hf' nat_deg_lt_fld_2
        _ ≤ 1 / 4 := by rw [hxt]; exact h_step_hyp_22974
    have h_step_hyp_8388 : 0 ≤ 2 / c0 * 2 ^ e i := by positivity
    have h_supp_mem_hyp_6 : 0 ≤ 2 / c0 * 2 ^ f i := by positivity
    refine (core_arithmetic_le_lem_5588 h_lt_hyp_894 (a * b) h1 h2).trans ?_
    nlinarith
  set S := ∑ i ∈ L, v (h i) * ρ ^ w i with hS
  set Φ : PowerSeries E := ∑ i ∈ L, C (h i) * X ^ w i with hΦ
  set D : PowerSeries E := ∑ i ∈ L, C (h i) * (X ^ w i * (Y ^ e i * Z ^ f i - 1)) with hD
  have h_mem_hyp_1606 : Φ = (Y ^ b - 1) - (Z ^ a - 1) - D := by
    have hsplit : ∑ i ∈ L, C (h i) * X ^ w i * Y ^ e i * Z ^ f i = Φ + D := by
      rw [hΦ, hD, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    linear_combination hrel - hsplit
  have hcoeff : ∀ i ∈ L, coeff (w i) Φ = h i := by
    intro i hi
    rw [hΦ, map_sum]
    simp only [coeff_C_mul_X_pow]
    rw [sum_eq_single i]
    · simp
    · intro j hj hji
      rw [ite_eq_right_iff]
      intro heq
      exact absurd (hinj hj hi heq.symm) hji
    · intro hi'
      exact absurd hi hi'
  have h_mem_hyp_1536 : S ≤ mvpolyPolyExpDef v ρ (a * b) Φ := by
    calc S = ∑ i ∈ L, v (coeff (w i) Φ) * ρ ^ w i := sum_congr rfl fun i hi => by rw [hcoeff i hi]
      _ = ∑ k ∈ L.image w, v (coeff k Φ) * ρ ^ k := (sum_image (f := fun k => v (coeff k Φ) * ρ ^ k) fun x hx y hy hxy => hinj hx hy hxy).symm
      _ ≤ mvpolyPolyExpDef v ρ (a * b) Φ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => mul_nonneg (v.nonneg _) (pow_nonneg h_lt_hyp_894 k)
        intro k hk
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
        exact mem_range.mpr (by have := (hw i hi).2; omega)
  have h_prod_le_hyp_10 : mvpolyPolyExpDef v ρ (a * b) D ≤ S / 2 := by
    calc mvpolyPolyExpDef v ρ (a * b) D
        ≤ ∑ i ∈ L, mvpolyPolyExpDef v ρ (a * b) (C (h i) * (X ^ w i * (Y ^ e i * Z ^ f i - 1))) :=
          sum_le_of_mvpoly_poly_lem_12 h_lt_hyp_894 _ _ _
      _ ≤ ∑ i ∈ L, v (h i) * ρ ^ w i * (1 / 2) := by
          refine sum_le_sum fun i hi => ?_
          rw [core_arithmetic_eq_lem_22748, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (v.nonneg _)
          exact (core_arithmetic_le_lem_1624 h_lt_hyp_894 _ _ _).trans
            (mul_le_mul_of_nonneg_left (hP i hi) (pow_nonneg h_lt_hyp_894 _))
      _ = S / 2 := by rw [hS, ← sum_mul]; ring
  have h_step_hyp_62454 : mvpolyPolyExpDef v ρ (a * b) Φ ≤ 2 / c0 * u + 2 / c0 * t + S / 2 := by
    rw [h_mem_hyp_1606]
    refine (core_arithmetic_le_lem_554 h_lt_hyp_894 _ _ _).trans ?_
    have := core_arithmetic_le_lem_554 (v := v) h_lt_hyp_894 (a * b) (Y ^ b - 1) (Z ^ a - 1)
    linarith
  have hS0 : 0 ≤ S := sum_nonneg fun i _ => mul_nonneg (v.nonneg _) (pow_nonneg h_lt_hyp_894 _)
  linarith

theorem core_arithmetic_prop_of_coeff_sum_lem_2 {E : Type} [Field E] (v : AbsoluteValue E ℝ) {ι : Type} (L : Finset ι) (h : ι → E) (w e f : ι → ℕ) (a b : ℕ)
    (Y Z : PowerSeries E) (B : ℝ) (h_mem_hyp_2608 : PowerSeries.constantCoeff Y = 1) (h_diff_hyp : PowerSeries.constantCoeff Z = 1)
    (hrel : Z ^ a - Y ^ b + ∑ i ∈ L, PowerSeries.C (h i) * PowerSeries.X ^ w i * Y ^ e i * Z ^ f i = 0)
    (hw : ∀ i ∈ L, 1 ≤ w i ∧ w i ≤ a * b) (hinj : Set.InjOn w L) (he : ∀ i ∈ L, e i ≤ b) (hf : ∀ i ∈ L, f i ≤ a)
    (hB : 0 < B) (hY : ∀ k, v (PowerSeries.coeff k Y) ≤ B ^ k) (IsConvexMeasureExistsPred82 : ∀ k ≤ a * b, v (PowerSeries.coeff k Z) ≤ B ^ k)
    (hva : 1 ≤ v a) (k : ℕ) : v (PowerSeries.coeff k Z) ≤ (B * 2 ^ (4 * a + 2 * b + 6)) ^ k := by
  classical
  have ha : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0
      norm_num at hva
    · exact h0
  have hS := core_arithmetic_prop_of_coeff_sum_lem_4 v L h w e f a b Y Z B h_mem_hyp_2608 h_diff_hyp hrel hw hinj he hf hB hY IsConvexMeasureExistsPred82 ha
  set t : ℝ := 2 ^ a with ht
  set u : ℝ := 2 ^ b with hu
  have polynomial_rings_eq_lem_2624 : 2 ≤ t := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
  have hu1 : 1 ≤ u := one_le_pow₀ (by norm_num)
  have hat : (a : ℝ) ≤ t := by
    rw [ht]
    exact_mod_cast (Nat.lt_two_pow_self).le
  set c0 : ℝ := 8 * t * u with hc0
  set c1 : ℝ := 64 * t ^ 4 * u ^ 2 with hc1
  have h_ne_zero_hyp_1604 : (2 : ℝ) ^ (4 * a + 2 * b + 6) = c1 := by
    rw [hc1, ht, hu, pow_add, pow_add, pow_mul', pow_mul']
    norm_num
    ring
  have h_le_hyp_13436 : 2 ≤ c1 := by
    have h1 : 1 ≤ t ^ 4 := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ u ^ 2 := one_le_pow₀ hu1
    have h3 : 1 ≤ t ^ 4 * u ^ 2 := one_le_mul_of_one_le_of_one_le h1 h2
    rw [hc1]
    linarith
  set ρ : ℝ := 1 / (B * c0) with hρ
  set r : ℝ := 1 / (B * c1) with hr
  have h_lt_hyp_894 : 0 ≤ ρ := by positivity
  have hr0 : 0 ≤ r := by positivity
  have h_ne_zero_hyp_1602 : c0 ≠ 0 := by positivity
  have h_ne_zero_hyp_1468 : c1 ≠ 0 := by positivity
  have h_exists_hyp_30 : B ≠ 0 := hB.ne'
  have h_exp_norm_lt_hyp : r = ρ * (c0 / c1) := by
    rw [hr, hρ]
    field_simp
  have polynomial_rings_eq_lem_1442 : 0 ≤ c0 / c1 := by positivity
  have polynomial_rings_eq_lem_774 : c0 / c1 ≤ 1 := by
    rw [div_le_one (by positivity), hc0, hc1]
    have h1 : 1 ≤ t ^ 3 * u := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hu1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * t * u)
    nlinarith
  have hH : ∑ i ∈ L, v (h i) * r ^ w i ≤ c0 / c1 := by
    calc ∑ i ∈ L, v (h i) * r ^ w i ≤ ∑ i ∈ L, v (h i) * ρ ^ w i * (c0 / c1) := by
          refine sum_le_sum fun i hi => ?_
          rw [h_exp_norm_lt_hyp, mul_pow, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (v.nonneg _)
          exact mul_le_mul_of_nonneg_left (pow_le_of_le_one polynomial_rings_eq_lem_1442 polynomial_rings_eq_lem_774 (by have := (hw i hi).1; omega))
            (pow_nonneg h_lt_hyp_894 _)
      _ = (∑ i ∈ L, v (h i) * ρ ^ w i) * (c0 / c1) := by rw [sum_mul]
      _ ≤ 1 * (c0 / c1) := mul_le_mul_of_nonneg_right hS polynomial_rings_eq_lem_1442
      _ = c0 / c1 := one_mul _
  have nat_deg_lt_fld_2 : 0 ≤ 2 / c1 := by positivity
  have h_step_hyp_15080 : 2 / c1 ≤ 1 := by rw [div_le_one (by linarith)]; exact h_le_hyp_13436
  have h_step_hyp_59806 : ∀ W, mvpolyPolyExpDef v r W (Y - 1) ≤ 2 / c1 := fun W =>
    core_arithmetic_le_of_coeff_lem_8 h_mem_hyp_2608 hB h_le_hyp_13436 W fun k _ => hY k
  set δ : PowerSeries E := Z - 1 with hδ
  set T : PowerSeries E := ∑ j ∈ range a, (Z ^ j - 1) with hT
  have prop_fld_1244 : constantCoeff δ = 0 := by rw [hδ, map_sub, h_diff_hyp, map_one, sub_self]
  have val_fld_2864 : constantCoeff T = 0 := by
    rw [hT, map_sum]
    exact sum_eq_zero fun j _ => by rw [map_sub, map_pow, h_diff_hyp, one_pow, map_one, sub_self]
  have coreArithmeticDef_2274 : C (a : E) * δ = (Y ^ b - 1) - δ * T - ∑ i ∈ L, C (h i) * X ^ w i * Y ^ e i * Z ^ f i := by
    have hg : (∑ j ∈ range a, Z ^ j) * (Z - 1) = Z ^ a - 1 := geom_sum_mul Z a
    have h_step_hyp_35408 : ∑ j ∈ range a, Z ^ j = T + C (a : E) := by
      rw [hT, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, map_natCast]
      ring
    rw [h_step_hyp_35408] at hg
    linear_combination hg + hrel
  set η : ℝ := 1 / (2 * t ^ 2) with hη
  have h_lt_hyp_1032 : 0 ≤ η := by positivity
  have h_step_hyp_27462 : η * t ^ 2 = 1 / 2 := by rw [hη]; field_simp
  have h_le_hyp_6070 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]
    nlinarith
  have hind : ∀ W, mvpolyPolyExpDef v r W δ ≤ η := by
    intro W
    induction W with
    | zero =>
      have : mvpolyPolyExpDef v r 0 δ = 0 := by simp [mvpolyPolyExpDef, prop_fld_1244]
      rw [this]
      exact h_lt_hyp_1032
    | succ W ih =>
      have h_eq_hyp_5894 : mvpolyPolyExpDef v r W T ≤ a * (η * t) := by
        refine (sum_le_of_mvpoly_poly_lem_12 hr0 W _ _).trans ?_
        calc ∑ j ∈ range a, mvpolyPolyExpDef v r W (Z ^ j - 1) ≤ ∑ j ∈ range a, η * t := by
              refine sum_le_sum fun j hj => ?_
              refine (core_arithmetic_le_lem_4314 hr0 W h_lt_hyp_1032 h_le_hyp_6070 ih j).trans ?_
              refine mul_le_mul_of_nonneg_left ?_ h_lt_hyp_1032
              exact pow_le_pow_right₀ (by norm_num) (mem_range.mp hj).le
          _ = a * (η * t) := by rw [sum_const, card_range, nsmul_eq_mul]
      have h_mem_hyp_3950 : mvpolyPolyExpDef v r (W + 1) (δ * T) ≤ η * (a * (η * t)) :=
        (core_arithmetic_le_lem_4082 hr0 W prop_fld_1244 val_fld_2864).trans
          (mul_le_mul ih h_eq_hyp_5894 (polynomial_rings_le_of_mvpoly_poly_lem_64 hr0 W T) h_lt_hyp_1032)
      have h_le_hyp_1480 : mvpolyPolyExpDef v r (W + 1) (Y ^ b - 1) ≤ 2 / c1 * u :=
        core_arithmetic_le_lem_4314 hr0 (W + 1) nat_deg_lt_fld_2 h_step_hyp_15080 (h_step_hyp_59806 (W + 1)) b
      have hYW : mvpolyPolyExpDef v r W Y ≤ 2 := by
        have := polynomial_rings_le_of_mvpoly_poly_lem_42 (v := v) hr0 W (Y - 1) 1
        rw [sub_add_cancel, mvpoly_poly_supp_le_lem_122] at this
        linarith [h_step_hyp_59806 W]
      have hZW : mvpolyPolyExpDef v r W Z ≤ 2 := by
        have := polynomial_rings_le_of_mvpoly_poly_lem_42 (v := v) hr0 W δ 1
        rw [hδ, sub_add_cancel, mvpoly_poly_supp_le_lem_122] at this
        linarith
      have hsum : mvpolyPolyExpDef v r (W + 1) (∑ i ∈ L, C (h i) * X ^ w i * Y ^ e i * Z ^ f i)
          ≤ c0 / c1 * (u * t) := by
        refine (sum_le_of_mvpoly_poly_lem_12 hr0 _ _ _).trans ?_
        calc ∑ i ∈ L, mvpolyPolyExpDef v r (W + 1) (C (h i) * X ^ w i * Y ^ e i * Z ^ f i)
            ≤ ∑ i ∈ L, v (h i) * r ^ w i * (u * t) := by
              refine sum_le_sum fun i hi => ?_
              rw [show C (h i) * X ^ w i * Y ^ e i * Z ^ f i = C (h i) * (X ^ w i * (Y ^ e i * Z ^ f i)) by ring,
                core_arithmetic_eq_lem_22748, mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (v.nonneg _)
              refine (core_arithmetic_le_lem_1740 hr0 W (hw i hi).1 _).trans ?_
              refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0 _)
              have h_diff_on_diff_hyp_14 : mvpolyPolyExpDef v r W (Y ^ e i) ≤ u :=
                (polynomial_rings_le_of_mvpoly_poly_lem_186 hr0 W _ _).trans ((pow_le_pow_left₀ (polynomial_rings_le_of_mvpoly_poly_lem_64 hr0 W Y) hYW _).trans
                  (pow_le_pow_right₀ (by norm_num) (he i hi)))
              have h_step_hyp_11460 : mvpolyPolyExpDef v r W (Z ^ f i) ≤ t :=
                (polynomial_rings_le_of_mvpoly_poly_lem_186 hr0 W _ _).trans ((pow_le_pow_left₀ (polynomial_rings_le_of_mvpoly_poly_lem_64 hr0 W Z) hZW _).trans
                  (pow_le_pow_right₀ (by norm_num) (hf i hi)))
              exact (polynomial_rings_le_of_mvpoly_poly_lem_106 hr0 W _ _).trans
                (mul_le_mul h_diff_on_diff_hyp_14 h_step_hyp_11460 (polynomial_rings_le_of_mvpoly_poly_lem_64 hr0 W _) (by linarith))
          _ = (∑ i ∈ L, v (h i) * r ^ w i) * (u * t) := by rw [sum_mul]
          _ ≤ c0 / c1 * (u * t) := mul_le_mul_of_nonneg_right hH (by positivity)
      have h_eq_hyp_1326 : v (a : E) * mvpolyPolyExpDef v r (W + 1) δ ≤ 2 / c1 * u + η * (a * (η * t)) + c0 / c1 * (u * t) := by
        rw [← core_arithmetic_eq_lem_22748, coreArithmeticDef_2274]
        have h1 := core_arithmetic_le_lem_554 (v := v) hr0 (W + 1) (Y ^ b - 1 - δ * T)
          (∑ i ∈ L, C (h i) * X ^ w i * Y ^ e i * Z ^ f i)
        have h2 := core_arithmetic_le_lem_554 (v := v) hr0 (W + 1) (Y ^ b - 1) (δ * T)
        linarith
      have e1 : 2 / c1 * u = η * (1 / (16 * t ^ 2 * u)) := by rw [hη, hc1]; field_simp; ring
      have e2 : c0 / c1 * (u * t) = η / 4 := by rw [hη, hc0, hc1]; field_simp; ring
      have matrix_linear_eq_lem_9940 : η * (a * (η * t)) ≤ η / 2 := by
        have h1 : η * (a * (η * t)) ≤ η * (t * (η * t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hat (by positivity)) h_lt_hyp_1032
        have h2 : η * (t * (η * t)) = η * (η * t ^ 2) := by ring
        rw [h2, h_step_hyp_27462] at h1
        linarith
      have matrix_linear_eq_lem_662 : 1 / (16 * t ^ 2 * u) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have hnum : 2 / c1 * u + η * (a * (η * t)) + c0 / c1 * (u * t) ≤ η := by
        rw [e1, e2]
        have := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_662 h_lt_hyp_1032
        linarith
      have h_eq_hyp_6932 := polynomial_rings_le_of_mvpoly_poly_lem_64 (v := v) hr0 (W + 1) δ
      have hle := le_mul_of_one_le_left h_eq_hyp_6932 hva
      linarith
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [coeff_zero_eq_constantCoeff_apply, h_diff_hyp]
  · have h_eq_hyp_9468 : coeff k Z = coeff k δ := by
      rw [hδ, map_sub, coeff_one]
      simp [hk.ne']
    have h1 : v (coeff k Z) * r ^ k ≤ 1 := by
      rw [h_eq_hyp_9468]
      exact ((coeff_le_lem_8 hr0 le_rfl δ).trans (hind k)).trans h_le_hyp_6070
    rw [h_ne_zero_hyp_1604]
    rw [hr, one_div_pow, mul_one_div, div_le_one (by positivity)] at h1
    exact h1

end Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50.CoreArithmeticNs1516
