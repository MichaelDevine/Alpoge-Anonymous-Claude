module
public import Proofs.AbelianHeights.CorollariesAbsLePred108

public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine
open scoped WithZero

section Values

variable {K : Type} [Field K] {v : Valuation K ℤᵐ⁰} {γ : ℤᵐ⁰}

private structure AbelianHeightsValuesNs (v : Valuation K ℤᵐ⁰) (γ : ℤᵐ⁰) : Prop where
  ne_zero : γ ≠ 0
  lt_one : γ < 1
  step : ∀ (z : K) (k : ℕ), v z < γ ^ k → v z ≤ γ ^ (k + 1)

private lemma AbelianHeightsValuesNs.convex_measure_le_lem_766 (hγ : AbelianHeightsValuesNs v γ) {i j : ℕ} (hij : i < j) : γ ^ j < γ ^ i :=
  pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.mpr hγ.ne_zero) hγ.lt_one hij

private lemma AbelianHeightsValuesNs.mono (hγ : AbelianHeightsValuesNs v γ) {a : K} {i j : ℕ} (ha : v a ≤ γ ^ i)
    (hij : j ≤ i) : v a ≤ γ ^ j := by
  rcases hij.eq_or_lt with rfl | h
  · exact ha
  · exact ha.trans (hγ.convex_measure_le_lem_766 h).le

private lemma abs_le_lem_2238 {a b : K} {i j : ℕ} (ha : v a ≤ γ ^ i) (hb : v b ≤ γ ^ j) :
    v (a * b) ≤ γ ^ (i + j) := by
  rw [map_mul, pow_add]
  exact mul_le_mul' ha hb

private lemma abs_prod_le_lem_16 {a : K} {i : ℕ} (ha : v a ≤ γ ^ i) (n : ℕ) :
    v (a ^ n) ≤ γ ^ (i * n) := by
  rw [map_pow, pow_mul]
  exact pow_le_pow_left₀ zero_le ha n

private lemma abelian_heights_le_lem_746 {a c : K} {i : ℕ} (hc : v c ≤ 1) (ha : v a ≤ γ ^ i) :
    v (c * a) ≤ γ ^ i := by
  rw [map_mul]
  calc v c * v a ≤ 1 * γ ^ i := mul_le_mul' hc ha
    _ = γ ^ i := one_mul _

private lemma AbelianHeightsValuesNs.add (hγ : AbelianHeightsValuesNs v γ) {a b : K} {i j : ℕ} (ha : v a ≤ γ ^ i)
    (hb : v b ≤ γ ^ j) : v (a + b) ≤ γ ^ min i j :=
  v.map_add_le (hγ.mono ha (min_le_left _ _)) (hγ.mono hb (min_le_right _ _))

private lemma AbelianHeightsValuesNs.core_arithmetic_prop_lem_12 (hγ : AbelianHeightsValuesNs v γ) {a b : K} {i j : ℕ} (ha : v a ≤ γ ^ i)
    (hb : v b ≤ γ ^ j) : v (a - b) ≤ γ ^ min i j :=
  v.map_sub_le (hγ.mono ha (min_le_left _ _)) (hγ.mono hb (min_le_right _ _))

private lemma AbelianHeightsValuesNs.matrix_linear_exists_of_poly_lem (hγ : AbelianHeightsValuesNs v γ) {a : K} {n m k : ℕ} (ha : v (a ^ n) ≤ γ ^ m)
    (hm : n * k < m) : v a ≤ γ ^ (k + 1) := by
  apply hγ.step
  by_contra h
  push Not at h
  have h1 : (γ ^ k) ^ n ≤ v a ^ n := pow_le_pow_left₀ zero_le h n
  rw [← pow_mul, ← map_pow, mul_comm] at h1
  exact absurd (h1.trans ha) (not_le.mpr (hγ.convex_measure_le_lem_766 hm))

private lemma abelian_heights_le_lem_114 (matrix_linear_eq_lem_4296 : v 2 = 1) {y y' : K} {k : ℕ} (h₁ : v (y' + y) ≤ γ ^ k)
    (h₂ : v (y' - y) ≤ γ ^ k) : v y ≤ γ ^ k := by
  have h := v.map_sub_le h₁ h₂
  rwa [show y' + y - (y' - y) = 2 * y by ring, map_mul, matrix_linear_eq_lem_4296, one_mul] at h

private lemma abelian_heights_lt_lem_96 (v : Valuation K ℤᵐ⁰) {z₀ : K} (hz₀ : z₀ ≠ 0) (core_arithmetic_eq_lem_15176 : v z₀ < 1) :
    ∃ n : ℤ, n < 0 ∧ AbelianHeightsValuesNs v (WithZero.exp n) := by
  have coeff_ne_zero_of_val_lem : v z₀ ≠ 0 := (Valuation.ne_zero_iff v).mpr hz₀
  have diff_on_diff_exists_lem_8 : WithZero.log (v z₀) < 0 := by
    rw [← WithZero.exp_lt_exp, WithZero.exp_log coeff_ne_zero_of_val_lem, WithZero.exp_zero]
    exact core_arithmetic_eq_lem_15176
  obtain ⟨n, ⟨π, nat_deg_lt_fld_2, hπ, hn⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun n : ℤ => ∃ z : K, z ≠ 0 ∧ v z = WithZero.exp n ∧ n < 0)
    ⟨0, fun _ ⟨_, _, _, h⟩ => h.le⟩
    ⟨WithZero.log (v z₀), z₀, hz₀, (WithZero.exp_log coeff_ne_zero_of_val_lem).symm, diff_on_diff_exists_lem_8⟩
  refine ⟨n, hn, WithZero.exp_ne_zero, ?_, ?_⟩
  · rw [← WithZero.exp_zero]
    exact WithZero.exp_lt_exp.mpr hn
  intro z k hz
  by_cases h_step_hyp_21172 : z = 0
  · simp [h_step_hyp_21172]
  set w := z / π ^ k with hw
  have hw0 : w ≠ 0 := div_ne_zero h_step_hyp_21172 (pow_ne_zero _ nat_deg_lt_fld_2)
  have hvw : v w = WithZero.exp (WithZero.log (v w)) :=
    (WithZero.exp_log ((Valuation.ne_zero_iff v).mpr hw0)).symm
  have h_step_hyp_30824 : v z = WithZero.exp (WithZero.log (v w) + k • n) := by
    rw [show z = w * π ^ k by rw [hw, div_mul_cancel₀ _ (pow_ne_zero _ nat_deg_lt_fld_2)], map_mul, map_pow,
      hvw, hπ]
    simp
  rw [h_step_hyp_30824, ← WithZero.exp_nsmul] at hz
  rw [h_step_hyp_30824, ← WithZero.exp_nsmul]
  have hm : WithZero.log (v w) < 0 := by
    have := WithZero.exp_lt_exp.mp hz
    omega
  have := hmax _ ⟨w, hw0, hvw, hm⟩
  apply WithZero.exp_le_exp.mpr
  rw [add_smul, one_smul]
  linarith

end Values

section CoreArithmeticNs2430

variable {K : Type} [Field K] {A B : K}

private lemma abelian_heights_exists_lem_88 (x y : K) : (IsAbsLePred108 A B).toAffine.negY x y = -y := by
  simp [IsAbsLePred108]

private lemma abelian_heights_eq_lem_1354 [DecidableEq K] {x₁ y₁ x₂ y₂ x₃ y₃ : K}
    {h₁ : (IsAbsLePred108 A B).toAffine.Nonsingular x₁ y₁}
    {h₂ : (IsAbsLePred108 A B).toAffine.Nonsingular x₂ y₂}
    {h₃ : (IsAbsLePred108 A B).toAffine.Nonsingular x₃ y₃}
    (h : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ + Point.some x₃ y₃ h₃ = 0) :
    ∃ ℓ : K, x₁ + x₂ + x₃ = ℓ ^ 2 ∧ y₂ - y₁ = ℓ * (x₂ - x₁) ∧ y₃ - y₁ = ℓ * (x₃ - x₁) ∧
      (x₁ = x₂ → y₁ = y₂ → 2 * ℓ * y₁ = 3 * x₁ ^ 2 + A) := by
  have e₃ := eq_neg_of_add_eq_zero_right h
  by_cases hxy : x₁ = x₂ ∧ y₁ = (IsAbsLePred108 A B).toAffine.negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.1 hxy.2, neg_zero] at e₃
    exact absurd e₃ (by simp)
  rw [Point.add_some hxy, Point.neg_some, Point.some.injEq] at e₃
  obtain ⟨rfl, rfl⟩ := e₃
  refine ⟨(IsAbsLePred108 A B).toAffine.slope x₁ x₂ y₁ y₂, ?_, ?_, ?_, ?_⟩
  · simp [IsAbsLePred108]
  · by_cases hx : x₁ = x₂
    · have hy := Y_eq_of_Y_ne h₁.1 h₂.1 hx (fun h => hxy ⟨hx, h⟩)
      subst hx hy
      ring
    · rw [slope_of_X_ne hx]
      field_simp [sub_ne_zero.mpr hx]
      ring
  · simp [Affine.addY, IsAbsLePred108]
  · intro hx hy
    subst hx hy
    have coeff_ne_zero_of_val_lem : y₁ ≠ (IsAbsLePred108 A B).toAffine.negY x₁ y₁ := fun h => hxy ⟨rfl, h⟩
    rw [slope_of_Y_ne rfl coeff_ne_zero_of_val_lem]
    have h2 : y₁ - (IsAbsLePred108 A B).toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr coeff_ne_zero_of_val_lem
    rw [abelian_heights_exists_lem_88] at h2 ⊢
    have hy0 : y₁ ≠ 0 := fun h0 => h2 (by rw [h0]; ring)
    have htwo : (2 : K) ≠ 0 := fun h0 => h2 (by rw [sub_neg_eq_add, ← two_mul, h0, zero_mul])
    simp only [IsAbsLePred108]
    field_simp
    linear_combination (3 * x₁ ^ 2 + A) * inv_mul_cancel₀ htwo

private lemma abelian_heights_le_lem_336 [DecidableEq K] {v : Valuation K ℤᵐ⁰} {γ : ℤᵐ⁰}
    (hγ : AbelianHeightsValuesNs v γ) (h_log_le_hyp_782 : v 3 = 1) (hA : v A < 1) {P : (IsAbsLePred108 A B).toAffine.Point}
    (hP : IsAbsPropPred54 v P) :
    ∃ x y : K, ∃ h : (IsAbsLePred108 A B).toAffine.Nonsingular x y, P = .some x y h ∧
      v x ≤ γ ^ 1 ∧ v y ≤ γ ^ 1 ∧ y ^ 2 = x ^ 3 + A * x + B := by
  rcases P with _ | ⟨x, y, h⟩
  · exact hP.elim
  obtain ⟨-, hy, hb⟩ := hP
  have h_eq_hyp_4680 : v (3 * x ^ 2) < 1 := by
    have := Valuation.map_sub v (3 * x ^ 2 + A) A
    rw [add_sub_cancel_right] at this
    exact this.trans_lt (max_lt hb hA)
  have hx : v x < 1 := by
    rw [map_mul, h_log_le_hyp_782, one_mul, map_pow] at h_eq_hyp_4680
    by_contra hx
    exact absurd h_eq_hyp_4680 (not_lt.mpr (one_le_pow₀ (not_lt.mp hx)))
  refine ⟨x, y, h, rfl, hγ.step x 0 (by simpa using hx), hγ.step y 0 (by simpa using hy), ?_⟩
  have he := (equation_iff x y).mp h.1
  simp only [IsAbsLePred108] at he
  linear_combination he

private lemma abelian_heights_not_lem_8 [DecidableEq K] {v : Valuation K ℤᵐ⁰} {γ : ℤᵐ⁰}
    (hγ : AbelianHeightsValuesNs v γ) (matrix_linear_eq_lem_4296 : v 2 = 1) (h_log_le_hyp_782 : v 3 = 1) (hA : v A < 1)
    (h_step_hyp_26672 : ¬ (v A ≤ γ ^ 4 ∧ v B ≤ γ ^ 6)) (P : (IsAbsLePred108 A B).toAffine.Point)
    (h₁ : IsAbsPropPred54 v P) (h₂ : IsAbsPropPred54 v (2 • P))
    (h₃ : IsAbsPropPred54 v (3 • P)) (h₄ : IsAbsPropPred54 v (4 • P)) : False := by
  obtain ⟨x₁, y₁, n₁, e₁, hx₁, hy₁, c₁⟩ := abelian_heights_le_lem_336 hγ h_log_le_hyp_782 hA h₁
  obtain ⟨x₂, y₂, n₂, e₂, hx₂, hy₂, c₂⟩ := abelian_heights_le_lem_336 hγ h_log_le_hyp_782 hA h₂
  obtain ⟨x₃, y₃, n₃, e₃, hx₃, -, -⟩ := abelian_heights_le_lem_336 hγ h_log_le_hyp_782 hA h₃
  obtain ⟨x₄, y₄, n₄, e₄, h_dvd_hyp_48, -, -⟩ := abelian_heights_le_lem_336 hγ h_log_le_hyp_782 hA h₄
  have k₁ : P + P + -(2 • P) = 0 := by abel
  have k₂ : P + 2 • P + -(3 • P) = 0 := by abel
  have k₃ : 2 • P + 2 • P + -(4 • P) = 0 := by abel
  rw [e₂, e₁, Point.neg_some] at k₁
  rw [e₃, e₂, e₁, Point.neg_some] at k₂
  rw [e₄, e₂, Point.neg_some] at k₃
  obtain ⟨h_step_hyp_39910, s₁, -, l₁, t₁⟩ := abelian_heights_eq_lem_1354 k₁
  obtain ⟨h_step_hyp_44876, s₂, l₂, -, -⟩ := abelian_heights_eq_lem_1354 k₂
  obtain ⟨h_step_hyp_20742, s₃, -, -, t₃⟩ := abelian_heights_eq_lem_1354 k₃
  rw [abelian_heights_exists_lem_88] at l₁
  have t₁' := t₁ rfl rfl
  have h_eq_hyp_7816 := t₃ rfl rfl
  have hℓ₁ : v h_step_hyp_39910 ≤ γ ^ 1 := hγ.matrix_linear_exists_of_poly_lem (n := 2) (m := 1) (k := 0)
    (by rw [← s₁]; exact hγ.mono (hγ.add (hγ.add hx₁ hx₁) hx₂) (by norm_num)) (by norm_num)
  have hℓ₂ : v h_step_hyp_44876 ≤ γ ^ 1 := hγ.matrix_linear_exists_of_poly_lem (n := 2) (m := 1) (k := 0)
    (by rw [← s₂]; exact hγ.mono (hγ.add (hγ.add hx₁ hx₂) hx₃) (by norm_num)) (by norm_num)
  have h_le_hyp_15344 : v h_step_hyp_20742 ≤ γ ^ 1 := hγ.matrix_linear_exists_of_poly_lem (n := 2) (m := 1) (k := 0)
    (by rw [← s₃]; exact hγ.mono (hγ.add (hγ.add hx₂ hx₂) h_dvd_hyp_48) (by norm_num)) (by norm_num)
  have eA : A = 2 * h_step_hyp_39910 * y₁ - 3 * x₁ ^ 2 := by linear_combination -t₁'
  have eB : B = y₁ ^ 2 - x₁ ^ 3 - A * x₁ := by linear_combination -c₁
  have coreArithmeticDef_1410 : y₂ + y₁ = -(h_step_hyp_39910 * (x₂ - x₁)) := by linear_combination -l₁
  have hA2 : v A ≤ γ ^ 2 := by
    rw [eA]
    exact hγ.mono (hγ.core_arithmetic_prop_lem_12 (abs_le_lem_2238 (abelian_heights_le_lem_746 matrix_linear_eq_lem_4296.le hℓ₁) hy₁)
      (abelian_heights_le_lem_746 h_log_le_hyp_782.le (abs_prod_le_lem_16 hx₁ 2))) (by norm_num)
  have val_fld_2436 : v B ≤ γ ^ 2 := by
    rw [eB]
    exact hγ.mono (hγ.core_arithmetic_prop_lem_12 (hγ.core_arithmetic_prop_lem_12 (abs_prod_le_lem_16 hy₁ 2) (abs_prod_le_lem_16 hx₁ 3)) (abs_le_lem_2238 hA2 hx₁))
      (by norm_num)
  have val_fld_5392 : v B ≤ γ ^ 3 := by
    by_contra val_fld_5392
    have hp : v (y₂ + y₁) ≤ γ ^ 2 := by
      rw [coreArithmeticDef_1410, Valuation.map_neg]
      exact hγ.mono (abs_le_lem_2238 hℓ₁ (hγ.core_arithmetic_prop_lem_12 hx₂ hx₁)) (by norm_num)
    have hm : v (y₂ - y₁) ≤ γ ^ 2 := by
      rw [l₂]
      exact hγ.mono (abs_le_lem_2238 hℓ₂ (hγ.core_arithmetic_prop_lem_12 hx₂ hx₁)) (by norm_num)
    have hy : v y₁ ≤ γ ^ 2 := abelian_heights_le_lem_114 matrix_linear_eq_lem_4296 hp hm
    exact val_fld_5392 (by
      rw [eB]
      exact hγ.mono (hγ.core_arithmetic_prop_lem_12 (hγ.core_arithmetic_prop_lem_12 (abs_prod_le_lem_16 hy 2) (abs_prod_le_lem_16 hx₁ 3)) (abs_le_lem_2238 hA2 hx₁))
        (by norm_num))
  have h_le_hyp_10108 : v y₁ ≤ γ ^ 2 := by
    refine hγ.matrix_linear_exists_of_poly_lem (n := 2) (m := 3) (k := 1) ?_ (by norm_num)
    rw [c₁]
    exact hγ.mono (hγ.add (hγ.add (abs_prod_le_lem_16 hx₁ 3) (abs_le_lem_2238 hA2 hx₁)) val_fld_5392) (by norm_num)
  have h_le_hyp_9840 : v y₂ ≤ γ ^ 2 := by
    refine hγ.matrix_linear_exists_of_poly_lem (n := 2) (m := 3) (k := 1) ?_ (by norm_num)
    rw [c₂]
    exact hγ.mono (hγ.add (hγ.add (abs_prod_le_lem_16 hx₂ 3) (abs_le_lem_2238 hA2 hx₂)) val_fld_5392) (by norm_num)
  by_cases hT : v A ≤ γ ^ 3 ∧ v B ≤ γ ^ 4
  · obtain ⟨val_fld_2980, val_fld_3474⟩ := hT
    have h_eq_hyp_6694 : v x₁ ≤ γ ^ 2 := by
      refine hγ.matrix_linear_exists_of_poly_lem (n := 3) (m := 4) (k := 1) ?_ (by norm_num)
      rw [show x₁ ^ 3 = y₁ ^ 2 - A * x₁ - B by linear_combination -c₁]
      exact hγ.mono (hγ.core_arithmetic_prop_lem_12 (hγ.core_arithmetic_prop_lem_12 (abs_prod_le_lem_16 h_le_hyp_10108 2) (abs_le_lem_2238 val_fld_2980 hx₁)) val_fld_3474) (by norm_num)
    have hx₂' : v x₂ ≤ γ ^ 2 := by
      refine hγ.matrix_linear_exists_of_poly_lem (n := 3) (m := 4) (k := 1) ?_ (by norm_num)
      rw [show x₂ ^ 3 = y₂ ^ 2 - A * x₂ - B by linear_combination -c₂]
      exact hγ.mono (hγ.core_arithmetic_prop_lem_12 (hγ.core_arithmetic_prop_lem_12 (abs_prod_le_lem_16 h_le_hyp_9840 2) (abs_le_lem_2238 val_fld_2980 hx₂)) val_fld_3474) (by norm_num)
    by_cases val_fld_2448 : v B ≤ γ ^ 5
    ·
      have hy : v y₁ ≤ γ ^ 3 := by
        refine hγ.matrix_linear_exists_of_poly_lem (n := 2) (m := 5) (k := 2) ?_ (by norm_num)
        rw [c₁]
        exact hγ.mono (hγ.add (hγ.add (abs_prod_le_lem_16 h_eq_hyp_6694 3) (abs_le_lem_2238 val_fld_2980 h_eq_hyp_6694)) val_fld_2448) (by norm_num)
      have val_fld_5760 : v A ≤ γ ^ 4 := by
        rw [eA]
        exact hγ.mono (hγ.core_arithmetic_prop_lem_12 (abs_le_lem_2238 (abelian_heights_le_lem_746 matrix_linear_eq_lem_4296.le hℓ₁) hy)
          (abelian_heights_le_lem_746 h_log_le_hyp_782.le (abs_prod_le_lem_16 h_eq_hyp_6694 2))) (by norm_num)
      refine h_step_hyp_26672 ⟨val_fld_5760, ?_⟩
      rw [eB]
      exact hγ.mono (hγ.core_arithmetic_prop_lem_12 (hγ.core_arithmetic_prop_lem_12 (abs_prod_le_lem_16 hy 2) (abs_prod_le_lem_16 h_eq_hyp_6694 3)) (abs_le_lem_2238 val_fld_5760 h_eq_hyp_6694))
        (by norm_num)
    ·
      have hp : v (y₂ + y₁) ≤ γ ^ 3 := by
        rw [coreArithmeticDef_1410, Valuation.map_neg]
        exact hγ.mono (abs_le_lem_2238 hℓ₁ (hγ.core_arithmetic_prop_lem_12 hx₂' h_eq_hyp_6694)) (by norm_num)
      have hm : v (y₂ - y₁) ≤ γ ^ 3 := by
        rw [l₂]
        exact hγ.mono (abs_le_lem_2238 hℓ₂ (hγ.core_arithmetic_prop_lem_12 hx₂' h_eq_hyp_6694)) (by norm_num)
      have hy : v y₁ ≤ γ ^ 3 := abelian_heights_le_lem_114 matrix_linear_eq_lem_4296 hp hm
      exact val_fld_2448 (by
        rw [eB]
        exact hγ.mono (hγ.core_arithmetic_prop_lem_12 (hγ.core_arithmetic_prop_lem_12 (abs_prod_le_lem_16 hy 2) (abs_prod_le_lem_16 h_eq_hyp_6694 3)) (abs_le_lem_2238 val_fld_2980 h_eq_hyp_6694))
          (by norm_num))
  ·
    apply hT
    have u₁ : v (3 * x₁ ^ 2 + A) ≤ γ ^ 3 := by
      rw [← t₁']
      exact hγ.mono (abs_le_lem_2238 (abelian_heights_le_lem_746 matrix_linear_eq_lem_4296.le hℓ₁) h_le_hyp_10108) (by norm_num)
    have tensorLiouvilleDef_56 : v (3 * x₂ ^ 2 + A) ≤ γ ^ 3 := by
      rw [← h_eq_hyp_7816]
      exact hγ.mono (abs_le_lem_2238 (abelian_heights_le_lem_746 matrix_linear_eq_lem_4296.le h_le_hyp_15344) h_le_hyp_9840) (by norm_num)
    have linear_recurrence_exists_lem_38 : x₂ = h_step_hyp_39910 ^ 2 - 2 * x₁ := by linear_combination s₁
    have core_arithmetic_eq_lem_2660 : 3 * (3 * x₁ ^ 2) = (3 * x₂ ^ 2 + A) - (3 * x₁ ^ 2 + A) - 3 * h_step_hyp_39910 ^ 4
        + 2 * (2 * (3 * (h_step_hyp_39910 ^ 2 * x₁))) := by
      linear_combination (-3 * (x₂ + h_step_hyp_39910 ^ 2 - 2 * x₁)) * linear_recurrence_exists_lem_38
    have h_eq_hyp_32 : v (x₁ ^ 2) ≤ γ ^ 3 := by
      have := hγ.add (hγ.core_arithmetic_prop_lem_12 (hγ.core_arithmetic_prop_lem_12 tensorLiouvilleDef_56 u₁) (abelian_heights_le_lem_746 h_log_le_hyp_782.le (abs_prod_le_lem_16 hℓ₁ 4)))
        (abelian_heights_le_lem_746 matrix_linear_eq_lem_4296.le (abelian_heights_le_lem_746 matrix_linear_eq_lem_4296.le (abelian_heights_le_lem_746 h_log_le_hyp_782.le
          (abs_le_lem_2238 (abs_prod_le_lem_16 hℓ₁ 2) hx₁))))
      rw [← core_arithmetic_eq_lem_2660, map_mul, h_log_le_hyp_782, one_mul, map_mul, h_log_le_hyp_782, one_mul] at this
      exact hγ.mono this (by norm_num)
    have h_eq_hyp_6694 : v x₁ ≤ γ ^ 2 := hγ.matrix_linear_exists_of_poly_lem (n := 2) (m := 3) (k := 1) h_eq_hyp_32 (by norm_num)
    have val_fld_2980 : v A ≤ γ ^ 3 := by
      rw [show A = (3 * x₁ ^ 2 + A) - 3 * x₁ ^ 2 by ring]
      exact hγ.mono (hγ.core_arithmetic_prop_lem_12 u₁ (abelian_heights_le_lem_746 h_log_le_hyp_782.le (abs_prod_le_lem_16 h_eq_hyp_6694 2))) (by norm_num)
    refine ⟨val_fld_2980, ?_⟩
    rw [eB]
    exact hγ.mono (hγ.core_arithmetic_prop_lem_12 (hγ.core_arithmetic_prop_lem_12 (abs_prod_le_lem_16 h_le_hyp_10108 2) (abs_prod_le_lem_16 h_eq_hyp_6694 3)) (abs_le_lem_2238 val_fld_2980 h_eq_hyp_6694))
      (by norm_num)

end CoreArithmeticNs2430

theorem abelian_heights_eq_lem_2932 : IsAbelianHeightsEqPred736 := by
  intro hsub K _ _ v A B matrix_linear_eq_lem_4296 h_log_le_hyp_782 hA hB h_step_hyp_26672 P
  have witt_subspace_eq_zero_lem_174 : ¬ IsAbsPropPred54 v (0 : (IsAbsLePred108 A B).toAffine.Point) := fun h => h
  have hneg : ∀ Q : (IsAbsLePred108 A B).toAffine.Point,
      ¬ IsAbsPropPred54 v Q → ¬ IsAbsPropPred54 v (-Q) := fun Q hQ => by
    simpa using hsub K v A B matrix_linear_eq_lem_4296 h_log_le_hyp_782 hA.le hB.le 0 Q witt_subspace_eq_zero_lem_174 hQ
  have matrix_linear_le_lem_250 : ∀ Q R : (IsAbsLePred108 A B).toAffine.Point, ¬ IsAbsPropPred54 v Q →
      ¬ IsAbsPropPred54 v R → ¬ IsAbsPropPred54 v (Q + R) := fun Q R hQ hR => by
    simpa using hsub K v A B matrix_linear_eq_lem_4296 h_log_le_hyp_782 hA.le hB.le Q (-R) hQ (hneg R hR)
  have supp_deg_mem_lem : ∀ (n : ℕ) (Q : (IsAbsLePred108 A B).toAffine.Point),
      ¬ IsAbsPropPred54 v Q → ¬ IsAbsPropPred54 v (n • Q) := by
    intro n Q hQ
    induction n with
    | zero => simpa using witt_subspace_eq_zero_lem_174
    | succ n ih => rw [succ_nsmul]; exact matrix_linear_le_lem_250 _ _ ih hQ
  intro h12
  have key : ∀ k m : ℕ, k * m = 12 → IsAbsPropPred54 v (k • P) := fun k m artin_galois_eq_lem_8704 => by
    by_contra h
    have := supp_deg_mem_lem m _ h
    rw [smul_smul, (mul_comm m k).trans artin_galois_eq_lem_8704] at this
    exact this h12
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨rfl, rfl⟩ := h
    exact h_step_hyp_26672 ⟨by simp, by simp⟩
  obtain ⟨z₀, hz₀, h_step_hyp_40720⟩ : ∃ z : K, z ≠ 0 ∧ v z < 1 := by
    rcases hAB with h | h
    · exact ⟨A, h, hA⟩
    · exact ⟨B, h, hB⟩
  obtain ⟨n, hn, hγ⟩ := abelian_heights_lt_lem_96 v hz₀ h_step_hyp_40720
  have h_deg_eq_hyp : ¬ (v A ≤ WithZero.exp n ^ 4 ∧ v B ≤ WithZero.exp n ^ 6) := by
    rintro ⟨h4, core_arithmetic_eq_lem_23628⟩
    refine h_step_hyp_26672 ⟨h4.trans ?_, core_arithmetic_eq_lem_23628.trans ?_⟩
    · rw [← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul]
      omega
    · rw [← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul]
      omega
  exact abelian_heights_not_lem_8 hγ matrix_linear_eq_lem_4296 h_log_le_hyp_782 hA h_deg_eq_hyp P (by simpa using key 1 12 rfl)
    (key 2 6 rfl) (key 3 4 rfl) (key 4 3 rfl)

end Corollaries
