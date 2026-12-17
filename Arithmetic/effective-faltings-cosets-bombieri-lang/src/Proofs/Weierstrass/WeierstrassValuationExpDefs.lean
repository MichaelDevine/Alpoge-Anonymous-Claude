module
public import Proofs.Weierstrass.WeierstrassValuationExp

public section

namespace AuxNs3019

open WeierstrassCurve WeierstrassCurve.Affine
open scoped WithZero

section Values

variable {K : Type} [Field K] {v : Valuation K ℤᵐ⁰} {γ : ℤᵐ⁰}

private structure AuxNs642 (v : Valuation K ℤᵐ⁰) (γ : ℤᵐ⁰) : Prop where
  ne_zero : γ ≠ 0
  lt_one : γ < 1
  step : ∀ (z : K) (k : ℕ), v z < γ ^ k → v z ≤ γ ^ (k + 1)

private lemma AuxNs642.aux_lem_5955 (hγ : AuxNs642 v γ) {i j : ℕ} (hij : i < j) : γ ^ j < γ ^ i :=
  pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.mpr hγ.ne_zero) hγ.lt_one hij

private lemma AuxNs642.mono (hγ : AuxNs642 v γ) {a : K} {i j : ℕ} (ha : v a ≤ γ ^ i)
    (hij : j ≤ i) : v a ≤ γ ^ j := by
  rcases hij.eq_or_lt with rfl | h
  · exact ha
  · exact ha.trans (hγ.aux_lem_5955 h).le

private lemma aux_lem_30146 {a b : K} {i j : ℕ} (ha : v a ≤ γ ^ i) (hb : v b ≤ γ ^ j) :
    v (a * b) ≤ γ ^ (i + j) := by
  rw [map_mul, pow_add]
  exact mul_le_mul' ha hb

private lemma aux_lem_10955 {a : K} {i : ℕ} (ha : v a ≤ γ ^ i) (n : ℕ) :
    v (a ^ n) ≤ γ ^ (i * n) := by
  rw [map_pow, pow_mul]
  exact pow_le_pow_left₀ zero_le ha n

private lemma aux_le_lem_6831 {a c : K} {i : ℕ} (hc : v c ≤ 1) (ha : v a ≤ γ ^ i) :
    v (c * a) ≤ γ ^ i := by
  rw [map_mul]
  calc v c * v a ≤ 1 * γ ^ i := mul_le_mul' hc ha
    _ = γ ^ i := one_mul _

private lemma AuxNs642.add (hγ : AuxNs642 v γ) {a b : K} {i j : ℕ} (ha : v a ≤ γ ^ i)
    (hb : v b ≤ γ ^ j) : v (a + b) ≤ γ ^ min i j :=
  v.map_add_le (hγ.mono ha (min_le_left _ _)) (hγ.mono hb (min_le_right _ _))

private lemma AuxNs642.aux_sym_60 (hγ : AuxNs642 v γ) {a b : K} {i j : ℕ} (ha : v a ≤ γ ^ i)
    (hb : v b ≤ γ ^ j) : v (a - b) ≤ γ ^ min i j :=
  v.map_sub_le (hγ.mono ha (min_le_left _ _)) (hγ.mono hb (min_le_right _ _))

private lemma AuxNs642.aux_sym_196 (hγ : AuxNs642 v γ) {a : K} {n m k : ℕ} (ha : v (a ^ n) ≤ γ ^ m)
    (hm : n * k < m) : v a ≤ γ ^ (k + 1) := by
  apply hγ.step
  by_contra h
  push Not at h
  have h1 : (γ ^ k) ^ n ≤ v a ^ n := pow_le_pow_left₀ zero_le h n
  rw [← pow_mul, ← map_pow, mul_comm] at h1
  exact absurd (h1.trans ha) (not_le.mpr (hγ.aux_lem_5955 hm))

private lemma aux_le_lem_948 (aux_sym_3543 : v 2 = 1) {y y' : K} {k : ℕ} (h₁ : v (y' + y) ≤ γ ^ k)
    (h₂ : v (y' - y) ≤ γ ^ k) : v y ≤ γ ^ k := by
  have h := v.map_sub_le h₁ h₂
  rwa [show y' + y - (y' - y) = 2 * y by ring, map_mul, aux_sym_3543, one_mul] at h

private lemma exp_lt_of_valuation_lem (v : Valuation K ℤᵐ⁰) {z₀ : K} (hz₀ : z₀ ≠ 0) (aux_sym_6589 : v z₀ < 1) :
    ∃ n : ℤ, n < 0 ∧ AuxNs642 v (WithZero.exp n) := by
  have aux_sym_8036 : v z₀ ≠ 0 := (Valuation.ne_zero_iff v).mpr hz₀
  have aux_sym_5417 : WithZero.log (v z₀) < 0 := by
    rw [← WithZero.exp_lt_exp, WithZero.exp_log aux_sym_8036, WithZero.exp_zero]
    exact aux_sym_6589
  obtain ⟨n, ⟨π, aux_sym_5293, hπ, hn⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun n : ℤ => ∃ z : K, z ≠ 0 ∧ v z = WithZero.exp n ∧ n < 0)
    ⟨0, fun _ ⟨_, _, _, h⟩ => h.le⟩
    ⟨WithZero.log (v z₀), z₀, hz₀, (WithZero.exp_log aux_sym_8036).symm, aux_sym_5417⟩
  refine ⟨n, hn, WithZero.exp_ne_zero, ?_, ?_⟩
  · rw [← WithZero.exp_zero]
    exact WithZero.exp_lt_exp.mpr hn
  intro z k hz
  by_cases h_step_18726 : z = 0
  · simp [h_step_18726]
  set w := z / π ^ k with hw
  have hw0 : w ≠ 0 := div_ne_zero h_step_18726 (pow_ne_zero _ aux_sym_5293)
  have hvw : v w = WithZero.exp (WithZero.log (v w)) :=
    (WithZero.exp_log ((Valuation.ne_zero_iff v).mpr hw0)).symm
  have h_step_27208 : v z = WithZero.exp (WithZero.log (v w) + k • n) := by
    rw [show z = w * π ^ k by rw [hw, div_mul_cancel₀ _ (pow_ne_zero _ aux_sym_5293)], map_mul, map_pow,
      hvw, hπ]
    simp
  rw [h_step_27208, ← WithZero.exp_nsmul] at hz
  rw [h_step_27208, ← WithZero.exp_nsmul]
  have hm : WithZero.log (v w) < 0 := by
    have := WithZero.exp_lt_exp.mp hz
    omega
  have := hmax _ ⟨w, hw0, hvw, hm⟩
  apply WithZero.exp_le_exp.mpr
  rw [add_smul, one_smul]
  linarith

end Values

section AuxStruct209

variable {K : Type} [Field K] {A B : K}

private lemma aux_eq_lem_7404 (x y : K) : (weierstrassDef_42 A B).toAffine.negY x y = -y := by
  simp [weierstrassDef_42]

private lemma aux_eq_lem_6818 [DecidableEq K] {x₁ y₁ x₂ y₂ x₃ y₃ : K}
    {h₁ : (weierstrassDef_42 A B).toAffine.Nonsingular x₁ y₁}
    {h₂ : (weierstrassDef_42 A B).toAffine.Nonsingular x₂ y₂}
    {h₃ : (weierstrassDef_42 A B).toAffine.Nonsingular x₃ y₃}
    (h : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ + Point.some x₃ y₃ h₃ = 0) :
    ∃ ℓ : K, x₁ + x₂ + x₃ = ℓ ^ 2 ∧ y₂ - y₁ = ℓ * (x₂ - x₁) ∧ y₃ - y₁ = ℓ * (x₃ - x₁) ∧
      (x₁ = x₂ → y₁ = y₂ → 2 * ℓ * y₁ = 3 * x₁ ^ 2 + A) := by
  have e₃ := eq_neg_of_add_eq_zero_right h
  by_cases hxy : x₁ = x₂ ∧ y₁ = (weierstrassDef_42 A B).toAffine.negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.1 hxy.2, neg_zero] at e₃
    exact absurd e₃ (by simp)
  rw [Point.add_some hxy, Point.neg_some, Point.some.injEq] at e₃
  obtain ⟨rfl, rfl⟩ := e₃
  refine ⟨(weierstrassDef_42 A B).toAffine.slope x₁ x₂ y₁ y₂, ?_, ?_, ?_, ?_⟩
  · simp [weierstrassDef_42]
  · by_cases hx : x₁ = x₂
    · have hy := Y_eq_of_Y_ne h₁.1 h₂.1 hx (fun h => hxy ⟨hx, h⟩)
      subst hx hy
      ring
    · rw [slope_of_X_ne hx]
      field_simp [sub_ne_zero.mpr hx]
      ring
  · simp [Affine.addY, weierstrassDef_42]
  · intro hx hy
    subst hx hy
    have aux_sym_8036 : y₁ ≠ (weierstrassDef_42 A B).toAffine.negY x₁ y₁ := fun h => hxy ⟨rfl, h⟩
    rw [slope_of_Y_ne rfl aux_sym_8036]
    have h2 : y₁ - (weierstrassDef_42 A B).toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr aux_sym_8036
    rw [aux_eq_lem_7404] at h2 ⊢
    have hy0 : y₁ ≠ 0 := fun h0 => h2 (by rw [h0]; ring)
    have htwo : (2 : K) ≠ 0 := fun h0 => h2 (by rw [sub_neg_eq_add, ← two_mul, h0, zero_mul])
    simp only [weierstrassDef_42]
    field_simp
    linear_combination (3 * x₁ ^ 2 + A) * inv_mul_cancel₀ htwo

private lemma le_of_valuation_lem_120 [DecidableEq K] {v : Valuation K ℤᵐ⁰} {γ : ℤᵐ⁰}
    (hγ : AuxNs642 v γ) (h_step_38136 : v 3 = 1) (hA : v A < 1) {P : (weierstrassDef_42 A B).toAffine.Point}
    (hP : valuationDef_20 v P) :
    ∃ x y : K, ∃ h : (weierstrassDef_42 A B).toAffine.Nonsingular x y, P = .some x y h ∧
      v x ≤ γ ^ 1 ∧ v y ≤ γ ^ 1 ∧ y ^ 2 = x ^ 3 + A * x + B := by
  rcases P with _ | ⟨x, y, h⟩
  · exact hP.elim
  obtain ⟨-, hy, hb⟩ := hP
  have h_step_27059 : v (3 * x ^ 2) < 1 := by
    have := Valuation.map_sub v (3 * x ^ 2 + A) A
    rw [add_sub_cancel_right] at this
    exact this.trans_lt (max_lt hb hA)
  have hx : v x < 1 := by
    rw [map_mul, h_step_38136, one_mul, map_pow] at h_step_27059
    by_contra hx
    exact absurd h_step_27059 (not_lt.mpr (one_le_pow₀ (not_lt.mp hx)))
  refine ⟨x, y, h, rfl, hγ.step x 0 (by simpa using hx), hγ.step y 0 (by simpa using hy), ?_⟩
  have he := (equation_iff x y).mp h.1
  simp only [weierstrassDef_42] at he
  linear_combination he

private lemma of_valuation_lem_12 [DecidableEq K] {v : Valuation K ℤᵐ⁰} {γ : ℤᵐ⁰}
    (hγ : AuxNs642 v γ) (aux_sym_3543 : v 2 = 1) (h_step_38136 : v 3 = 1) (hA : v A < 1)
    (h_step_23599 : ¬ (v A ≤ γ ^ 4 ∧ v B ≤ γ ^ 6)) (P : (weierstrassDef_42 A B).toAffine.Point)
    (h₁ : valuationDef_20 v P) (h₂ : valuationDef_20 v (2 • P))
    (h₃ : valuationDef_20 v (3 • P)) (h₄ : valuationDef_20 v (4 • P)) : False := by
  obtain ⟨x₁, y₁, n₁, e₁, hx₁, hy₁, c₁⟩ := le_of_valuation_lem_120 hγ h_step_38136 hA h₁
  obtain ⟨x₂, y₂, n₂, e₂, hx₂, hy₂, c₂⟩ := le_of_valuation_lem_120 hγ h_step_38136 hA h₂
  obtain ⟨x₃, y₃, n₃, e₃, hx₃, -, -⟩ := le_of_valuation_lem_120 hγ h_step_38136 hA h₃
  obtain ⟨x₄, y₄, n₄, e₄, h_step_11152, -, -⟩ := le_of_valuation_lem_120 hγ h_step_38136 hA h₄
  have k₁ : P + P + -(2 • P) = 0 := by abel
  have k₂ : P + 2 • P + -(3 • P) = 0 := by abel
  have k₃ : 2 • P + 2 • P + -(4 • P) = 0 := by abel
  rw [e₂, e₁, Point.neg_some] at k₁
  rw [e₃, e₂, e₁, Point.neg_some] at k₂
  rw [e₄, e₂, Point.neg_some] at k₃
  obtain ⟨h_step_35232, s₁, -, l₁, t₁⟩ := aux_eq_lem_6818 k₁
  obtain ⟨h_step_39615, s₂, l₂, -, -⟩ := aux_eq_lem_6818 k₂
  obtain ⟨h_step_18355, s₃, -, -, t₃⟩ := aux_eq_lem_6818 k₃
  rw [aux_eq_lem_7404] at l₁
  have t₁' := t₁ rfl rfl
  have h_step_45003 := t₃ rfl rfl
  have hℓ₁ : v h_step_35232 ≤ γ ^ 1 := hγ.aux_sym_196 (n := 2) (m := 1) (k := 0)
    (by rw [← s₁]; exact hγ.mono (hγ.add (hγ.add hx₁ hx₁) hx₂) (by norm_num)) (by norm_num)
  have hℓ₂ : v h_step_39615 ≤ γ ^ 1 := hγ.aux_sym_196 (n := 2) (m := 1) (k := 0)
    (by rw [← s₂]; exact hγ.mono (hγ.add (hγ.add hx₁ hx₂) hx₃) (by norm_num)) (by norm_num)
  have h_step_55738 : v h_step_18355 ≤ γ ^ 1 := hγ.aux_sym_196 (n := 2) (m := 1) (k := 0)
    (by rw [← s₃]; exact hγ.mono (hγ.add (hγ.add hx₂ hx₂) h_step_11152) (by norm_num)) (by norm_num)
  have eA : A = 2 * h_step_35232 * y₁ - 3 * x₁ ^ 2 := by linear_combination -t₁'
  have eB : B = y₁ ^ 2 - x₁ ^ 3 - A * x₁ := by linear_combination -c₁
  have aux_sym_5370 : y₂ + y₁ = -(h_step_35232 * (x₂ - x₁)) := by linear_combination -l₁
  have hA2 : v A ≤ γ ^ 2 := by
    rw [eA]
    exact hγ.mono (hγ.aux_sym_60 (aux_lem_30146 (aux_le_lem_6831 aux_sym_3543.le hℓ₁) hy₁)
      (aux_le_lem_6831 h_step_38136.le (aux_lem_10955 hx₁ 2))) (by norm_num)
  have aux_sym_4104 : v B ≤ γ ^ 2 := by
    rw [eB]
    exact hγ.mono (hγ.aux_sym_60 (hγ.aux_sym_60 (aux_lem_10955 hy₁ 2) (aux_lem_10955 hx₁ 3)) (aux_lem_30146 hA2 hx₁))
      (by norm_num)
  have aux_sym_8842 : v B ≤ γ ^ 3 := by
    by_contra aux_sym_8842
    have hp : v (y₂ + y₁) ≤ γ ^ 2 := by
      rw [aux_sym_5370, Valuation.map_neg]
      exact hγ.mono (aux_lem_30146 hℓ₁ (hγ.aux_sym_60 hx₂ hx₁)) (by norm_num)
    have hm : v (y₂ - y₁) ≤ γ ^ 2 := by
      rw [l₂]
      exact hγ.mono (aux_lem_30146 hℓ₂ (hγ.aux_sym_60 hx₂ hx₁)) (by norm_num)
    have hy : v y₁ ≤ γ ^ 2 := aux_le_lem_948 aux_sym_3543 hp hm
    exact aux_sym_8842 (by
      rw [eB]
      exact hγ.mono (hγ.aux_sym_60 (hγ.aux_sym_60 (aux_lem_10955 hy 2) (aux_lem_10955 hx₁ 3)) (aux_lem_30146 hA2 hx₁))
        (by norm_num))
  have h_step_35969 : v y₁ ≤ γ ^ 2 := by
    refine hγ.aux_sym_196 (n := 2) (m := 3) (k := 1) ?_ (by norm_num)
    rw [c₁]
    exact hγ.mono (hγ.add (hγ.add (aux_lem_10955 hx₁ 3) (aux_lem_30146 hA2 hx₁)) aux_sym_8842) (by norm_num)
  have h_step_35063 : v y₂ ≤ γ ^ 2 := by
    refine hγ.aux_sym_196 (n := 2) (m := 3) (k := 1) ?_ (by norm_num)
    rw [c₂]
    exact hγ.mono (hγ.add (hγ.add (aux_lem_10955 hx₂ 3) (aux_lem_30146 hA2 hx₂)) aux_sym_8842) (by norm_num)
  by_cases hT : v A ≤ γ ^ 3 ∧ v B ≤ γ ^ 4
  · obtain ⟨aux_sym_5044, aux_sym_5852⟩ := hT
    have h_step_38438 : v x₁ ≤ γ ^ 2 := by
      refine hγ.aux_sym_196 (n := 3) (m := 4) (k := 1) ?_ (by norm_num)
      rw [show x₁ ^ 3 = y₁ ^ 2 - A * x₁ - B by linear_combination -c₁]
      exact hγ.mono (hγ.aux_sym_60 (hγ.aux_sym_60 (aux_lem_10955 h_step_35969 2) (aux_lem_30146 aux_sym_5044 hx₁)) aux_sym_5852) (by norm_num)
    have hx₂' : v x₂ ≤ γ ^ 2 := by
      refine hγ.aux_sym_196 (n := 3) (m := 4) (k := 1) ?_ (by norm_num)
      rw [show x₂ ^ 3 = y₂ ^ 2 - A * x₂ - B by linear_combination -c₂]
      exact hγ.mono (hγ.aux_sym_60 (hγ.aux_sym_60 (aux_lem_10955 h_step_35063 2) (aux_lem_30146 aux_sym_5044 hx₂)) aux_sym_5852) (by norm_num)
    by_cases aux_sym_4132 : v B ≤ γ ^ 5
    ·
      have hy : v y₁ ≤ γ ^ 3 := by
        refine hγ.aux_sym_196 (n := 2) (m := 5) (k := 2) ?_ (by norm_num)
        rw [c₁]
        exact hγ.mono (hγ.add (hγ.add (aux_lem_10955 h_step_38438 3) (aux_lem_30146 aux_sym_5044 h_step_38438)) aux_sym_4132) (by norm_num)
      have aux_sym_9466 : v A ≤ γ ^ 4 := by
        rw [eA]
        exact hγ.mono (hγ.aux_sym_60 (aux_lem_30146 (aux_le_lem_6831 aux_sym_3543.le hℓ₁) hy)
          (aux_le_lem_6831 h_step_38136.le (aux_lem_10955 h_step_38438 2))) (by norm_num)
      refine h_step_23599 ⟨aux_sym_9466, ?_⟩
      rw [eB]
      exact hγ.mono (hγ.aux_sym_60 (hγ.aux_sym_60 (aux_lem_10955 hy 2) (aux_lem_10955 h_step_38438 3)) (aux_lem_30146 aux_sym_9466 h_step_38438))
        (by norm_num)
    ·
      have hp : v (y₂ + y₁) ≤ γ ^ 3 := by
        rw [aux_sym_5370, Valuation.map_neg]
        exact hγ.mono (aux_lem_30146 hℓ₁ (hγ.aux_sym_60 hx₂' h_step_38438)) (by norm_num)
      have hm : v (y₂ - y₁) ≤ γ ^ 3 := by
        rw [l₂]
        exact hγ.mono (aux_lem_30146 hℓ₂ (hγ.aux_sym_60 hx₂' h_step_38438)) (by norm_num)
      have hy : v y₁ ≤ γ ^ 3 := aux_le_lem_948 aux_sym_3543 hp hm
      exact aux_sym_4132 (by
        rw [eB]
        exact hγ.mono (hγ.aux_sym_60 (hγ.aux_sym_60 (aux_lem_10955 hy 2) (aux_lem_10955 h_step_38438 3)) (aux_lem_30146 aux_sym_5044 h_step_38438))
          (by norm_num))
  ·
    apply hT
    have u₁ : v (3 * x₁ ^ 2 + A) ≤ γ ^ 3 := by
      rw [← t₁']
      exact hγ.mono (aux_lem_30146 (aux_le_lem_6831 aux_sym_3543.le hℓ₁) h_step_35969) (by norm_num)
    have aux_sym_2424 : v (3 * x₂ ^ 2 + A) ≤ γ ^ 3 := by
      rw [← h_step_45003]
      exact hγ.mono (aux_lem_30146 (aux_le_lem_6831 aux_sym_3543.le h_step_55738) h_step_35063) (by norm_num)
    have aux_sym_3545 : x₂ = h_step_35232 ^ 2 - 2 * x₁ := by linear_combination s₁
    have aux_sym_1340 : 3 * (3 * x₁ ^ 2) = (3 * x₂ ^ 2 + A) - (3 * x₁ ^ 2 + A) - 3 * h_step_35232 ^ 4
        + 2 * (2 * (3 * (h_step_35232 ^ 2 * x₁))) := by
      linear_combination (-3 * (x₂ + h_step_35232 ^ 2 - 2 * x₁)) * aux_sym_3545
    have h_step_256 : v (x₁ ^ 2) ≤ γ ^ 3 := by
      have := hγ.add (hγ.aux_sym_60 (hγ.aux_sym_60 aux_sym_2424 u₁) (aux_le_lem_6831 h_step_38136.le (aux_lem_10955 hℓ₁ 4)))
        (aux_le_lem_6831 aux_sym_3543.le (aux_le_lem_6831 aux_sym_3543.le (aux_le_lem_6831 h_step_38136.le
          (aux_lem_30146 (aux_lem_10955 hℓ₁ 2) hx₁))))
      rw [← aux_sym_1340, map_mul, h_step_38136, one_mul, map_mul, h_step_38136, one_mul] at this
      exact hγ.mono this (by norm_num)
    have h_step_38438 : v x₁ ≤ γ ^ 2 := hγ.aux_sym_196 (n := 2) (m := 3) (k := 1) h_step_256 (by norm_num)
    have aux_sym_5044 : v A ≤ γ ^ 3 := by
      rw [show A = (3 * x₁ ^ 2 + A) - 3 * x₁ ^ 2 by ring]
      exact hγ.mono (hγ.aux_sym_60 u₁ (aux_le_lem_6831 h_step_38136.le (aux_lem_10955 h_step_38438 2))) (by norm_num)
    refine ⟨aux_sym_5044, ?_⟩
    rw [eB]
    exact hγ.mono (hγ.aux_sym_60 (hγ.aux_sym_60 (aux_lem_10955 h_step_35969 2) (aux_lem_10955 h_step_38438 3)) (aux_lem_30146 aux_sym_5044 h_step_38438))
      (by norm_num)

end AuxStruct209

theorem aux_lem_30090 : auxDef_8775 := by
  intro hsub K _ _ v A B aux_sym_3543 h_step_38136 hA hB h_step_23599 P
  have aux_sym_6647 : ¬ valuationDef_20 v (0 : (weierstrassDef_42 A B).toAffine.Point) := fun h => h
  have hneg : ∀ Q : (weierstrassDef_42 A B).toAffine.Point,
      ¬ valuationDef_20 v Q → ¬ valuationDef_20 v (-Q) := fun Q hQ => by
    simpa using hsub K v A B aux_sym_3543 h_step_38136 hA.le hB.le 0 Q aux_sym_6647 hQ
  have aux_sym_1264 : ∀ Q R : (weierstrassDef_42 A B).toAffine.Point, ¬ valuationDef_20 v Q →
      ¬ valuationDef_20 v R → ¬ valuationDef_20 v (Q + R) := fun Q R hQ hR => by
    simpa using hsub K v A B aux_sym_3543 h_step_38136 hA.le hB.le Q (-R) hQ (hneg R hR)
  have aux_sym_2955 : ∀ (n : ℕ) (Q : (weierstrassDef_42 A B).toAffine.Point),
      ¬ valuationDef_20 v Q → ¬ valuationDef_20 v (n • Q) := by
    intro n Q hQ
    induction n with
    | zero => simpa using aux_sym_6647
    | succ n ih => rw [succ_nsmul]; exact aux_sym_1264 _ _ ih hQ
  intro h12
  have key : ∀ k m : ℕ, k * m = 12 → valuationDef_20 v (k • P) := fun k m aux_sym_9143 => by
    by_contra h
    have := aux_sym_2955 m _ h
    rw [smul_smul, (mul_comm m k).trans aux_sym_9143] at this
    exact this h12
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨rfl, rfl⟩ := h
    exact h_step_23599 ⟨by simp, by simp⟩
  obtain ⟨z₀, hz₀, h_step_35976⟩ : ∃ z : K, z ≠ 0 ∧ v z < 1 := by
    rcases hAB with h | h
    · exact ⟨A, h, hA⟩
    · exact ⟨B, h, hB⟩
  obtain ⟨n, hn, hγ⟩ := exp_lt_of_valuation_lem v hz₀ h_step_35976
  have h_step_30032 : ¬ (v A ≤ WithZero.exp n ^ 4 ∧ v B ≤ WithZero.exp n ^ 6) := by
    rintro ⟨h4, aux_sym_10106⟩
    refine h_step_23599 ⟨h4.trans ?_, aux_sym_10106.trans ?_⟩
    · rw [← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul]
      omega
    · rw [← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul]
      omega
  exact of_valuation_lem_12 hγ aux_sym_3543 h_step_38136 hA h_step_30032 P (by simpa using key 1 12 rfl)
    (key 2 6 rfl) (key 3 4 rfl) (key 4 3 rfl)

end AuxNs3019
