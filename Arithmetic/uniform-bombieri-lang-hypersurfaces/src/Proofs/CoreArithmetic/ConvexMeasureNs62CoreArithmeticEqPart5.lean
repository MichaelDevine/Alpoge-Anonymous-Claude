module
public import Proofs.AbelianHeights.ConvexMeasureNs62Sum532

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

variable {A K : Type*} [AddCommGroup A] [Field K] {N : AddSubgroup A} {g₂ g₃ : K} {X Y : A → K}

private theorem core_arithmetic_eq_lem_10116 {xa coreArithmeticDef_2134 core_arithmetic_le_lem_5916 lam nu α β : K}
    (hQ : 4 * xa ^ 3 - g₂ * xa - g₃ = (lam * xa + nu) ^ 2)
    (hq : 4 * (xa ^ 2 + xa * coreArithmeticDef_2134 + coreArithmeticDef_2134 ^ 2) - lam ^ 2 * (xa + coreArithmeticDef_2134) - (g₂ + 2 * lam * nu) = 0)
    (hx3 : 4 * (xa + coreArithmeticDef_2134 + core_arithmetic_le_lem_5916) = lam ^ 2) (hαβ : α + β * lam = 0) (h_step_hyp_60290 : β * nu = 1) :
    4 - g₂ * α ^ 2 - g₃ * α ^ 3 =
        4 * (β * (lam * xa + nu)) * (β * (lam * coreArithmeticDef_2134 + nu)) * (β * (lam * core_arithmetic_le_lem_5916 + nu)) ∧
      -2 * g₂ * α * β - 3 * g₃ * α ^ 2 * β =
        -4 * β * (xa * (β * (lam * coreArithmeticDef_2134 + nu)) * (β * (lam * core_arithmetic_le_lem_5916 + nu)) +
          (β * (lam * xa + nu)) * coreArithmeticDef_2134 * (β * (lam * core_arithmetic_le_lem_5916 + nu)) +
          (β * (lam * xa + nu)) * (β * (lam * coreArithmeticDef_2134 + nu)) * core_arithmetic_le_lem_5916) := by
  have h2 : g₂ + 2 * lam * nu = -4 * (xa * coreArithmeticDef_2134 + xa * core_arithmetic_le_lem_5916 + coreArithmeticDef_2134 * core_arithmetic_le_lem_5916) := by
    linear_combination (-1) * hq + (xa + coreArithmeticDef_2134) * hx3
  have h3 : g₃ + nu ^ 2 = 4 * xa * coreArithmeticDef_2134 * core_arithmetic_le_lem_5916 := by linear_combination xa ^ 2 * hx3 - xa * h2 - hQ
  have hl : lam + nu * α = 0 := by linear_combination nu * hαβ - lam * h_step_hyp_60290
  have hy : ∀ x, β * (lam * x + nu) = 1 - α * x := fun x => by linear_combination x * hαβ + h_step_hyp_60290
  rw [hy, hy, hy]
  constructor
  · linear_combination α * hx3 - α ^ 2 * h2 - α ^ 3 * h3 + α * (lam + nu * α) * hl
  · linear_combination β * hx3 - 2 * α * β * h2 - 3 * α ^ 2 * β * h3 + β * (lam + 3 * nu * α) * hl

private theorem core_arithmetic_ne_zero_lem_204 (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {x y : K} (hc : y ^ 2 = 4 * x ^ 3 - g₂ * x - g₃)
    (hx : 1 < v x) : y ≠ 0 ∧ 0 < v (x / y) ∧ v (x / y) < 1 ∧ v (1 / y) = v (x / y) ^ 3 := by
  have h4 : v 4 = 1 := by
    rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  have hx3 : v x < v x ^ 3 := lt_self_pow₀ hx (by norm_num)
  have h_step_hyp_47216 : v (g₂ * x + g₃) < v (4 * x ^ 3) := by
    rw [map_mul, map_pow, h4, one_mul]
    refine lt_of_le_of_lt (v.map_add_le ?_ ?_) hx3
    · rw [map_mul]; exact mul_le_of_le_one_left (by positivity) hg₂
    · exact hg₃.trans hx.le
  have hy2 : v y ^ 2 = v x ^ 3 := by
    rw [← map_pow, hc, show 4 * x ^ 3 - g₂ * x - g₃ = 4 * x ^ 3 - (g₂ * x + g₃) by ring,
      v.map_sub_eq_of_lt_left h_step_hyp_47216, map_mul, map_pow, h4, one_mul]
  have hx0 : 0 < v x := zero_lt_one.trans hx
  have hw : 0 < v y := by
    rcases (show (0 : ℝ≥0) ≤ v y by positivity).lt_or_eq with h | h
    · exact h
    · rw [← h] at hy2; rw [zero_pow two_ne_zero] at hy2; exact absurd hy2.symm (pow_pos hx0 3).ne'
  have hy0 : y ≠ 0 := (v.ne_zero_iff).1 hw.ne'
  refine ⟨hy0, ?_, ?_, ?_⟩
  · rw [map_div₀]; exact div_pos hx0 hw
  · rw [map_div₀, div_lt_one hw]
    have : v x ^ 2 < v y ^ 2 := by rw [hy2]; exact pow_lt_pow_right₀ hx (by norm_num)
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
  · rw [map_div₀, map_div₀, map_one, div_pow, ← hy2]
    field_simp

private theorem core_arithmetic_le_lem_4892 (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {polynomialRingsDef_692 matrixLinearDef_96 artin_galois_le_lem_2234 ub : K} {m : ℝ≥0} (hm : m < 1)
    (hsa : v polynomialRingsDef_692 ≤ m) (finrank_le_lem_260 : v artin_galois_le_lem_2234 ≤ m) (hua : v matrixLinearDef_96 ≤ m ^ 3) (combinatoricsGraphDef_132 : v ub ≤ m ^ 3) :
    v (1 + g₂ * artin_galois_le_lem_2234 * (matrixLinearDef_96 + ub) + g₃ * (matrixLinearDef_96 ^ 2 + matrixLinearDef_96 * ub + ub ^ 2)) = 1 ∧
      v (4 * (polynomialRingsDef_692 ^ 2 + polynomialRingsDef_692 * artin_galois_le_lem_2234 + artin_galois_le_lem_2234 ^ 2) - g₂ * matrixLinearDef_96 ^ 2) ≤ m ^ 2 := by
  have hm1 : m ≤ 1 := hm.le
  have prop_fld_212 : m ^ 3 ≤ m := pow_le_of_le_one (by positivity) hm1 (by norm_num)
  have h_eventually_hyp_24 : v matrixLinearDef_96 ≤ m := hua.trans prop_fld_212
  have h_eventually_hyp_30 : v ub ≤ m := combinatoricsGraphDef_132.trans prop_fld_212
  have h4 : v 4 = 1 := by
    rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  have hmm : m * m ≤ m := mul_le_of_le_one_left (by positivity) hm1
  have prod : ∀ x y, v x ≤ m → v y ≤ m → v (x * y) ≤ m * m := fun x y hx hy => by
    rw [map_mul]; exact mul_le_mul' hx hy
  constructor
  · rw [add_assoc]
    apply v.map_one_add_of_lt
    refine lt_of_le_of_lt (v.map_add_le ?_ ?_) hm
    · rw [map_mul, map_mul]
      calc v g₂ * v artin_galois_le_lem_2234 * v (matrixLinearDef_96 + ub) ≤ 1 * m * m := by
            gcongr
            exact v.map_add_le h_eventually_hyp_24 h_eventually_hyp_30
        _ ≤ m := by rw [one_mul]; exact hmm
    · rw [map_mul]
      calc v g₃ * v (matrixLinearDef_96 ^ 2 + matrixLinearDef_96 * ub + ub ^ 2) ≤ 1 * m := by
            gcongr
            rw [sq, sq]
            exact v.map_add_le (v.map_add_le ((prod _ _ h_eventually_hyp_24 h_eventually_hyp_24).trans hmm)
              ((prod _ _ h_eventually_hyp_24 h_eventually_hyp_30).trans hmm)) ((prod _ _ h_eventually_hyp_30 h_eventually_hyp_30).trans hmm)
        _ = m := one_mul m
  · refine v.map_sub_le ?_ ?_
    · rw [map_mul, h4, one_mul, sq polynomialRingsDef_692, sq artin_galois_le_lem_2234, sq m]
      exact v.map_add_le (v.map_add_le (prod _ _ hsa hsa) (prod _ _ hsa finrank_le_lem_260)) (prod _ _ finrank_le_lem_260 finrank_le_lem_260)
    · rw [map_mul, map_pow]
      calc v g₂ * v matrixLinearDef_96 ^ 2 ≤ 1 * (m ^ 3) ^ 2 := by gcongr
        _ ≤ m ^ 2 := by
          rw [one_mul, ← pow_mul]
          exact pow_le_pow_of_le_one (by positivity)     hm1 (by norm_num)

private theorem core_arithmetic_prop_lem_3490 (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {xa wittSubspaceDef_750 coreArithmeticDef_2134 yb core_arithmetic_le_lem_5916 h_val_hyp_172 lam nu α β : K} {m : ℝ≥0} (hm0 : 0 < m)
    (hm : m < 1) (hα : v α ≤ m ^ 2) (hβ : v β ≤ m ^ 3) (hya : wittSubspaceDef_750 ≠ 0) (hyb : yb ≠ 0)
    (hca : wittSubspaceDef_750 ^ 2 = 4 * xa ^ 3 - g₂ * xa - g₃) (hc3 : h_val_hyp_172 ^ 2 = 4 * core_arithmetic_le_lem_5916 ^ 3 - g₂ * core_arithmetic_le_lem_5916 - g₃)
    (h_step_hyp_52078 : wittSubspaceDef_750 = lam * xa + nu) (h_le_hyp_1480 : yb = lam * coreArithmeticDef_2134 + nu) (h_step_hyp_39882 : h_val_hyp_172 = -(lam * core_arithmetic_le_lem_5916 + nu))
    (hq : 4 * (xa ^ 2 + xa * coreArithmeticDef_2134 + coreArithmeticDef_2134 ^ 2) - lam ^ 2 * (xa + coreArithmeticDef_2134) - (g₂ + 2 * lam * nu) = 0)
    (hx3 : core_arithmetic_le_lem_5916 = lam ^ 2 / 4 - xa - coreArithmeticDef_2134) (hαβ : α + β * lam = 0) (h_step_hyp_60290 : β * nu = 1) :
    1 < v core_arithmetic_le_lem_5916 ∧ v (core_arithmetic_le_lem_5916 / h_val_hyp_172 - xa / wittSubspaceDef_750 - coreArithmeticDef_2134 / yb) < m := by
  have h4 : v 4 = 1 := by
    rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  have h_eq_hyp_5498 : (4 : K) ≠ 0 := fun h => by rw [h, map_zero] at h4; exact zero_ne_one h4
  have hQ : 4 * xa ^ 3 - g₂ * xa - g₃ = (lam * xa + nu) ^ 2 := by rw [← h_step_hyp_52078, hca]
  have h_step_hyp_29478 : 4 * (xa + coreArithmeticDef_2134 + core_arithmetic_le_lem_5916) = lam ^ 2 := by rw [hx3]; field_simp; ring
  obtain ⟨hA, hB⟩ := core_arithmetic_eq_lem_10116 hQ hq h_step_hyp_29478 hαβ h_step_hyp_60290
  rw [← h_step_hyp_52078, ← h_le_hyp_1480] at hA hB
  have hm1 : m ≤ 1 := hm.le
  have hα1 : v α < 1 := hα.trans_lt (pow_lt_one₀ (by positivity) hm (by norm_num))
  have h_le_hyp_2972 : v β < 1 := hβ.trans_lt (pow_lt_one₀ (by positivity) hm (by norm_num))
  have h_det_lt_hyp_2 : v (4 - g₂ * α ^ 2 - g₃ * α ^ 3) = 1 := by
    rw [show 4 - g₂ * α ^ 2 - g₃ * α ^ 3 = 4 - (g₂ * α ^ 2 + g₃ * α ^ 3) by ring,
      v.map_sub_eq_of_lt_left, h4]
    rw [h4]
    refine v.map_add_lt ?_ ?_ <;> rw [map_mul, map_pow]
    · exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) hg₂)
        (pow_lt_one₀ (by positivity) hα1 (by norm_num))
    · exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) hg₃)
        (pow_lt_one₀ (by positivity) hα1 (by norm_num))
  have h_ne_zero_hyp_1368 : 4 - g₂ * α ^ 2 - g₃ * α ^ 3 ≠ 0 := fun h => by
    rw [h, map_zero] at h_det_lt_hyp_2; exact zero_ne_one h_det_lt_hyp_2
  have h_eq_hyp_7082 : lam * core_arithmetic_le_lem_5916 + nu ≠ 0 := fun h => by rw [h, mul_zero, mul_zero] at hA; exact h_ne_zero_hyp_1368 hA
  have h_ne_zero_hyp_1696 : β ≠ 0 := fun h => by rw [h, zero_mul] at h_step_hyp_60290; exact zero_ne_one h_step_hyp_60290
  have h_step_hyp_45128 : β * (lam * core_arithmetic_le_lem_5916 + nu) = 1 - α * core_arithmetic_le_lem_5916 := by linear_combination core_arithmetic_le_lem_5916 * hαβ + h_step_hyp_60290
  constructor
  · by_contra hle
    push Not at hle
    have hv1 : v (β * (lam * core_arithmetic_le_lem_5916 + nu)) = 1 := by
      rw [h_step_hyp_45128]
      apply v.map_one_sub_of_lt
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hle) hα1
    have hvy : v (lam * core_arithmetic_le_lem_5916 + nu) ≤ 1 := by
      rw [← sq_le_one_iff₀ (by positivity), ← map_pow, ← neg_sq, ← h_step_hyp_39882, hc3]
      refine v.map_sub_le (v.map_sub_le ?_ ?_) hg₃
      · rw [map_mul, map_pow, h4, one_mul]; exact pow_le_one₀ (by positivity) hle
      · rw [map_mul]; exact mul_le_one' hg₂ hle
    rw [map_mul] at hv1
    have : v β * v (lam * core_arithmetic_le_lem_5916 + nu) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hvy) h_le_hyp_2972
    exact this.ne hv1
  · have key : core_arithmetic_le_lem_5916 / h_val_hyp_172 - xa / wittSubspaceDef_750 - coreArithmeticDef_2134 / yb = (-2 * g₂ * α * β - 3 * g₃ * α ^ 2 * β) /
        (4 - g₂ * α ^ 2 - g₃ * α ^ 3) := by
      rw [eq_div_iff h_ne_zero_hyp_1368, hA, hB, h_step_hyp_39882]
      generalize lam * core_arithmetic_le_lem_5916 + nu = y at h_eq_hyp_7082 ⊢
      field_simp
      ring
    rw [key, map_div₀, h_det_lt_hyp_2, div_one]
    have h3 : v 3 ≤ 1 := by
      rw [show (3 : K) = 2 + 1 by norm_num]
      exact v.map_add_le h2.le (map_one v).le
    calc v (-2 * g₂ * α * β - 3 * g₃ * α ^ 2 * β) = v (β * α * (-(2 * g₂) - 3 * g₃ * α)) := by
          congr 1; ring
      _ ≤ m ^ 3 * m ^ 2 * 1 := by
          rw [map_mul, map_mul]
          gcongr
          refine v.map_sub_le ?_ ?_
          · rw [v.map_neg, map_mul, h2, one_mul]; exact hg₂
          · rw [map_mul, map_mul]
            exact mul_le_one' (mul_le_one' h3 hg₃) hα1.le
      _ = m ^ 5 := by ring
      _ < m := pow_lt_self_of_lt_one₀ hm0 hm (by norm_num)

private theorem core_arithmetic_exists_lem_1344 (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {xa wittSubspaceDef_750 coreArithmeticDef_2134 yb : K} {m : ℝ≥0} (hm : m < 1) (hya : wittSubspaceDef_750 ≠ 0)
    (hyb : yb ≠ 0) (hca : wittSubspaceDef_750 ^ 2 = 4 * xa ^ 3 - g₂ * xa - g₃)
    (hcb : yb ^ 2 = 4 * coreArithmeticDef_2134 ^ 3 - g₂ * coreArithmeticDef_2134 - g₃)
    (hsa : v (xa / wittSubspaceDef_750) ≤ m) (finrank_le_lem_260 : v (coreArithmeticDef_2134 / yb) ≤ m) (hua : v (1 / wittSubspaceDef_750) ≤ m ^ 3)
    (combinatoricsGraphDef_132 : v (1 / yb) ≤ m ^ 3) :
    ∃ α β, v α ≤ m ^ 2 ∧ v β ≤ m ^ 3 ∧ α * xa + β * wittSubspaceDef_750 = 1 ∧ α * coreArithmeticDef_2134 + β * yb = 1 ∧
      (xa = coreArithmeticDef_2134 → wittSubspaceDef_750 = yb → α + β * ((12 * xa ^ 2 - g₂) / (2 * wittSubspaceDef_750)) = 0) := by
  obtain ⟨polynomialRingsDef_692, h_step_hyp_10368⟩ : ∃ s, s = xa / wittSubspaceDef_750 := ⟨_, rfl⟩
  obtain ⟨artin_galois_le_lem_2234, h_step_hyp_20936⟩ : ∃ s, s = coreArithmeticDef_2134 / yb := ⟨_, rfl⟩
  obtain ⟨matrixLinearDef_96, h_step_hyp_1310⟩ : ∃ u, u = 1 / wittSubspaceDef_750 := ⟨_, rfl⟩
  obtain ⟨ub, h_step_hyp_62132⟩ : ∃ u, u = 1 / yb := ⟨_, rfl⟩
  rw [← h_step_hyp_10368] at hsa
  rw [← h_step_hyp_20936] at finrank_le_lem_260
  rw [← h_step_hyp_1310] at hua
  rw [← h_step_hyp_62132] at combinatoricsGraphDef_132
  obtain ⟨hD, hN⟩ := core_arithmetic_le_lem_4892 v h2 hg₂ hg₃ hm hsa finrank_le_lem_260 hua combinatoricsGraphDef_132
  obtain ⟨D, h_step_hyp_33764⟩ : ∃ D, D = 1 + g₂ * artin_galois_le_lem_2234 * (matrixLinearDef_96 + ub) + g₃ * (matrixLinearDef_96 ^ 2 + matrixLinearDef_96 * ub + ub ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨N, h_step_hyp_12946⟩ : ∃ N, N = 4 * (polynomialRingsDef_692 ^ 2 + polynomialRingsDef_692 * artin_galois_le_lem_2234 + artin_galois_le_lem_2234 ^ 2) - g₂ * matrixLinearDef_96 ^ 2 := ⟨_, rfl⟩
  rw [← h_step_hyp_33764] at hD
  rw [← h_step_hyp_12946] at hN
  have h_le_hyp_11598 : (2 : K) ≠ 0 := fun h => by rw [h, map_zero] at h2; exact zero_ne_one h2
  have hD0 : D ≠ 0 := fun h => by rw [h, map_zero] at hD; exact zero_ne_one hD
  have h_step_hyp_34138 : N / D * D = N := div_mul_cancel₀ N hD0
  have h_step_hyp_37086 : matrixLinearDef_96 = 4 * polynomialRingsDef_692 ^ 3 - g₂ * polynomialRingsDef_692 * matrixLinearDef_96 ^ 2 - g₃ * matrixLinearDef_96 ^ 3 := by
    subst h_step_hyp_10368 h_step_hyp_1310
    field_simp
    linear_combination hca
  have hsub : ub = 4 * artin_galois_le_lem_2234 ^ 3 - g₂ * artin_galois_le_lem_2234 * ub ^ 2 - g₃ * ub ^ 3 := by
    subst h_step_hyp_20936 h_step_hyp_62132
    field_simp
    linear_combination hcb
  have h_eq_zero_hyp_80 : (N / D * (polynomialRingsDef_692 - artin_galois_le_lem_2234) - (matrixLinearDef_96 - ub)) * D = 0 := by
    rw [h_step_hyp_33764, h_step_hyp_12946] at h_step_hyp_34138 ⊢
    linear_combination (polynomialRingsDef_692 - artin_galois_le_lem_2234) * h_step_hyp_34138 - h_step_hyp_37086 + hsub
  have hla : N / D * xa + (matrixLinearDef_96 - N / D * polynomialRingsDef_692) * wittSubspaceDef_750 = 1 := by
    subst h_step_hyp_10368 h_step_hyp_1310
    field_simp
    ring
  refine ⟨N / D, matrixLinearDef_96 - N / D * polynomialRingsDef_692, ?_, ?_, hla, ?_, ?_⟩
  · rw [map_div₀, hD, div_one]; exact hN
  · refine v.map_sub_le hua ?_
    rw [map_mul, map_div₀, hD, div_one]
    exact (mul_le_mul' hN hsa).trans_eq (by ring)
  · have hc := (mul_eq_zero.1 h_eq_zero_hyp_80).resolve_right hD0
    have h_eventually_hyp_30 : ub = N / D * artin_galois_le_lem_2234 + (matrixLinearDef_96 - N / D * polynomialRingsDef_692) := by linear_combination hc
    rw [h_step_hyp_20936, h_step_hyp_62132] at h_eventually_hyp_30
    calc N / D * coreArithmeticDef_2134 + (matrixLinearDef_96 - N / D * polynomialRingsDef_692) * yb = (N / D * (coreArithmeticDef_2134 / yb) + (matrixLinearDef_96 - N / D * polynomialRingsDef_692)) * yb := by
          field_simp
      _ = 1 := by rw [← h_eventually_hyp_30]; field_simp
  · intro hx hy
    subst hx hy
    have e1 : (N / D + (matrixLinearDef_96 - N / D * polynomialRingsDef_692) * ((12 * xa ^ 2 - g₂) / (2 * wittSubspaceDef_750))) * D =
        N * (1 - polynomialRingsDef_692 * ((12 * xa ^ 2 - g₂) / (2 * wittSubspaceDef_750))) +
          D * matrixLinearDef_96 * ((12 * xa ^ 2 - g₂) / (2 * wittSubspaceDef_750)) := by
      linear_combination (1 - polynomialRingsDef_692 * ((12 * xa ^ 2 - g₂) / (2 * wittSubspaceDef_750))) * h_step_hyp_34138
    have e2 : N * (1 - polynomialRingsDef_692 * ((12 * xa ^ 2 - g₂) / (2 * wittSubspaceDef_750))) +
        D * matrixLinearDef_96 * ((12 * xa ^ 2 - g₂) / (2 * wittSubspaceDef_750)) = 0 := by
      subst h_step_hyp_12946 h_step_hyp_33764 h_step_hyp_10368 h_step_hyp_20936 h_step_hyp_1310 h_step_hyp_62132
      field_simp
      linear_combination (36 * xa ^ 2 - 3 * g₂) * hca
    rw [e2] at e1
    exact (mul_eq_zero.1 e1).resolve_right hD0

theorem CoreArithmeticNs3348.core_arithmetic_lt_lem_466 (h : CoreArithmeticNs3348 N g₂ g₃ X Y) (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {a b : A} (ha : a ∉ N) (hb : b ∉ N) (hab : a + b ∉ N)
    (h_step_hyp_5936 : 1 < v (X a)) (h_le_hyp_11880 : 1 < v (X b)) :
    1 < v (X (a + b)) ∧ v (X (a + b) / Y (a + b) - X a / Y a - X b / Y b) <
      max (v (X a / Y a)) (v (X b / Y b)) := by
  have hca := h.polynomial_rings_mem_of_has_deriv_deriv_lem a ha
  have hcb := h.polynomial_rings_mem_of_has_deriv_deriv_lem b hb
  obtain ⟨hya, h_norm_lt_hyp_28, h_le_hyp_9234, hua⟩ := core_arithmetic_ne_zero_lem_204 v h2 hg₂ hg₃ hca h_step_hyp_5936
  obtain ⟨hyb, h_ne_zero_hyp_2062, h_val_hyp_312, combinatoricsGraphDef_132⟩ := core_arithmetic_ne_zero_lem_204 v h2 hg₂ hg₃ hcb h_le_hyp_11880
  have hm0 : 0 < max (v (X a / Y a)) (v (X b / Y b)) := lt_max_of_lt_left h_norm_lt_hyp_28
  have hm1 : max (v (X a / Y a)) (v (X b / Y b)) < 1 := max_lt h_le_hyp_9234 h_val_hyp_312
  have hsa := le_max_left (v (X a / Y a)) (v (X b / Y b))
  have finrank_le_lem_260 := le_max_right (v (X a / Y a)) (v (X b / Y b))
  have h_eventually_hyp_24 : v (1 / Y a) ≤ (max (v (X a / Y a)) (v (X b / Y b))) ^ 3 := by
    rw [hua]; exact pow_le_pow_left₀ (by positivity) hsa 3
  have h_eventually_hyp_30 : v (1 / Y b) ≤ (max (v (X a / Y a)) (v (X b / Y b))) ^ 3 := by
    rw [combinatoricsGraphDef_132]; exact pow_le_pow_left₀ (by positivity) finrank_le_lem_260 3
  obtain ⟨α, β, hα, hβ, hla, hlb, htan⟩ :=
    core_arithmetic_exists_lem_1344 v h2 hg₂ hg₃ hm1 hya hyb hca hcb hsa finrank_le_lem_260 h_eventually_hyp_24 h_eventually_hyp_30
  have h_le_hyp_11598 : (2 : K) ≠ 0 := fun h => by rw [h, map_zero] at h2; exact zero_ne_one h2
  obtain ⟨lam, nu, h_step_hyp_52078, h_le_hyp_1480, h_step_hyp_39882, hq, hx3, hαβ, h_step_hyp_60290⟩ : ∃ lam nu, Y a = lam * X a + nu ∧
      Y b = lam * X b + nu ∧ Y (a + b) = -(lam * X (a + b) + nu) ∧
      4 * (X a ^ 2 + X a * X b + X b ^ 2) - lam ^ 2 * (X a + X b) - (g₂ + 2 * lam * nu) = 0 ∧
      X (a + b) = lam ^ 2 / 4 - X a - X b ∧ α + β * lam = 0 ∧ β * nu = 1 := by
    by_cases hx : X a = X b
    · have hN := (h.fibre a b ha hb hx).resolve_right hab
      have hy := (h.periodic a b hN).2
      have prop_fld_1970 : a + a ∉ N := fun h' => hab (by
        have := N.sub_mem h' hN
        rwa [show a + a - (a - b) = a + b by abel] at this)
      obtain ⟨h_eq_hyp_4680, h_step_hyp_49886⟩ := h.periodic (a + b) (a + a)
        (by rw [show a + b - (a + a) = -(a - b) by abel]; exact N.neg_mem hN)
      obtain ⟨hdx, hdy⟩ := h.double a ha prop_fld_1970
      have h_eq_hyp_4646 := htan hx hy
      refine ⟨(12 * X a ^ 2 - g₂) / (2 * Y a), Y a - (12 * X a ^ 2 - g₂) / (2 * Y a) * X a, by ring,
        by rw [← hy, ← hx]; ring, by rw [h_step_hyp_49886, hdy, h_eq_hyp_4680]; ring, ?_,
        by rw [h_eq_hyp_4680, hdx, ← hx]; ring, h_eq_hyp_4646, ?_⟩
      · rw [← hx]
        field_simp
        ring
      · linear_combination hla - X a * h_eq_hyp_4646
    · obtain ⟨h_eq_hyp_4680, h_step_hyp_49886⟩ := h.add a b ha hb hab hx
      have hxx : X a - X b ≠ 0 := sub_ne_zero.2 hx
      obtain ⟨lam, h_step_hyp_62112⟩ : ∃ l, l = (Y a - Y b) / (X a - X b) := ⟨_, rfl⟩
      rw [← h_step_hyp_62112] at h_eq_hyp_4680 h_step_hyp_49886
      have val_fld_4140 : lam * (X a - X b) = Y a - Y b := by rw [h_step_hyp_62112]; field_simp
      have h_le_hyp_1480 : Y b = lam * X b + (Y a - lam * X a) := by linear_combination val_fld_4140
      have hαβ : α + β * lam = 0 := by
        have : (α + β * lam) * (X a - X b) = 0 := by
          linear_combination hla - hlb + β * h_le_hyp_1480
        exact (mul_eq_zero.1 this).resolve_right hxx
      refine ⟨lam, Y a - lam * X a, by ring, h_le_hyp_1480, by rw [h_step_hyp_49886]; ring, ?_, h_eq_hyp_4680, hαβ,
        by linear_combination hla - X a * hαβ⟩
      have : (4 * (X a ^ 2 + X a * X b + X b ^ 2) - lam ^ 2 * (X a + X b) -
          (g₂ + 2 * lam * (Y a - lam * X a))) * (X a - X b) = 0 := by
        linear_combination (-1) * hca + hcb + ((lam * (X a - X b) - (Y a - Y b)) - 2 * Y b) * val_fld_4140
      exact (mul_eq_zero.1 this).resolve_right hxx
  exact core_arithmetic_prop_lem_3490 v h2 hg₂ hg₃ hm0 hm1 hα hβ hya hyb hca (h.polynomial_rings_mem_of_has_deriv_deriv_lem _ hab) h_step_hyp_52078 h_le_hyp_1480 h_step_hyp_39882 hq hx3
    hαβ h_step_hyp_60290

end Corollaries.ConvexMeasureNs62
