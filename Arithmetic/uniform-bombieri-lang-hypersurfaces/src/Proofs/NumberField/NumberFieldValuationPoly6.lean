module
public import Proofs.Weierstrass.WeierstrassNumberFieldPoly9

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

variable {A K : Type*} [AddCommGroup A] [Field K] {N : AddSubgroup A} {g₂ g₃ : K} {X Y : A → K}

private theorem aux_lem_13082 {xa aux_sym_7898 aux_sym_9616 lam nu α β : K}
    (hQ : 4 * xa ^ 3 - g₂ * xa - g₃ = (lam * xa + nu) ^ 2)
    (hq : 4 * (xa ^ 2 + xa * aux_sym_7898 + aux_sym_7898 ^ 2) - lam ^ 2 * (xa + aux_sym_7898) - (g₂ + 2 * lam * nu) = 0)
    (hx3 : 4 * (xa + aux_sym_7898 + aux_sym_9616) = lam ^ 2) (hαβ : α + β * lam = 0) (h_step_53353 : β * nu = 1) :
    4 - g₂ * α ^ 2 - g₃ * α ^ 3 =
        4 * (β * (lam * xa + nu)) * (β * (lam * aux_sym_7898 + nu)) * (β * (lam * aux_sym_9616 + nu)) ∧
      -2 * g₂ * α * β - 3 * g₃ * α ^ 2 * β =
        -4 * β * (xa * (β * (lam * aux_sym_7898 + nu)) * (β * (lam * aux_sym_9616 + nu)) +
          (β * (lam * xa + nu)) * aux_sym_7898 * (β * (lam * aux_sym_9616 + nu)) +
          (β * (lam * xa + nu)) * (β * (lam * aux_sym_7898 + nu)) * aux_sym_9616) := by
  have h2 : g₂ + 2 * lam * nu = -4 * (xa * aux_sym_7898 + xa * aux_sym_9616 + aux_sym_7898 * aux_sym_9616) := by
    linear_combination (-1) * hq + (xa + aux_sym_7898) * hx3
  have h3 : g₃ + nu ^ 2 = 4 * xa * aux_sym_7898 * aux_sym_9616 := by linear_combination xa ^ 2 * hx3 - xa * h2 - hQ
  have hl : lam + nu * α = 0 := by linear_combination nu * hαβ - lam * h_step_53353
  have hy : ∀ x, β * (lam * x + nu) = 1 - α * x := fun x => by linear_combination x * hαβ + h_step_53353
  rw [hy, hy, hy]
  constructor
  · linear_combination α * hx3 - α ^ 2 * h2 - α ^ 3 * h3 + α * (lam + nu * α) * hl
  · linear_combination β * hx3 - 2 * α * β * h2 - 3 * α ^ 2 * β * h3 + β * (lam + 3 * nu * α) * hl

private theorem ne_zero_of_valuation_nnreal_lem_4 (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {x y : K} (hc : y ^ 2 = 4 * x ^ 3 - g₂ * x - g₃)
    (hx : 1 < v x) : y ≠ 0 ∧ 0 < v (x / y) ∧ v (x / y) < 1 ∧ v (1 / y) = v (x / y) ^ 3 := by
  have h4 : v 4 = 1 := by
    rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  have hx3 : v x < v x ^ 3 := lt_self_pow₀ hx (by norm_num)
  have h_step_41736 : v (g₂ * x + g₃) < v (4 * x ^ 3) := by
    rw [map_mul, map_pow, h4, one_mul]
    refine lt_of_le_of_lt (v.map_add_le ?_ ?_) hx3
    · rw [map_mul]; exact mul_le_of_le_one_left (by positivity) hg₂
    · exact hg₃.trans hx.le
  have hy2 : v y ^ 2 = v x ^ 3 := by
    rw [← map_pow, hc, show 4 * x ^ 3 - g₂ * x - g₃ = 4 * x ^ 3 - (g₂ * x + g₃) by ring,
      v.map_sub_eq_of_lt_left h_step_41736, map_mul, map_pow, h4, one_mul]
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

private theorem le_of_valuation_nnreal_lem_16 (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {aux_sym_6198 aux_sym_692 aux_sym_6682 ub : K} {m : ℝ≥0} (hm : m < 1)
    (hsa : v aux_sym_6198 ≤ m) (aux_sym_8090 : v aux_sym_6682 ≤ m) (hua : v aux_sym_692 ≤ m ^ 3) (aux_sym_1520 : v ub ≤ m ^ 3) :
    v (1 + g₂ * aux_sym_6682 * (aux_sym_692 + ub) + g₃ * (aux_sym_692 ^ 2 + aux_sym_692 * ub + ub ^ 2)) = 1 ∧
      v (4 * (aux_sym_6198 ^ 2 + aux_sym_6198 * aux_sym_6682 + aux_sym_6682 ^ 2) - g₂ * aux_sym_692 ^ 2) ≤ m ^ 2 := by
  have hm1 : m ≤ 1 := hm.le
  have aux_sym_1236 : m ^ 3 ≤ m := pow_le_of_le_one (by positivity) hm1 (by norm_num)
  have h_step_6109 : v aux_sym_692 ≤ m := hua.trans aux_sym_1236
  have h_step_6804 : v ub ≤ m := aux_sym_1520.trans aux_sym_1236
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
      calc v g₂ * v aux_sym_6682 * v (aux_sym_692 + ub) ≤ 1 * m * m := by
            gcongr
            exact v.map_add_le h_step_6109 h_step_6804
        _ ≤ m := by rw [one_mul]; exact hmm
    · rw [map_mul]
      calc v g₃ * v (aux_sym_692 ^ 2 + aux_sym_692 * ub + ub ^ 2) ≤ 1 * m := by
            gcongr
            rw [sq, sq]
            exact v.map_add_le (v.map_add_le ((prod _ _ h_step_6109 h_step_6109).trans hmm)
              ((prod _ _ h_step_6109 h_step_6804).trans hmm)) ((prod _ _ h_step_6804 h_step_6804).trans hmm)
        _ = m := one_mul m
  · refine v.map_sub_le ?_ ?_
    · rw [map_mul, h4, one_mul, sq aux_sym_6198, sq aux_sym_6682, sq m]
      exact v.map_add_le (v.map_add_le (prod _ _ hsa hsa) (prod _ _ hsa aux_sym_8090)) (prod _ _ aux_sym_8090 aux_sym_8090)
    · rw [map_mul, map_pow]
      calc v g₂ * v aux_sym_692 ^ 2 ≤ 1 * (m ^ 3) ^ 2 := by gcongr
        _ ≤ m ^ 2 := by
          rw [one_mul, ← pow_mul]
          exact pow_le_pow_of_le_one (by positivity)     hm1 (by norm_num)

private theorem lt_of_valuation_nnreal_lem_4 (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {xa aux_sym_7712 aux_sym_7898 yb aux_sym_9616 h_step_28263 lam nu α β : K} {m : ℝ≥0} (hm0 : 0 < m)
    (hm : m < 1) (hα : v α ≤ m ^ 2) (hβ : v β ≤ m ^ 3) (hya : aux_sym_7712 ≠ 0) (hyb : yb ≠ 0)
    (hca : aux_sym_7712 ^ 2 = 4 * xa ^ 3 - g₂ * xa - g₃) (hc3 : h_step_28263 ^ 2 = 4 * aux_sym_9616 ^ 3 - g₂ * aux_sym_9616 - g₃)
    (h_step_46113 : aux_sym_7712 = lam * xa + nu) (h_step_5484 : yb = lam * aux_sym_7898 + nu) (h_step_35208 : h_step_28263 = -(lam * aux_sym_9616 + nu))
    (hq : 4 * (xa ^ 2 + xa * aux_sym_7898 + aux_sym_7898 ^ 2) - lam ^ 2 * (xa + aux_sym_7898) - (g₂ + 2 * lam * nu) = 0)
    (hx3 : aux_sym_9616 = lam ^ 2 / 4 - xa - aux_sym_7898) (hαβ : α + β * lam = 0) (h_step_53353 : β * nu = 1) :
    1 < v aux_sym_9616 ∧ v (aux_sym_9616 / h_step_28263 - xa / aux_sym_7712 - aux_sym_7898 / yb) < m := by
  have h4 : v 4 = 1 := by
    rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  have h_step_31637 : (4 : K) ≠ 0 := fun h => by rw [h, map_zero] at h4; exact zero_ne_one h4
  have hQ : 4 * xa ^ 3 - g₂ * xa - g₃ = (lam * xa + nu) ^ 2 := by rw [← h_step_46113, hca]
  have h_step_26044 : 4 * (xa + aux_sym_7898 + aux_sym_9616) = lam ^ 2 := by rw [hx3]; field_simp; ring
  obtain ⟨hA, hB⟩ := aux_lem_13082 hQ hq h_step_26044 hαβ h_step_53353
  rw [← h_step_46113, ← h_step_5484] at hA hB
  have hm1 : m ≤ 1 := hm.le
  have hα1 : v α < 1 := hα.trans_lt (pow_lt_one₀ (by positivity) hm (by norm_num))
  have h_step_10953 : v β < 1 := hβ.trans_lt (pow_lt_one₀ (by positivity) hm (by norm_num))
  have h_step_3190 : v (4 - g₂ * α ^ 2 - g₃ * α ^ 3) = 1 := by
    rw [show 4 - g₂ * α ^ 2 - g₃ * α ^ 3 = 4 - (g₂ * α ^ 2 + g₃ * α ^ 3) by ring,
      v.map_sub_eq_of_lt_left, h4]
    rw [h4]
    refine v.map_add_lt ?_ ?_ <;> rw [map_mul, map_pow]
    · exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) hg₂)
        (pow_lt_one₀ (by positivity) hα1 (by norm_num))
    · exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) hg₃)
        (pow_lt_one₀ (by positivity) hα1 (by norm_num))
  have h_step_37854 : 4 - g₂ * α ^ 2 - g₃ * α ^ 3 ≠ 0 := fun h => by
    rw [h, map_zero] at h_step_3190; exact zero_ne_one h_step_3190
  have h_step_40754 : lam * aux_sym_9616 + nu ≠ 0 := fun h => by rw [h, mul_zero, mul_zero] at hA; exact h_step_37854 hA
  have h_step_45916 : β ≠ 0 := fun h => by rw [h, zero_mul] at h_step_53353; exact zero_ne_one h_step_53353
  have h_step_39849 : β * (lam * aux_sym_9616 + nu) = 1 - α * aux_sym_9616 := by linear_combination aux_sym_9616 * hαβ + h_step_53353
  constructor
  · by_contra hle
    push Not at hle
    have hv1 : v (β * (lam * aux_sym_9616 + nu)) = 1 := by
      rw [h_step_39849]
      apply v.map_one_sub_of_lt
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hle) hα1
    have hvy : v (lam * aux_sym_9616 + nu) ≤ 1 := by
      rw [← sq_le_one_iff₀ (by positivity), ← map_pow, ← neg_sq, ← h_step_35208, hc3]
      refine v.map_sub_le (v.map_sub_le ?_ ?_) hg₃
      · rw [map_mul, map_pow, h4, one_mul]; exact pow_le_one₀ (by positivity) hle
      · rw [map_mul]; exact mul_le_one' hg₂ hle
    rw [map_mul] at hv1
    have : v β * v (lam * aux_sym_9616 + nu) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hvy) h_step_10953
    exact this.ne hv1
  · have key : aux_sym_9616 / h_step_28263 - xa / aux_sym_7712 - aux_sym_7898 / yb = (-2 * g₂ * α * β - 3 * g₃ * α ^ 2 * β) /
        (4 - g₂ * α ^ 2 - g₃ * α ^ 3) := by
      rw [eq_div_iff h_step_37854, hA, hB, h_step_35208]
      generalize lam * aux_sym_9616 + nu = y at h_step_40754 ⊢
      field_simp
      ring
    rw [key, map_div₀, h_step_3190, div_one]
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

private theorem eq_zero_of_valuation_nnreal_lem_4 (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {xa aux_sym_7712 aux_sym_7898 yb : K} {m : ℝ≥0} (hm : m < 1) (hya : aux_sym_7712 ≠ 0)
    (hyb : yb ≠ 0) (hca : aux_sym_7712 ^ 2 = 4 * xa ^ 3 - g₂ * xa - g₃)
    (hcb : yb ^ 2 = 4 * aux_sym_7898 ^ 3 - g₂ * aux_sym_7898 - g₃)
    (hsa : v (xa / aux_sym_7712) ≤ m) (aux_sym_8090 : v (aux_sym_7898 / yb) ≤ m) (hua : v (1 / aux_sym_7712) ≤ m ^ 3)
    (aux_sym_1520 : v (1 / yb) ≤ m ^ 3) :
    ∃ α β, v α ≤ m ^ 2 ∧ v β ≤ m ^ 3 ∧ α * xa + β * aux_sym_7712 = 1 ∧ α * aux_sym_7898 + β * yb = 1 ∧
      (xa = aux_sym_7898 → aux_sym_7712 = yb → α + β * ((12 * xa ^ 2 - g₂) / (2 * aux_sym_7712)) = 0) := by
  obtain ⟨aux_sym_6198, h_step_9122⟩ : ∃ s, s = xa / aux_sym_7712 := ⟨_, rfl⟩
  obtain ⟨aux_sym_6682, h_step_18522⟩ : ∃ s, s = aux_sym_7898 / yb := ⟨_, rfl⟩
  obtain ⟨aux_sym_692, h_step_1114⟩ : ∃ u, u = 1 / aux_sym_7712 := ⟨_, rfl⟩
  obtain ⟨ub, h_step_55002⟩ : ∃ u, u = 1 / yb := ⟨_, rfl⟩
  rw [← h_step_9122] at hsa
  rw [← h_step_18522] at aux_sym_8090
  rw [← h_step_1114] at hua
  rw [← h_step_55002] at aux_sym_1520
  obtain ⟨hD, hN⟩ := le_of_valuation_nnreal_lem_16 v h2 hg₂ hg₃ hm hsa aux_sym_8090 hua aux_sym_1520
  obtain ⟨D, h_step_29743⟩ : ∃ D, D = 1 + g₂ * aux_sym_6682 * (aux_sym_692 + ub) + g₃ * (aux_sym_692 ^ 2 + aux_sym_692 * ub + ub ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨N, h_step_11421⟩ : ∃ N, N = 4 * (aux_sym_6198 ^ 2 + aux_sym_6198 * aux_sym_6682 + aux_sym_6682 ^ 2) - g₂ * aux_sym_692 ^ 2 := ⟨_, rfl⟩
  rw [← h_step_29743] at hD
  rw [← h_step_11421] at hN
  have h_step_41701 : (2 : K) ≠ 0 := fun h => by rw [h, map_zero] at h2; exact zero_ne_one h2
  have hD0 : D ≠ 0 := fun h => by rw [h, map_zero] at hD; exact zero_ne_one hD
  have h_step_30090 : N / D * D = N := div_mul_cancel₀ N hD0
  have h_step_32758 : aux_sym_692 = 4 * aux_sym_6198 ^ 3 - g₂ * aux_sym_6198 * aux_sym_692 ^ 2 - g₃ * aux_sym_692 ^ 3 := by
    subst h_step_9122 h_step_1114
    field_simp
    linear_combination hca
  have hsub : ub = 4 * aux_sym_6682 ^ 3 - g₂ * aux_sym_6682 * ub ^ 2 - g₃ * ub ^ 3 := by
    subst h_step_18522 h_step_55002
    field_simp
    linear_combination hcb
  have h_step_26035 : (N / D * (aux_sym_6198 - aux_sym_6682) - (aux_sym_692 - ub)) * D = 0 := by
    rw [h_step_29743, h_step_11421] at h_step_30090 ⊢
    linear_combination (aux_sym_6198 - aux_sym_6682) * h_step_30090 - h_step_32758 + hsub
  have hla : N / D * xa + (aux_sym_692 - N / D * aux_sym_6198) * aux_sym_7712 = 1 := by
    subst h_step_9122 h_step_1114
    field_simp
    ring
  refine ⟨N / D, aux_sym_692 - N / D * aux_sym_6198, ?_, ?_, hla, ?_, ?_⟩
  · rw [map_div₀, hD, div_one]; exact hN
  · refine v.map_sub_le hua ?_
    rw [map_mul, map_div₀, hD, div_one]
    exact (mul_le_mul' hN hsa).trans_eq (by ring)
  · have hc := (mul_eq_zero.1 h_step_26035).resolve_right hD0
    have h_step_6804 : ub = N / D * aux_sym_6682 + (aux_sym_692 - N / D * aux_sym_6198) := by linear_combination hc
    rw [h_step_18522, h_step_55002] at h_step_6804
    calc N / D * aux_sym_7898 + (aux_sym_692 - N / D * aux_sym_6198) * yb = (N / D * (aux_sym_7898 / yb) + (aux_sym_692 - N / D * aux_sym_6198)) * yb := by
          field_simp
      _ = 1 := by rw [← h_step_6804]; field_simp
  · intro hx hy
    subst hx hy
    have e1 : (N / D + (aux_sym_692 - N / D * aux_sym_6198) * ((12 * xa ^ 2 - g₂) / (2 * aux_sym_7712))) * D =
        N * (1 - aux_sym_6198 * ((12 * xa ^ 2 - g₂) / (2 * aux_sym_7712))) +
          D * aux_sym_692 * ((12 * xa ^ 2 - g₂) / (2 * aux_sym_7712)) := by
      linear_combination (1 - aux_sym_6198 * ((12 * xa ^ 2 - g₂) / (2 * aux_sym_7712))) * h_step_30090
    have e2 : N * (1 - aux_sym_6198 * ((12 * xa ^ 2 - g₂) / (2 * aux_sym_7712))) +
        D * aux_sym_692 * ((12 * xa ^ 2 - g₂) / (2 * aux_sym_7712)) = 0 := by
      subst h_step_11421 h_step_29743 h_step_9122 h_step_18522 h_step_1114 h_step_55002
      field_simp
      linear_combination (36 * xa ^ 2 - 3 * g₂) * hca
    rw [e2] at e1
    exact (mul_eq_zero.1 e1).resolve_right hD0

theorem AuxNs5702.aux_lem_17760 (h : AuxNs5702 N g₂ g₃ X Y) (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {a b : A} (ha : a ∉ N) (hb : b ∉ N) (hab : a + b ∉ N)
    (h_step_5195 : 1 < v (X a)) (h_step_42629 : 1 < v (X b)) :
    1 < v (X (a + b)) ∧ v (X (a + b) / Y (a + b) - X a / Y a - X b / Y b) <
      max (v (X a / Y a)) (v (X b / Y b)) := by
  have hca := h.aux_sym_5632 a ha
  have hcb := h.aux_sym_5632 b hb
  obtain ⟨hya, h_step_21923, h_step_32916, hua⟩ := ne_zero_of_valuation_nnreal_lem_4 v h2 hg₂ hg₃ hca h_step_5195
  obtain ⟨hyb, h_step_55684, h_step_50604, aux_sym_1520⟩ := ne_zero_of_valuation_nnreal_lem_4 v h2 hg₂ hg₃ hcb h_step_42629
  have hm0 : 0 < max (v (X a / Y a)) (v (X b / Y b)) := lt_max_of_lt_left h_step_21923
  have hm1 : max (v (X a / Y a)) (v (X b / Y b)) < 1 := max_lt h_step_32916 h_step_50604
  have hsa := le_max_left (v (X a / Y a)) (v (X b / Y b))
  have aux_sym_8090 := le_max_right (v (X a / Y a)) (v (X b / Y b))
  have h_step_6109 : v (1 / Y a) ≤ (max (v (X a / Y a)) (v (X b / Y b))) ^ 3 := by
    rw [hua]; exact pow_le_pow_left₀ (by positivity) hsa 3
  have h_step_6804 : v (1 / Y b) ≤ (max (v (X a / Y a)) (v (X b / Y b))) ^ 3 := by
    rw [aux_sym_1520]; exact pow_le_pow_left₀ (by positivity) aux_sym_8090 3
  obtain ⟨α, β, hα, hβ, hla, hlb, htan⟩ :=
    eq_zero_of_valuation_nnreal_lem_4 v h2 hg₂ hg₃ hm1 hya hyb hca hcb hsa aux_sym_8090 h_step_6109 h_step_6804
  have h_step_41701 : (2 : K) ≠ 0 := fun h => by rw [h, map_zero] at h2; exact zero_ne_one h2
  obtain ⟨lam, nu, h_step_46113, h_step_5484, h_step_35208, hq, hx3, hαβ, h_step_53353⟩ : ∃ lam nu, Y a = lam * X a + nu ∧
      Y b = lam * X b + nu ∧ Y (a + b) = -(lam * X (a + b) + nu) ∧
      4 * (X a ^ 2 + X a * X b + X b ^ 2) - lam ^ 2 * (X a + X b) - (g₂ + 2 * lam * nu) = 0 ∧
      X (a + b) = lam ^ 2 / 4 - X a - X b ∧ α + β * lam = 0 ∧ β * nu = 1 := by
    by_cases hx : X a = X b
    · have hN := (h.fibre a b ha hb hx).resolve_right hab
      have hy := (h.periodic a b hN).2
      have aux_sym_9233 : a + a ∉ N := fun h' => hab (by
        have := N.sub_mem h' hN
        rwa [show a + a - (a - b) = a + b by abel] at this)
      obtain ⟨h_step_27059, h_step_44151⟩ := h.periodic (a + b) (a + a)
        (by rw [show a + b - (a + a) = -(a - b) by abel]; exact N.neg_mem hN)
      obtain ⟨hdx, hdy⟩ := h.double a ha aux_sym_9233
      have h_step_26924 := htan hx hy
      refine ⟨(12 * X a ^ 2 - g₂) / (2 * Y a), Y a - (12 * X a ^ 2 - g₂) / (2 * Y a) * X a, by ring,
        by rw [← hy, ← hx]; ring, by rw [h_step_44151, hdy, h_step_27059]; ring, ?_,
        by rw [h_step_27059, hdx, ← hx]; ring, h_step_26924, ?_⟩
      · rw [← hx]
        field_simp
        ring
      · linear_combination hla - X a * h_step_26924
    · obtain ⟨h_step_27059, h_step_44151⟩ := h.add a b ha hb hab hx
      have hxx : X a - X b ≠ 0 := sub_ne_zero.2 hx
      obtain ⟨lam, h_step_54984⟩ : ∃ l, l = (Y a - Y b) / (X a - X b) := ⟨_, rfl⟩
      rw [← h_step_54984] at h_step_27059 h_step_44151
      have aux_sym_6910 : lam * (X a - X b) = Y a - Y b := by rw [h_step_54984]; field_simp
      have h_step_5484 : Y b = lam * X b + (Y a - lam * X a) := by linear_combination aux_sym_6910
      have hαβ : α + β * lam = 0 := by
        have : (α + β * lam) * (X a - X b) = 0 := by
          linear_combination hla - hlb + β * h_step_5484
        exact (mul_eq_zero.1 this).resolve_right hxx
      refine ⟨lam, Y a - lam * X a, by ring, h_step_5484, by rw [h_step_44151]; ring, ?_, h_step_27059, hαβ,
        by linear_combination hla - X a * hαβ⟩
      have : (4 * (X a ^ 2 + X a * X b + X b ^ 2) - lam ^ 2 * (X a + X b) -
          (g₂ + 2 * lam * (Y a - lam * X a))) * (X a - X b) = 0 := by
        linear_combination (-1) * hca + hcb + ((lam * (X a - X b) - (Y a - Y b)) - 2 * Y b) * aux_sym_6910
      exact (mul_eq_zero.1 this).resolve_right hxx
  exact lt_of_valuation_nnreal_lem_4 v h2 hg₂ hg₃ hm0 hm1 hα hβ hya hyb hca (h.aux_sym_5632 _ hab) h_step_46113 h_step_5484 h_step_35208 hq hx3
    hαβ h_step_53353

end AuxNs3019.AuxNs273
