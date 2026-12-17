module

public import Proofs.Metric.DistNnrealLe9

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824

open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256
open scoped NNReal

variable {𝔏 : Type*} [aux_sym_7861 𝔏] {X : Type*} [MetricSpace X]

namespace DistNnrealNs7

theorem aux_le_lem_7574 {x ρ s : ℝ} (hρ : 1 ≤ ρ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h : ∀ r : ℝ, 0 < r → r ≤ 1 → r * x ≤ r ^ 2 * ρ ^ 2 / 2 + s) :
    x ≤ 3 / 2 * ρ * √s := by
  have h_step_22640 : 0 < ρ := by linarith
  rcases hs0.lt_or_eq with hs | hs
  · obtain ⟨t, ht⟩ : ∃ t, t = √s := ⟨_, rfl⟩
    rw [← ht]
    have aux_sym_9449 : 0 < t := ht ▸ Real.sqrt_pos.mpr hs
    have aux_sym_799 : t ≤ 1 := ht ▸ Real.sqrt_le_one.mpr hs1
    have h_step_36891 : t ^ 2 = s := ht ▸ Real.sq_sqrt hs0
    have hr0 : 0 < t / ρ := div_pos aux_sym_9449 h_step_22640
    have hr1 : t / ρ ≤ 1 := (div_le_one h_step_22640).mpr (by linarith)
    have key := h (t / ρ) hr0 hr1
    have e1 : (t / ρ) ^ 2 * ρ ^ 2 = t ^ 2 := by field_simp
    have e2 : t / ρ * x = t * (x / ρ) := by ring
    have aux_sym_5555 : t * (x / ρ) ≤ t * (3 / 2 * t) := by
      rw [← e2]
      nlinarith [key, e1, h_step_36891]
    have h3 : x / ρ ≤ 3 / 2 * t := le_of_mul_le_mul_left aux_sym_5555 aux_sym_9449
    rw [div_le_iff₀ h_step_22640] at h3
    linarith
  · subst hs
    rw [Real.sqrt_zero, mul_zero]
    by_contra hc
    push_neg at hc
    have h_step_18911 : 0 < ρ ^ 2 := by positivity
    have hr0 : 0 < min 1 (x / ρ ^ 2) := lt_min one_pos (div_pos hc h_step_18911)
    have hr1 : min 1 (x / ρ ^ 2) ≤ 1 := min_le_left _ _
    have hrx : min 1 (x / ρ ^ 2) ≤ x / ρ ^ 2 := min_le_right _ _
    have key := h _ hr0 hr1
    have h_step_46742 : min 1 (x / ρ ^ 2) * ρ ^ 2 ≤ x := by rwa [le_div_iff₀ h_step_18911] at hrx
    nlinarith [mul_le_mul_of_nonneg_left h_step_46742 hr0.le, mul_pos hr0 hc]

end DistNnrealNs7

namespace AuxNs6320

variable (S : AuxNs6320 𝔏 X)

theorem le_of_nnreal_lem_155 {n : X} (hn : n ∈ S.AuxStruct50) {u z : aux_sym_6440 𝔏} (hu : auxDef_1821 u) (hz : auxDef_1821 z)
    {r : ℝ≥0} (hr : r ≤ 1) :
    (r : ℝ) * S.aux_sym_5421 n z (S.R n u) ≤
      (r : ℝ) ^ 2 * aux_sym_2804 z ^ 2 / 2 + r * aux_sym_6129 u z + S.aux_sym_3781 n u z := by
  have h_step_13948 : n ∈ S.Z := S.fld_853 hn
  have h_step_38147 : S.R n u ∈ S.Z := S.fld_336 n hn u hu
  have h_step_28515 : auxDef_1821 (r • z) := of_nnreal_lem_359 hz r
  have h_step_50881 : S.R n (r • z) ∈ S.Z := S.fld_336 n hn _ h_step_28515
  have h0 : auxDef_1821 (0 : aux_sym_6440 𝔏) := aux_sym_6440.aux_sym_8397
  have hcmp := S.cmp n hn (S.R n u) h_step_38147 (r • z) h_step_28515
  rw [S.dist_fld_6 n hn u hu, aux_eq_lem_14871, S.aux_sym_1544 _ h_step_38147 r z hz, S.aux_sym_1544 _ h_step_13948 r z hz] at hcmp
  have hlip := S.aux_sym_2541 (S.R n u) h_step_38147 (S.R n (r • z)) h_step_50881 u 0 hu h0
  rw [S.aux_sym_4556 _ h_step_38147, S.aux_sym_4556 _ h_step_50881, sub_zero, sub_zero] at hlip
  have h_step_42919 : S.b u (S.R n u) - S.b u (S.R n (r • z)) ≤ aux_sym_2804 u * dist (S.R n u) (S.R n (r • z)) :=
    (le_abs_self _).trans hlip
  have hR := S.fld_824 n hn u u hu hu
  rw [aux_sym_2604] at hR
  have hmono := S.aux_le_lem_713 hn hu hz (s := r) (t := 1) hr
  rw [one_smul] at hmono
  have h_step_45035 : S.aux_sym_3781 n u (r • z) = S.b u (S.R n (r • z)) - S.b u n - r * aux_sym_6129 u z := by
    unfold aux_sym_3781 aux_sym_5421
    rw [eq_of_nnreal_lem_359]
  rw [h_step_45035] at hmono
  have aux_sym_6653 := dist_nonneg (x := S.R n u) (y := S.R n (r • z))
  have hu0 := aux_sym_6881 u
  unfold aux_sym_5421
  nlinarith [sq_nonneg (aux_sym_2804 u - dist (S.R n u) (S.R n (r • z)))]

theorem aux_le_lem_3932 {n : X} (hn : n ∈ S.AuxStruct50) {u z : aux_sym_6440 𝔏} (hu : auxDef_1821 u) (hz : auxDef_1821 z)
    {κ e ρ : ℝ} (hκ : |aux_sym_6129 u z| ≤ κ) (he : S.aux_sym_5421 n u (S.R n z) ≤ e) (hzρ : aux_sym_2804 z ≤ ρ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    r * S.aux_sym_5421 n z (S.R n u) ≤ r ^ 2 * ρ ^ 2 / 2 + (e + κ) ∧
      r * S.aux_sym_3781 n z u ≤ r ^ 2 * ρ ^ 2 / 2 + (e + κ) := by
  have h_step_39528 : r.toNNReal ≤ 1 := by
    rw [← Real.toNNReal_one]
    exact Real.toNNReal_le_toNNReal hr1
  have key := S.le_of_nnreal_lem_155 hn hu hz h_step_39528
  rw [Real.coe_toNNReal _ hr0.le] at key
  have hz2 : aux_sym_2804 z ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (aux_sym_6881 z) hzρ 2
  have aux_sym_4352 : r ^ 2 * aux_sym_2804 z ^ 2 ≤ r ^ 2 * ρ ^ 2 := mul_le_mul_of_nonneg_left hz2 (sq_nonneg r)
  have hδ : S.aux_sym_3781 n u z = S.aux_sym_5421 n u (S.R n z) - aux_sym_6129 u z := rfl
  have h_step_9480 := neg_abs_le (aux_sym_6129 u z)
  have h_step_18868 : 0 ≤ κ := (abs_nonneg _).trans hκ
  have hD : S.aux_sym_3781 n z u = S.aux_sym_5421 n z (S.R n u) - aux_sym_6129 u z := by
    unfold aux_sym_3781
    rw [aux_sym_876]
  refine ⟨?_, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hr1) (show 0 ≤ κ + aux_sym_6129 u z by linarith),
      mul_nonneg hr0.le h_step_18868]
  · rw [hD]
    nlinarith

theorem aux_le_lem_7396 {n : X} (hn : n ∈ S.AuxStruct50) {u z : aux_sym_6440 𝔏} (hu : auxDef_1821 u) (hz : auxDef_1821 z)
    {κ e : ℝ} (hκ : |aux_sym_6129 u z| ≤ κ) (he : S.aux_sym_5421 n u (S.R n z) ≤ e) :
    0 ≤ S.aux_sym_3781 n u z ∧ S.aux_sym_3781 n u z ≤ e + κ := by
  have h0 := S.aux_le_lem_10636 hn hu hz
  have h1 : S.aux_sym_3781 n u z = S.aux_sym_5421 n u (S.R n z) - aux_sym_6129 u z := rfl
  have := neg_abs_le (aux_sym_6129 u z)
  exact ⟨h0, by linarith⟩

theorem aux_le_lem_1239 {n : X} (hn : n ∈ S.AuxStruct50) {u z : aux_sym_6440 𝔏} (hu : auxDef_1821 u) (hz : auxDef_1821 z)
    {κ e ρ : ℝ} (hκ : |aux_sym_6129 u z| ≤ κ) (he : S.aux_sym_5421 n u (S.R n z) ≤ e) (h_step_44514 : e + κ ≤ 1)
    (hzρ : aux_sym_2804 z ≤ ρ) (hρ : 1 ≤ ρ) :
    S.aux_sym_3781 n z u ≤ 3 / 2 * ρ * √(e + κ) := by
  obtain ⟨h0, h1⟩ := S.aux_le_lem_7396 hn hu hz hκ he
  exact DistNnrealNs7.aux_le_lem_7574 hρ (h0.trans h1) h_step_44514 fun r hr0 hr1 =>
    (S.aux_le_lem_3932 hn hu hz hκ he hzρ hr0 hr1).2

theorem aux_le_lem_952 {n : X} (hn : n ∈ S.AuxStruct50) {u z : aux_sym_6440 𝔏} (hu : auxDef_1821 u) (hz : auxDef_1821 z)
    {κ e ρ : ℝ} (hκ : |aux_sym_6129 u z| ≤ κ) (he : S.aux_sym_5421 n u (S.R n z) ≤ e) (h_step_44514 : e + κ ≤ 1)
    (hzρ : aux_sym_2804 z ≤ ρ) (hρ : 1 ≤ ρ) :
    S.aux_sym_5421 n z (S.R n u) ≤ 2 * ρ * √(e + κ) := by
  obtain ⟨h0, h1⟩ := S.aux_le_lem_7396 hn hu hz hκ he
  have h := DistNnrealNs7.aux_le_lem_7574 hρ (h0.trans h1) h_step_44514 fun r hr0 hr1 =>
    (S.aux_le_lem_3932 hn hu hz hκ he hzρ hr0 hr1).1
  have : 0 ≤ ρ * √(e + κ) := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  linarith

theorem dist_le_lem_56 {n : X} (hn : n ∈ S.AuxStruct50) {u z : aux_sym_6440 𝔏} (hu : auxDef_1821 u) (hz : auxDef_1821 z)
    (aux_sym_1520 : auxDef_9217 u) (hzb : auxDef_9217 z)
    {κ e ρ : ℝ} (hκ : |aux_sym_6129 u z| ≤ κ) (he : S.aux_sym_5421 n u (S.R n z) ≤ e) (h_step_44514 : e + κ ≤ 1)
    (hzρ : aux_sym_2804 z ≤ ρ) (hρ : 1 ≤ ρ) :
    dist (S.R (S.R n z) u) (S.R (S.R n u) z) ≤ 5 * √ρ * (e + κ) ^ (1 / 4 : ℝ) := by
  obtain ⟨aux_sym_6035, hδ⟩ := S.aux_le_lem_7396 hn hu hz hκ he
  have hs0 : 0 ≤ e + κ := aux_sym_6035.trans hδ
  have hA := S.dist_le_lem_348 hn hu hz hzb
  have hB := S.dist_le_lem_348 hn hz hu aux_sym_1520
  rw [aux_sym_7494 z u] at hB
  have hD := S.aux_le_lem_1239 hn hu hz hκ he h_step_44514 hzρ hρ
  obtain ⟨q, hq⟩ : ∃ q, q = (e + κ) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  rw [← hq]
  have aux_sym_2439 : 0 ≤ q := hq ▸ Real.rpow_nonneg hs0 _
  have aux_sym_5010 : q ^ 2 = √(e + κ) := by
    rw [hq, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs0]
    norm_num
  have h_step_22640 : 0 ≤ ρ := by linarith
  have h_step_3054 : √ρ ^ 2 = ρ := Real.sq_sqrt h_step_22640
  have h_step_51073 : 0 ≤ √ρ := Real.sqrt_nonneg ρ
  have h_step_50534 : √(e + κ) ≤ 1 := Real.sqrt_le_one.mpr h_step_44514
  have h_step_27875 : 0 ≤ √(e + κ) := Real.sqrt_nonneg _
  have hss : e + κ ≤ √(e + κ) := by
    have := Real.sq_sqrt hs0
    nlinarith
  have aux_sym_4786 : 0 ≤ 2 * √ρ * q := by positivity
  have aux_sym_10464 : (2 * √ρ * q) ^ 2 = 4 * ρ * √(e + κ) := by
    rw [show (2 * √ρ * q) ^ 2 = 4 * √ρ ^ 2 * q ^ 2 by ring, h_step_3054, aux_sym_5010]
  have h_step_38953 : 0 ≤ ρ * √(e + κ) := mul_nonneg h_step_22640 h_step_27875
  have hA' : dist (S.R n (u ⊞₂ z)) (S.R (S.R n z) u) ≤ 2 * √ρ * q := by
    refine (pow_le_pow_iff_left₀ dist_nonneg aux_sym_4786 two_ne_zero).mp ?_
    rw [aux_sym_10464]
    nlinarith
  have hB' : dist (S.R n (u ⊞₂ z)) (S.R (S.R n u) z) ≤ 2 * √ρ * q := by
    refine (pow_le_pow_iff_left₀ dist_nonneg aux_sym_4786 two_ne_zero).mp ?_
    rw [aux_sym_10464]
    nlinarith
  calc dist (S.R (S.R n z) u) (S.R (S.R n u) z)
      ≤ dist (S.R (S.R n z) u) (S.R n (u ⊞₂ z)) + dist (S.R n (u ⊞₂ z)) (S.R (S.R n u) z) :=
        dist_triangle _ _ _
    _ ≤ 2 * √ρ * q + 2 * √ρ * q := add_le_add (by rw [dist_comm]; exact hA') hB'
    _ ≤ 5 * √ρ * q := by nlinarith [mul_nonneg h_step_51073 aux_sym_2439]

end AuxNs6320

end aux_sym_10207.AuxNs1824

