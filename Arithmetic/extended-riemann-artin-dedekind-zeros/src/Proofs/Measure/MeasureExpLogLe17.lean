module
public import Proofs.Measure.MeasureExpLog14
public import Proofs.Measure.MeasurableMeasureZmodMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs2783

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200 aux_sym_10207.AuxNs4689

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}


private theorem exp_log_le_lem_130 {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) :
    h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  set t := Real.log (μ / h) / η with ht
  have h1 : ((⌈t⌉ - 1 : ℤ) : ℝ) < t := by push_cast; linarith [Int.ceil_lt_add_one t]
  have h2 : t ≤ ((⌈t⌉ - 1 : ℤ) : ℝ) + 1 := by push_cast; linarith [Int.le_ceil t]
  have h_step_27654 : 0 < μ / h := div_pos hμ hh
  have ht' : t * η = Real.log (μ / h) := by rw [ht, div_mul_cancel₀ _ hη.ne']
  have aux_sym_4200 : h * Real.exp (t * η) = μ := by
    rw [ht', Real.exp_log h_step_27654]; field_simp
  constructor
  · rw [← aux_sym_4200]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right h1 hη)) hh
  · conv_lhs => rw [← aux_sym_4200]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h2 hη.le)) hh.le

private theorem exp_le_lem_75 {η : ℝ} (hη : 0 < η) (h_step_21851 : η ≤ 1) : Real.exp η ≤ 1 + 2 * η := by
  have := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos hη]; exact h_step_21851)
  rw [abs_of_pos hη] at this
  linarith [le_abs_self (Real.exp η - 1)]

private theorem aux_lem_5941 {h η μ : ℝ} {k₀ k : ℤ} (hh : 0 < h) (hη : 0 < η) (hk₀ : k₀ ≤ k)
    (h_step_1651 : k + 1 ≤ logDef_79 η) (t1 : h * Real.exp (k * η) < μ) (t2 : μ ≤ h * Real.exp ((k + 1) * η)) :
    μ ∈ expDef_70 h η k₀ := by
  have e1 : (k₀ : ℝ) ≤ k := by exact_mod_cast hk₀
  have e2 : (k : ℝ) + 1 ≤ logDef_79 η := by exact_mod_cast h_step_1651
  refine ⟨lt_of_le_of_lt ?_ t1, le_trans t2 ?_⟩
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right e1 hη.le)) hh.le
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right e2 hη.le)) hh.le

private theorem aux_le_lem_4957 {h η β : ℝ} {k : ℤ} (hh : 0 < h) (hη : 0 < η) (hβ : 0 < β) (h_step_10953 : β ≤ 1 / 20)
    (h_step_42568 : expDef_20 h η β k) : 0 ≤ k ∧ k + 1 ≤ logDef_79 η := by
  obtain ⟨aux_sym_7635, aux_sym_4725⟩ := h_step_42568
  unfold aux_sym_9400 at aux_sym_7635
  unfold aux_sym_9400 aux_sym_8062 at aux_sym_4725
  constructor
  · by_contra hk
    have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have : Real.exp (k * η) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith
  · have hlt : Real.exp ((k + 1) * η) < 2 := by nlinarith
    have aux_sym_5417 : ((k : ℝ) + 1) * η < Real.log 2 := by
      rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]; exact hlt
    have hc : ((k : ℝ) + 1) < Real.log 2 / η := by rw [lt_div_iff₀ hη]; exact aux_sym_5417
    have aux_sym_514 := lt_of_lt_of_le hc (Int.le_ceil (Real.log 2 / η))
    unfold logDef_79
    have hc3 : ((k + 1 : ℤ) : ℝ) < (⌈Real.log 2 / η⌉ : ℝ) := by push_cast; exact aux_sym_514
    exact (Int.cast_lt.mp hc3).le

private theorem aux_le_lem_3082 {a b c μ ν R l ρ η : ℝ} (ha : 0 < a) (hR : 0 < R) (hρ : R ≤ ρ) (h_step_17229 : 0 ≤ l)
    (h_step_35672 : l ≤ R) (hμν : μ ≤ ν) (hν : ν - μ ≤ 2 * η * μ) (h_step_24515 : μ ≤ 3 * a) (hη : 0 ≤ η) :
    3 * a * (c + R * b / 2) + max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) * (R / 2 - l) ≤
      max (3 * a * ρ) 0 *
          max ((3 * a * (c + R * b / 2) + max 0 (6 * min (a * b) ν - 3 * a * b - 2 * ν) * (R / 2 - l)) /
            (3 * a * ρ)) 0 +
        max (30 * a * ρ * η) 0 := by
  have h_step_22640 : 0 < ρ := lt_of_lt_of_le hR hρ
  have hD : 0 < 3 * a * ρ := by positivity
  set g₁ := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) with hg₁
  set g₂ := max 0 (6 * min (a * b) ν - 3 * a * b - 2 * ν) with hg₂
  set X' := 3 * a * (c + R * b / 2) + g₂ * (R / 2 - l) with hX'
  have hm1 : min (a * b) μ ≤ min (a * b) ν := min_le_min_left _ hμν
  have aux_sym_3668 : min (a * b) ν ≤ min (a * b) μ + (ν - μ) := by
    rw [← min_add_add_right]
    exact min_le_min (by linarith) (by linarith)
  have hg : |g₁ - g₂| ≤ 8 * (ν - μ) := by
    rw [hg₁, hg₂, max_comm 0, max_comm 0]
    refine le_trans (abs_max_sub_max_le_abs _ _ _) ?_
    rw [abs_le]
    constructor <;> linarith
  have hl : |R / 2 - l| ≤ R / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hdiff : (g₁ - g₂) * (R / 2 - l) ≤ 30 * a * ρ * η := by
    have h1 : (g₁ - g₂) * (R / 2 - l) ≤ |g₁ - g₂| * |R / 2 - l| := by
      rw [← abs_mul]; exact le_abs_self _
    have h2 : |g₁ - g₂| * |R / 2 - l| ≤ 8 * (ν - μ) * (R / 2) :=
      mul_le_mul hg hl (abs_nonneg _) (by linarith)
    have h3 : 8 * (ν - μ) * (R / 2) ≤ 8 * (2 * η * μ) * (R / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h4 : η * μ * R ≤ η * (3 * a) * ρ :=
      mul_le_mul (mul_le_mul_of_nonneg_left h_step_24515 hη) hρ hR.le (by positivity)
    have h5 : 0 ≤ a * ρ * η := by positivity
    nlinarith
  have h_step_7688 : 3 * a * (c + R * b / 2) + g₁ * (R / 2 - l) ≤ X' + 30 * a * ρ * η := by
    rw [hX']; nlinarith
  have hA : X' ≤ max (3 * a * ρ) 0 * max (X' / (3 * a * ρ)) 0 := by
    rw [max_eq_left hD.le]
    calc X' = 3 * a * ρ * (X' / (3 * a * ρ)) := by field_simp
      _ ≤ 3 * a * ρ * max (X' / (3 * a * ρ)) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hD.le
  have hB : 30 * a * ρ * η ≤ max (30 * a * ρ * η) 0 := le_max_left _ _
  linarith

private theorem aux_le_lem_4676 {a b hE e em μ β η : ℝ} (ha : 0 < a) (hb : b = 1) (hee : e * em = 1)
    (he : e ≤ 1 + 2 * η) (hem : 1 - η ≤ em) (h_step_16991 : 0 < em) (hβ : 0 < β) (h_step_10953 : β ≤ 1 / 20)
    (hη : 0 < η) (h_step_18742 : η ≤ β / 100) (t1 : hE < μ) (t2 : μ ≤ hE * e)
    (hoff : hE < a * (1 - β) ∨ a * (1 + β) < hE * e) :
    max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) ≤ a * (1 - 2 * β + 4 * η) := by
  subst hb
  have hpos : 0 ≤ a * (1 - 2 * β + 4 * η) := mul_nonneg ha.le (by linarith)
  refine max_le hpos ?_
  rcases hoff with hA | hB
  · have aux_sym_2099 : min (a * 1) μ ≤ μ := min_le_right _ _
    have he0 : 0 ≤ e := by nlinarith
    have h1 : hE * e ≤ a * (1 - β) * e := mul_le_mul_of_nonneg_right hA.le he0
    have h2 : a * (1 - β) * e ≤ a * (1 - β) * (1 + 2 * η) :=
      mul_le_mul_of_nonneg_left he (mul_nonneg ha.le (by linarith))
    have h3 : 0 ≤ a * β * η := by positivity
    nlinarith
  · have aux_sym_2099 : min (a * 1) μ ≤ a * 1 := min_le_left _ _
    have h1 : a * (1 + β) * em ≤ hE * e * em := mul_le_mul_of_nonneg_right hB.le h_step_16991.le
    have h_step_48525 : hE * e * em = hE := by rw [mul_assoc, hee, mul_one]
    have h2 : a * (1 + β) * (1 - η) ≤ a * (1 + β) * em :=
      mul_le_mul_of_nonneg_left hem (mul_nonneg ha.le (by linarith))
    have h3 : 0 ≤ a * β * η := by positivity
    nlinarith

private theorem aux_le_lem_2524 {a b c μ R l ρ r η β : ℝ} (ha : 0 < a) (hb : b = 1) (hR : 0 < R) (hρ : R ≤ ρ)
    (h_step_17229 : 0 ≤ l) (hc : c ≤ 2 * r) (hβ : 0 < β) (h_step_18742 : η ≤ β / 100)
    (h_step_37646 : 60 * r ≤ β * R) (hg : max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) ≤ a * (1 - 2 * β + 4 * η)) :
    3 * a * (c + R * b / 2) + max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) * (R / 2 - l) ≤
      max (3 * a * ρ) 0 * max ((2 - 4 / 5 * β) * R / (3 * ρ)) 0 + max (30 * a * ρ * η) 0 := by
  subst hb
  have h_step_22640 : 0 < ρ := lt_of_lt_of_le hR hρ
  have hD : 0 < 3 * a * ρ := by positivity
  set g := max 0 (6 * min (a * 1) μ - 3 * a * 1 - 2 * μ) with hgd
  have hg0 : 0 ≤ g := le_max_left _ _
  have hA : (2 - 4 / 5 * β) * a * R ≤ max (3 * a * ρ) 0 * max ((2 - 4 / 5 * β) * R / (3 * ρ)) 0 := by
    rw [max_eq_left hD.le]
    calc (2 - 4 / 5 * β) * a * R = 3 * a * ρ * ((2 - 4 / 5 * β) * R / (3 * ρ)) := by field_simp
      _ ≤ 3 * a * ρ * max ((2 - 4 / 5 * β) * R / (3 * ρ)) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) hD.le
  have hB : 0 ≤ max (30 * a * ρ * η) 0 := le_max_right _ _
  have h1 : g * (R / 2 - l) ≤ g * (R / 2) := mul_le_mul_of_nonneg_left (by linarith) hg0
  have h2 : g * (R / 2) ≤ a * (1 - 2 * β + 4 * η) * (R / 2) := mul_le_mul_of_nonneg_right hg (by linarith)
  have h3 : 3 * a * c ≤ 3 * a * (2 * r) := mul_le_mul_of_nonneg_left hc (by positivity)
  have h4 : a * (60 * r) ≤ a * (β * R) := mul_le_mul_of_nonneg_left h_step_37646 ha.le
  have h5 : a * (η * R) ≤ a * (β / 100 * R) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_step_18742 hR.le) ha.le
  have aux_sym_10106 : 0 ≤ a * (β * R) := by positivity
  nlinarith

private theorem nnreal_le_lem_20 {a R t μ : ℝ} (X : ℝ≥0) (hμ : 0 < μ) :
    3 * a * (((0 : ℝ≥0) : ℝ) + R * ((0 : ℝ≥0) : ℝ) / 2) +
      max 0 (6 * min (a * ((0 : ℝ≥0) : ℝ)) μ - 3 * a * ((0 : ℝ≥0) : ℝ) - 2 * μ) * t ≤ (X : ℝ) := by
  have hm : min (a * ((0 : ℝ≥0) : ℝ)) μ = 0 := by rw [NNReal.coe_zero, mul_zero]; exact min_eq_left hμ.le
  have hx : max (0 : ℝ) (6 * 0 - 3 * a * ((0 : ℝ≥0) : ℝ) - 2 * μ) = 0 := by
    rw [NNReal.coe_zero]; exact max_eq_left (by linarith)
  rw [hm, hx, NNReal.coe_zero]
  simp only [mul_zero, zero_add, zero_div, zero_mul]
  exact X.2

theorem indicator_le_lem_6 (hN : aux_sym_25 h η β r k₀) (i : ℕ) (l : Fin (aux_sym_637 β r + 1)) (j : ℕ) {μ : ℝ}
    (hμ : μ ∈ auxDef_1974 (aux_sym_9400 h)) :
    nnrealIndicatorDef_4 (aux_sym_637 β r) (aux_sym_9400 h) ((aux_sym_9583 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i)).aux_sym_3831 h η)
            ((aux_sym_6792 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i)).aux_sym_3831 h η) l j μ ≤ (Real.toNNReal (3 * aux_sym_9400 h * aux_sym_3513 β r) * (aux_sym_8204 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) l).aux_sym_3831 h η j μ +
            (if j < r then (expDef_70 h η k₀).indicator (fun _ => Real.toNNReal (30 * aux_sym_9400 h * aux_sym_3513 β r * η)) μ else 0)) := by
  have hh := hN.h_pos
  have hη := hN.fld_2681
  have hβ := hN.fld_2271
  have h_step_10953 := hN.fld_1526
  have h_step_18742 := hN.fld_1681
  have h_step_21050 : 0.76 * aux_sym_9400 h ≤ μ := hμ
  have ha : 0 < aux_sym_9400 h := by unfold aux_sym_9400; positivity
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) h_step_21050
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.fld_2639
  have hR : (0 : ℝ) < aux_sym_637 β r := by
    have h_step_14821 : (0 : ℝ) < 60 * (r : ℝ) / β := div_pos (by linarith) hβ
    exact Nat.cast_pos.mpr (Nat.ceil_pos.mpr h_step_14821)
  have hρ : (aux_sym_637 β r : ℝ) ≤ aux_sym_3513 β r := by unfold aux_sym_3513; push_cast; linarith
  have h_step_35672 : ((l : ℕ) : ℝ) ≤ aux_sym_637 β r := by exact_mod_cast Nat.lt_succ_iff.mp l.2
  have h_step_37646 : 60 * (r : ℝ) ≤ β * aux_sym_637 β r := by
    have := Nat.le_ceil (60 * (r : ℝ) / β)
    rw [div_le_iff₀ hβ] at this
    unfold aux_sym_637; linarith
  have h_step_21851 : η ≤ 1 := by linarith
  obtain ⟨t1, t2⟩ := exp_log_le_lem_130 hh hη hμ0
  simp only [nnrealIndicatorDef_4, Set.indicator_of_mem hμ, aux_sym_2427.aux_sym_3831, hμ0, ↓reduceIte, aux_sym_8122, AuxNs829.aux_sym_7793]
  generalize ⌈Real.log (μ / h) / η⌉ - 1 = k at t1 t2 ⊢
  rw [Real.toNNReal_le_iff_le_coe]
  have aux_sym_2758 : Real.exp ((k + 1) * η) = Real.exp (k * η) * Real.exp η := by
    rw [← Real.exp_add]; ring_nf
  by_cases h_step_42568 : expDef_20 h η β k
  · obtain ⟨aux_sym_6142, h_step_1651⟩ := aux_le_lem_4957 hh hη hβ h_step_10953 h_step_42568
    simp only [aux_sym_9583, aux_sym_6792, aux_sym_8204, h_step_42568, ↓reduceIte]
    by_cases hj : j < r
    · rw [Set.indicator_of_mem (aux_lem_5941 hh hη (le_trans hN.fld_2185 aux_sym_6142) h_step_1651 t1 t2)]
      simp only [hj, ↓reduceIte, auxDef_14038, auxDef_8924, aux_sym_8062, NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal']
      have h_step_34082 : μ ≤ 3 * aux_sym_9400 h := by
        have := h_step_42568.2; unfold aux_sym_8062 at this; nlinarith
      have hν : h * Real.exp ((k + 1) * η) - μ ≤ 2 * η * μ := by
        rw [aux_sym_2758]
        have := exp_le_lem_75 hη h_step_21851
        nlinarith [Real.exp_pos η, Real.exp_pos (k * η)]
      exact aux_le_lem_3082 ha hR hρ (Nat.cast_nonneg _) h_step_35672 t2 hν h_step_34082 hη.le
    · have hω : AuxNs259.auxDef_13334 r η k₀ i j k = 0 := by
        have aux_sym_6640 : k < ⌈Real.log 2 / η⌉ := by unfold logDef_79 at h_step_1651; omega
        unfold AuxNs259.auxDef_13334 AuxNs259.aux_sym_165
        simp only [aux_sym_6142, aux_sym_6640, and_self, ↓reduceIte, Real.toNNReal_eq_zero]
        have h_step_39101 : (r : ℝ) ≤ j := by exact_mod_cast Nat.le_of_not_lt hj
        have aux_sym_8999 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
        rw [sub_nonpos, le_div_iff₀ (by linarith)]
        linarith
      rw [hω, mul_zero]
      exact nnreal_le_lem_20 _ hμ0
  · simp only [aux_sym_9583, aux_sym_6792, aux_sym_8204, h_step_42568, ↓reduceIte]
    by_cases hW : auxDef_7234 η k₀ k
    · by_cases hj : j < r
      · rw [Set.indicator_of_mem (aux_lem_5941 hh hη hW.1 (by have := hW.2; omega) t1 t2)]
        simp only [hW, hj, ↓reduceIte, NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal', NNReal.coe_natCast]
        have hg := aux_le_lem_4676 (a := aux_sym_9400 h) (b := ((1 : ℝ≥0) : ℝ)) (hE := h * Real.exp (k * η))
          (e := Real.exp η) (em := Real.exp (-η)) (μ := μ) ha NNReal.coe_one
          (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]) (exp_le_lem_75 hη h_step_21851)
          (by linarith [Real.add_one_le_exp (-η)]) (Real.exp_pos _) hβ h_step_10953 hη h_step_18742 t1
          (by rw [mul_assoc, ← aux_sym_2758]; exact t2)
          (by
            unfold expDef_20 aux_sym_8062 at h_step_42568
            rw [mul_assoc, ← aux_sym_2758]
            by_contra hc
            push Not at hc
            exact h_step_42568 ⟨hc.1, hc.2⟩)
        have hc : (((2 * r - j : ℕ) : ℝ)) ≤ 2 * r := by
          have := Nat.sub_le (2 * r) j
          exact_mod_cast this
        exact aux_le_lem_2524 ha NNReal.coe_one hR hρ (Nat.cast_nonneg _) hc hβ h_step_18742 h_step_37646 hg
      · simp only [hW, hj, ↓reduceIte]
        exact nnreal_le_lem_20 _ hμ0
    · simp only [hW, ↓reduceIte]
      exact nnreal_le_lem_20 _ hμ0

end aux_sym_10207.AuxNs200.AuxNs2783
