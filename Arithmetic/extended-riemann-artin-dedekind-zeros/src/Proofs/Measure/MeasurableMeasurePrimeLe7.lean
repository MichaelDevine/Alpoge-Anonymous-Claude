module
public import Proofs.Measure.MeasureExpLog14
public import Proofs.Measure.MeasurableMeasureZmodMem
public import Proofs.Measure.MeasurableMeasurePrimeLe6
public import Proofs.Measure.MeasurableMeasureExpLe2
public import Proofs.Measure.MeasureExpLogLe17

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829

open AuxNs4689

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

private theorem exp_log_le_lem_57 {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) :
    h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  have h1 : ((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) < Real.log (μ / h) / η := by
    push_cast; linarith [Int.ceil_lt_add_one (Real.log (μ / h) / η)]
  have h2 : Real.log (μ / h) / η ≤ ((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1 := by
    push_cast; linarith [Int.le_ceil (Real.log (μ / h) / η)]
  have h_step_27654 : 0 < μ / h := div_pos hμ hh
  constructor
  · have e : ((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η < Real.log (μ / h) := by
      have := mul_lt_mul_of_pos_right h1 hη
      rwa [div_mul_cancel₀ _ hη.ne'] at this
    have := Real.exp_lt_exp.mpr e
    rw [Real.exp_log h_step_27654] at this
    calc h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < h * (μ / h) :=
          mul_lt_mul_of_pos_left this hh
      _ = μ := by field_simp
  · have e : Real.log (μ / h) ≤ (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η := by
      have := mul_le_mul_of_nonneg_right h2 hη.le
      rwa [div_mul_cancel₀ _ hη.ne'] at this
    have := Real.exp_le_exp.mpr e
    rw [Real.exp_log h_step_27654] at this
    calc μ = h * (μ / h) := by field_simp
      _ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) :=
          mul_le_mul_of_nonneg_left this hh.le

private theorem measurable_lem_122 (P : aux_sym_2427) (h η : ℝ) (j : ℕ) : Measurable (P.aux_sym_3831 h η j) := by
  unfold aux_sym_2427.aux_sym_3831
  refine Measurable.ite (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) ?_ measurable_const
  exact (measurable_of_countable fun z : ℤ => P j (z - 1)).comp
    (Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η))

private theorem aux_le_lem_8573 (X Y D : ℝ) (hD : 0 < D) : |max X 0 / D - max (Y / D) 0| ≤ |X - Y| / D := by
  have e : max X 0 / D = max (X / D) 0 := by rw [← max_div_div_right hD.le, zero_div]
  rw [e]
  calc |max (X / D) 0 - max (Y / D) 0| ≤ |X / D - Y / D| := abs_max_sub_max_le_abs _ _ _
    _ = |X - Y| / D := by rw [← sub_div, abs_div, abs_of_pos hD]

private theorem aux_le_lem_7020 {a b c μ ν R l ρ η : ℝ} (ha : 0 < a) (hR : 0 < R) (hρ : R ≤ ρ) (h_step_17229 : 0 ≤ l)
    (h_step_35672 : l ≤ R) (hμν : μ ≤ ν) (hν : ν - μ ≤ 2 * η * μ) (h_step_24515 : μ ≤ 3 * a) (hη : 0 ≤ η) :
    |(3 * a * (c + R * b / 2) + max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) * (R / 2 - l)) -
      (3 * a * (c + R * b / 2) + max 0 (6 * min (a * b) ν - 3 * a * b - 2 * ν) * (R / 2 - l))| /
      (3 * a * ρ) ≤ 10 * η := by
  have h_step_22640 : 0 < ρ := lt_of_lt_of_le hR hρ
  set g₁ := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) with hg₁
  set g₂ := max 0 (6 * min (a * b) ν - 3 * a * b - 2 * ν) with hg₂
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
  rw [div_le_iff₀ (by positivity)]
  have e : (3 * a * (c + R * b / 2) + g₁ * (R / 2 - l)) - (3 * a * (c + R * b / 2) + g₂ * (R / 2 - l)) =
      (g₁ - g₂) * (R / 2 - l) := by ring
  rw [e, abs_mul]
  have h1 : |g₁ - g₂| * |R / 2 - l| ≤ 8 * (ν - μ) * (R / 2) :=
    mul_le_mul hg hl (abs_nonneg _) (by linarith)
  have h2 : 8 * (ν - μ) * (R / 2) ≤ 8 * (2 * η * μ) * (R / 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h3 := mul_nonneg (mul_nonneg hη hR.le) (sub_nonneg.mpr h_step_24515)
  have h4 := mul_le_mul_of_nonneg_left hρ (by positivity : (0 : ℝ) ≤ 24 * η * a)
  have h5 := mul_nonneg (mul_nonneg hη ha.le) h_step_22640.le
  nlinarith

theorem nnreal_le_lem_38 (hN : aux_sym_25 h η β r k₀) {ω : aux_sym_2427} (hω : ∀ j k, ω j k ≤ 1) (i : Fin (aux_sym_637 β r + 1)) (j : ℕ) {μ : ℝ}
    (hμ : μ ∈ auxDef_1974 (aux_sym_9400 h)) (hμ' : μ ≤ 3 * aux_sym_9400 h) :
    |(nnrealIndicatorDef_4 (aux_sym_637 β r) (aux_sym_9400 h) (ω.aux_sym_3831 h η) (aux_sym_2427.aux_sym_3831 (fun j k => (r : ℝ≥0) * ω j k) h η) i j μ : ℝ) /
        (3 * aux_sym_9400 h * aux_sym_3513 β r) - ((auxDef_14038 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) i).aux_sym_3831 h η j μ : ℝ)| ≤ 10 * η := by
  have hh := hN.h_pos
  have hη := hN.fld_2681
  have ha : 0 < aux_sym_9400 h := by unfold aux_sym_9400; positivity
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) (show (0.76 : ℝ) * aux_sym_9400 h ≤ μ from hμ)
  obtain ⟨-, t2⟩ := exp_log_le_lem_57 hh hη hμ0
  have t1 := (exp_log_le_lem_57 hh hη hμ0).1
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.fld_2639
  have hR : (0 : ℝ) < aux_sym_637 β r := by
    have h_step_14821 : (0 : ℝ) < 60 * (r : ℝ) / β := div_pos (by linarith) hN.fld_2271
    exact Nat.cast_pos.mpr (Nat.ceil_pos.mpr h_step_14821)
  have hρ : (aux_sym_637 β r : ℝ) ≤ aux_sym_3513 β r := by unfold aux_sym_3513; push_cast; linarith
  have h_step_51390 : ((i : ℕ) : ℝ) ≤ aux_sym_637 β r := by exact_mod_cast Nat.lt_succ_iff.mp i.2
  have h_step_21851 : η ≤ 1 := by linarith [hN.fld_1681, hN.fld_1526]
  have aux_sym_4200 : Real.exp η - 1 ≤ 2 * η := by
    have := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos hη]; exact h_step_21851)
    rw [abs_of_pos hη] at this
    exact le_trans (le_abs_self _) this
  have hν : h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) - μ ≤ 2 * η * μ := by
    have e : h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) =
        h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) * Real.exp η := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    rw [e]
    have m1 := mul_le_mul_of_nonneg_right t1.le (Real.exp_pos η).le
    have aux_sym_1112 := mul_le_mul_of_nonneg_left aux_sym_4200 hμ0.le
    nlinarith
  simp only [nnrealIndicatorDef_4, Set.indicator_of_mem hμ, aux_sym_2427.aux_sym_3831, if_pos hμ0, auxDef_14038, auxDef_8924, aux_sym_8062, aux_sym_8122, AuxNs829.aux_sym_7793,
    Real.coe_toNNReal']
  exact le_trans (aux_le_lem_8573 _ _ _ (mul_pos (mul_pos (by norm_num) ha) (lt_of_lt_of_le hR hρ)))
    (aux_le_lem_7020 ha hR hρ (Nat.cast_nonneg _) h_step_51390 t2 hν hμ' hη.le)

def indicatorDef_6 (h η β : ℝ) (r : ℕ) (k₀ : ℤ) (i : ℕ) : AuxNs829.aux_decl_584 (aux_sym_637 β r) := fun l j μ =>
  Real.toNNReal (3 * aux_sym_9400 h * aux_sym_3513 β r) * (aux_sym_8204 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) l).aux_sym_3831 h η j μ +
    (if j < r then (expDef_70 h η k₀).indicator (fun _ => Real.toNNReal (30 * aux_sym_9400 h * aux_sym_3513 β r * η)) μ else 0)

theorem ne_zero_of_prime_exp_lem (hN : aux_sym_25 h η β r k₀) {p n : ℕ} [Fact p.Prime] {lo : ℝ} (hlo : 2 ≤ lo)
    (hp : 3 * aux_sym_9400 h ≤ p * lo) (hrn : r ≤ n) (h_step_50089 : lo ≤ h * Real.exp (k₀ * η))
    (h_step_41930 : ∀ μ ∈ expDef_70 h η k₀, μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p) (i : ℕ) :
    ∃ L : NnrealStruct2 p n, (L.a : ℝ) = aux_sym_9400 h ∧ L.lo = lo ∧ L.aux_sym_7644 = r ∧
      L.b = (aux_sym_9583 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i)).aux_sym_3831 h η ∧
      L.c = (aux_sym_6792 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i)).aux_sym_3831 h η ∧
      measurableDef L (expDef_70 h η k₀) ∧ AuxNs829.auxDef_3059 n (indicatorDef_6 h η β r k₀ i) ∧
      (∀ l j μ, μ ∈ auxDef_1974 L.a → nnrealIndicatorDef_4 (aux_sym_637 β r) L.a L.b L.c l j μ ≤ indicatorDef_6 h η β r k₀ i l j μ) ∧
      (∀ l j μ, μ ∉ auxDef_1974 L.a → indicatorDef_6 h η β r k₀ i l j μ = indicatorDef_6 h η β r k₀ i 0 j μ) ∧
      (∀ j μ, (L.c j μ : ℝ) ≤ 2 * r) ∧
      (∀ j μ, μ ∉ auxDef_1974 L.a → j < L.aux_sym_7644 → L.c 0 μ ≠ 0 →
        3 * L.a * ((2 * r : ℝ) + aux_sym_637 β r / 2) + μ * aux_sym_637 β r / 2 ≤ indicatorDef_6 h η β r k₀ i 0 j μ) := by
  obtain ⟨L, ha, h_step_21650, hD, hb, hc, aux_sym_8976, aux_sym_514⟩ := AuxNs2783.le_of_prime_exp_lem hN hlo hp hrn h_step_50089 h_step_41930 i
  refine ⟨L, ha, h_step_21650, hD, hb, hc, aux_sym_8976, AuxNs2783.indicator_lt_lem hN hrn i, ?_, ?_, aux_sym_514, ?_⟩
  · intro l j μ hμ
    rw [ha] at hμ
    rw [ha, hb, hc]
    exact AuxNs2783.indicator_le_lem_6 hN i l j hμ
  · intro l j μ hμ
    rw [ha] at hμ
    exact AuxNs2783.indicator_lt_lem_3 hN i l j hμ
  · intro j μ hμ hj hc0
    rw [ha] at hμ ⊢
    rw [hc] at hc0
    rw [hD] at hj
    exact AuxNs2783.nnreal_indicator_le_lem hN i j hμ hj hc0

theorem nnreal_eq_of_prime_lem_2 (hN : aux_sym_25 h η β r k₀) {p n : ℕ} [Fact p.Prime] {lo : ℝ} (hlo : 2 ≤ lo)
    (hp : 3 * aux_sym_9400 h ≤ p * lo) (hrn : r ≤ n) (h_step_50089 : lo ≤ 6 / 5 * h)
    (h_step_41930 : ∀ μ, 6 / 5 * h < μ → μ ≤ 8 / 5 * h → μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p) {ω : aux_sym_2427}
    (hst : ∀ j k, (ω j k : ℝ) ≤ r * ((ω j k : ℝ) - ω (j + 1) k)) (hω : ∀ j k, ω j k ≤ 1)
    (hr : ∀ j k, r ≤ j → ω j k = 0) (hb : ∀ j k, ¬ AuxNs259.expDef_75 η k → ω j k = 0) :
    ∃ L : NnrealStruct2 p n, (L.a : ℝ) = aux_sym_9400 h ∧ L.lo = lo ∧ L.aux_sym_7644 = r ∧ L.b = ω.aux_sym_3831 h η ∧
      L.c = aux_sym_2427.aux_sym_3831 (fun j k => (r : ℝ≥0) * ω j k) h η := by
  have hh := hN.h_pos
  have hη := hN.fld_2681
  have ha : 0 < aux_sym_9400 h := by unfold aux_sym_9400; positivity
  have h_step_54435 : (0 : ℝ) < r := by exact_mod_cast hN.fld_2639
  have hanti : ∀ j k, ω (j + 1) k ≤ ω j k := by
    intro j k
    by_contra hc
    push_neg at hc
    have hc' : (ω j k : ℝ) < ω (j + 1) k := by exact_mod_cast hc
    have := mul_neg_of_pos_of_neg h_step_54435 (sub_neg.mpr hc')
    linarith [hst j k, NNReal.coe_nonneg (ω j k)]
  have hsupp : ∀ P : aux_sym_2427, (∀ j k, P j k ≠ 0 → ω j k ≠ 0) →
      ∀ j μ, P.aux_sym_3831 h η j μ ≠ 0 → lo < μ ∧ μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p := by
    intro P hP j μ aux_sym_8036
    unfold aux_sym_2427.aux_sym_3831 at aux_sym_8036
    split_ifs at aux_sym_8036 with hμ
    · obtain ⟨t1, t2⟩ := exp_log_le_lem_57 hh hη hμ
      have hib : AuxNs259.expDef_75 η (⌈Real.log (μ / h) / η⌉ - 1) := by
        by_contra hnb
        exact hP _ _ aux_sym_8036 (hb _ _ hnb)
      obtain ⟨hb1, hb2⟩ := hib
      have m1 := mul_le_mul_of_nonneg_left hb1 hh.le
      have aux_sym_1112 := mul_le_mul_of_nonneg_left hb2 hh.le
      have e1 : 6 / 5 * h < μ := by linarith
      have e2 : μ ≤ 8 / 5 * h := by linarith
      exact ⟨lt_of_le_of_lt h_step_50089 e1, h_step_41930 μ e1 e2⟩
    · exact absurd rfl aux_sym_8036
  have h_step_39571 : (0 : ℝ≥0) < ⟨aux_sym_9400 h, ha.le⟩ :=
    NNReal.coe_pos.mp (show (0 : ℝ) < ((⟨aux_sym_9400 h, ha.le⟩ : ℝ≥0) : ℝ) from ha)
  refine ⟨NnrealStruct2.mk ⟨aux_sym_9400 h, ha.le⟩ lo r (ω.aux_sym_3831 h η) (aux_sym_2427.aux_sym_3831 (fun j k => (r : ℝ≥0) * ω j k) h η)
      h_step_39571 hlo hp hrn ?_ ?_ ?_ ?_ ?_ ?_, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨measurable_lem_122 _ _ _, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
    · unfold aux_sym_2427.aux_sym_3831
      split_ifs
      exacts [hω _ _, zero_le_one]
    · unfold aux_sym_2427.aux_sym_3831
      split_ifs
      exacts [hanti _ _, le_rfl]
    · funext μ
      unfold aux_sym_2427.aux_sym_3831
      split_ifs
      exacts [hr _ _ hj, rfl]
  · refine ⟨measurable_lem_122 _ _ _, ⟨r, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
    · unfold aux_sym_2427.aux_sym_3831
      split_ifs
      exacts [mul_le_of_le_one_right (by positivity) (hω _ _), by positivity]
    · unfold aux_sym_2427.aux_sym_3831
      split_ifs
      exacts [mul_le_mul_of_nonneg_left (hanti _ _) (by positivity), le_rfl]
    · funext μ
      unfold aux_sym_2427.aux_sym_3831
      split_ifs
      · show (r : ℝ≥0) * ω j _ = 0
        rw [hr _ _ hj, mul_zero]
      · rfl
  · intro j μ
    unfold aux_sym_2427.aux_sym_3831
    split_ifs
    exacts [hω _ _, zero_le_one]
  · exact hsupp ω fun j k h => h
  · exact hsupp _ fun j k aux_sym_8036 h0 => aux_sym_8036 (by rw [h0, mul_zero])
  · intro j μ
    unfold aux_sym_2427.aux_sym_3831
    split_ifs
    · rw [← NNReal.coe_le_coe]
      push_cast
      linarith [hst j (⌈Real.log (μ / h) / η⌉ - 1)]
    · simp

end aux_sym_10207.AuxNs200
