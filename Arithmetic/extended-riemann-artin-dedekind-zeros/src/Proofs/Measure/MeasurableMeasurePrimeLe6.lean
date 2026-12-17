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

private theorem log_eq_lem_79 (P : aux_sym_2427) {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    P.aux_sym_3831 h η j μ = P j (⌈Real.log (μ / h) / η⌉ - 1) := by
  unfold aux_sym_2427.aux_sym_3831; rw [ite_eq_left hμ]

private theorem aux_lem_31992 (P : aux_sym_2427) {μ : ℝ} (hμ : μ ≤ 0) (j : ℕ) : P.aux_sym_3831 h η j μ = 0 := by
  unfold aux_sym_2427.aux_sym_3831; rw [ite_eq_right (not_lt.mpr hμ)]

private theorem aux_le_lem_1352 (P : aux_sym_2427) (B : ℝ≥0) (hB : ∀ j k, P j k ≤ B) (j : ℕ) (μ : ℝ) :
    P.aux_sym_3831 h η j μ ≤ B := by
  unfold aux_sym_2427.aux_sym_3831; split_ifs
  · exact hB _ _
  · exact zero_le

private theorem of_nnreal_lem_353 (P : aux_sym_2427) (m : ℕ) (B : ℝ≥0) (hB : ∀ j k, P j k ≤ B)
    (hanti : ∀ j k, P (j + 1) k ≤ P j k) (hz : ∀ j k, m ≤ j → P j k = 0) :
    aux_sym_9833.AuxNs5949 m (P.aux_sym_3831 h η) := by
  refine ⟨measurable_lem_122 P h η, ⟨B, aux_le_lem_1352 P B hB⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold aux_sym_2427.aux_sym_3831; split_ifs
    · exact hanti _ _
    · exact le_refl _
  · funext μ
    simp only [aux_sym_2427.aux_sym_3831, Pi.zero_apply, hz _ _ hj, ite_self]

private theorem aux_sym_9515 (hh : 0 < h) (hη : 0 < η) {x y : ℝ} (hxy : x ≤ y) :
    h * Real.exp (x * η) ≤ h * Real.exp (y * η) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxy hη.le)) hh.le

private theorem iff_of_exp_lem (hh : 0 < h) (hη : 0 < η) {μ : ℝ} {k : ℤ}
    (h1 : h * Real.exp (k * η) < μ) (h2 : μ ≤ h * Real.exp ((k + 1) * η)) :
    μ ∈ expDef_70 h η k₀ ↔ auxDef_7234 η k₀ k := by
  unfold expDef_70 auxDef_7234
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hA, hB⟩
    refine ⟨?_, ?_⟩
    · by_contra hk
      have hk' : (k : ℝ) + 1 ≤ k₀ := by exact_mod_cast (by omega : k + 1 ≤ k₀)
      linarith [aux_sym_9515 hh hη hk']
    · by_contra hk
      have hk' : (logDef_79 η : ℝ) ≤ k := by exact_mod_cast (by omega : logDef_79 η ≤ k)
      linarith [aux_sym_9515 hh hη hk']
  · rintro ⟨hA, hB⟩
    refine ⟨?_, ?_⟩
    · have : (k₀ : ℝ) ≤ k := by exact_mod_cast hA
      linarith [aux_sym_9515 hh hη this]
    · have : (k : ℝ) + 1 ≤ logDef_79 η := by exact_mod_cast (by omega : k + 1 ≤ logDef_79 η)
      linarith [aux_sym_9515 hh hη this]

private theorem aux_le_lem_8143 (i j : ℕ) (k : ℤ) : AuxNs259.auxDef_13334 r η k₀ i j k ≤ 1 := by
  unfold AuxNs259.auxDef_13334 AuxNs259.aux_sym_165
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  split_ifs <;> first
      | exact le_refl _
      | exact zero_le
      | exact Real.toNNReal_le_one.mpr (by linarith)

private theorem aux_eq_zero_lem_1603 (hr : 0 < r) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    AuxNs259.auxDef_13334 r η k₀ i j k = 0 := by
  unfold AuxNs259.auxDef_13334 AuxNs259.aux_sym_165
  have h0 : 1 - ((i : ℝ) + j) / r ≤ 0 := by
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    rw [sub_nonpos, le_div_iff₀ hr']
    have : (r : ℝ) ≤ j := by exact_mod_cast hj
    have : (0 : ℝ) ≤ i := by positivity
    linarith
  split_ifs <;> first
      | rfl
      | exact Real.toNNReal_eq_zero.mpr h0
      | (exfalso; omega)

private theorem aux_le_lem_215 (i j : ℕ) (k : ℤ) :
    AuxNs259.auxDef_13334 r η k₀ i (j + 1) k ≤ AuxNs259.auxDef_13334 r η k₀ i j k := by
  unfold AuxNs259.auxDef_13334 AuxNs259.aux_sym_165
  split_ifs <;> first
      | exact le_refl _
      | exact zero_le
      | (exfalso; omega)
      | exact Real.toNNReal_le_toNNReal (by push_cast; gcongr; linarith)

private theorem aux_lem_10984 (hN : aux_sym_25 h η β r k₀) (i j : ℕ) {k : ℤ} (hk : AuxNs259.auxDef_13334 r η k₀ i j k ≠ 0) :
    auxDef_7234 η k₀ k := by
  have hE : 0 < logDef_79 η := Int.ceil_pos.mpr (div_pos (Real.log_pos one_lt_two) hN.fld_2681)
  have := hN.fld_2185
  unfold AuxNs259.auxDef_13334 at hk
  unfold auxDef_7234
  split_ifs at hk with h1 h2 <;> first
      | exact absurd rfl hk
      | exact ⟨by omega, h1.2⟩
      | exact ⟨h2.1, by omega⟩

private theorem aux_lt_lem_1088 (hN : aux_sym_25 h η β r k₀) {k : ℤ} (hk : expDef_20 h η β k) : 0 < k ∧ k < logDef_79 η := by
  obtain ⟨h1, h2⟩ := hk
  have hh := hN.h_pos
  have hη := hN.fld_2681
  have hβ := hN.fld_1526
  have h_step_45916 := hN.fld_2271
  unfold aux_sym_9400 at h1 h2
  unfold aux_sym_8062 at h2
  have e1 : 0 < (k : ℝ) * η := by
    by_contra hc
    push Not at hc
    have := Real.exp_le_exp.mpr hc
    rw [Real.exp_zero] at this
    nlinarith [mul_le_mul_of_nonneg_left this hh.le]
  have e2 : Real.exp (((k : ℝ) + 1) * η) < 2 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left hc hh.le]
  have aux_sym_7858 : ((k : ℝ) + 1) * η < Real.log 2 := (Real.lt_log_iff_exp_lt two_pos).mpr e2
  have aux_sym_755 : (k : ℝ) + 1 < Real.log 2 / η := (lt_div_iff₀ hη).mpr aux_sym_7858
  have aux_sym_6595 : (k : ℝ) + 1 < (logDef_79 η : ℝ) := lt_of_lt_of_le aux_sym_755 (Int.le_ceil _)
  have aux_sym_8197 : k + 1 < logDef_79 η := by exact_mod_cast aux_sym_6595
  have h_step_33036 : (0 : ℝ) < k := by
    by_contra hc
    push Not at hc
    nlinarith
  exact ⟨by exact_mod_cast h_step_33036, by omega⟩

private theorem aux_le_lem_5439 {r x y : ℝ} (hr : 1 ≤ r) (hx : x ≤ 1) (hy : r * y = r * x - 1) :
    max x 0 + r * max y 0 ≤ r * max x 0 := by
  rcases le_or_gt x 0 with h1 | h1 <;> rcases le_or_gt y 0 with h2 | h2
  · rw [max_eq_right h1, max_eq_right h2]; simp
  · nlinarith
  · rw [max_eq_left h1.le, max_eq_right h2]; nlinarith
  · rw [max_eq_left h1.le, max_eq_left h2.le]; nlinarith

private theorem nnreal_le_lem_44 (hr : 1 ≤ r) (i j : ℕ) (k : ℤ) :
    AuxNs259.aux_sym_165 r i j k + (r : ℝ≥0) * AuxNs259.aux_sym_165 r i (j + 1) k ≤ (r : ℝ≥0) * AuxNs259.aux_sym_165 r i j k := by
  unfold AuxNs259.aux_sym_165
  rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_natCast,
    Real.coe_toNNReal', Real.coe_toNNReal']
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  refine aux_le_lem_5439 hr1 (by linarith) ?_
  push_cast
  field_simp
  ring

private theorem aux_le_lem_299 (i j : ℕ) (k : ℤ) : aux_sym_9583 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) j k ≤ 1 := by
  unfold aux_sym_9583
  split_ifs <;> first
      | exact aux_le_lem_8143 i j k
      | exact le_refl _
      | exact zero_le

private theorem nnreal_le_lem_37 (i j : ℕ) (k : ℤ) :
    aux_sym_6792 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) j k ≤ 2 * (r : ℝ≥0) := by
  unfold aux_sym_6792
  split_ifs
  · calc (r : ℝ≥0) * AuxNs259.auxDef_13334 r η k₀ i j k ≤ r * 1 :=
        mul_le_mul_of_nonneg_left (aux_le_lem_8143 i j k) zero_le
      _ ≤ 2 * r := by rw [mul_one]; exact le_mul_of_one_le_left (zero_le) one_le_two
  · exact_mod_cast Nat.sub_le (2 * r) j
  · exact zero_le
  · exact zero_le

private theorem aux_eq_zero_lem_714 (hr : 0 < r) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    aux_sym_9583 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) j k = 0 := by
  unfold aux_sym_9583
  split_ifs <;> first
      | rfl
      | exact aux_eq_zero_lem_1603 hr i hj k
      | (exfalso; omega)

private theorem aux_eq_zero_lem_399 (hr : 0 < r) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    aux_sym_6792 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) j k = 0 := by
  unfold aux_sym_6792
  split_ifs <;> first
      | rfl
      | rw [aux_eq_zero_lem_1603 hr i hj k, mul_zero]
      | (exfalso; omega)

private theorem aux_le_lem_4055 (i j : ℕ) (k : ℤ) :
    aux_sym_9583 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) (j + 1) k ≤ aux_sym_9583 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) j k := by
  unfold aux_sym_9583
  split_ifs <;> first
      | exact aux_le_lem_215 i j k
      | exact le_refl _
      | exact zero_le
      | (exfalso; omega)

private theorem aux_le_lem_9980 (i j : ℕ) (k : ℤ) :
    aux_sym_6792 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) (j + 1) k ≤ aux_sym_6792 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) j k := by
  unfold aux_sym_6792
  split_ifs <;> first
      | exact mul_le_mul_of_nonneg_left (aux_le_lem_215 i j k) zero_le
      | exact le_refl _
      | exact zero_le
      | (exfalso; omega)
      | exact_mod_cast (by omega : 2 * r - (j + 1) ≤ 2 * r - j)

private theorem aux_lem_25651 (hN : aux_sym_25 h η β r k₀) (i j : ℕ) {k : ℤ}
    (hk : aux_sym_9583 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) j k ≠ 0) : auxDef_7234 η k₀ k := by
  unfold aux_sym_9583 at hk
  split_ifs at hk <;> first
      | exact absurd rfl hk
      | exact aux_lem_10984 hN i j hk
      | assumption

private theorem aux_lem_3429 (hN : aux_sym_25 h η β r k₀) (i j : ℕ) {k : ℤ}
    (hk : aux_sym_6792 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) j k ≠ 0) : auxDef_7234 η k₀ k := by
  unfold aux_sym_6792 at hk
  split_ifs at hk <;> first
      | exact absurd rfl hk
      | exact aux_lem_10984 hN i j (right_ne_zero_of_mul hk)
      | assumption

private theorem aux_le_lem_3554 (hN : aux_sym_25 h η β r k₀) (i j : ℕ) (k : ℤ) :
    aux_sym_9583 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) j k + aux_sym_6792 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) (j + 1) k ≤
      aux_sym_6792 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) j k := by
  unfold aux_sym_9583 aux_sym_6792
  by_cases hI : expDef_20 h η β k
  · simp only [ite_eq_left hI]
    obtain ⟨aux_sym_6142, aux_sym_6640⟩ := aux_lt_lem_1088 hN hI
    have e : ∀ m, AuxNs259.auxDef_13334 r η k₀ i m k = AuxNs259.aux_sym_165 r i m k := fun m => by
      unfold AuxNs259.auxDef_13334; rw [ite_eq_left ⟨aux_sym_6142.le, aux_sym_6640⟩]
    simp only [e]
    exact nnreal_le_lem_44 hN.fld_2639 i j k
  · simp only [ite_eq_right hI]
    split_ifs <;> first
      | exact le_refl _
      | (exfalso; omega)
      | exact_mod_cast (by omega : 1 + (2 * r - (j + 1)) ≤ 2 * r - j)
      | (rw [add_zero]; exact_mod_cast (by omega : 1 ≤ 2 * r - j))
      | simp

private theorem aux_lem_20649 (hN : aux_sym_25 h η β r k₀) {lo : ℝ} {p : ℕ}
    (h_step_50089 : lo ≤ h * Real.exp (k₀ * η))
    (h_step_41930 : ∀ μ ∈ expDef_70 h η k₀, μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p) (P : aux_sym_2427)
    (hP : ∀ j k, P j k ≠ 0 → auxDef_7234 η k₀ k)
    (j : ℕ) (μ : ℝ) (aux_sym_8036 : P.aux_sym_3831 h η j μ ≠ 0) : lo < μ ∧ μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p := by
  have hμ : 0 < μ := by
    by_contra hc
    exact aux_sym_8036 (aux_lem_31992 P (not_lt.mp hc) j)
  rw [log_eq_lem_79 P hμ] at aux_sym_8036
  obtain ⟨t1, t2⟩ := exp_log_le_lem_57 hN.h_pos hN.fld_2681 hμ
  have hw : μ ∈ expDef_70 h η k₀ := (iff_of_exp_lem hN.h_pos hN.fld_2681 t1 t2).mpr (hP _ _ aux_sym_8036)
  have hw1 : h * Real.exp (k₀ * η) < μ := hw.1
  exact ⟨lt_of_le_of_lt h_step_50089 hw1, h_step_41930 μ hw⟩

theorem le_of_prime_exp_lem (hN : aux_sym_25 h η β r k₀) {p n : ℕ} [Fact p.Prime] {lo : ℝ} (hlo : 2 ≤ lo)
    (hp : 3 * aux_sym_9400 h ≤ p * lo) (hrn : r ≤ n) (h_step_50089 : lo ≤ h * Real.exp (k₀ * η))
    (h_step_41930 : ∀ μ ∈ expDef_70 h η k₀, μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p) (i : ℕ) :
    ∃ L : NnrealStruct2 p n, (L.a : ℝ) = aux_sym_9400 h ∧ L.lo = lo ∧ L.aux_sym_7644 = r ∧
      L.b = (aux_sym_9583 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i)).aux_sym_3831 h η ∧
      L.c = (aux_sym_6792 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i)).aux_sym_3831 h η ∧
      measurableDef L (expDef_70 h η k₀) ∧ ∀ j μ, (L.c j μ : ℝ) ≤ 2 * r := by
  have hh := hN.h_pos
  have hη := hN.fld_2681
  have hr : 0 < r := hN.fld_2639
  have ha0 : 0 < aux_sym_9400 h := by unfold aux_sym_9400; positivity
  have hac : (((aux_sym_9400 h).toNNReal : ℝ≥0) : ℝ) = aux_sym_9400 h := Real.coe_toNNReal _ ha0.le
  refine ⟨{
      a := (aux_sym_9400 h).toNNReal
      lo := lo
      aux_sym_7644 := r
      b := (aux_sym_9583 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i)).aux_sym_3831 h η
      c := (aux_sym_6792 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i)).aux_sym_3831 h η
      a_pos := Real.toNNReal_pos.mpr ha0
      fld_1020 := hlo
      fld_1534 := by rw [hac]; exact hp
      fld_2396 := hrn
      fld_371 := of_nnreal_lem_353 _ r 1 (aux_le_lem_299 i) (aux_le_lem_4055 i) (fun j k hj => aux_eq_zero_lem_714 hr i hj k)
      fld_1563 := of_nnreal_lem_353 _ r (2 * (r : ℝ≥0)) (nnreal_le_lem_37 i) (aux_le_lem_9980 i)
        (fun j k hj => aux_eq_zero_lem_399 hr i hj k)
      fld_1478 := aux_le_lem_1352 _ 1 (aux_le_lem_299 i)
      fld_188 := aux_lem_20649 hN h_step_50089 h_step_41930 _ (aux_lem_25651 hN i)
      fld_2915 := aux_lem_20649 hN h_step_50089 h_step_41930 _ (aux_lem_3429 hN i)
      fld_2702 := fun j μ => by
        unfold aux_sym_2427.aux_sym_3831
        split_ifs
        · exact aux_le_lem_3554 hN i j _
        · simp }, hac, rfl, rfl, rfl, rfl, ⟨measurableSet_Ioc, ?_⟩, ?_⟩
  · intro j μ hμ
    dsimp only at hμ ⊢
    simp only [auxDef_1974, Set.mem_ofPred_eq, not_le, hac] at hμ
    unfold aux_sym_9400 at hμ
    rcases le_or_gt μ 0 with hμ0 | hμ0
    · rw [aux_lem_31992 _ hμ0]
      have h_step_36821 : μ ∉ expDef_70 h η k₀ := fun hw => by
        have hw1 : h * Real.exp (k₀ * η) < μ := hw.1
        linarith [mul_pos hh (Real.exp_pos (k₀ * η))]
      rw [ite_eq_right fun hc => h_step_36821 hc.2]
    · rw [log_eq_lem_79 _ hμ0]
      obtain ⟨t1, t2⟩ := exp_log_le_lem_57 hh hη hμ0
      have hnI : ¬ expDef_20 h η β (⌈Real.log (μ / h) / η⌉ - 1) := fun hI => by
        have hI1 := hI.1
        unfold aux_sym_9400 at hI1
        nlinarith [hN.fld_1526]
      have hiff := iff_of_exp_lem (k₀ := k₀) hh hη t1 t2
      unfold aux_sym_9583
      rw [ite_eq_right hnI]
      by_cases hW : auxDef_7234 η k₀ (⌈Real.log (μ / h) / η⌉ - 1)
      · rw [ite_eq_left hW]
        by_cases hj : j < r <;> simp [hj, hiff.mpr hW]
      · rw [ite_eq_right hW, ite_eq_right fun hc => hW (hiff.mp hc.2)]
  · intro j μ
    dsimp only
    exact_mod_cast aux_le_lem_1352 _ (2 * (r : ℝ≥0)) (nnreal_le_lem_37 i) j μ

end aux_sym_10207.AuxNs200.AuxNs2783
