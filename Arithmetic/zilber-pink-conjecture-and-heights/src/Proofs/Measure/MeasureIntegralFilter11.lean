module
public import Proofs.Measure.MeasurableMeasureIntegrableLe61

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_10033.MeasureIntegralNs26
open aux_sym_10020 aux_sym_6440
variable {L : Type*} [aux_sym_7861 L] {z z' : aux_sym_6440 L}

def AuxNs5847 (z : aux_sym_6440 L) : Prop := ∀ a, z.step a = z.step (⌈a⌉ : ℤ)

private theorem aux_eq_lem_7201 (a : ℝ) {n : ℕ} (hn : 0 < n) : ⌈(⌈a⌉ : ℝ) / n⌉ = ⌈a / n⌉ := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine le_antisymm (Int.ceil_le.2 ((div_le_iff₀ hn').2 ?_)) (Int.ceil_mono (by gcongr; exact Int.le_ceil a))
  have : a ≤ ((⌈a / n⌉ * n : ℤ) : ℝ) := by push_cast; exact (div_le_iff₀ hn').1 (Int.le_ceil _)
  exact_mod_cast Int.ceil_le.2 this

private theorem integral_finset_eq_of_measure_lem {g : ℝ → ℝ} (hg : ∀ a, g a = g (⌈a⌉ : ℤ))
    (int : ∀ a b, IntervalIntegrable g volume a b) (m : ℤ) (n : ℕ) :
    ∫ a in (m - n : ℝ)..m, g a = ∑ i ∈ Finset.range n, g (m - i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step : ∫ a in (m - (n + 1 : ℕ) : ℝ)..(m - n), g a = g (m - n) := by
      rw [intervalIntegral.integral_of_le (by push_cast; linarith),
        setIntegral_congr_fun measurableSet_Ioc (g := fun _ => g (m - n)) fun a ha => ?_]
      · rw [setIntegral_const, Real.volume_real_Ioc_of_le (by push_cast; linarith), smul_eq_mul]
        push_cast; ring
      · obtain ⟨h1, h2⟩ := ha; push_cast at h1
        rw [hg a, Int.ceil_eq_iff.2 (⟨by push_cast; linarith, by push_cast; linarith⟩ :
          ((m - n : ℤ) : ℝ) - 1 < a ∧ a ≤ ((m - n : ℤ) : ℝ))]
        push_cast; rfl
    rw [Finset.sum_range_succ, ← ih, ← step]
    exact (intervalIntegral.integral_add_adjacent_intervals (int _ _) (int _ _)).symm.trans (add_comm _ _)

private theorem finset_sum_mem_lem_28 (f : ℕ → ℝ) (n : ℕ) : ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n, f (min i k) =
    ∑ i ∈ Finset.range n, (2 * (n - i : ℝ) - 1) * f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∀ i ∈ Finset.range n, f (min i n) = f i := fun i hi => by rw [min_eq_left (Finset.mem_range.1 hi).le]
    have h2 : ∀ k ∈ Finset.range n, f (min n k) = f k := fun k hk => by rw [min_eq_right (Finset.mem_range.1 hk).le]
    have e : ∀ i ∈ Finset.range n,
        (2 * (((n + 1 : ℕ) : ℝ) - i) - 1) * f i = (2 * ((n : ℝ) - i) - 1) * f i + 2 * f i :=
      fun i _ => by push_cast; ring
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, min_self]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ih, Finset.sum_congr rfl e, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    push_cast; ring

theorem AuxNs5847.aux_sym_7862 (h : AuxNs5847 z) {R : ℕ} (low : z.step (-R) = ⊤) (high : z.step (R + 1) = ⊥) :
    AuxNs381 z R where
  low a ha := by rw [← top_le_iff, ← low]; exact z.anti ha
  high a ha := by
    rw [h a, ← le_bot_iff, ← high]
    have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.add_one_le_of_lt (Int.lt_ceil.2 (by exact_mod_cast ha))
    exact z.anti (by exact_mod_cast this)

theorem AuxNs5847.i_sup_eq_lem_5 (h : AuxNs5847 z) (h' : AuxNs5847 z') (c : ℝ) :
    ⨆ a, z.step a ⊓ z'.step (c - a) = ⨆ a : ℤ, z.step a ⊓ z'.step (⌈c⌉ - a : ℤ) := by
  refine le_antisymm (iSup_le fun a => le_iSup_of_le ⌈a⌉ ?_) (iSup_le fun n => le_iSup_of_le (n - ⌈c⌉ + c) ?_)
  · rw [h a, h' (c - a)]
    refine inf_le_inf_left _ (z'.anti ?_)
    have : ⌈c⌉ ≤ ⌈c - a⌉ + ⌈a⌉ := by simpa using Int.ceil_add_le (c - a) a
    exact_mod_cast (by omega : ⌈c⌉ - ⌈a⌉ ≤ ⌈c - a⌉)
  · refine inf_le_inf (z.anti (by linarith [Int.le_ceil c])) (le_of_eq ?_)
    congr 1; push_cast; ring

theorem AuxNs5847.aux_lem_27740 (h : AuxNs5847 z) (h' : AuxNs5847 z') (c : ℝ) :
    (z ⊞₂ z').step c = ⨆ a : ℤ, z.step a ⊓ z'.step (⌈c⌉ - a : ℤ) := by
  simp only [aux_sym_6440.aux_lem_27740, h.i_sup_eq_lem_5 h']
  have lt := Int.ceil_lt_add_one c
  have le := Int.le_ceil c
  refine le_antisymm (iInf₂_le_of_le ((⌈c⌉ - 1 + c) / 2) (by simp only [mem_Iio]; linarith) (le_of_eq ?_))
    (le_iInf₂ fun c' hc => iSup_mono fun a => inf_le_inf_left _ (z'.anti ?_))
  · rw [(Int.ceil_eq_iff (z := ⌈c⌉)).2 ⟨by linarith, by linarith⟩]
  · exact_mod_cast Int.sub_le_sub_right (Int.ceil_mono (mem_Iio.1 hc).le) a

theorem AuxNs5847.box (h : AuxNs5847 z) (h' : AuxNs5847 z') : AuxNs5847 (z ⊞₂ z') := fun c => by
  rw [h.aux_lem_27740 h', h.aux_lem_27740 h', Int.ceil_intCast]

theorem aux_lem_31970 {R R' : ℝ} (h : AuxNs381 z R) (h' : AuxNs381 z' R') : AuxNs381 (z ⊞₂ z') (R + R') where
  low a ha := by
    have := aux_le_lem_6193 z z' (-R) (a + R)
    rwa [h.low (-R) le_rfl, h'.low (a + R) (by linarith), top_inf_eq, show -R + (a + R) = a by ring,
      top_le_iff] at this
  high a ha := by
    obtain ⟨c, hc, hca⟩ := exists_between ha
    refine le_bot_iff.1 ((aux_sym_6440.aux_lem_27740 z z' a).le.trans (iInf₂_le_of_le c hca (iSup_le fun b => ?_)))
    rcases le_or_gt b R with hb | hb
    · simp [h'.high (c - b) (by linarith)]
    · simp [h.high b hb]

theorem AuxNs5847.aux_sym_256 : AuxNs5847 (0 : aux_sym_6440 L) := fun a => by
  simp only [aux_sym_6440.aux_sym_8603, Int.cast_nonpos, Int.ceil_le, Int.cast_zero]

theorem AuxNs5847.smul (h : AuxNs5847 z) (n : ℕ) : AuxNs5847 ((n : ℝ≥0) • z) := fun a => by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa using AuxNs5847.aux_sym_256 (L := L) a
  · have ht : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
    rw [aux_sym_6440.aux_sym_10291 ht, aux_sym_6440.aux_sym_10291 ht, NNReal.coe_natCast, h (a / n), h ((⌈a⌉ : ℝ) / n), aux_eq_lem_7201 a hn]

theorem AuxNs5847.aux_sym_366 (h : AuxNs5847 z) (q : ℤ) : AuxNs5847 (z.aux_sym_366 q) := fun a => by
  simp only [aux_sym_3903]
  rw [h (a - q), h (⌈a⌉ - q), Int.ceil_sub_intCast, Int.ceil_sub_intCast, Int.ceil_intCast]

theorem AuxNs5847.finset_sum_eq_lem_137 (h : AuxNs5847 z) {R : ℕ} (hR : AuxNs381 z R) (y : aux_sym_6440 L) :
    aux_sym_6129 z y = -R * y.aux_sym_181 + ∑ i ∈ Finset.range (2 * R), aux_sym_6129 (aux_sym_294 (z.step (R - i))) y := by
  rw [integral_eq_lem_85 (Nat.cast_nonneg R) (hR.low _ le_rfl) hR.high y]
  have := integral_finset_eq_of_measure_lem (g := fun a => aux_sym_6129 (aux_sym_294 (z.step a)) y) (fun a => congrArg (fun S => aux_sym_6129 (aux_sym_294 S) y) (h a))
    (measure_lem_19 z y) R (2 * R)
  push_cast at this
  rw [show (R : ℝ) - 2 * R = -R by ring] at this
  rw [this]

theorem AuxNs5847.aux_eq_lem_11018 (h : AuxNs5847 z) {R : ℕ} (hR : AuxNs381 z R) (S : L) :
    aux_sym_6129 (aux_sym_294 S) z + R * val S = ∑ i ∈ Finset.range (2 * R), val (S ⊓ z.step (R - i)) := by
  have e : ∀ i : ℕ, aux_sym_6129 (aux_sym_294 (z.step (R - i))) (aux_sym_294 S) = val (S ⊓ z.step (R - i)) := fun i => by
    rw [aux_eq_lem_4130, inf_comm]
  rw [aux_sym_876, h.finset_sum_eq_lem_137 hR, aux_eq_lem_8348]
  simp only [e]; ring

theorem AuxNs5847.aux_sym_5814 (h : AuxNs5847 z) {R : ℕ} (hR : AuxNs381 z R) :
    z.aux_sym_181 + R * aux_sym_127 L = ∑ i ∈ Finset.range (2 * R), val (z.step (R - i)) := by
  simpa [aux_eq_lem_4087, aux_eq_lem_2372, aux_sym_127] using h.aux_eq_lem_11018 hR ⊤

theorem AuxNs5847.aux_sym_9005 (h : AuxNs5847 z) {R : ℕ} (hR : AuxNs381 z R) :
    aux_sym_2804 z ^ 2 = R ^ 2 * aux_sym_127 L + ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * val (z.step (R - i)) := by
  have e : ∀ i : ℕ, aux_sym_6129 (aux_sym_294 (z.step (R - i))) z =
      ∑ k ∈ Finset.range (2 * R), val (z.step (R - min i k)) - R * val (z.step (R - i)) := fun i => by
    rw [eq_sub_iff_add_eq, h.aux_eq_lem_11018 hR]
    refine Finset.sum_congr rfl fun k _ => congrArg val ?_
    rcases le_total i k with hik | hik
    · have : (i : ℝ) ≤ k := by exact_mod_cast hik
      rw [min_eq_left hik, inf_eq_left.2 (z.anti (by linarith))]
    · have : (k : ℝ) ≤ i := by exact_mod_cast hik
      rw [min_eq_right hik, inf_eq_right.2 (z.anti (by linarith))]
  have key : ∑ i ∈ Finset.range (2 * R), (2 * (((2 * R : ℕ) : ℝ) - i) - 1) * val (z.step (R - i)) =
      ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * val (z.step (R - i)) +
        2 * R * ∑ i ∈ Finset.range (2 * R), val (z.step (R - i)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [← aux_sym_2604, h.finset_sum_eq_lem_137 hR, Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib,
    finset_sum_mem_lem_28 (fun i => val (z.step (R - i))), ← Finset.mul_sum]
  linear_combination key - (R : ℝ) * h.aux_sym_5814 hR

end aux_sym_4249.aux_sym_10033.MeasureIntegralNs26
