module

public import Proofs.Measure.MeasureIntegrableIntegralLe20

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_10033.MeasureIntegralNs26
open aux_sym_10020 aux_sym_6440
variable {L : Type*} [aux_sym_7861 L] {z z' : aux_sym_6440 L}

def AuxNs5847 (z : aux_sym_6440 L) : Prop := ∀ a, z.step a = z.step (⌈a⌉ : ℤ)

theorem AuxNs5847.aux_sym_7862 (h : AuxNs5847 z) {R : ℕ} (low : z.step (-R) = ⊤) (high : z.step (R + 1) = ⊥) :
    AuxNs381 z R where
  low a ha := top_unique (low.ge.trans (z.anti ha))
  high a ha := by
    have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    rw [h a]
    exact bot_unique ((z.anti (by exact_mod_cast this)).trans high.le)

theorem AuxNs5847.i_sup_eq_lem_5 (h : AuxNs5847 z) (h' : AuxNs5847 z') (c : ℝ) :
    ⨆ a, z.step a ⊓ z'.step (c - a) = ⨆ a : ℤ, z.step a ⊓ z'.step (⌈c⌉ - a : ℤ) := by
  refine le_antisymm (iSup_le fun a => le_iSup_of_le ⌈a⌉ (inf_le_inf (h a).le ?_))
    (iSup_le fun a => le_iSup_of_le (a : ℝ) (inf_le_inf_left _ ?_))
  · have : ⌈c⌉ - ⌈a⌉ ≤ ⌈c - a⌉ := by
      have := Int.ceil_add_le (c - a) a
      rw [sub_add_cancel] at this
      linarith
    rw [h' (c - a)]
    exact z'.anti (Int.cast_le.2 this)
  · rw [h' (c - a), Int.ceil_sub_intCast]

theorem AuxNs5847.aux_lem_27740 (h : AuxNs5847 z) (h' : AuxNs5847 z') (c : ℝ) :
    (z ⊞₂ z').step c = ⨆ a : ℤ, z.step a ⊓ z'.step (⌈c⌉ - a : ℤ) := by
  rw [aux_sym_6440.aux_lem_27740]
  simp only [h.i_sup_eq_lem_5 h']
  refine le_antisymm ?_ (le_iInf₂ fun c' hc' => iSup_mono fun a => inf_le_inf_left _ (z'.anti ?_))
  · obtain ⟨c', low, high⟩ := exists_between (show (⌈c⌉ : ℝ) - 1 < c by linarith [Int.ceil_lt_add_one c])
    have aux_sym_1626 : ⌈c'⌉ = ⌈c⌉ := Int.ceil_eq_iff.2 ⟨low, high.le.trans (Int.le_ceil c)⟩
    exact iInf₂_le_of_le c' high (by rw [aux_sym_1626])
  · exact Int.cast_le.2 (sub_le_sub_right (Int.ceil_mono (le_of_lt hc')) a)

theorem AuxNs5847.box (h : AuxNs5847 z) (h' : AuxNs5847 z') : AuxNs5847 (z ⊞₂ z') := fun c => by
  rw [h.aux_lem_27740 h', h.aux_lem_27740 h', Int.ceil_intCast]

theorem aux_lem_31970 {R R' : ℝ} (h : AuxNs381 z R) (h' : AuxNs381 z' R') : AuxNs381 (z ⊞₂ z') (R + R') where
  low c hc := by
    have := aux_le_lem_6193 z z' (-R) (c + R)
    rwa [h.low _ le_rfl, h'.low _ (by linarith), inf_idem, top_le_iff, show -R + (c + R) = c by ring] at this
  high c hc := by
    obtain ⟨c', low, high⟩ := exists_between hc
    rw [aux_sym_6440.aux_lem_27740]
    refine bot_unique (iInf₂_le_of_le c' high (iSup_le fun a => ?_))
    rcases le_or_gt a R with ha | ha
    · rw [h'.high _ (by linarith), inf_bot_eq]
    · rw [h.high _ ha, bot_inf_eq]

private theorem aux_eq_lem_7201 (a : ℝ) {n : ℕ} (hn : 0 < n) : ⌈(⌈a⌉ : ℝ) / n⌉ = ⌈a / n⌉ := by
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine eq_of_forall_ge_iff fun k => ?_
  rw [Int.ceil_le, Int.ceil_le, div_le_iff₀ pos, div_le_iff₀ pos]
  exact_mod_cast Int.ceil_le (z := k * n)

theorem AuxNs5847.aux_sym_256 : AuxNs5847 (0 : aux_sym_6440 L) := fun a => by
  simp only [aux_sym_8603, Int.cast_nonpos, Int.ceil_nonpos]

theorem AuxNs5847.smul (h : AuxNs5847 z) (n : ℕ) : AuxNs5847 ((n : ℝ≥0) • z) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [Nat.cast_zero, aux_sym_10020.nnreal_eq_zero_lem_2]
    exact AuxNs5847.aux_sym_256
  · intro a
    have ne : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [aux_sym_10291 ne, aux_sym_10291 ne, h, h (_ / _), NNReal.coe_natCast, aux_eq_lem_7201 a hn]

theorem AuxNs5847.aux_sym_366 (h : AuxNs5847 z) (q : ℤ) : AuxNs5847 (z.aux_sym_366 q) := fun a => by
  rw [aux_sym_3903, aux_sym_3903, h, Int.ceil_sub_intCast, Int.cast_sub]

private theorem integral_finset_eq_of_measure_lem {g : ℝ → ℝ} (hg : ∀ a, g a = g (⌈a⌉ : ℤ))
    (int : ∀ a b, IntervalIntegrable g volume a b) (m : ℤ) (n : ℕ) :
    ∫ a in (m - n : ℝ)..m, g a = ∑ i ∈ Finset.range n, g (m - i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have le : (m - (n + 1 : ℕ) : ℝ) ≤ m - n := by push_cast; linarith
    have cell : EqOn g (fun _ => g (m - n)) (Ioc (m - (n + 1 : ℕ) : ℝ) (m - n)) := fun a ha => by
      have : ⌈a⌉ = m - n := Int.ceil_eq_iff.2 (by push_cast at ha ⊢; exact ⟨by linarith [ha.1], ha.2⟩)
      rw [hg a, this, Int.cast_sub, Int.cast_natCast]
    rw [Finset.sum_range_succ, ← ih, ← intervalIntegral.integral_add_adjacent_intervals (int _ (m - n)) (int _ _),
      add_comm, intervalIntegral.integral_of_le le, setIntegral_congr_fun measurableSet_Ioc cell,
      ← intervalIntegral.integral_of_le le]
    simp

theorem AuxNs5847.finset_sum_eq_lem_137 (h : AuxNs5847 z) {R : ℕ} (hR : AuxNs381 z R) (y : aux_sym_6440 L) :
    aux_sym_6129 z y = -R * y.aux_sym_181 + ∑ i ∈ Finset.range (2 * R), aux_sym_6129 (aux_sym_294 (z.step (R - i))) y := by
  have := integral_finset_eq_of_measure_lem (g := fun a => aux_sym_6129 (aux_sym_294 (z.step a)) y) (fun a => by rw [← h a])
    (measure_lem_19 z y) R (2 * R)
  rw [integral_eq_lem_85 R.cast_nonneg (hR.low _ le_rfl) hR.high, ← Int.cast_natCast R, ← this]
  congr 2
  push_cast
  ring

theorem AuxNs5847.aux_eq_lem_11018 (h : AuxNs5847 z) {R : ℕ} (hR : AuxNs381 z R) (S : L) :
    aux_sym_6129 (aux_sym_294 S) z + R * val S = ∑ i ∈ Finset.range (2 * R), val (S ⊓ z.step (R - i)) := by
  simp only [aux_sym_876 (aux_sym_294 S), h.finset_sum_eq_lem_137 hR, aux_eq_lem_8348, aux_eq_lem_4130, inf_comm S]
  ring

theorem AuxNs5847.aux_sym_5814 (h : AuxNs5847 z) {R : ℕ} (hR : AuxNs381 z R) :
    z.aux_sym_181 + R * aux_sym_127 L = ∑ i ∈ Finset.range (2 * R), val (z.step (R - i)) := by
  simpa only [aux_eq_lem_4633, top_inf_eq, aux_sym_127] using h.aux_eq_lem_11018 hR ⊤

private theorem finset_sum_mem_lem_28 (f : ℕ → ℝ) (n : ℕ) : ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n, f (min i k) =
    ∑ i ∈ Finset.range n, (2 * (n - i : ℝ) - 1) * f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have col : ∑ i ∈ Finset.range n, f (min i n) = ∑ i ∈ Finset.range n, f i :=
      Finset.sum_congr rfl fun i hi => by rw [min_eq_left (Finset.mem_range.1 hi).le]
    have row : ∑ i ∈ Finset.range n, f (min n i) = ∑ i ∈ Finset.range n, f i := by simpa only [min_comm] using col
    have shift : ∑ i ∈ Finset.range n, (2 * ((n + 1 : ℕ) - i : ℝ) - 1) * f i =
        ∑ i ∈ Finset.range n, (2 * (n - i : ℝ) - 1) * f i + 2 * ∑ i ∈ Finset.range n, f i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by push_cast; ring
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, ih, col, row, shift, min_self]
    push_cast
    ring

theorem AuxNs5847.aux_sym_9005 (h : AuxNs5847 z) {R : ℕ} (hR : AuxNs381 z R) :
    aux_sym_2804 z ^ 2 = R ^ 2 * aux_sym_127 L + ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * val (z.step (R - i)) := by
  have meet : ∀ i k : ℕ, z.step (R - i) ⊓ z.step (R - k) = z.step (R - (min i k : ℕ)) := fun i k => by
    rcases le_total i k with hik | hik
    · rw [min_eq_left hik, inf_eq_left.2 (z.anti (sub_le_sub_left (Nat.cast_le.2 hik) _))]
    · rw [min_eq_right hik, inf_eq_right.2 (z.anti (sub_le_sub_left (Nat.cast_le.2 hik) _))]
  have aux_sym_8131 : ∀ i : ℕ, aux_sym_6129 (aux_sym_294 (z.step (R - i))) z =
      ∑ k ∈ Finset.range (2 * R), val (z.step (R - (min i k : ℕ))) - R * val (z.step (R - i)) := fun i => by
    simp only [← meet, ← h.aux_eq_lem_11018 hR, add_sub_cancel_right]
  have split : ∑ i ∈ Finset.range (2 * R), (2 * ((2 * R : ℕ) - i : ℝ) - 1) * val (z.step (R - i)) =
      ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * val (z.step (R - i)) +
        2 * R * ∑ i ∈ Finset.range (2 * R), val (z.step (R - i)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [← aux_sym_2604, h.finset_sum_eq_lem_137 hR]
  simp only [aux_sym_8131, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [finset_sum_mem_lem_28 fun i => val (z.step (R - i)), split, ← h.aux_sym_5814 hR]
  ring

end aux_sym_4249.aux_sym_10033.MeasureIntegralNs26
