module
public import Proofs.Measure.MeasurableMeasureIntegral113
public import Proofs.Finset.ExpLogFinsetDefs

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833

def nnrealDef_2 (η : ℝ) : ℝ → ℝ≥0 := fun x => (aux_sym_6634 η x).toNNReal

namespace MeasurableMeasureNs21

theorem aux_sym_6870 {η : ℝ} (hη : 0 < η) (x : ℝ) : 0 ≤ aux_sym_6634 η x := by
  unfold aux_sym_6634
  exact div_nonneg (le_max_left _ _) hη.le

theorem aux_le_lem_2925 {η : ℝ} (hη : 0 < η) (x : ℝ) : aux_sym_6634 η x ≤ 1 / 2 := by
  unfold aux_sym_6634
  rw [div_le_iff₀ hη]
  have h1 : min (1 + η / 2 - x) (2 * x - 2 + η / 2) ≤ η / 2 := by
    rcases le_total x 1 with h | h
    · exact (min_le_right _ _).trans (by linarith)
    · exact (min_le_left _ _).trans (by linarith)
  have h2 : max 0 (min (1 + η / 2 - x) (2 * x - 2 + η / 2)) ≤ η / 2 := max_le (by linarith) h1
  linarith

theorem aux_mem_lem_1479 {η x : ℝ} (hη : 0 < η) (h : 0 < aux_sym_6634 η x) :
    x ∈ Set.Ioo (1 - η / 4) (1 + η / 2) := by
  unfold aux_sym_6634 at h
  have hm : 0 < min (1 + η / 2 - x) (2 * x - 2 + η / 2) := by
    by_contra hc
    push_neg at hc
    rw [max_eq_left hc, zero_div] at h
    exact lt_irrefl _ h
  have ha := lt_of_lt_of_le hm (min_le_left _ _)
  have hb := lt_of_lt_of_le hm (min_le_right _ _)
  constructor <;> linarith

theorem aux_le_lem_3927 {η x : ℝ} (hη : 0 < η) (hx : x ∈ Set.Icc (1 - η / 8) (1 + η / 8)) :
    1 / 4 ≤ aux_sym_6634 η x := by
  obtain ⟨h1, h2⟩ := hx
  unfold aux_sym_6634
  rw [le_div_iff₀ hη]
  have h3 : η / 4 ≤ min (1 + η / 2 - x) (2 * x - 2 + η / 2) := le_min (by linarith) (by linarith)
  have h4 := h3.trans (le_max_right 0 _)
  linarith

theorem aux_le_lem_9803 {η : ℝ} (hη : 0 < η) (x y : ℝ) : |aux_sym_6634 η x - aux_sym_6634 η y| ≤ 2 / η * |x - y| := by
  unfold aux_sym_6634
  rw [← sub_div, abs_div, abs_of_pos hη, div_le_iff₀ hη]
  have h1 := abs_max_sub_max_le_max (0 : ℝ) (min (1 + η / 2 - x) (2 * x - 2 + η / 2)) 0
    (min (1 + η / 2 - y) (2 * y - 2 + η / 2))
  have h2 := abs_min_sub_min_le_max (1 + η / 2 - x) (2 * x - 2 + η / 2) (1 + η / 2 - y) (2 * y - 2 + η / 2)
  have e1 : |1 + η / 2 - x - (1 + η / 2 - y)| = |x - y| := by
    rw [show 1 + η / 2 - x - (1 + η / 2 - y) = -(x - y) by ring, abs_neg]
  have e2 : |2 * x - 2 + η / 2 - (2 * y - 2 + η / 2)| = 2 * |x - y| := by
    rw [show 2 * x - 2 + η / 2 - (2 * y - 2 + η / 2) = 2 * (x - y) by ring, abs_mul, abs_two]
  rw [sub_self, abs_zero] at h1
  rw [e1, e2] at h2
  have h3 : max |x - y| (2 * |x - y|) = 2 * |x - y| := max_eq_right (by linarith [abs_nonneg (x - y)])
  rw [h3] at h2
  have h4 : max 0 |min (1 + η / 2 - x) (2 * x - 2 + η / 2) - min (1 + η / 2 - y) (2 * y - 2 + η / 2)| ≤
      2 * |x - y| := max_le (by positivity) h2
  have h5 : 2 / η * |x - y| * η = 2 * |x - y| := by field_simp
  linarith [h1.trans h4]

theorem eq_of_nnreal_lem_384 (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) :
    (nnreal_aux_2 k f μ : ℝ) = max ((f μ : ℝ) - max μ 0 / k) ((f μ : ℝ) / 2) := by
  unfold nnreal_aux_2
  simp only [NNReal.coe_max, NNReal.coe_sub_def, NNReal.coe_div, Real.coe_toNNReal', NNReal.coe_natCast,
    NNReal.coe_ofNat]
  have h0 : (0 : ℝ) ≤ (f μ : ℝ) / 2 := by positivity
  rcases le_total ((f μ : ℝ) - max μ 0 / k) 0 with h | h
  · rw [max_eq_right h, max_eq_right h0, max_eq_right (h.trans h0)]
  · rw [max_eq_left h]

theorem le_of_nnreal_lem_133 (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : (nnreal_aux_2 k f μ : ℝ) ≤ f μ := by
  rw [eq_of_nnreal_lem_384]
  have h1 : 0 ≤ max μ 0 / k := div_nonneg (le_max_right _ _) (Nat.cast_nonneg _)
  have h2 : (0 : ℝ) ≤ f μ := NNReal.coe_nonneg _
  exact max_le (by linarith) (by linarith)

theorem le_of_nnreal_lem_206 (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : (f μ : ℝ) - max μ 0 / k ≤ nnreal_aux_2 k f μ := by
  rw [eq_of_nnreal_lem_384]
  exact le_max_left _ _

theorem le_of_nnreal_lem_29 (k : ℕ) {f : ℝ → ℝ≥0} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x y, |(f x : ℝ) - f y| ≤ C * |x - y|) (x y : ℝ) :
    |(nnreal_aux_2 k f x : ℝ) - nnreal_aux_2 k f y| ≤ (C + 1 / k) * |x - y| := by
  rw [eq_of_nnreal_lem_384, eq_of_nnreal_lem_384]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · have hk : |max x 0 / k - max y 0 / k| ≤ 1 / k * |x - y| := by
      rw [← sub_div, abs_div, Nat.abs_cast, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (abs_max_sub_max_le_abs x y 0) (Nat.cast_nonneg k)
    calc |(f x : ℝ) - max x 0 / k - ((f y : ℝ) - max y 0 / k)|
        = |((f x : ℝ) - f y) - (max x 0 / k - max y 0 / k)| := by congr 1; ring
      _ ≤ |(f x : ℝ) - f y| + |max x 0 / k - max y 0 / k| := abs_sub _ _
      _ ≤ C * |x - y| + 1 / k * |x - y| := add_le_add (hf x y) hk
      _ = (C + 1 / k) * |x - y| := by ring
  · rw [← sub_div, abs_div, abs_two]
    have h1 := hf x y
    have h2 : (0 : ℝ) ≤ 1 / k := div_nonneg zero_le_one (Nat.cast_nonneg k)
    have h3 := abs_nonneg (x - y)
    nlinarith

theorem measurable_of_nnreal_lem_10 (k : ℕ) {f : ℝ → ℝ≥0} (hf : Measurable f) : Measurable (nnreal_aux_2 k f) := by
  unfold nnreal_aux_2
  fun_prop

theorem measurable_of_nnreal_lem_5 (k n : ℕ) {f : ℝ → ℝ≥0} (hf : Measurable f) :
    Measurable ((nnreal_aux_2 k)^[n] f) := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact measurable_of_nnreal_lem_10 k ih

theorem le_of_nnreal_lem_69 (k n : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : ((nnreal_aux_2 k)^[n] f μ : ℝ) ≤ f μ := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply']; exact (le_of_nnreal_lem_133 k _ μ).trans ih

theorem le_of_nnreal_lem_42 (k n : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) :
    (f μ : ℝ) - n * (max μ 0 / k) ≤ (nnreal_aux_2 k)^[n] f μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h1 := le_of_nnreal_lem_206 k ((nnreal_aux_2 k)^[n] f) μ
    have h2 : (((n + 1 : ℕ) : ℝ)) * (max μ 0 / k) = n * (max μ 0 / k) + max μ 0 / k := by push_cast; ring
    rw [h2]
    linarith

theorem le_of_nnreal_lem_197 (k n : ℕ) {f : ℝ → ℝ≥0} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x y, |(f x : ℝ) - f y| ≤ C * |x - y|) :
    ∀ x y : ℝ, |((nnreal_aux_2 k)^[n] f x : ℝ) - (nnreal_aux_2 k)^[n] f y| ≤ (C + n * (1 / k)) * |x - y| := by
  induction n with
  | zero => intro x y; simpa using hf x y
  | succ n ih =>
    intro x y
    rw [Function.iterate_succ_apply']
    have hC' : 0 ≤ C + n * (1 / k) := by positivity
    have h1 := le_of_nnreal_lem_29 k hC' ih x y
    have h2 : C + ((n + 1 : ℕ) : ℝ) * (1 / k) = C + n * (1 / k) + 1 / k := by push_cast; ring
    rw [h2]
    exact h1

theorem aux_eq_lem_3417 {η : ℝ} (hη : 0 < η) (x : ℝ) : (nnrealDef_2 η x : ℝ) = aux_sym_6634 η x :=
  Real.coe_toNNReal _ (aux_sym_6870 hη x)

end MeasurableMeasureNs21

open MeasurableMeasureNs21

theorem measurable_lem_150 (η : ℝ) : Measurable (nnrealDef_2 η) := by
  have h : Continuous fun x : ℝ => aux_sym_6634 η x := by
    unfold aux_sym_6634
    fun_prop
  exact h.measurable.real_toNNReal


theorem aux_le_lem_8100 {η : ℝ} (hη : 0 < η) (x : ℝ) : nnrealDef_2 η x ≤ 1 := by
  have h : (nnrealDef_2 η x : ℝ) ≤ 1 := by rw [aux_eq_lem_3417 hη]; linarith [aux_le_lem_2925 hη x]
  exact_mod_cast h

theorem aux_le_lem_6505 {η : ℝ} (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 5) (x : ℝ) (hx : 0 ≤ x) :
    (nnrealDef_2 η x : ℝ) ≤ x := by
  rw [aux_eq_lem_3417 hη]
  rcases le_or_gt (1 / 2) x with h | h
  · exact (aux_le_lem_2925 hη x).trans h
  · have h0 : aux_sym_6634 η x = 0 := by
      unfold aux_sym_6634
      have h1 : min (1 + η / 2 - x) (2 * x - 2 + η / 2) ≤ 0 := (min_le_right _ _).trans (by linarith)
      rw [max_eq_left h1, zero_div]
    rw [h0]
    exact hx

theorem aux_mem_lem_900 {η l : ℝ} (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 5) (hl : 2 ≤ l) (x : ℝ)
    (hx : nnrealDef_2 η x ≠ 0) : x ∈ Set.Icc (1 / l) 2 := by
  have hpos : 0 < aux_sym_6634 η x := by
    by_contra hle
    push_neg at hle
    exact hx (Real.toNNReal_eq_zero.mpr hle)
  obtain ⟨h1, h2⟩ := aux_mem_lem_1479 hη hpos
  have hx1 : 1 / 2 ≤ x := by linarith
  constructor
  · rw [div_le_iff₀ (by linarith)]
    calc (1 : ℝ) = 1 / 2 * 2 := by norm_num
      _ ≤ x * l := mul_le_mul hx1 hl (by norm_num) (by linarith)
  · linarith

theorem measurable_lem_140 (η L : ℝ) : Measurable (nnrealDef_204 L (nnrealDef_2 η)) :=
  measurable_of_nnreal_lem_5 _ _ (measurable_lem_150 η)

theorem aux_lem_4548 {η L : ℝ} (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 5) (hL : 1 ≤ L) :
    AuxNs1583 η fun x => (nnrealDef_204 L (nnrealDef_2 η) x : ℝ) := by
  have hlen : 0 < auxDef_243 L := by
    unfold auxDef_243
    exact Nat.ceil_pos.mpr (by linarith)
  have h_step_28292 : (auxDef_243 L : ℝ) * (1 / (auxDef_8779 L : ℝ)) = 1 / 20 := by
    unfold auxDef_8779
    have h : (auxDef_243 L : ℝ) ≠ 0 := by exact_mod_cast hlen.ne'
    push_cast
    field_simp
  have hle : ∀ x, (nnrealDef_204 L (nnrealDef_2 η) x : ℝ) ≤ aux_sym_6634 η x := fun x => by
    have h := le_of_nnreal_lem_69 (auxDef_8779 L) (auxDef_243 L) (nnrealDef_2 η) x
    rw [aux_eq_lem_3417 hη] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    apply aux_mem_lem_1479 hη
    rcases (aux_sym_6870 hη x).lt_or_eq with h | h
    · exact h
    · exfalso
      apply hx
      exact le_antisymm ((hle x).trans h.symm.le) (NNReal.coe_nonneg _)
  · intro x
    exact NNReal.coe_nonneg _
  · intro x
    exact (hle x).trans (aux_le_lem_2925 hη x)
  · intro x y
    have h := le_of_nnreal_lem_197 (auxDef_8779 L) (auxDef_243 L) (f := nnrealDef_2 η) (C := 2 / η)
      (by positivity) (fun x y => by rw [aux_eq_lem_3417 hη, aux_eq_lem_3417 hη]; exact aux_le_lem_9803 hη x y) x y
    rw [h_step_28292] at h
    show |(nnrealDef_204 L (nnrealDef_2 η) x : ℝ) - nnrealDef_204 L (nnrealDef_2 η) y| ≤ (2 / η + 1) * |x - y|
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  · intro x hx
    have h := le_of_nnreal_lem_42 (auxDef_8779 L) (auxDef_243 L) (nnrealDef_2 η) x
    rw [aux_eq_lem_3417 hη] at h
    have hq := aux_le_lem_3927 hη hx
    obtain ⟨hx1, hx2⟩ := hx
    have hm : max x 0 = x := max_eq_left (by linarith)
    have he : (auxDef_243 L : ℝ) * (max x 0 / auxDef_8779 L) = x / 20 := by
      rw [hm, show (auxDef_243 L : ℝ) * (x / auxDef_8779 L) = x * ((auxDef_243 L : ℝ) * (1 / auxDef_8779 L)) by ring,
        h_step_28292]
      ring
    rw [he] at h
    show 1 / 8 ≤ (nnrealDef_204 L (nnrealDef_2 η) x : ℝ)
    have h' : aux_sym_6634 η x - x / 20 ≤ (nnrealDef_204 L (nnrealDef_2 η) x : ℝ) := h
    linarith

end aux_sym_9833
