module
public import Proofs.Measure.MeasureMatrixNnreal2

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs1060
universe u

theorem tendsto_nhds_of_integral_lem {I : Type*} {l : Filter I} {g : I → ℝ → ℝ} {G : ℝ → ℝ} (hg : ∀ i, Antitone (g i))
    (hG : Antitone G) (cont : ContinuousAt G 0)
    (h : ∀ a b, Tendsto (fun i => ∫ t in a..b, g i t) l (𝓝 (∫ t in a..b, G t))) :
    Tendsto (fun i => g i 0) l (𝓝 (G 0)) := by
  refine tendsto_order.2 ⟨fun w hw => ?_, fun u hu => ?_⟩
  ·
    obtain ⟨δ, hGδ, hδ : 0 < δ⟩ := ((cont.eventually (lt_mem_nhds hw)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin |>.exists
    have lo := intervalIntegral.integral_mono_on (μ := volume) hδ.le intervalIntegrable_const hG.intervalIntegrable
      fun t ht => hG ht.2
    filter_upwards [(h 0 δ).eventually (lt_mem_nhds ((mul_lt_mul_of_pos_left hGδ hδ).trans_le (by simpa using lo)))]
      with i hi
    have := intervalIntegral.integral_mono_on (μ := volume) hδ.le (hg i).intervalIntegrable intervalIntegrable_const
      fun t ht => hg i ht.1
    exact lt_of_mul_lt_mul_left (hi.trans_le (by simpa using this)) hδ.le
  ·
    obtain ⟨δ, hGδ, hδ : δ < 0⟩ := ((cont.eventually (gt_mem_nhds hu)).filter_mono
      (nhdsWithin_le_nhds (s := Iio 0))).and self_mem_nhdsWithin |>.exists
    have up := intervalIntegral.integral_mono_on (μ := volume) hδ.le hG.intervalIntegrable intervalIntegrable_const
      fun t ht => hG ht.1
    filter_upwards [(h δ 0).eventually (gt_mem_nhds ((by simpa using up : _ ≤ -δ * G δ).trans_lt
      (mul_lt_mul_of_pos_left hGδ (neg_pos.2 hδ))))] with i hi
    have := intervalIntegral.integral_mono_on (μ := volume) hδ.le intervalIntegrable_const (hg i).intervalIntegrable
      fun t ht => hg i ht.2
    exact lt_of_mul_lt_mul_left ((by simpa using this : -δ * g i 0 ≤ _).trans_lt hi) (neg_pos.2 hδ).le

variable {K : Type} [Field K] {M : aux_sym_3844.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

def auxDef_13151 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) : ℝ :=
  aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v fun i => (y i).step (b - β i))

omit [Fintype κ] in
theorem aux_lem_6063 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : Antitone (auxDef_13151 v y β) := fun _ _ h =>
  aux_le_lem_1915 (mono_of_matrix_lem_2 v fun i => (y i).anti (sub_le_sub_right h _))

theorem continuous_of_matrix_lem_3 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) {b : ℝ}
    (h : ∀ i, ContinuousAt (fun c => val ((y i).step c)) (b - β i)) : ContinuousAt (auxDef_13151 v y β) b := by
  have key : ∀ c, |auxDef_13151 v y β c - auxDef_13151 v y β b| ≤ ∑ i, |val ((y i).step (c - β i)) - val ((y i).step (b - β i))| := by
    intro c
    rcases le_total c b with hc | hc
    · rw [abs_of_nonneg (sub_nonneg.2 (aux_lem_6063 v y β hc))]
      exact (sum_le_of_matrix_lem_8 v _ _ fun i => (y i).anti (sub_le_sub_right hc _)).trans
        (Finset.sum_le_sum fun i _ => le_abs_self _)
    · rw [abs_of_nonpos (sub_nonpos.2 (aux_lem_6063 v y β hc)), neg_sub]
      exact (sum_le_of_matrix_lem_8 v _ _ fun i => (y i).anti (sub_le_sub_right hc _)).trans
        (Finset.sum_le_sum fun i _ => (le_abs_self _).trans (abs_sub_comm _ _).le)
  have lim := tendsto_finsetSum Finset.univ fun i _ =>
    (((h i).tendsto.comp ((continuous_sub_right (β i)).tendsto b)).sub_const (val ((y i).step (b - β i)))).abs
  simp only [sub_self, abs_zero, Finset.sum_const_zero] at lim
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun c => (Real.norm_eq_abs _).trans_le (key c)) lim

variable [DecidableEq ρ]

omit [Fintype ρ] [Fintype κ] in
theorem matrix_lem_11 (v : Matrix ρ κ ℤ) : matrixDef_298 (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) := fun j =>
  ⟨.inr j, fun j' => by rw [Matrix.fromCols_apply_inr, Matrix.one_apply]⟩

omit [Fintype κ] in
theorem matrix_card_le_lem_14 (hm : M.aux_sym_127 = 1) (v : Matrix ρ κ ℤ) {y : κ ⊕ ρ → M.F} (hy : ∀ j, y (.inr j) = 0)
    (β : κ → ℝ) (φ b : ℝ) : auxDef_13151 (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => φ) b =
      if b ≤ φ then (Fintype.card ρ : ℝ) else auxDef_13151 v (fun i => y (.inl i)) β b := by
  simp only [auxDef_13151, matrix_eq_lem_76, Sum.elim_inl, Sum.elim_inr, hy, aux_sym_6440.aux_sym_8603, sub_nonpos]
  split_ifs with h
  · rw [eq_of_matrix_lem_742 (U := fun _ => ⊤) fun j => ⟨j, rfl, fun j' => Matrix.one_apply⟩, sup_top_eq,
      aux_sym_3844.aux_eq_lem_930, hm, mul_one]
  · rw [show matrixISupDef_2 (M := M) (1 : Matrix ρ ρ ℤ) (fun _ => ⊥) = ⊥ from eq_of_matrix_lem_176 _, sup_bot_eq]

theorem integral_matrix_eq_lem (hm : M.aux_sym_127 = 1) (v : Matrix ρ κ ℤ) {y : κ ⊕ ρ → M.F} (hy : ∀ j, y (.inr j) = 0)
    (β : κ → ℝ) (a b : ℝ) : ∫ t in a..b, auxDef_13151 v (fun i => y (.inl i)) β t = (b - a) * Fintype.card ρ -
      (aux_sym_1282 (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => b) -
        aux_sym_1282 (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => a)) := by
  wlog hab : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm, this b a (le_of_not_ge hab)]; ring
  have int : ∀ φ, Integrable (matrixCardDef_6 (Matrix.fromCols v 1) y (Sum.elim β fun _ => φ)) := fun φ => by
    rw [aux_lt_lem_835 hm (matrix_lem_11 v)]; exact aux_sym_6440.integrable_lt_lem _
  have e : ∀ t, matrixCardDef_6 (Matrix.fromCols v 1) y (Sum.elim β fun _ => b) t - matrixCardDef_6 (Matrix.fromCols v 1) y
      (Sum.elim β fun _ => a) t = (Ioc a b).indicator (fun t => Fintype.card ρ - auxDef_13151 v (fun i => y (.inl i)) β t) t := by
    intro t
    show auxDef_13151 _ y _ t - _ - (auxDef_13151 _ y _ t - _) = _
    rw [matrix_card_le_lem_14 hm v hy, matrix_card_le_lem_14 hm v hy]
    rcases le_or_gt t a with aux_sym_7163 | aux_sym_7163
    · rw [ite_eq_left aux_sym_7163, ite_eq_left (aux_sym_7163.trans hab), indicator_of_notMem fun h => h.1.not_ge aux_sym_7163]; ring
    rcases le_or_gt t b with aux_sym_8993 | aux_sym_8993
    · rw [ite_eq_right aux_sym_7163.not_ge, ite_eq_left aux_sym_8993, indicator_of_mem (show t ∈ Ioc a b from ⟨aux_sym_7163, aux_sym_8993⟩)]; ring
    · rw [ite_eq_right aux_sym_7163.not_ge, ite_eq_right aux_sym_8993.not_ge, indicator_of_notMem fun h => h.2.not_gt aux_sym_8993]; ring
  rw [aux_sym_1282, aux_sym_1282, ← integral_sub (int b) (int a), integral_congr_ae (.of_forall e), integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_sub intervalIntegrable_const
    (aux_lem_6063 _ _ _).intervalIntegrable, intervalIntegral.integral_const, smul_eq_mul]
  ring

end aux_sym_4249.AuxNs1060
