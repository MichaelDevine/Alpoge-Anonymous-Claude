module

public import Proofs.Measure.MeasureTendstoEventually4
import Proofs.Measure.MeasureIntegrableIntegralLe22
import Proofs.Measure.MeasureEnnrealNnreal

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs6111
open aux_sym_10020 aux_sym_6440
variable {L : Type*} [aux_sym_7861 L] {a : ℝ} {k : ℝ≥0} {y u v : aux_sym_6440 L}

def nnrealDef_154 (a : ℝ) (k : ℝ≥0) (t : ℝ) : ℝ := min (max (t - a) 0) k

def nnrealDef_176 (a : ℝ) (k : ℝ≥0) (t : ℝ) : ℝ := max (min t a) (t + -k)

theorem aux_le_lem_1536 (t : ℝ) : 0 ≤ nnrealDef_154 a k t ∧ nnrealDef_154 a k t ≤ k :=
  ⟨le_min (le_max_right _ _) k.coe_nonneg, min_le_right _ _⟩

theorem aux_eq_lem_2938 : nnrealDef_176 a k + nnrealDef_154 a k = id := by
  funext t
  have := k.coe_nonneg
  simp only [Pi.add_apply, nnrealDef_176, nnrealDef_154, id, min_def, max_def]
  split_ifs <;> linarith

theorem aux_lem_14963 : AuxNs1460 id := ⟨monotone_id, 1, fun t => by simp⟩

theorem of_nnreal_lem_84 (a : ℝ) (k : ℝ≥0) : AuxNs1460 (nnrealDef_154 a k) := by
  refine ⟨fun s t h => by unfold nnrealDef_154; gcongr, k, fun t => ?_⟩
  rw [abs_of_nonneg (aux_le_lem_1536 t).1]
  exact (aux_le_lem_1536 t).2.trans (le_mul_of_one_le_right k.coe_nonneg (by simp))

theorem of_nnreal_lem_246 (a : ℝ) (k : ℝ≥0) : AuxNs1460 (nnrealDef_176 a k) := by
  refine ⟨fun s t h => by unfold nnrealDef_176; gcongr, 1 + k, fun t => ?_⟩
  have sum : nnrealDef_176 a k t + nnrealDef_154 a k t = t := congrFun aux_eq_lem_2938 t
  obtain ⟨h₀, h₁⟩ := aux_le_lem_1536 (a := a) (k := k) t
  have := mul_nonneg k.coe_nonneg (abs_nonneg t)
  rw [abs_le]
  constructor <;> nlinarith [le_abs_self t, neg_abs_le t]

theorem of_nnreal_lem_459 (a : ℝ) (k : ℝ≥0) : LipschitzWith 1 (nnrealDef_176 a k) := by
  have aux_sym_10973 := (LipschitzWith.id.min_const a).max (isometry_add_right (-(k : ℝ))).lipschitzWith
  rwa [max_self] at aux_sym_10973

def mid (a : ℝ) (k : ℝ≥0) (y : aux_sym_6440 L) : aux_sym_6440 L := comp (nnrealDef_154 a k) (of_nnreal_lem_84 a k) y

def aux_sym_5108 (a : ℝ) (k : ℝ≥0) (y : aux_sym_6440 L) : aux_sym_6440 L := comp (nnrealDef_176 a k) (of_nnreal_lem_246 a k) y

theorem eq_of_nnreal_lem_487 (a : ℝ) (k : ℝ≥0) (y : aux_sym_6440 L) : aux_sym_5108 a k y ⊞₂ mid a k y = y := by
  rw [aux_sym_5108, mid, aux_eq_lem_10158 _ _ _ _ (aux_eq_lem_2938 ▸ aux_lem_14963)]
  simpa only [aux_eq_lem_2938] using aux_eq_lem_174 aux_lem_14963 y

theorem aux_le_lem_8327 (c : ℝ) : (mid a k y).step c = if c ≤ 0 then ⊤ else if c ≤ k then y.step (a + c) else ⊥ := by
  split_ifs with h₀ h₁
  · exact AuxNs6457.aux_eq_lem_6517 _ _ fun b => h₀.trans (aux_le_lem_1536 b).1
  · refine AuxNs6457.aux_eq_lem_2375 _ _ fun b => ?_
    simp only [nnrealDef_154, le_min_iff, le_max_iff, h₀, h₁, or_false, and_true, le_sub_iff_add_le']
  · exact AuxNs6457.aux_eq_lem_3108 _ _ fun b => (aux_le_lem_1536 b).2.trans_lt (not_le.1 h₁)

theorem aux_le_lem_1785 (c : ℝ) : (aux_sym_5108 a k y).step c = if c ≤ a then y.step c else y.step (c + k) := by
  have := k.coe_nonneg
  split_ifs with h
  · refine AuxNs6457.aux_eq_lem_2375 _ _ fun b => ?_
    simp only [nnrealDef_176, le_min_iff, le_max_iff, h, and_true, or_iff_left_iff_imp]
    exact fun _ => by linarith
  · refine AuxNs6457.aux_eq_lem_2375 _ _ fun b => ?_
    simp only [nnrealDef_176, le_min_iff, le_max_iff, h, and_false, false_or, le_add_neg_iff_add_le]

theorem aux_le_lem_7768 (T : L) (c : ℝ) : (k • aux_sym_294 T).step c = if c ≤ 0 then ⊤ else if c ≤ k then T else ⊥ := by
  obtain rfl | hk := eq_or_ne k 0
  · rw [aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_8603]
    split_ifs with h₀ h₁
    exacts [rfl, absurd h₁ h₀, rfl]
  · have pos : (0 : ℝ) < k := NNReal.coe_pos.2 hk.bot_lt
    simp only [aux_sym_10291 hk, aux_sym_4019, div_le_iff₀ pos, zero_mul, one_mul]

theorem aux_lem_7572 : (mid a k y).AuxNs381 k where
  low c hc := by rw [aux_le_lem_8327, ite_eq_left (by linarith [k.coe_nonneg])]
  high c hc := by rw [aux_le_lem_8327, ite_eq_right (by linarith [k.coe_nonneg]), ite_eq_right hc.not_ge]

theorem aux_lem_5707 {r : ℝ} (h : y.AuxNs381 r) : (aux_sym_5108 a k y).AuxNs381 (r + k) where
  low c hc := by
    rw [aux_le_lem_1785]
    split_ifs <;> exact h.low _ (by linarith [k.coe_nonneg])
  high c hc := by
    rw [aux_le_lem_1785]
    split_ifs <;> exact h.high _ (by linarith [k.coe_nonneg])

theorem aux_lem_6042 {r c s : ℝ} (h : y.AuxNs381 r) (hc : |c| ≤ s) : (y.aux_sym_366 c).AuxNs381 (r + s) :=
  ⟨fun b hb => h.low _ (by linarith [(abs_le.1 hc).1]), fun b hb => h.high _ (by linarith [(abs_le.1 hc).2])⟩

theorem dist_le_lem_243 (u v : aux_sym_6440 L) : dist (aux_sym_5108 a k u) (aux_sym_5108 a k v) ≤ dist u v := by
  simpa only [aux_sym_5108, NNReal.coe_one, one_mul] using
    (of_nnreal_lem_489 (of_nnreal_lem_246 a k) (of_nnreal_lem_459 a k)).dist_le_mul u v

theorem dist_le_lem_72 {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) :
    dist (mid a k y) (k • aux_sym_294 (y.step j)) ^ 2 ≤ k ^ 2 * (val (y.step a) - val (y.step (a + k))) := by
  have hk := k.coe_nonneg
  have aux_sym_5807 : AuxNs1460 fun t => if j ≤ t then (k : ℝ) else 0 := by
    refine ⟨fun s t h => ?_, k, fun t => ?_⟩
    · split_ifs with hs ht ht
      exacts [le_rfl, absurd (hs.trans h) ht, hk, le_rfl]
    · refine le_trans ?_ (le_mul_of_one_le_right hk (by simp))
      split_ifs <;> simp
  have aux_sym_1727 : k • aux_sym_294 (y.step j) = comp _ aux_sym_5807 y := by
    ext c
    rw [aux_le_lem_7768]
    split_ifs with c₀ c₁
    · exact (AuxNs6457.aux_eq_lem_6517 _ _ fun b => by split_ifs <;> linarith).symm
    · exact (AuxNs6457.aux_eq_lem_2375 _ _ fun b => by split_ifs with hb <;> simp [hb, c₀, c₁]).symm
    · exact (AuxNs6457.aux_eq_lem_3108 _ _ fun b => by split_ifs <;> linarith).symm
  rw [aux_sym_1727, mid, integral_dist_eq_lem_7, ← aux_sym_1256.AuxNs5076.aux_eq_lem_1606 y (by linarith), mul_comm, ← smul_eq_mul,
    ← integral_indicator_const _ measurableSet_Ico]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((integrable_const _).indicator measurableSet_Ico) (.of_forall fun t => ?_)
  obtain ⟨m₀, m₁⟩ := aux_le_lem_1536 (a := a) (k := k) t
  by_cases ht : t ∈ Set.Ico a (a + k)
  · rw [Set.indicator_of_mem ht]
    refine sq_le_sq' ?_ ?_ <;> split_ifs <;> linarith
  · rw [Set.indicator_of_notMem ht]
    rcases not_and_or.1 ht with h | h
    · simp [nnrealDef_154, max_eq_right (show t - a ≤ 0 by linarith), show ¬j ≤ t by linarith]
    · simp [nnrealDef_154, show (k : ℝ) ≤ t - a by linarith, show j ≤ t by linarith]

def AuxNs3664 (y u : aux_sym_6440 L) : Prop := ∀ c, u.step c = ⊤ ∨ u.step c = ⊥ ∨ ∃ b, y.step b = u.step c

theorem aux_lem_16881 : AuxNs3664 y (mid a k y) := fun c => by
  rw [aux_le_lem_8327]
  split_ifs <;> simp

theorem aux_lem_9453 : AuxNs3664 y (aux_sym_5108 a k y) := fun c => by
  rw [aux_le_lem_1785]
  split_ifs <;> simp

theorem AuxNs3664.aux_sym_366 (h : AuxNs3664 y u) (c : ℝ) : AuxNs3664 y (u.aux_sym_366 c) := fun _ => h _

theorem AuxNs3664.aux_lem_32116 (h : AuxNs3664 y u) (h' : AuxNs3664 y v) : auxDef_7304 u v := fun b c => by
  rcases h b with e | e | ⟨s, e⟩
  · exact .inr (e ▸ le_top)
  · exact .inl (e ▸ bot_le)
  rcases h' c with e' | e' | ⟨t, e'⟩
  · exact .inl (e' ▸ le_top)
  · exact .inr (e' ▸ bot_le)
  · rw [← e, ← e']
    exact (le_total t s).imp (fun l => y.anti l) fun l => y.anti l

theorem dist_le_of_nnreal_lem_63 {r : ℝ≥0} (h : v.AuxNs381 r) (u : aux_sym_6440 L) : dist u (u.aux_decl_133 r) ≤ 2 * dist u v := by
  have short := (of_nnreal_lem_366 r).dist_le_mul u v
  rw [h.aux_eq_lem_10710, NNReal.coe_one, one_mul] at short
  linarith [dist_triangle_right u (u.aux_decl_133 r) v]

end aux_sym_4249.AuxNs1028.AuxNs6111
