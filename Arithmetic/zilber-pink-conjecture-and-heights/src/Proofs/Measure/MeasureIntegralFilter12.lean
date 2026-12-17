module
public import Proofs.Measure.MeasureTendstoEventually23
import Proofs.Measure.MeasurableMeasureIntegrableLe63
import Proofs.Measure.MeasureEnnrealNnreal2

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
  simp only [Pi.add_apply, id, nnrealDef_176, nnrealDef_154, max_def, min_def]
  split_ifs <;> linarith [k.coe_nonneg]

theorem aux_lem_14963 : AuxNs1460 id := ⟨monotone_id, 1, fun t => by simp⟩

theorem of_nnreal_lem_84 (a : ℝ) (k : ℝ≥0) : AuxNs1460 (nnrealDef_154 a k) := by
  refine ⟨fun s t h => by unfold nnrealDef_154; gcongr, k, fun t => ?_⟩
  have m := aux_le_lem_1536 (a := a) (k := k) t
  rw [abs_of_nonneg m.1]
  nlinarith [mul_nonneg k.coe_nonneg (abs_nonneg t)]

theorem of_nnreal_lem_246 (a : ℝ) (k : ℝ≥0) : AuxNs1460 (nnrealDef_176 a k) := by
  refine ⟨fun s t h => by unfold nnrealDef_176; gcongr, 1 + k, fun t => ?_⟩
  have e := congrFun (aux_eq_lem_2938 (a := a) (k := k)) t
  have m := aux_le_lem_1536 (a := a) (k := k) t
  simp only [Pi.add_apply, id] at e
  rw [abs_le]
  constructor <;> nlinarith [le_abs_self t, neg_abs_le t, mul_nonneg k.coe_nonneg (abs_nonneg t)]

theorem of_nnreal_lem_459 (a : ℝ) (k : ℝ≥0) : LipschitzWith 1 (nnrealDef_176 a k) := by
  rw [show nnrealDef_176 a k = fun t => max (min t a) (t + -k) from rfl]
  simpa using (LipschitzWith.id.min_const a).max
    (IsometryEquiv.addRight (-(k : ℝ))).isometry.lipschitzWith

def mid (a : ℝ) (k : ℝ≥0) (y : aux_sym_6440 L) : aux_sym_6440 L := comp (nnrealDef_154 a k) (of_nnreal_lem_84 a k) y

def aux_sym_5108 (a : ℝ) (k : ℝ≥0) (y : aux_sym_6440 L) : aux_sym_6440 L := comp (nnrealDef_176 a k) (of_nnreal_lem_246 a k) y

theorem eq_of_nnreal_lem_487 (a : ℝ) (k : ℝ≥0) (y : aux_sym_6440 L) : aux_sym_5108 a k y ⊞₂ mid a k y = y := by
  rw [aux_eq_lem_9201, aux_sym_5108, mid,
    AuxNs6457.aux_eq_lem_883 _ _ _ _ (aux_eq_lem_2938 ▸ aux_lem_14963)]
  simp only [aux_eq_lem_2938, aux_sym_6440.aux_eq_lem_174]

theorem aux_le_lem_8327 (c : ℝ) :
    (mid a k y).step c = if c ≤ 0 then ⊤ else if c ≤ k then y.step (a + c) else ⊥ := by
  unfold mid
  split_ifs with h₀ h₁
  · exact AuxNs6457.aux_eq_lem_6517 _ _ fun b => h₀.trans (aux_le_lem_1536 b).1
  · refine AuxNs6457.aux_eq_lem_2375 _ _ fun b => ?_
    simp only [nnrealDef_154, max_def, min_def]
    split_ifs <;> constructor <;> intro <;> linarith
  · exact AuxNs6457.aux_eq_lem_3108 _ _ fun b => (aux_le_lem_1536 b).2.trans_lt (not_le.1 h₁)

theorem aux_le_lem_1785 (c : ℝ) : (aux_sym_5108 a k y).step c = if c ≤ a then y.step c else y.step (c + k) := by
  unfold aux_sym_5108
  have := k.coe_nonneg
  split_ifs <;> refine AuxNs6457.aux_eq_lem_2375 _ _ fun b => ?_ <;>
    simp only [nnrealDef_176, max_def, min_def] <;> split_ifs <;> constructor <;> intro <;> linarith

theorem aux_le_lem_7768 (T : L) (c : ℝ) :
    (k • aux_sym_294 T).step c = if c ≤ 0 then ⊤ else if c ≤ k then T else ⊥ := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [aux_eq_lem_22, aux_lem_33349, ite_eq_left rfl, aux_sym_7735, NNReal.coe_zero]
    split_ifs <;> rfl
  · have hk' : (0 : ℝ) < k := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
    rw [aux_sym_10291 hk, aux_sym_4019]
    simp only [div_le_iff₀ hk', zero_mul, one_mul]

theorem aux_lem_7572 : (mid a k y).AuxNs381 k where
  low c hc := by rw [aux_le_lem_8327, ite_eq_left (by linarith [k.coe_nonneg])]
  high c hc := by
    rw [aux_le_lem_8327, ite_eq_right (by linarith [k.coe_nonneg]), ite_eq_right (not_le.2 hc)]

theorem aux_lem_5707 {r : ℝ} (h : y.AuxNs381 r) : (aux_sym_5108 a k y).AuxNs381 (r + k) where
  low c hc := by rw [aux_le_lem_1785]; split_ifs <;> exact h.low _ (by linarith [k.coe_nonneg])
  high c hc := by rw [aux_le_lem_1785]; split_ifs <;> exact h.high _ (by linarith [k.coe_nonneg])

theorem aux_lem_6042 {r c s : ℝ} (h : y.AuxNs381 r) (hc : |c| ≤ s) :
    (y.aux_sym_366 c).AuxNs381 (r + s) := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hc
  exact ⟨fun b hb => by rw [aux_sym_3903]; exact h.low _ (by linarith),
    fun b hb => by rw [aux_sym_3903]; exact h.high _ (by linarith)⟩

theorem dist_le_lem_243 (u v : aux_sym_6440 L) : dist (aux_sym_5108 a k u) (aux_sym_5108 a k v) ≤ dist u v := by
  simpa [aux_sym_5108] using (aux_sym_6440.of_nnreal_lem_489 (of_nnreal_lem_246 a k) (of_nnreal_lem_459 a k)).dist_le_mul u v

theorem dist_le_lem_72 {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) :
    dist (mid a k y) (k • aux_sym_294 (y.step j)) ^ 2 ≤
      k ^ 2 * (val (y.step a) - val (y.step (a + k))) := by
  have hk := k.coe_nonneg
  let ψ : ℝ → ℝ := fun t => if j ≤ t then k else 0
  have hψ : ∀ t, 0 ≤ ψ t ∧ ψ t ≤ k := fun t => by simp only [ψ]; split_ifs <;> simp [hk]
  have aux_sym_5807 : AuxNs1460 ψ := by
    refine ⟨fun s t h => by simp only [ψ]; split_ifs <;> linarith, k, fun t => ?_⟩
    rw [abs_of_nonneg (hψ t).1]
    nlinarith [hψ t, mul_nonneg hk (abs_nonneg t)]
  have e : k • aux_sym_294 (y.step j) = comp ψ aux_sym_5807 y := by
    ext c
    rw [aux_le_lem_7768]
    split_ifs with hc hc'
    · exact (AuxNs6457.aux_eq_lem_6517 _ _ fun b => hc.trans (hψ b).1).symm
    · refine (AuxNs6457.aux_eq_lem_2375 _ _ fun b => ?_).symm
      simp only [ψ]
      split_ifs <;> constructor <;> intro <;> linarith
    · exact (AuxNs6457.aux_eq_lem_3108 _ _ fun b => (hψ b).2.trans_lt (not_le.1 hc')).symm
  rw [e, mid, aux_sym_6440.integral_dist_eq_lem_7, ← aux_sym_1256.AuxNs5076.aux_eq_lem_1606 y (by linarith)]
  calc ∫ t, (nnrealDef_154 a k t - ψ t) ^ 2 ∂y.aux_decl_3
      ≤ ∫ t, (Set.Ico a (a + k)).indicator (fun _ => (k : ℝ) ^ 2) t ∂y.aux_decl_3 := by
        refine integral_mono_of_nonneg (ae_of_all _ fun t => sq_nonneg _)
          ((integrable_const _).indicator measurableSet_Ico) (ae_of_all _ fun t => ?_)
        simp only [nnrealDef_154, ψ, Set.indicator_apply, Set.mem_Ico, max_def, min_def]
        by_cases hI : a ≤ t ∧ t < a + k
        · rw [ite_eq_left hI]; split_ifs <;> nlinarith
        · rw [ite_eq_right hI]; rcases not_and_or.1 hI with hI | hI <;> split_ifs <;> nlinarith
    _ = _ := by rw [integral_indicator_const _ measurableSet_Ico, smul_eq_mul, mul_comm]

def AuxNs3664 (y u : aux_sym_6440 L) : Prop := ∀ c, u.step c = ⊤ ∨ u.step c = ⊥ ∨ ∃ b, y.step b = u.step c

theorem aux_lem_16881 : AuxNs3664 y (mid a k y) := fun c => by
  rw [aux_le_lem_8327]
  split_ifs <;> simp

theorem aux_lem_9453 : AuxNs3664 y (aux_sym_5108 a k y) := fun c => by
  rw [aux_le_lem_1785]
  split_ifs <;> exact Or.inr (Or.inr ⟨_, rfl⟩)

theorem AuxNs3664.aux_sym_366 (h : AuxNs3664 y u) (c : ℝ) : AuxNs3664 y (u.aux_sym_366 c) := fun d => by
  rw [aux_sym_3903]
  exact h _

theorem AuxNs3664.aux_lem_32116 (h : AuxNs3664 y u) (h' : AuxNs3664 y v) : auxDef_7304 u v := fun s t => by
  rcases h s with hs | hs | ⟨b, hb⟩
  · exact Or.inr (hs ▸ le_top)
  · exact Or.inl (hs ▸ bot_le)
  rcases h' t with ht | ht | ⟨b', hb'⟩
  · exact Or.inl (ht ▸ le_top)
  · exact Or.inr (ht ▸ bot_le)
  rw [← hb, ← hb']
  exact (le_total b' b).imp (fun hh => y.anti hh) (fun hh => y.anti hh)

theorem dist_le_of_nnreal_lem_63 {r : ℝ≥0} (h : v.AuxNs381 r) (u : aux_sym_6440 L) : dist u (u.aux_decl_133 r) ≤ 2 * dist u v :=
  dist_le_of_nnreal_lem_60 h

end aux_sym_4249.AuxNs1028.AuxNs6111
