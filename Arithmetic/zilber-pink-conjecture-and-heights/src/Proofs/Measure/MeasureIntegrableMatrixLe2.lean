module
public import Proofs.Measure.MeasureMatrixSubmoduleLe5
public import Proofs.Convex.ConvexMeasurableMeasureEq3
import Proofs.Measure.MeasurableMeasureIntegrableLe61

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs2672
open aux_sym_10020 AuxNs1060 aux_sym_3844
universe u

section AuxNs1675
variable {L : Type*} [aux_sym_7861 L] {Z y : aux_sym_6440 L} {ξ : ℝ}

theorem aux_le_lem_5083 (hy : y.AuxNs381 ξ) (b : ℝ) : Z.step (b + ξ) ≤ (Z ⊞₂ y).step b := by
  have h := aux_sym_6440.aux_le_lem_6193 Z y (b + ξ) (-ξ)
  rwa [hy.low _ le_rfl, inf_top_eq, add_neg_cancel_right] at h

theorem aux_le_lem_5922 (hy : y.AuxNs381 ξ) (b : ℝ) : (Z ⊞₂ y).step b ≤ Z.step (b - ξ) := by
  rw [Z.left (b - ξ), aux_sym_6440.aux_lem_27740]
  refine le_iInf₂ fun c hc => iInf₂_le_of_le (c + ξ) (mem_Iio.2 (by linarith [mem_Iio.1 hc])) (iSup_le fun a => ?_)
  rcases le_or_gt c a with h | h
  · exact inf_le_left.trans (Z.anti h)
  · rw [hy.high _ (by linarith), inf_bot_eq]
    exact bot_le

private theorem le_of_nnreal_lem_188 {ϱ : ℝ≥0} (h_step_2350 : ϱ ≠ 0) (hy : y.AuxNs381 ξ) (b : ℝ) :
    Z.step ((b + ξ) / ϱ) ≤ (ϱ • Z ⊞₂ y).step b :=
  aux_sym_6440.aux_sym_10291 h_step_2350 Z _ ▸ aux_le_lem_5083 hy b

private theorem le_of_nnreal_lem_65 {ϱ : ℝ≥0} (h_step_2350 : ϱ ≠ 0) (hy : y.AuxNs381 ξ) (b : ℝ) :
    (ϱ • Z ⊞₂ y).step b ≤ Z.step ((b - ξ) / ϱ) :=
  aux_sym_6440.aux_sym_10291 h_step_2350 Z _ ▸ aux_le_lem_5922 hy b

def aux_sym_10485 (z : aux_sym_6440 L) (g r : ℝ) : ℝ := val (z.step (g - r)) - val (z.step (g + r))

theorem aux_le_lem_5465 (z : aux_sym_6440 L) (g : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ aux_sym_10485 z g r :=
  sub_nonneg.2 (aux_sym_6440.aux_sym_5520 (z.anti (by linarith)))

theorem tendsto_nhds_lem_215 {z : aux_sym_6440 L} {g : ℝ} (aux_sym_2268 : z.aux_decl_3 {g} = 0) : Tendsto (aux_sym_10485 z g) (𝓝 0) (𝓝 0) := by
  have c := (aux_sym_6440.continuous_lem_199 z aux_sym_2268).tendsto
  have h := (c.comp ((continuous_sub_left g).tendsto' 0 g (sub_zero g))).sub
    (c.comp ((by fun_prop : Continuous (g + ·)).tendsto' 0 g (add_zero g)))
  rwa [sub_self] at h
end AuxNs1675

variable {K : Type} [Field K] {M : aux_sym_3844.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ} (C : M.AuxNs3039) {z : M.F} {g : Fin (C.n + 1) → ℝ}
  (hg : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step (g j)) {y : κ → M.F} {ξ : ℝ} (hy : ∀ i, (y i).AuxNs381 ξ)
  {ϱ : ℝ≥0} (h_step_2350 : ϱ ≠ 0)
include hg hy h_step_2350

omit [Fintype κ] in
theorem aux_le_lem_8878 {b : ℝ} (j : Fin (C.n + 1)) (aux_sym_3399 : b ∉ Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)) :
    (∀ i, C.c j ≤ (ϱ • z ⊞₂ y i).step b) ∨ ∀ i, (ϱ • z ⊞₂ y i).step b ≤ C.c j := by
  have pos : (0 : ℝ) < ϱ := by positivity
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at aux_sym_3399
  rcases hg j with h | h | h <;> rw [h]
  · exact .inr fun _ => le_top
  · exact .inl fun _ => bot_le
  · refine aux_sym_3399.imp (fun l i => (z.anti ?_).trans (le_of_nnreal_lem_188 h_step_2350 (hy i) b)) fun l i => (le_of_nnreal_lem_65 h_step_2350 (hy i) b).trans (z.anti ?_)
    · exact (div_le_iff₀ pos).2 (by linarith)
    · exact (le_div_iff₀ pos).2 (by linarith)

theorem card_indicator_le_lem (aux_sym_6589 : matrixDef_298 v) (hξ : 0 ≤ ξ) (b : ℝ) :
    aux_sym_6360 (matrixISupDef_2 v fun i => (ϱ • z ⊞₂ y i).step b) - aux_sym_6360 (matrixISupDef_2 v fun i => C.auxDef_13070 Unit ((ϱ • z ⊞₂ y i).step b)) ≤
      ∑ j, (Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator (fun _ => Fintype.card κ * aux_sym_10485 z (g j) (2 * ξ / ϱ)) b := by
  have pos : (0 : ℝ) < ϱ := by positivity
  have term (j) : 0 ≤ (Fintype.card κ : ℝ) * aux_sym_10485 z (g j) (2 * ξ / ϱ) :=
    mul_nonneg (Nat.cast_nonneg _) (aux_le_lem_5465 z _ (by positivity))
  by_cases aux_sym_3679 : ∃ j, b ∈ Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)
  · obtain ⟨j, hj⟩ := aux_sym_3679
    have cmp (k) : C.c k ≤ z.step ((b + ξ) / ϱ) ∨ z.step ((b + ξ) / ϱ) ≤ C.c k := by
      rcases hg k with h | h | h <;> rw [h]
      exacts [.inr le_top, .inl bot_le, (le_total _ (g k)).imp (z.anti ·) (z.anti ·)]
    refine (card_le_lem_154 aux_sym_6589 C (fun i => le_of_nnreal_lem_188 h_step_2350 (hy i) b) (fun i => le_of_nnreal_lem_65 h_step_2350 (hy i) b) cmp).trans ?_
    refine le_trans ?_ (Finset.single_le_sum (fun k _ => indicator_nonneg (fun _ _ => term k) b) (Finset.mem_univ j))
    rw [indicator_of_mem hj]
    gcongr
    refine sub_le_sub (aux_sym_6440.aux_sym_5520 (z.anti ?_)) (aux_sym_6440.aux_sym_5520 (z.anti ?_))
    · rw [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
      linarith [hj.1]
    · rw [div_le_iff₀ pos, add_mul, div_mul_cancel₀ _ pos.ne']
      linarith [hj.2]
  · push Not at aux_sym_3679
    rw [aux_eq_lem_9182 aux_sym_6589 C fun k => aux_le_lem_8878 C hg hy h_step_2350 k (aux_sym_3679 k), sub_self]
    exact Finset.sum_nonneg fun k _ => indicator_nonneg (fun _ _ => term k) b

theorem card_sum_le_lem_59 (hm : M.aux_sym_127 = 1) (aux_sym_6589 : matrixDef_298 v) (hξ : 0 ≤ ξ) :
    aux_sym_1282 v (fun i => ϱ • z ⊞₂ y i) 0 - aux_sym_1282 v (fun i => C.aux_decl_612 (ϱ • z ⊞₂ y i)) 0 ≤
      ∑ j, 2 * ξ * (Fintype.card κ * aux_sym_10485 z (g j) (2 * ξ / ϱ)) := by
  have hm' : C.aux_sym_8744.aux_sym_127 = 1 := by
    rw [← hm]
    show aux_sym_6360 (⊤ : C.aux_sym_8744.Sub Unit) = aux_sym_6360 (⊤ : M.Sub Unit)
    rw [← (C.aux_iff_lem_1051 Unit).choose_spec.2.1]
    exact (C.aux_iff_lem_1051 Unit).choose_spec.1 ⊤
  have I₁ := integrable_lem_32 hm aux_sym_6589 (fun i => ϱ • z ⊞₂ y i) 0
  have I₂ := integrable_lem_32 hm' aux_sym_6589 (fun i => C.aux_decl_612 (ϱ • z ⊞₂ y i)) 0
  have I₃ (j) : Integrable ((Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator
      fun _ => (Fintype.card κ : ℝ) * aux_sym_10485 z (g j) (2 * ξ / ϱ)) :=
    (integrableOn_const measure_Ioo_lt_top.ne).integrable_indicator measurableSet_Ioo
  rw [aux_sym_1282, aux_sym_1282, ← integral_sub I₁ I₂]
  refine (integral_mono (I₁.sub I₂) (integrable_finsetSum .univ fun j _ => I₃ j) fun b => ?_).trans_eq ?_
  · have := card_indicator_le_lem C hg hy h_step_2350 aux_sym_6589 hξ b
    simp only [matrixCardDef_6, Pi.sub_apply, Pi.zero_apply, sub_zero, sub_sub_sub_cancel_right]
    exact this
  rw [integral_finsetSum _ fun j _ => I₃ j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
  ring

omit hg hy h_step_2350 [Fintype ρ] [DecidableEq ρ] in
theorem tendsto_nhds_lem_51 (aux_sym_2268 : ∀ a, z.aux_decl_3 {a} = 0) :
    Tendsto (fun ϱ : ℝ≥0 => ∑ j, 2 * ξ * (Fintype.card κ * aux_sym_10485 z (g j) (2 * ξ / ϱ))) atTop (𝓝 0) := by
  have r : Tendsto (fun ϱ : ℝ≥0 => 2 * ξ / (ϱ : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id)
  simpa using tendsto_finsetSum _ fun j _ => (((tendsto_nhds_lem_215 (aux_sym_2268 (g j))).comp r).const_mul _).const_mul _

end aux_sym_4249.AuxNs2672
