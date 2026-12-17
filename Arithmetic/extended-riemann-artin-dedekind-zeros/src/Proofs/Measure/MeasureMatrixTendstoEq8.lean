module
public import Proofs.Convex.ConvexMeasurableMeasureEq3
import Proofs.Measure.MeasureIntegrableMatrixLe2
import Proofs.Measure.MeasureIntegralTendsto7

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

variable {K : Type} [Field K] {M : aux_sym_3844.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

private theorem aux_eq_lem_11272 (C : M.AuxNs3039) (S T : M.Sub Unit) (h : ∀ j, C.c j ≤ T ∨ T ≤ C.c j) :
    aux_sym_3844.aux_sym_6360 (C.auxDef_13070 Unit S ⊓ C.auxDef_13070 Unit T) = aux_sym_3844.aux_sym_6360 (S ⊓ T) := by
  refine Eq.trans ?_ (C.aux_sym_10573.aux_sym_6370 Unit (S ⊓ T))
  show _ = aux_sym_3844.aux_sym_6360 (C.auxDef_13070 Unit (S ⊓ T))
  rw [← inf_idem (C.auxDef_13070 Unit (S ⊓ T)), C.aux_lem_26924, C.aux_lem_26924]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases h j.succ with l | l
  · rw [inf_idem, aux_sym_3844.aux_eq_lem_16121 _ (by rwa [AuxStruct26.Sub.aux_eq_lem_16223])]
  have z : ∀ U ≤ T, aux_sym_3844.auxDef_14174 (C.aux_lem_13978 j) Unit U = ⊥ := fun U hU =>
    le_bot_iff.1 (((aux_sym_3844.aux_iff_lem_315 _).2 (inf_le_left.trans (le_sup_of_le_right
      (by rw [AuxStruct26.Sub.aux_eq_lem_16223]; exact hU.trans l)))).trans (aux_sym_3844.aux_eq_lem_7548 _ Unit).le)
  rw [z T le_rfl, z _ inf_le_right, inf_bot_eq, inf_bot_eq]
private theorem aux_eq_lem_8176 (C : M.AuxNs3039) (x y : M.F) (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    aux_sym_6129 (C.aux_decl_612 x) (C.aux_decl_612 y) = aux_sym_6129 x y := by
  rw [aux_sym_6440.aux_sym_4277, aux_sym_6440.aux_sym_4277, aux_sym_6440.eq_of_measure_lem_10 (C.aux_decl_612 x) (C.aux_decl_612 y) (μ := x.aux_decl_825 y) fun a b => by
    rw [aux_sym_6440.aux_eq_lem_1601]; exact (aux_eq_lem_11272 C _ _ (h · b)).symm]

section
variable [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.aux_sym_127 = 1) (aux_sym_6589 : matrixDef_298 v)
include hm aux_sym_6589
theorem card_le_lem_114 (z : M.F) (y : κ → M.F) (β : κ → ℝ) :
    aux_sym_1282 v (fun i => z ⊞₂ y i) β ≤ aux_sym_1282 v y β + Fintype.card ρ * z.aux_sym_181 := by
  rw [aux_eq_lem_1602 hm aux_sym_6589, aux_eq_lem_1602 hm aux_sym_6589, ← AuxNs2672.card_eq_lem_96, add_comm, ← aux_sym_6440.aux_eq_lem_2289]
  exact aux_sym_6440.aux_le_lem_1525 (AuxNs2672.aux_le_lem_3989 aux_sym_6589 z y β)
theorem aux_le_lem_7751 {M' : aux_sym_3844.{u} K} (d : aux_sym_3844.AuxStruct334 M M') (y : κ → M.F) (β : κ → ℝ) :
    aux_sym_1282 v (fun i => d.aux_sym_4638 (y i)) β ≤ aux_sym_1282 v y β := by
  refine integral_mono (integrable_lem_32 (d.aux_sym_127.trans hm) aux_sym_6589 _ β) (integrable_lem_32 hm aux_sym_6589 y β) fun b => ?_
  simp only [matrixCardDef_6, aux_sym_3844.AuxStruct334.aux_sym_1662]
  exact sub_le_sub_right (AuxNs2672.aux_le_lem_6535 d _) _
private theorem le_of_nnreal_lem_158 {z : M.F} (hz : z.aux_sym_181 = 0) (y : κ → M.F) (β : κ → ℝ) (ϱ : ℝ≥0) :
    aux_sym_1282 v (fun i => ϱ • z ⊞₂ y i) β ≤ aux_sym_1282 v y β := by
  simpa only [aux_sym_6440.aux_sym_1080, hz, mul_zero, add_zero] using card_le_lem_114 hm aux_sym_6589 (ϱ • z) y β
theorem nnreal_lem_50 {z : M.F} (hz : z.aux_sym_181 = 0) (y : κ → M.F) (β : κ → ℝ) :
    Antitone fun ϱ : ℝ≥0 => aux_sym_1282 v (fun i => ϱ • z ⊞₂ y i) β := fun ϱ h_step_25787 h => by
  have e : ∀ i, h_step_25787 • z ⊞₂ y i = (h_step_25787 - ϱ) • z ⊞₂ (ϱ • z ⊞₂ y i) := fun i => by
    rw [aux_sym_7494 _ (ϱ • z ⊞₂ y i), aux_sym_7494 (ϱ • z), aux_sym_6440.eq_of_nnreal_lem_367, add_tsub_cancel_of_le h, aux_sym_7494]
  simpa only [← e] using le_of_nnreal_lem_158 hm aux_sym_6589 hz (fun i => ϱ • z ⊞₂ y i) β (h_step_25787 - ϱ)
theorem eventually_filter_le_lem_93 {z : M.F} (hz : z.aux_sym_181 = 0) (aux_sym_2268 : ∀ a, z.aux_decl_3 {a} = 0) (C : M.AuxNs3039)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) (y : κ → M.F) (β : κ → ℝ) :
    ∀ ε > 0, ∀ᶠ ϱ : ℝ≥0 in atTop,
      aux_sym_1282 v (fun i => ϱ • z ⊞₂ y i) β ≤ aux_sym_1282 v (fun i => C.aux_decl_612 (y i)) β + ε := by
  have hm' : C.aux_sym_8744.aux_sym_127 = 1 := C.aux_sym_10573.aux_sym_127.trans hm
  suffices h : ∀ (w : κ → M.F), ∀ ε > 0, ∀ᶠ ϱ : ℝ≥0 in atTop,
      aux_sym_1282 v (fun i => ϱ • z ⊞₂ w i) 0 ≤ aux_sym_1282 v (fun i => C.aux_decl_612 (w i)) 0 + ε by
    intro ε hε
    filter_upwards [h (fun i => (y i).aux_sym_366 (β i)) ε hε] with ϱ h_step_2350
    rw [aux_eq_lem_12683 hm aux_sym_6589, aux_eq_lem_12683 hm' aux_sym_6589]
    simp only [aux_sym_7494 (ϱ • z), ← aux_sym_6440.aux_eq_lem_14433] at h_step_2350 ⊢
    exact h_step_2350
  intro w ε hε
  have : ∀ j, ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step a := fun j => by
    simpa only [exists_or, exists_const] using hC j
  choose g hg using this
  have hd : Tendsto (fun A : ℝ≥0 => ∑ i, dist ((w i).aux_decl_133 A) (w i)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => (aux_sym_6440.tendsto_nhds_lem_256 (w i)).dist (tendsto_const_nhds (x := w i))
  obtain ⟨A, hA⟩ := ((tendsto_order.1 hd).2 (ε / 3) (by positivity)).exists
  filter_upwards [eventually_ne_atTop 0,
    (tendsto_order.1 (AuxNs2672.tendsto_nhds_lem_51 C (g := g) (ξ := A) (κ := κ) aux_sym_2268)).2 (ε / 3) (by positivity)]
    with ϱ h_step_2350 hl
  have cmp : ∀ j a, C.c j ≤ (ϱ • z).step a ∨ (ϱ • z).step a ≤ C.c j := fun j a => by
    rw [aux_sym_6440.aux_sym_10291 h_step_2350]
    rcases hg j with h | h | h <;> rw [h]
    exacts [.inr le_top, .inl bot_le, (le_total (g j) (a / ϱ)).symm.imp (z.anti ·) (z.anti ·)]
  have e : ∀ u, C.aux_decl_612 (ϱ • z ⊞₂ u) = ϱ • C.aux_decl_612 z ⊞₂ C.aux_decl_612 u := fun u => by
    rw [← C.aux_eq_lem_12887, C.aux_sym_10573.aux_eq_lem_15705 (by rw [aux_sym_876, C.aux_eq_lem_12887, C.aux_eq_lem_12887, aux_eq_lem_8176 C u _ cmp, aux_sym_876]),
      C.aux_sym_10573.eq_of_nnreal_lem_300]; rfl
  have aux_sym_7858 := le_of_nnreal_lem_158 hm' aux_sym_6589 (z := C.aux_decl_612 z) ((C.aux_sym_10573.aux_eq_lem_485 z).trans hz)
    (fun i => C.aux_decl_612 ((w i).aux_decl_133 A)) 0 ϱ
  simp only [← e] at aux_sym_7858
  have e1 := (dist_sum_le_lem_12 hm aux_sym_6589 (fun i => ϱ • z ⊞₂ w i) (fun i => ϱ • z ⊞₂ (w i).aux_decl_133 A) 0).trans
    (Finset.sum_le_sum fun i _ => (dist_lem_19 _ _ _ _).trans (by rw [dist_self, zero_add, dist_comm]))
  have e2 := (dist_sum_le_lem_12 hm' aux_sym_6589 (fun i => C.aux_decl_612 ((w i).aux_decl_133 A)) (fun i => C.aux_decl_612 (w i)) 0).trans
    (Finset.sum_le_sum fun i _ => (C.aux_sym_10573.aux_lem_6366.dist_le_mul _ _).trans (by rw [NNReal.coe_one, one_mul]))
  linarith [abs_le.1 e1, abs_le.1 e2, aux_sym_7858,
    AuxNs2672.card_sum_le_lem_59 C hg (fun i => aux_sym_6440.of_nnreal_lem_371 (w i) A) h_step_2350 hm aux_sym_6589 A.coe_nonneg]
end

end aux_sym_4249
