module

public import Proofs.Measure.MeasureMatrixTendstoMem2
import Proofs.Measure.MeasurableMeasureIntegrable36
import Proofs.Measure.MeasureIntegrableIntegralLt
import Proofs.Measure.MeasureMatrixFilterMem
import Proofs.Topology.TendstoNhdsFilterEq
import Proofs.Matrix.MatrixSubmoduleTendstoLe

@[expose] public section

open MeasureTheory Filter Topology
open scoped BigOperators
noncomputable section
namespace aux_sym_4249
open AuxNs3845 aux_sym_223

theorem AuxNs3845.integrable_lem_8 (d β : ℝ) :
    Integrable fun b => auxDef_3573 d (b - β) - if b < 0 then (1 : ℝ) else 0 := by
  have box : Integrable ((Set.Icc (-|β|) |β|).indicator fun _ => (1 : ℝ)) :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have steps : Integrable fun b => (if b - β < 0 then (1 : ℝ) else 0) - if b < 0 then (1 : ℝ) else 0 := by
    refine box.mono' (Measurable.sub
      (Antitone.measurable fun _ _ h => aux_lt_lem_61 zero_le_one (sub_le_sub_right h β))
      (aux_lt_lem_61 zero_le_one).measurable).aestronglyMeasurable (.of_forall fun b => ?_)
    have h₁ := le_abs_self β
    have h₂ := neg_abs_le β
    by_cases hb : b ∈ Set.Icc (-|β|) |β|
    · rw [Set.indicator_of_mem hb]
      split_ifs <;> simp
    · rw [Set.indicator_of_notMem hb]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hb
      split_ifs <;> simp <;> rcases hb with hb | hb <;> linarith
  simpa only [Pi.add_def, sub_add_sub_cancel] using ((integrable_lt_lem_2 d).comp_sub_right β).add steps

variable {N : Type} [AuxClass N] [DecidableEq N] {Q : aux_sym_1917 N → Prop} {f : auxDef_6965 N}

namespace AuxNs5217
variable (R : AuxNs5217 Q f) (hQ : AuxNs3830 Q) (hf : AuxNs263 Q f) (hp : finsetDef_222 Q f)
  {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : aux_sym_10109 N ρ κ} (hs : s.AuxNs91 Q)
include hQ hf hp hs

theorem aux_mem_lem_1208 (b : ℝ) : R.aux_sym_8456 s b ∈ R.T.C ρ := mem_of_matrix_lem_32 _ fun i => (R.aux_lem_23654 hQ hf hp (hs.1 i) _).1.1

theorem aux_le_lem_2694 (b : ℝ) : R.aux_sym_8456 s b ≤ R.T.o.pow ρ := aux_le_lem_1533 fun i => (R.aux_lem_23654 hQ hf hp (hs.1 i) _).1

theorem aux_lem_28133 : Antitone (R.aux_sym_8456 s) := fun _ _ h =>
  AuxNs1079.aux_le_lem_24 _ fun i => R.aux_lem_6630 hQ hf hp (hs.1 i) (sub_le_sub_right h _)

theorem aux_eq_lem_10876 {ξ : ℝ} (hξ : 0 < ξ) (b : ℝ) : R.aux_sym_8456 (s.aux_sym_226 ξ) b = R.aux_sym_8456 s (b / ξ) := by
  refine congrArg (AuxStruct26.Sub.aux_decl_369 s.v) (funext fun i => ?_)
  rw [← R.aux_eq_lem_13805 hQ hf hp (hs.1 i) hξ, mul_sub, mul_div_cancel₀ _ hξ.ne']
  rfl

theorem integrable_card_lt_lem_4 {g : ℝ → ℝ} (anti : Antitone g) {φ : ℝ} (hφ : 0 < φ)
    (low : ∀ b, R.T.aux_sym_3447 (R.aux_sym_8456 s b) φ / φ ≤ g b) (high : ∀ b, g b ≤ R.T.aux_sym_332 (R.T.aux_decl_279 (R.aux_sym_8456 s b))) :
    Integrable fun b => g b - if b < 0 then (Fintype.card ρ : ℝ) else 0 := by
  choose c hc using hs.2
  have pure := fun i b => (R.aux_lem_23654 hQ hf hp (hs.1 i) b).1
  have rk := fun i b => (R.aux_lem_23654 hQ hf hp (hs.1 i) b).2
  refine integrable_of_le_of_le
    (anti.measurable.sub (aux_lt_lem_61 (Nat.cast_nonneg _)).measurable).aestronglyMeasurable
    (.of_forall fun b => ?_) (.of_forall fun b => ?_)
    (integrable_finsetSum Finset.univ fun j _ => integrable_lem_8 (s.x (c j)).norm (s.β (c j)))
    (integrable_finsetSum Finset.univ fun i _ => (integrable_lem_8 (s.x i).norm (s.β i)).abs)
  · have h := (sum_le_lem_407 (fun i => pure i (b - s.β i)) hc hφ).trans (low b)
    simp only [rk] at h
    simp only [Finset.sum_sub_distrib]
    refine sub_le_sub h (le_of_eq ?_)
    split_ifs <;> simp
  · by_cases hb : b < 0
    · simp only [hb, ite_true]
      exact (sub_nonpos.2 ((high b).trans (aux_sym_5565 (tendsto_nhds_le_lem_5 (R.aux_mem_lem_1208 hQ hf hp hs b)
        (R.aux_le_lem_2694 hQ hf hp hs b)).1.2.1))).trans (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    · simp only [hb, ite_false, sub_zero]
      exact (high b).trans ((sum_le_lem_268 fun i => pure i (b - s.β i)).trans
        (Finset.sum_le_sum fun i _ => (rk i _).le.trans (le_abs_self _)))

theorem aux_lem_23663 : Antitone fun b => R.T.aux_decl_279 (R.aux_sym_8456 s b) := fun x y h =>
  aux_lem_3310 (R.aux_mem_lem_1208 hQ hf hp hs y) (R.aux_mem_lem_1208 hQ hf hp hs x) (R.aux_le_lem_2694 hQ hf hp hs x)
    (R.aux_lem_28133 hQ hf hp hs h)

theorem integrable_card_lt_lem_2 :
    Integrable fun b => R.T.aux_sym_332 (R.T.aux_decl_279 (R.aux_sym_8456 s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0 :=
  R.integrable_card_lt_lem_4 hQ hf hp hs
    (fun x _ h => AuxNs227.aux_le_lem_3613 (tendsto_nhds_le_lem_5 (R.aux_mem_lem_1208 hQ hf hp hs x) (R.aux_le_lem_2694 hQ hf hp hs x)).1.2.1
      (R.aux_lem_23663 hQ hf hp hs h) zero_le_one) one_pos
    (fun b => aux_le_lem_9050 (R.aux_mem_lem_1208 hQ hf hp hs b) (R.aux_le_lem_2694 hQ hf hp hs b) one_pos) fun _ => le_rfl

theorem integrable_card_lt_lem_3 {φ : ℝ} (hφ : 0 < φ) :
    Integrable fun b => R.T.aux_sym_3447 (R.aux_sym_8456 s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0 :=
  R.integrable_card_lt_lem_4 hQ hf hp hs
    (fun x _ h => div_le_div_of_nonneg_right
      (AuxNs227.aux_le_lem_3613 (R.aux_le_lem_2694 hQ hf hp hs x) (R.aux_lem_28133 hQ hf hp hs h) hφ.le) hφ.le) hφ
    (fun _ => le_rfl) fun b => aux_le_lem_9050 (R.aux_mem_lem_1208 hQ hf hp hs b) (R.aux_le_lem_2694 hQ hf hp hs b) hφ

omit hQ hf hp in
private theorem aux_mem_lem_1827 : AuxStruct26.Sub.aux_decl_369 s.v (fun i => R.T.aux_sym_9569 (-s.β i) (R.U (s.x i))) ∈ R.T.L ρ :=
  R.T.toAuxStruct262.aux_lem_4523 (of_matrix_lem_78 hs.2) fun i => aux_mem_lem_1060 _ (R.aux_mem_lem_628 (hs.1 i))

theorem integral_card_le_lem_2 {φ : ℝ} (hφ : 0 < φ) :
    (∫ b, (R.T.aux_sym_3447 (R.aux_sym_8456 s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0)) - Fintype.card ρ * φ ≤ f s := by
  rw [← R.value s hs]
  refine integral_card_le_of_integrable_lem (R.aux_mem_lem_1827 hs) (R.aux_mem_lem_1208 hQ hf hp hs) (R.aux_le_lem_2694 hQ hf hp hs)
    (R.aux_lem_28133 hQ hf hp hs) (fun b => ?_) hφ (R.integrable_card_lt_lem_3 hQ hf hp hs hφ)
  have mem := fun i b => (R.aux_lem_23654 hQ hf hp (hs.1 i) b).1.1
  rw [aux_sym_8456, eq_of_matrix_lem_873 _ _ fun i => mem i _]
  refine AuxNs1079.aux_le_lem_24 _ fun i => ?_
  rw [show -b = -s.β i + -(b - s.β i) by ring, aux_lem_19528 _ _ (mem i _)]
  exact (aux_sym_4375 _ (R.T.aux_sym_7336 _ _ (mem i _)) (R.mem _ (hs.1 i))).2 ((R.aux_lem_27219 hQ hf hp (hs.1 i)).2.1 _ ⟨_, rfl⟩)

theorem integral_card_le_lem :
    f s ≤ ∫ b, (R.T.aux_sym_332 (R.T.aux_decl_279 (R.aux_sym_8456 s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  have sat := fun b => tendsto_nhds_le_lem_5 (R.aux_mem_lem_1208 hQ hf hp hs b) (R.aux_le_lem_2694 hQ hf hp hs b)
  have mem := fun i b => (R.aux_lem_23654 hQ hf hp (hs.1 i) b).1.1
  obtain ⟨n, hn, sup, aux_sym_10069⟩ := integral_card_lt_of_integrable_lem (fun b => (sat b).1) (R.aux_lem_23663 hQ hf hp hs)
    (R.integrable_card_lt_lem_2 hQ hf hp hs)
  rw [← R.value s hs, ← aux_sym_10069]
  refine AuxNs227.aux_sym_8681 hn (R.aux_mem_lem_1827 hs) (Finset.sup_le fun i _ => ?_)
  have hU := R.mem _ (hs.1 i)
  have hn' := R.T.aux_sym_7336 (s.β i) n sup.1
  have le : (R.U (s.x i)).aux_sym_139 (fun j => s.v j i) ≤ R.T.aux_sym_9569 (s.β i) n := by
    refine aux_le_lem_2843 (mem i) (R.aux_lem_27219 hQ hf hp (hs.1 i)) _ hn' fun b => ?_
    have col : (R.aux_sym_7026 (s.x i) b).aux_sym_139 (fun j => s.v j i) ≤ R.T.aux_decl_279 (R.aux_sym_8456 s (b + s.β i)) := by
      refine le_trans ?_ (sat _).2.1
      simpa only [add_sub_cancel_right, aux_sym_8456] using
        AuxNs1079.le_of_matrix_lem_119 s.v (fun i' => R.aux_sym_7026 (s.x i') (b + s.β i - s.β i')) i
    refine ((aux_sym_4375 _ (R.T.matrix_fld_28 _ _ (mem i b)) (sat _).1.1).2 col).trans ?_
    rw [show -b = s.β i + -(b + s.β i) by ring, aux_lem_19528 _ _ (sat _).1.1]
    exact (aux_sym_4375 _ (R.T.aux_sym_7336 _ _ (sat _).1.1) sup.1).2 (sup.2.1 _ ⟨_, rfl⟩)
  have aux_sym_4232 := (aux_sym_4375 (-s.β i) (R.T.matrix_fld_28 _ _ hU) hn').2 le
  rw [← aux_lem_19528 _ _ sup.1, neg_add_cancel, aux_eq_lem_845 sup.1] at aux_sym_4232
  exact (aux_eq_lem_12808 _ _ hU).ge.trans aux_sym_4232
end AuxNs5217

end aux_sym_4249
