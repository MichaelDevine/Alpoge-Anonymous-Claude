module
public import Proofs.Measure.MeasureMatrixTendstoMem4
import Proofs.Measure.MeasurableMeasureIntegrable132
import Proofs.Measure.MeasureIntegrableIntegralLt5
import Proofs.Measure.MeasureMatrixSubmoduleMem
import Proofs.Topology.TendstoNhdsFilterEq8
import Proofs.Matrix.MatrixSubmoduleFilterLe

@[expose] public section

open MeasureTheory Filter Topology
open scoped BigOperators
noncomputable section
namespace aux_sym_4249
open AuxNs3845 aux_sym_223

theorem AuxNs3845.integrable_lem_8 (d β : ℝ) :
    Integrable fun b => auxDef_3573 d (b - β) - if b < 0 then (1 : ℝ) else 0 := by
  have hI : ∀ a c : ℝ, Integrable ((Set.Ico a c).indicator fun _ => (1 : ℝ)) := fun a c =>
    (((continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).integrableOn_Icc (μ := volume) (a := a) (b := c)).mono_set
      Set.Ico_subset_Icc_self).integrable_indicator measurableSet_Ico
  refine (((integrable_lt_lem_2 d).comp_sub_right β).add ((hI 0 β).sub (hI β 0))).congr
    (Eventually.of_forall fun b => ?_)
  rcases lt_or_ge b 0 with h0 | h0 <;> rcases lt_or_ge b β with hb | hb <;>
    simp [sub_neg, h0, hb, not_le_of_gt, not_lt_of_ge]
  all_goals ring

variable {N : Type} [AuxClass N] [DecidableEq N] {Q : aux_sym_1917 N → Prop} {f : auxDef_6965 N}

namespace AuxNs5217
variable (R : AuxNs5217 Q f) (hQ : AuxNs3830 Q) (hf : AuxNs263 Q f) (hp : finsetDef_222 Q f)
  {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : aux_sym_10109 N ρ κ} (hs : s.AuxNs91 Q)
include hQ hf hp hs

theorem aux_mem_lem_1208 (b : ℝ) : R.aux_sym_8456 s b ∈ R.T.C ρ :=
  mem_of_matrix_lem_32 s.v fun i => (R.aux_lem_23654 hQ hf hp (hs.1 i) _).1.1

theorem aux_le_lem_2694 (b : ℝ) : R.aux_sym_8456 s b ≤ R.T.o.pow ρ :=
  aux_le_lem_1533 fun i => (R.aux_lem_23654 hQ hf hp (hs.1 i) _).1

theorem aux_lem_28133 : Antitone (R.aux_sym_8456 s) := fun _ _ h =>
  AuxNs1079.aux_le_lem_24 s.v fun i => R.aux_lem_6630 hQ hf hp (hs.1 i) (sub_le_sub_right h _)

theorem aux_eq_lem_10876 {ξ : ℝ} (hξ : 0 < ξ) (b : ℝ) : R.aux_sym_8456 (s.aux_sym_226 ξ) b = R.aux_sym_8456 s (b / ξ) := by
  refine congrArg (AuxStruct26.Sub.aux_decl_369 s.v) (funext fun i => ?_)
  rw [← R.aux_eq_lem_13805 hQ hf hp (hs.1 i) hξ, mul_sub, mul_div_cancel₀ _ hξ.ne']; rfl

theorem integrable_card_lt_lem_4 {g : ℝ → ℝ} (anti : Antitone g) {φ : ℝ} (hφ : 0 < φ)
    (low : ∀ b, R.T.aux_sym_3447 (R.aux_sym_8456 s b) φ / φ ≤ g b) (high : ∀ b, g b ≤ R.T.aux_sym_332 (R.T.aux_decl_279 (R.aux_sym_8456 s b))) :
    Integrable fun b => g b - if b < 0 then (Fintype.card ρ : ℝ) else 0 := by
  choose c hc using hs.2
  set st : ℝ → ℝ := fun b => if b < 0 then 1 else 0
  set t : κ → ℝ → ℝ := fun i b => auxDef_3573 (s.x i).norm (b - s.β i)
  have h_step_42241 : ∀ i b, R.T.aux_sym_332 (R.aux_sym_7026 (s.x i) (b - s.β i)) = t i b := fun i b =>
    (R.aux_lem_23654 hQ hf hp (hs.1 i) _).2
  have pure : ∀ b i, R.T.AuxNs94 (R.aux_sym_7026 (s.x i) (b - s.β i)) := fun b i => (R.aux_lem_23654 hQ hf hp (hs.1 i) _).1
  have lo : ∀ b, ∑ j, t (c j) b ≤ g b := fun b => by
    simpa only [h_step_42241] using (sum_le_lem_407 (pure b) hc hφ).trans (low b)
  have hi : ∀ b, g b ≤ ∑ i, t i b := fun b => by
    simpa only [h_step_42241] using (high b).trans (sum_le_lem_268 (pure b))
  have card : ∀ b, g b ≤ Fintype.card ρ := fun b => (high b).trans <| by
    simpa only [AuxNs1079.card_eq_lem_189] using AuxNs1079.aux_le_lem_9402 (R.aux_mem_lem_1208 hQ hf hp hs b) aux_mem_lem_2553 le_rfl
      (R.aux_le_lem_2694 hQ hf hp hs b)
  have bound : Integrable fun b => ∑ j, |t (c j) b - st b| + ∑ i, |t i b - st b| :=
    (integrable_finsetSum _ fun j _ => (integrable_lem_8 _ _).abs).add
      (integrable_finsetSum _ fun i _ => (integrable_lem_8 _ _).abs)
  refine bound.mono' ((anti.measurable.sub (aux_lt_lem_61 (Nat.cast_nonneg _)).measurable).aestronglyMeasurable)
    (Eventually.of_forall fun b => ?_)
  have h₁ := Finset.abs_sum_le_sum_abs (fun j => t (c j) b - st b) Finset.univ
  have h₂ := Finset.abs_sum_le_sum_abs (fun i => t i b - st b) Finset.univ
  have h₃ : 0 ≤ ∑ i, |t i b - st b| := Finset.sum_nonneg fun i _ => abs_nonneg _
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h₁ h₂
  rw [Real.norm_eq_abs, abs_le]
  by_cases hb : b < 0 <;> simp only [st, hb, ↓reduceIte, mul_one, mul_zero, sub_zero] at h₁ h₂ ⊢ <;>
    constructor <;> linarith [lo b, hi b, card b, abs_le.1 h₁, abs_le.1 h₂]

theorem aux_lem_23663 : Antitone fun b => R.T.aux_decl_279 (R.aux_sym_8456 s b) := fun _ _ h =>
  aux_lem_3310 (R.aux_mem_lem_1208 hQ hf hp hs _) (R.aux_mem_lem_1208 hQ hf hp hs _) (R.aux_le_lem_2694 hQ hf hp hs _) (R.aux_lem_28133 hQ hf hp hs h)

theorem integrable_card_lt_lem_2 :
    Integrable fun b => R.T.aux_sym_332 (R.T.aux_decl_279 (R.aux_sym_8456 s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0 :=
  R.integrable_card_lt_lem_4 hQ hf hp hs (fun _ _ h => AuxNs1079.aux_le_lem_9402 (R.aux_mem_lem_1208 hQ hf hp hs _)
    (R.aux_mem_lem_1208 hQ hf hp hs _) (R.aux_le_lem_2694 hQ hf hp hs _) (R.aux_lem_28133 hQ hf hp hs h)) one_pos
    (fun b => aux_le_lem_9050 (R.aux_mem_lem_1208 hQ hf hp hs b) (R.aux_le_lem_2694 hQ hf hp hs b) one_pos) fun _ => le_rfl

theorem integrable_card_lt_lem_3 {φ : ℝ} (hφ : 0 < φ) :
    Integrable fun b => R.T.aux_sym_3447 (R.aux_sym_8456 s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0 :=
  R.integrable_card_lt_lem_4 hQ hf hp hs (fun _ _ h => div_le_div_of_nonneg_right
    (AuxNs1079.aux_le_lem_3613 (R.aux_le_lem_2694 hQ hf hp hs _) (R.aux_lem_28133 hQ hf hp hs h) φ) hφ.le) hφ (fun _ => le_rfl)
    fun b => aux_le_lem_9050 (R.aux_mem_lem_1208 hQ hf hp hs b) (R.aux_le_lem_2694 hQ hf hp hs b) hφ

private theorem aux_le_lem_3968 (b : ℝ) :
    R.T.aux_sym_9569 (-b) (R.aux_sym_8456 s b) ≤ AuxStruct26.Sub.aux_decl_369 s.v fun i => R.T.aux_sym_9569 (-s.β i) (R.U (s.x i)) := by
  have mem : ∀ i, R.aux_sym_7026 (s.x i) (b - s.β i) ∈ R.T.C Unit := fun i => (R.aux_lem_23654 hQ hf hp (hs.1 i) _).1.1
  rw [AuxNs5217.aux_sym_8456, eq_of_matrix_lem_873 _ _ mem]
  refine AuxNs1079.aux_le_lem_24 s.v fun i => ?_
  rw [show -b = -s.β i + -(b - s.β i) by ring, aux_lem_19528 _ _ (mem i),
    aux_sym_4375 _ (R.T.aux_sym_7336 _ _ (mem i)) (R.mem _ (hs.1 i))]
  exact (R.aux_lem_27219 hQ hf hp (hs.1 i)).2.1 _ ⟨b - s.β i, rfl⟩

private theorem aux_mem_lem_1827 : AuxStruct26.Sub.aux_decl_369 s.v (fun i => R.T.aux_sym_9569 (-s.β i) (R.U (s.x i))) ∈ R.T.L ρ := by
  have hC := mem_of_matrix_lem_32 s.v fun i => R.T.aux_sym_7336 (-s.β i) _ (R.mem _ (hs.1 i))
  exact aux_mem_lem_2742 hC fun φ => integral_card_le_of_integrable_lem (aux_mem_lem_2583 φ hC) (R.aux_mem_lem_1208 hQ hf hp hs)
    (R.aux_le_lem_2694 hQ hf hp hs) (R.aux_lem_28133 hQ hf hp hs)
    (fun b => (R.aux_le_lem_3968 hQ hf hp hs b).trans (aux_le_lem_5036 φ _)) one_pos (R.integrable_card_lt_lem_3 hQ hf hp hs one_pos)

theorem integral_card_le_lem_2 {φ : ℝ} (hφ : 0 < φ) :
    (∫ b, (R.T.aux_sym_3447 (R.aux_sym_8456 s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0)) - Fintype.card ρ * φ ≤ f s :=
  R.value s hs ▸ integral_card_le_of_integrable_lem (R.aux_mem_lem_1827 hQ hf hp hs) (R.aux_mem_lem_1208 hQ hf hp hs) (R.aux_le_lem_2694 hQ hf hp hs)
    (R.aux_lem_28133 hQ hf hp hs) (R.aux_le_lem_3968 hQ hf hp hs) hφ (R.integrable_card_lt_lem_3 hQ hf hp hs hφ)

theorem integral_card_le_lem :
    f s ≤ ∫ b, (R.T.aux_sym_332 (R.T.aux_decl_279 (R.aux_sym_8456 s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  have hS := fun b => tendsto_nhds_le_lem_5 (R.aux_mem_lem_1208 hQ hf hp hs b) (R.aux_le_lem_2694 hQ hf hp hs b)
  obtain ⟨n, aux_sym_6924, hn, aux_sym_10069⟩ := aux_sym_223.integral_card_lt_of_integrable_lem (fun b => (hS b).1) (R.aux_lem_23663 hQ hf hp hs)
    (R.integrable_card_lt_lem_2 hQ hf hp hs)
  have aux_sym_10309 : n ∈ R.T.C ρ := hn.1
  have up : ∀ {X : R.T.Sub ρ}, X ∈ R.T.C ρ → ∀ t, R.T.aux_sym_9569 (-t) X ≤ n ↔ X ≤ R.T.aux_sym_9569 t n := fun hX t => by
    rw [← aux_sym_4375 (-t) hX (R.T.aux_sym_7336 t n aux_sym_10309), ← aux_lem_19528 _ _ aux_sym_10309, neg_add_cancel, aux_eq_lem_845 aux_sym_10309]
  rw [← R.value s hs, ← aux_sym_10069]
  refine AuxNs227.aux_sym_8681 aux_sym_6924 (R.aux_mem_lem_1827 hQ hf hp hs) (Finset.sup_le fun i _ => ?_)
  have h_step_45986 : ∀ b, R.aux_sym_7026 (s.x i) b ∈ R.T.C Unit := fun b => (R.aux_lem_23654 hQ hf hp (hs.1 i) b).1.1
  have h_step_32200 : ∀ {V}, V ∈ R.T.C Unit → AuxStruct26.Sub.aux_sym_139 (fun j => s.v j i) V ∈ R.T.C ρ := fun h => R.T.matrix_fld_28 _ _ h
  rw [← aux_eq_lem_12808 _ _ (R.mem _ (hs.1 i))]
  refine (up (h_step_32200 (R.mem _ (hs.1 i))) _).2 (aux_le_lem_2843 h_step_45986 (R.aux_lem_27219 hQ hf hp (hs.1 i)) _
    (R.T.aux_sym_7336 _ n aux_sym_10309) fun b => (up (R.T.aux_sym_7336 _ _ (h_step_32200 (h_step_45986 b))) _).1 ?_)
  rw [← aux_lem_19528 _ _ (h_step_32200 (h_step_45986 b)), show -s.β i + -b = -(b + s.β i) by ring]
  refine le_trans ((aux_sym_4375 _ (h_step_32200 (h_step_45986 b)) (hS _).1.1).2 (le_trans ?_ (hS _).2.1)) (hn.2.1 _ ⟨b + s.β i, rfl⟩)
  have := AuxNs1079.le_of_matrix_lem_119 s.v (fun k => R.aux_sym_7026 (s.x k) (b + s.β i - s.β k)) i
  simp only [add_sub_cancel_right] at this
  exact this
end AuxNs5217

end aux_sym_4249
