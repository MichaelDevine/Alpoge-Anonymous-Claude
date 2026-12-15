module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiExtProdEq446
import Proofs.CoreArithmetic.CoreArithmeticNs398CoreArithmeticLt
import Proofs.ConvexMeasure.CoreArithmeticNs398ConvexMeasureNs1128

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {B : Type} [Fintype B] [DecidableEq B]

structure ConvexMeasureNs2180 (B : Type) : Type 1 where
  A : Type
  C : Type
  J : Type
  [abs_eq_fld_2 : Fintype A]
  [val_fld_5210 : DecidableEq A]
  [val_fld_3530 : Fintype C]
  [val_fld_162 : DecidableEq C]
  [val_fld_2476 : Fintype J]
  [val_fld_834 : DecidableEq J]
  node : A → B
  pos : A → EuclideanPlaneR2
  val_fld_1856 : A → Option C
  val_fld_816 : C → B
  convexMeasureDef_372 : J → A
  val_fld_3616 : J → C
  tensorLiouvilleDef_130 : J → EuclideanPlaneR2
  γ : J → ℝ
  pt : B → Bool

attribute [instance] ConvexMeasureNs2180.abs_eq_fld_2 ConvexMeasureNs2180.val_fld_5210 ConvexMeasureNs2180.val_fld_3530 ConvexMeasureNs2180.val_fld_162 ConvexMeasureNs2180.val_fld_2476 ConvexMeasureNs2180.val_fld_834

namespace ConvexMeasureNs2180
variable (D : ConvexMeasureNs2180 B)

def mvpoly_poly_val_exists_lem (b : B) : Set EuclideanPlaneR2 := IsAbsLePred4 D.node D.pos b
def convexMeasureDef_774 (j : D.J) : B := D.node (D.convexMeasureDef_372 j)
def mvpolyPolySuppDef (j : D.J) : ℝ := dist (D.pos (D.convexMeasureDef_372 j)) (D.tensorLiouvilleDef_130 j)
def sumDef_326 (i : D.C) : ℝ := ∑ j with D.val_fld_3616 j = i, D.γ j
def mvpolyPolyDerivDef_50 (j : D.J) (t : ℝ) : EuclideanPlaneR2 := AffineMap.lineMap (D.pos (D.convexMeasureDef_372 j)) (D.tensorLiouvilleDef_130 j) t
def IsAbsSumLePred12 (t : D.J → ℝ) (b : B) : Set EuclideanPlaneR2 :=
  D.pos '' {a | D.node a = b ∧ D.val_fld_1856 a = none} ∪ (fun j => D.mvpolyPolyDerivDef_50 j (t j)) '' {j | D.convexMeasureDef_774 j = b}
def IsCombinatoricsGraphLtPred14 (i : D.C) : Set EuclideanPlaneR2 :=
  D.pos '' {a | D.node a = D.val_fld_816 i ∧ D.val_fld_1856 a ≠ some i} ∪ D.tensorLiouvilleDef_130 '' {j | D.val_fld_3616 j = i}
def IsConvexMeasureNePred2 (a : D.A) : Prop := D.val_fld_1856 a ≠ none ∨ D.pt (D.node a) = true

structure CoreArithmeticNs3170 (ε γ₀ : ℝ) : Prop where
  combinatorics_graph_eq_lem_462 : Function.Surjective D.node
  prop_fld_188 : ∀ a i, D.val_fld_1856 a = some i → D.node a = D.val_fld_816 i
  prop_fld_1060 : ∀ j, D.val_fld_1856 (D.convexMeasureDef_372 j) = some (D.val_fld_3616 j)
  prop_fld_2098 : ∀ i, D.pt (D.val_fld_816 i) = false
  polynomial_rings_lt_lem_46 : ∀ b, D.pt b = true → integralDef_36 (D.mvpoly_poly_val_exists_lem b) = 0
  abs_mem_lem_370 : ∀ j, D.tensorLiouvilleDef_130 j ∈ convexHull ℝ (D.mvpoly_poly_val_exists_lem (D.convexMeasureDef_774 j))
  polynomial_rings_lt_lem_228 : ∀ j, 0 < D.mvpolyPolySuppDef j
  prop_fld_1318 : ∀ j, 0 ≤ D.γ j
  prop_fld_390 : ∀ i, γ₀ ≤ D.sumDef_326 i
  lin : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) → ∀ b,
    integralDef_36 (D.mvpoly_poly_val_exists_lem b) - ∑ j with D.convexMeasureDef_774 j = b, t j * D.γ j ≤ integralDef_36 (D.IsAbsSumLePred12 t b)
  rem : ∀ i, integralDef_36 (D.IsCombinatoricsGraphLtPred14 i) ≤ integralDef_36 (D.mvpoly_poly_val_exists_lem (D.val_fld_816 i)) - D.sumDef_326 i
  small : ∑ i, integralDef_36 (D.pos '' {a | D.val_fld_1856 a = some i}) ≤ ε
  IsCoreArithmeticNeZeroPred34 : ∀ b, (∃ a, D.node a = b ∧ D.IsConvexMeasureNePred2 a) ∧ integralDef_36 (D.mvpoly_poly_val_exists_lem b) - ε ≤ integralDef_36 (D.pos '' {a | D.node a = b ∧ D.IsConvexMeasureNePred2 a})

end ConvexMeasureNs2180

section h_step_hyp_12050
open CoreArithmeticNs398
variable {K : B → Set EuclideanPlaneR2} {ε r γ₀ : ℝ} {P : B → Finset EuclideanPlaneR2}

private theorem convex_measure_iff_lem_28 (hC : CoreArithmeticNs3618 K ε P r γ₀) (V : B → Finset EuclideanPlaneR2) :
    ∃ val_fld_1856 : (Σ b, V b) → Option (Σ b, P b),
      ∀ a i, val_fld_1856 a = some i ↔ a.1 = i.1 ∧ (a.2 : EuclideanPlaneR2) ∈ Metric.ball (i.2 : EuclideanPlaneR2) r := by
  classical
  refine ⟨fun a => if h : ∃ i : Σ b, P b, a.1 = i.1 ∧ (a.2 : EuclideanPlaneR2) ∈ Metric.ball (i.2 : EuclideanPlaneR2) r then some h.choose
    else none, fun a i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · beta_reduce at hi
    split_ifs at hi with h
    exact Option.some.inj hi ▸ h.choose_spec
  · have h : ∃ i : Σ b, P b, a.1 = i.1 ∧ (a.2 : EuclideanPlaneR2) ∈ Metric.ball (i.2 : EuclideanPlaneR2) r := ⟨i, hi⟩
    have huniq : ∀ i' : Σ b, P b, a.1 = i'.1 ∧ (a.2 : EuclideanPlaneR2) ∈ Metric.ball (i'.2 : EuclideanPlaneR2) r → i' = i := by
      obtain ⟨b, p, hp⟩ := i
      rintro ⟨b', p', hp'⟩ ⟨hb', hd'⟩
      obtain rfl : b = b' := hi.1.symm.trans hb'
      by_contra coeff_ne_zero_of_val_lem
      have h_norm_le_hyp_172 := hC.IsMatrixLePred24 b p' hp' p hp fun hpp => coeff_ne_zero_of_val_lem (by subst hpp; rfl)
      linarith [dist_triangle_left p' p (a.2 : EuclideanPlaneR2), Metric.mem_ball.1 hd', Metric.mem_ball.1 hi.2]
    simp only [h, dite_true, huniq _ h.choose_spec]

private theorem core_arithmetic_eventually_of_abs_lem (hC : CoreArithmeticNs3618 K ε P r γ₀) (hε : 0 < ε) (hK : ∀ b, Bornology.IsBounded (K b))
    (V : B → Finset EuclideanPlaneR2) (coeff_ne_zero_of_val_lem : ∀ b, (V b).Nonempty) (h_step_hyp_10226 : ∀ b, P b ⊆ V b) (hVK : ∀ b, (V b : Set EuclideanPlaneR2) ⊆ K b)
    (h_step_hyp_23306 : ∀ b, integralDef_36 (K b) - γ₀ ≤ integralDef_36 (V b)) (hout : ∀ b, ∀ p ∈ P b, ∃ q ∈ V b, q ∉ Metric.ball p r) :
    ∃ D : ConvexMeasureNs2180 B, D.CoreArithmeticNs3170 ε γ₀ ∧ ∀ b, D.mvpoly_poly_val_exists_lem b = V b := by
  classical
  obtain ⟨val_fld_1856, hcap⟩ := convex_measure_iff_lem_28 hC V
  let pos : (Σ b, V b) → EuclideanPlaneR2 := fun a => a.2
  have h_step_hyp_27118 : ∀ a : Σ b, V b, pos a ∈ K a.1 := fun a => hVK a.1 a.2.2
  have h_step_hyp_23160 : ∀ b, pos '' {a | a.1 = b} = V b := fun b => Set.Subset.antisymm
    (by rintro _ ⟨a, rfl, rfl⟩; exact a.2.2) fun q hq => ⟨⟨b, q, hq⟩, rfl, rfl⟩
  have h_eq_hyp_158 : Function.Surjective (Sigma.fst : (Σ b, V b) → B) := fun b => ⟨⟨b, _, (coeff_ne_zero_of_val_lem b).choose_spec⟩, rfl⟩
  have h_step_hyp_10790 : ∀ (i : Σ b, P b) a, a ∈ absDef_478 Sigma.fst val_fld_1856 Sigma.fst i ↔
      a.1 = i.1 ∧ pos a ∉ Metric.ball (i.2 : EuclideanPlaneR2) r := fun i a =>
    and_congr_right fun ha => by simp only [ne_eq, hcap, ha, true_and, pos]
  choose k hk using fun b => convex_measure_exists_lem_114 pos (Set.toFinite {a : Σ b, V b | a.1 = b}) (h_eq_hyp_158 b)
  choose x hx using fun i : Σ b, P b => convex_measure_exists_lem_114 pos (Set.toFinite (absDef_478 Sigma.fst val_fld_1856 Sigma.fst i)) <|
    let ⟨q, hq, h_step_hyp_56282⟩ := hout i.1 i.2 i.2.2
    ⟨⟨i.1, q, hq⟩, (h_step_hyp_10790 _ _).2 ⟨rfl, h_step_hyp_56282⟩⟩
  have hM : ConvexMeasureNs1814 Sigma.fst pos val_fld_1856 Sigma.fst k x := ⟨fun a i h => ((hcap a i).1 h).1, hk, hx⟩
  have := Pair.convex_measure_eq_of_measurable_lem (node := Sigma.fst) (val_fld_1856 := val_fld_1856) (val_fld_816 := Sigma.fst)
  let _ := Fintype.ofFinite (Pair Sigma.fst val_fld_1856 Sigma.fst)
  let D : ConvexMeasureNs2180 B :=
    { A := Σ b, V b, C := Σ b, P b, J := Pair Sigma.fst val_fld_1856 Sigma.fst, node := Sigma.fst, pos := pos,
      val_fld_1856 := val_fld_1856, val_fld_816 := Sigma.fst, convexMeasureDef_372 := Pair.convexMeasureDef_372, val_fld_3616 := Pair.convexMeasureDef_660, tensorLiouvilleDef_130 := fun j => pos j.convexMeasureDef_152,
      γ := fun j => j.mvpolyPolyIdealDef pos k x, pt := fun b => decide (K b).Subsingleton }
  have hγ : ∀ i, D.sumDef_326 i = integralDef_36 (D.mvpoly_poly_val_exists_lem i.1) - integralDef_36 (pos '' absDef_478 Sigma.fst val_fld_1856 Sigma.fst i) := hM.sum_mem_lem_1722
  have matrix_linear_exists_lem_288 : ∀ b, (K b).Subsingleton → integralDef_36 (D.mvpoly_poly_val_exists_lem b) = 0 := fun b hb => by
    obtain ⟨q, hq⟩ := coeff_ne_zero_of_val_lem b
    have hsub : (V b : Set EuclideanPlaneR2).Subsingleton := hb.anti (hVK b)
    exact (congrArg integralDef_36 ((h_step_hyp_23160 b).trans (hsub.eq_singleton_of_mem hq))).trans (convex_measure_eq_zero_lem_936 q)
  have h_step_hyp_52076 : ∀ b p (hp : p ∈ P b), D.IsConvexMeasureNePred2 ⟨b, p, h_step_hyp_10226 b hp⟩ := fun b p hp => Or.inl <| by
    have : val_fld_1856 ⟨b, p, h_step_hyp_10226 b hp⟩ = some ⟨b, p, hp⟩ := (hcap _ _).2 ⟨rfl, Metric.mem_ball_self hC.r_pos⟩
    exact this.trans_ne (Option.some_ne_none _)
  refine ⟨D, ⟨h_eq_hyp_158, hM.prop_fld_188, Pair.convex_measure_mem_lem_384, fun i => ?_, fun b hb => matrix_linear_exists_lem_288 b (of_decide_eq_true hb),
    fun j => ?_, fun j => ?_, hM.witt_subspace_le_lem, fun i => ?_, fun t _ b => hM.matrix_linear_prop_of_mvpoly_poly_lem_16 t b, fun i => ?_, ?_,
    fun b => ?_⟩, h_step_hyp_23160⟩
  ·
    exact decide_eq_false fun hb => eq_empty_iff_forall_notMem.1 (hC.point i.1 hb) _ i.2.2
  ·
    exact subset_convexHull ℝ _ ⟨j.convexMeasureDef_152, j.convex_measure_mem_lem_438.1.trans (hM.convex_measure_le_lem_1736 j).symm, rfl⟩
  ·
    refine dist_pos.2 fun heq => ((h_step_hyp_10790 _ _).1 j.convex_measure_mem_lem_438).2 ?_
    exact (show pos j.convexMeasureDef_372 = pos j.convexMeasureDef_152 from heq) ▸ ((hcap _ _).1 j.convex_measure_mem_lem_384).2
  ·
    have h_prod_mem_hyp_4 : integralDef_36 (pos '' absDef_478 Sigma.fst val_fld_1856 Sigma.fst i) ≤ integralDef_36 (K i.1 \ Metric.ball i.2 r) := by
      refine abs_le_lem_514 ?_ ((hK i.1).subset Set.sdiff_subset)
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨((h_step_hyp_10790 _ _).1 ha).1 ▸ h_step_hyp_27118 a, ((h_step_hyp_10790 _ _).1 ha).2⟩
    have hV : integralDef_36 (D.mvpoly_poly_val_exists_lem i.1) = integralDef_36 (V i.1) := congrArg integralDef_36 (h_step_hyp_23160 i.1)
    linarith [hγ i, hC.abelian_heights_eq_lem_3072 i.1 i.2 i.2.2, h_step_hyp_23306 i.1]
  ·
    have h_prod_mem_hyp_4 : D.IsCombinatoricsGraphLtPred14 i = pos '' absDef_478 Sigma.fst val_fld_1856 Sigma.fst i := by
      refine Set.union_eq_self_of_subset_right ?_
      rintro _ ⟨j, rfl, rfl⟩
      exact ⟨j.convexMeasureDef_152, j.convex_measure_mem_lem_438, rfl⟩
    rw [h_prod_mem_hyp_4, hγ, sub_sub_cancel]
  ·
    have h_step_hyp_32150 : ∀ i : Σ b, P b, integralDef_36 (pos '' {a | val_fld_1856 a = some i}) ≤ Real.pi * r := fun i => by
      have h := convex_measure_le_lem_1208 (K := pos '' {a | val_fld_1856 a = some i}) (K' := {(i.2 : EuclideanPlaneR2)})
        Bornology.isBounded_singleton hC.r_pos.le
        (by rintro _ ⟨a, ha, rfl⟩; exact ⟨_, rfl, (Metric.mem_ball.1 ((hcap a i).1 ha).2).le⟩)
      rwa [convex_measure_eq_zero_lem_936, zero_add] at h
    refine (sum_le_card_nsmul univ _ _ fun i _ => h_step_hyp_32150 i).trans ?_
    simpa using hC.small
  ·
    have supp_coeff_le_of_mvpoly_poly_lem_80 : Bornology.IsBounded (pos '' {a | a.1 = b ∧ D.IsConvexMeasureNePred2 a}) := (Set.toFinite _).isBounded
    by_cases hb : (K b).Subsingleton
    · obtain ⟨a, rfl⟩ := h_eq_hyp_158 b
      exact ⟨⟨a, rfl, Or.inr (decide_eq_true hb)⟩, by linarith [matrix_linear_exists_lem_288 _ hb, abs_le_lem_2134 supp_coeff_le_of_mvpoly_poly_lem_80]⟩
    · obtain ⟨⟨p, hp⟩, h_step_hyp_31388⟩ := hC.full b hb
      have h1 : integralDef_36 (D.mvpoly_poly_val_exists_lem b) ≤ integralDef_36 (K b) := abs_le_lem_514 ((h_step_hyp_23160 b).subset.trans (hVK b)) (hK b)
      have h2 : integralDef_36 (P b) ≤ integralDef_36 (pos '' {a | a.1 = b ∧ D.IsConvexMeasureNePred2 a}) :=
        abs_le_lem_514 (fun q hq => ⟨⟨b, q, h_step_hyp_10226 b hq⟩, ⟨rfl, h_step_hyp_52076 b q hq⟩, rfl⟩) supp_coeff_le_of_mvpoly_poly_lem_80
      exact ⟨⟨_, rfl, h_step_hyp_52076 b p hp⟩, by linarith⟩

end h_step_hyp_12050

theorem convex_measure_subset_of_compact_convex_lem (K : B → Set EuclideanPlaneR2) (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b) ∧ Convex ℝ (K b)) {ε : ℝ}
    (hε : 0 < ε) : ∃ γ₀ > 0, ∀ S : B → Finset EuclideanPlaneR2, (∀ b, (S b : Set EuclideanPlaneR2) ⊆ K b) →
      ∃ D : ConvexMeasureNs2180 B, D.CoreArithmeticNs3170 ε γ₀ ∧ ∀ b, (S b : Set EuclideanPlaneR2) ⊆ D.mvpoly_poly_val_exists_lem b ∧ D.mvpoly_poly_val_exists_lem b ⊆ K b := by
  have hK' : ∀ b, (K b).Nonempty ∧ IsCompact (K b) := fun b => ⟨(hK b).1, (hK b).2.1⟩
  obtain ⟨P, r, γ₀, hC⟩ := CoreArithmeticNs398.core_arithmetic_exists_of_compact_lem K hK' hε
  refine ⟨γ₀, hC.val_fld_704, fun S hS => ?_⟩
  choose V coeff_ne_zero_of_val_lem h_mem_hyp_4116 h_step_hyp_10226 hVK h_step_hyp_23306 hout using hC.core_arithmetic_exists_of_compact_lem_4 hK' S hS
  obtain ⟨D, hD, h_step_hyp_23160⟩ := core_arithmetic_eventually_of_abs_lem hC hε (fun b => (hK b).2.1.isBounded) V coeff_ne_zero_of_val_lem h_step_hyp_10226 hVK h_step_hyp_23306 hout
  exact ⟨D, hD, fun b => h_step_hyp_23160 b ▸ ⟨coe_subset.2 (h_mem_hyp_4116 b), hVK b⟩⟩

end PlacedTensorLiouville.LiouvilleMeasureExtraction
