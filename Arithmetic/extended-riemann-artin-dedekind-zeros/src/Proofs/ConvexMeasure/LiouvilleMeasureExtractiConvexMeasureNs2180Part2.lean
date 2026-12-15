module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiExtProdEq446Part2
import Proofs.CoreArithmetic.CoreArithmeticNs398CoreArithmeticLtPart2
import Proofs.ConvexMeasure.CoreArithmeticNs398ConvexMeasureNs1128Part2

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
  IsCoreArithmeticNeZeroPred34 : ∀ b, (∃ a, D.node a = b ∧ D.IsConvexMeasureNePred2 a) ∧
    integralDef_36 (D.mvpoly_poly_val_exists_lem b) - ε ≤ integralDef_36 (D.pos '' {a | D.node a = b ∧ D.IsConvexMeasureNePred2 a})

end ConvexMeasureNs2180

section h_step_hyp_12050
open CoreArithmeticNs398
variable {K : B → Set EuclideanPlaneR2} {ε r γ₀ : ℝ} {P : B → Finset EuclideanPlaneR2}

private theorem convex_measure_iff_lem_28 (hC : CoreArithmeticNs3618 K ε P r γ₀) (V : B → Finset EuclideanPlaneR2) :
    ∃ val_fld_1856 : (Σ b, V b) → Option (Σ b, P b),
      ∀ a i, val_fld_1856 a = some i ↔ a.1 = i.1 ∧ (a.2 : EuclideanPlaneR2) ∈ Metric.ball (i.2 : EuclideanPlaneR2) r := by
  classical
  have uniq : ∀ (a : Σ b, V b) (i i' : Σ b, P b),
      a.1 = i.1 ∧ (a.2 : EuclideanPlaneR2) ∈ Metric.ball (i.2 : EuclideanPlaneR2) r →
      a.1 = i'.1 ∧ (a.2 : EuclideanPlaneR2) ∈ Metric.ball (i'.2 : EuclideanPlaneR2) r → i = i' := by
    rintro ⟨b, v⟩ ⟨c, p, hp⟩ ⟨c', q, hq⟩ ⟨rfl, h⟩ ⟨rfl, h'⟩
    rw [Metric.mem_ball] at h h'
    by_contra coeff_ne_zero_of_val_lem
    have hpq : p ≠ q := fun e => coeff_ne_zero_of_val_lem (by subst e; rfl)
    linarith [hC.IsMatrixLePred24 _ p hp q hq hpq, dist_triangle_left p q (v : EuclideanPlaneR2)]
  refine ⟨fun a => if h : ∃ i : Σ b, P b, a.1 = i.1 ∧ (a.2 : EuclideanPlaneR2) ∈ Metric.ball (i.2 : EuclideanPlaneR2) r
    then some h.choose else none, fun a i => ?_⟩
  dsimp only
  by_cases h : ∃ i : Σ b, P b, a.1 = i.1 ∧ (a.2 : EuclideanPlaneR2) ∈ Metric.ball (i.2 : EuclideanPlaneR2) r
  · rw [dif_pos h, Option.some_inj]
    exact ⟨fun e => (by subst e; exact h.choose_spec), fun hi => uniq a _ _ h.choose_spec hi⟩
  · rw [dif_neg h]
    exact ⟨fun e => (nomatch e), fun hi => (h ⟨i, hi⟩).elim⟩

private theorem core_arithmetic_eventually_of_abs_lem (hC : CoreArithmeticNs3618 K ε P r γ₀) (hε : 0 < ε)
    (hK : ∀ b, Bornology.IsBounded (K b)) (V : B → Finset EuclideanPlaneR2) (coeff_ne_zero_of_val_lem : ∀ b, (V b).Nonempty)
    (h_step_hyp_10226 : ∀ b, P b ⊆ V b) (hVK : ∀ b, (V b : Set EuclideanPlaneR2) ⊆ K b)
    (h_step_hyp_23306 : ∀ b, integralDef_36 (K b) - γ₀ ≤ integralDef_36 (V b))
    (hout : ∀ b, ∀ p ∈ P b, ∃ q ∈ V b, q ∉ Metric.ball p r) :
    ∃ D : ConvexMeasureNs2180 B, D.CoreArithmeticNs3170 ε γ₀ ∧ ∀ b, D.mvpoly_poly_val_exists_lem b = V b := by
  classical
  obtain ⟨val_fld_1856, hcap⟩ := convex_measure_iff_lem_28 hC V
  let pos : (Σ b, V b) → EuclideanPlaneR2 := fun a => a.2
  have h_step_hyp_23160 : ∀ b, pos '' {a | a.1 = b} = V b := fun b => by
    ext q
    refine ⟨?_, fun hq => ⟨⟨b, q, hq⟩, rfl, rfl⟩⟩
    rintro ⟨⟨c, v, core_arithmetic_eq_lem_15176⟩, rfl, rfl⟩
    exact core_arithmetic_eq_lem_15176
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ T, Bornology.IsBounded (pos '' T) := fun T => ((Set.toFinite T).image _).isBounded
  have coreArithmeticDef_2740 : ∀ b, {a : Σ b, V b | a.1 = b}.Nonempty := fun b =>
    let ⟨v, core_arithmetic_eq_lem_15176⟩ := coeff_ne_zero_of_val_lem b; ⟨⟨b, v, core_arithmetic_eq_lem_15176⟩, rfl⟩
  have h_step_hyp_52076 : ∀ b, ∀ p (hp : p ∈ P b), val_fld_1856 ⟨b, p, h_step_hyp_10226 b hp⟩ ≠ none := fun b p hp => by
    rw [(hcap _ ⟨b, p, hp⟩).2 ⟨rfl, Metric.mem_ball_self hC.r_pos⟩]
    exact Option.some_ne_none _
  have h_step_hyp_29002 : ∀ i : Σ b, P b, (absDef_478 Sigma.fst val_fld_1856 Sigma.fst i).Nonempty := fun i => by
    obtain ⟨q, hq, hqr⟩ := hout i.1 i.2 i.2.2
    exact ⟨⟨i.1, q, hq⟩, rfl, fun h => hqr ((hcap _ _).1 h).2⟩
  choose k hk using fun b => convex_measure_exists_lem_114 pos (Set.toFinite _) (coreArithmeticDef_2740 b)
  choose x hx using fun i => convex_measure_exists_lem_114 pos (Set.toFinite _) (h_step_hyp_29002 i)
  have hM : ConvexMeasureNs1814 Sigma.fst pos val_fld_1856 Sigma.fst k x :=
    ⟨fun a i h => ((hcap a i).1 h).1, hk, hx⟩
  letI : Fintype (Pair (Sigma.fst : (Σ b, V b) → B) val_fld_1856 Sigma.fst) :=
    @Fintype.ofFinite _ Pair.convex_measure_eq_of_measurable_lem
  refine ⟨{
      A := (Σ b, V b), C := (Σ b, P b), J := Pair (Sigma.fst : (Σ b, V b) → B) val_fld_1856 Sigma.fst,
      node := Sigma.fst, pos := pos, val_fld_1856 := val_fld_1856, val_fld_816 := Sigma.fst, convexMeasureDef_372 := Pair.convexMeasureDef_372,
      val_fld_3616 := Pair.convexMeasureDef_660, tensorLiouvilleDef_130 := fun j => pos j.convexMeasureDef_152, γ := fun j => j.mvpolyPolyIdealDef pos k x,
      pt := fun b => decide (K b).Subsingleton },
    ⟨fun b => coreArithmeticDef_2740 b, fun a i h => ((hcap a i).1 h).1, fun j => j.convex_measure_mem_lem_384, fun i =>
      decide_eq_false fun hs => Finset.ne_empty_of_mem i.2.2 (hC.point _ hs), fun b hb => ?_,
      fun j => subset_convexHull ℝ _ ⟨j.convexMeasureDef_152, j.convex_measure_mem_lem_438.1.trans (hM.convex_measure_le_lem_1736 j).symm, rfl⟩, fun j => ?_,
      fun j => hM.witt_subspace_le_lem j, fun i => ?_, fun t _ b => hM.matrix_linear_prop_of_mvpoly_poly_lem_16 t b, fun i => ?_, ?_,
      fun b => ?_⟩, fun b => h_step_hyp_23160 b⟩
  · obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := coeff_ne_zero_of_val_lem b
    dsimp only [ConvexMeasureNs2180.mvpoly_poly_val_exists_lem, IsAbsLePred4]
    rw [h_step_hyp_23160, ((of_decide_eq_true hb).anti (hVK b)).eq_singleton_of_mem core_arithmetic_eq_lem_15176, convex_measure_eq_zero_lem_936]
  · refine dist_pos.2 fun he => j.convex_measure_mem_lem_438.2 ((hcap _ _).2 ⟨j.convex_measure_mem_lem_438.1, ?_⟩)
    rw [← show (j.convexMeasureDef_372.2 : EuclideanPlaneR2) = j.convexMeasureDef_152.2 from he]
    exact ((hcap _ _).1 j.convex_measure_mem_lem_384).2
  · dsimp only [ConvexMeasureNs2180.sumDef_326]
    rw [hM.sum_mem_lem_1722 i, h_step_hyp_23160]
    refine le_trans ?_ (sub_le_sub_left (abs_le_lem_514 ?_
      ((hK i.1).subset (Set.diff_subset (t := Metric.ball (i.2 : EuclideanPlaneR2) r)))) _)
    · linarith [h_step_hyp_23306 i.1, hC.abelian_heights_eq_lem_3072 i.1 i.2 i.2.2]
    · rintro _ ⟨⟨c, v, core_arithmetic_eq_lem_15176⟩, ⟨rfl, hc⟩, rfl⟩
      exact ⟨hVK _ core_arithmetic_eq_lem_15176, fun hb => hc ((hcap _ _).2 ⟨rfl, hb⟩)⟩
  · dsimp only [ConvexMeasureNs2180.IsCombinatoricsGraphLtPred14, ConvexMeasureNs2180.mvpoly_poly_val_exists_lem, ConvexMeasureNs2180.sumDef_326, IsAbsLePred4]
    rw [hM.sum_mem_lem_1722 i, sub_sub_cancel]
    refine (congrArg integralDef_36 (Set.union_eq_left.2 ?_)).le
    rintro _ ⟨j, rfl, rfl⟩
    exact ⟨j.convexMeasureDef_152, j.convex_measure_mem_lem_438, rfl⟩
  · refine (Finset.sum_le_sum (g := fun _ => Real.pi * r) fun i _ => ?_).trans
      (le_of_eq_of_le ?_ hC.small)
    · refine (convex_measure_le_lem_1208 (Bornology.isBounded_singleton (x := (i.2 : EuclideanPlaneR2))) hC.r_pos.le
        ?_).trans (by rw [convex_measure_eq_zero_lem_936, zero_add])
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨_, rfl, (Metric.mem_ball.1 ((hcap a i).1 ha).2).le⟩
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sigma, Fintype.card_coe,
        nsmul_eq_mul, Nat.cast_sum]
  · dsimp only [ConvexMeasureNs2180.mvpoly_poly_val_exists_lem, IsAbsLePred4]
    rw [h_step_hyp_23160]
    by_cases hs : (K b).Subsingleton
    · obtain ⟨a, ha⟩ := coreArithmeticDef_2740 b
      obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := coeff_ne_zero_of_val_lem b
      refine ⟨⟨a, ha, Or.inr (decide_eq_true (by subst ha; exact hs))⟩, ?_⟩
      rw [(hs.anti (hVK b)).eq_singleton_of_mem core_arithmetic_eq_lem_15176, convex_measure_eq_zero_lem_936]
      exact le_trans (by linarith) (abs_le_lem_2134 (supp_coeff_le_of_mvpoly_poly_lem_80 _))
    · obtain ⟨⟨p, hp⟩, h_step_hyp_31388⟩ := hC.full b hs
      refine ⟨⟨⟨b, p, h_step_hyp_10226 b hp⟩, rfl, Or.inl (h_step_hyp_52076 b p hp)⟩,
        le_trans ?_ (abs_le_lem_514 (K := P b) (fun q hq => ?_) (supp_coeff_le_of_mvpoly_poly_lem_80 _))⟩
      · linarith [abs_le_lem_514 (hVK b) (hK b)]
      · exact ⟨⟨b, q, h_step_hyp_10226 b hq⟩, ⟨rfl, Or.inl (h_step_hyp_52076 b q hq)⟩, rfl⟩

end h_step_hyp_12050

theorem convex_measure_subset_of_compact_convex_lem (K : B → Set EuclideanPlaneR2)
    (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b) ∧ Convex ℝ (K b)) {ε : ℝ}
    (hε : 0 < ε) : ∃ γ₀ > 0, ∀ S : B → Finset EuclideanPlaneR2, (∀ b, (S b : Set EuclideanPlaneR2) ⊆ K b) →
      ∃ D : ConvexMeasureNs2180 B, D.CoreArithmeticNs3170 ε γ₀ ∧ ∀ b, (S b : Set EuclideanPlaneR2) ⊆ D.mvpoly_poly_val_exists_lem b ∧ D.mvpoly_poly_val_exists_lem b ⊆ K b := by
  classical
  have hK' : ∀ b, (K b).Nonempty ∧ IsCompact (K b) := fun b => ⟨(hK b).1, (hK b).2.1⟩
  obtain ⟨P, r, γ₀, hC⟩ := CoreArithmeticNs398.core_arithmetic_exists_of_compact_lem K hK' hε
  refine ⟨γ₀, hC.val_fld_704, fun S hS => ?_⟩
  choose V coeff_ne_zero_of_val_lem h_mem_hyp_4116 h_step_hyp_10226 hVK h_step_hyp_23306 hout using hC.core_arithmetic_exists_of_compact_lem_4 hK' S hS
  obtain ⟨D, hD, core_arithmetic_eq_lem_15176⟩ :=
    core_arithmetic_eventually_of_abs_lem hC hε (fun b => (hK b).2.1.isBounded) V coeff_ne_zero_of_val_lem h_step_hyp_10226 hVK h_step_hyp_23306 hout
  exact ⟨D, hD, fun b => by rw [core_arithmetic_eq_lem_15176]; exact ⟨Finset.coe_subset.2 (h_mem_hyp_4116 b), hVK b⟩⟩

end PlacedTensorLiouville.LiouvilleMeasureExtraction
