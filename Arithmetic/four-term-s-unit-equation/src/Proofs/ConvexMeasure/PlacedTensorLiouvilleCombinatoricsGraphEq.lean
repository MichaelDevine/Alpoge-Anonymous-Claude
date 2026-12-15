module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart34
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMono
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs306FiniteCardLt44
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs306ConvexMeasureNs504

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
set_option warn.classDefReducibility false
universe u

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N]

theorem combinatorics_graph_eq_lem_270 (I : Finset N) (Y : ConvexMeasureNs106 N) :
    artinGaloisDef_934 I Y = ComplexAnalyticNs196.H fun a : (n : I) → Fin (ConvexMeasureTypeclass.size (n : N)) => Quotient.mk Y (extend_2 I a) :=
  CombinatoricsGraphNs306.combinatorics_graph_eq_lem_270 I Y
theorem log_le_lem_810 (I : Finset N) (Y : ConvexMeasureNs106 N) : 0 ≤ artinGaloisDef_934 I Y :=
  (combinatorics_graph_eq_lem_270 I Y).symm ▸ ComplexAnalyticNs196.log_le_lem_1278 _
theorem combinatorics_graph_eq_zero_lem_530 (I : Finset N) : artinGaloisDef_934 I (⊤ : ConvexMeasureNs106 N) = 0 :=
  CombinatoricsGraphNs306.combinatorics_graph_eq_zero_lem_530 I
theorem combinatorics_graph_eq_zero_lem_470 (I : Finset N) {Y Y' : ConvexMeasureNs106 N} (h : Y ≤ Y') : artinGaloisDef_934 I Y' ≤ artinGaloisDef_934 I Y :=
  CombinatoricsGraphNs306.combinatorics_graph_eq_zero_lem_470 I h
theorem combinatorics_graph_eq_lem_1228 {I : Finset N} {Y Y' : ConvexMeasureNs106 N} (hY : Y.ArtinGaloisNs2186 I) (h : Y ≤ Y') (e : artinGaloisDef_934 I Y ≤ artinGaloisDef_934 I Y') :
    Y = Y' :=
  CombinatoricsGraphNs306.combinatorics_graph_eq_lem_1228 hY h e
theorem combinatorics_graph_eq_lem_4932 {I I' : Finset N} (h : I ⊆ I') {Y : ConvexMeasureNs106 N} (hY : Y.ArtinGaloisNs2186 I) : artinGaloisDef_934 I' Y = artinGaloisDef_934 I Y :=
  CombinatoricsGraphNs306.combinatorics_graph_eq_lem_4932 h hY
theorem combinatorics_graph_eq_of_disjoint_lem_6 {I I' : Finset N} (h : Disjoint I I') {Y Y' : ConvexMeasureNs106 N} (hY : Y.ArtinGaloisNs2186 I)
    (hY' : Y'.ArtinGaloisNs2186 I') : artinGaloisDef_934 (I ∪ I') (Y ⊓ Y') = artinGaloisDef_934 I Y + artinGaloisDef_934 I' Y' :=
  CombinatoricsGraphNs306.combinatorics_graph_eq_of_disjoint_lem_6 h hY hY'

namespace ConvexMeasureNs406
variable {I I' : Finset N} {x x' y : ConvexMeasureNs406 N}
theorem ConvexMeasureNs1992.convex_measure_eq_lem_60 (h : x.ConvexMeasureNs1992 I) (le : I ⊆ I') : x.ConvexMeasureNs1992 I' :=
  CombinatoricsGraphNs422.combinatorics_graph_prop_lem_668 h le
theorem ConvexMeasureNs1992.convex_measure_eq_lem_2 (h : x.ConvexMeasureNs1992 I) (h' : x.ConvexMeasureNs1992 I') : x.ConvexMeasureNs1992 (I ∩ I') :=
  CombinatoricsGraphNs306.combinatorics_graph_eq_lem_5598 h h'
theorem CoreArithmeticStruct82 {κ : Type} [Finite κ] (x : κ → ConvexMeasureNs406 N) (h : ∀ i, (x i).CombinatoricsGraphNs34) : ∃ I, ∀ i, (x i).ConvexMeasureNs1992 I := by
  have := Fintype.ofFinite κ
  choose A hA using h
  exact ⟨Finset.univ.biUnion A, fun i => (hA i).convex_measure_eq_lem_60 (Finset.subset_biUnion_of_mem A (Finset.mem_univ i))⟩
theorem convex_measure_eq_lem_6660 {Y : ConvexMeasureNs106 N} (h : Y.ArtinGaloisNs2186 I) : (F Y).ConvexMeasureNs1992 I :=
  CombinatoricsGraphNs306.convex_measure_eq_lem_5782 Y I ▸ (CombinatoricsGraphNs306.combinatorics_graph_le_lem_1930 h 0 1 zero_le_one).combinatorics_graph_eq_lem_2312
theorem convex_measure_eq_lem_4354 {Y : ConvexMeasureNs106 N} (h : Y.ArtinGaloisNs2186 I) : (ArtinGaloisNs2422 Y I).ConvexMeasureNs1992 I :=
  CombinatoricsGraphNs306.combinatorics_graph_le_lem_2818 Y I ▸ (CombinatoricsGraphNs306.combinatorics_graph_le_lem_1930 h (-1) 0 neg_one_lt_zero.le).combinatorics_graph_eq_lem_2312
theorem combinatorics_graph_prop_lem_654 : (mvpoly_poly_eq_lem_20 : ConvexMeasureNs406 N).ConvexMeasureNs1992 I :=
  convex_measure_eq_lem_6660 le_top
theorem convex_measure_lt_lem_286 {Y : ConvexMeasureNs106 N} (h : Y.ArtinGaloisNs2186 I) : (F Y).Chain2 :=
  ⟨⟨I, convex_measure_eq_lem_6660 h⟩, fun _ ht => ite_eq_left ht⟩
theorem ConvexMeasureNs1992.tensorLiouvilleDef_6 (h : x.ConvexMeasureNs1992 I) {ξ : ℝ} (hξ : 0 < ξ) : (x.tensorLiouvilleDef_6 ξ).ConvexMeasureNs1992 I := by
  rw [← CombinatoricsGraphNs306.combinatorics_graph_eq_lem_180 h, CombinatoricsGraphNs306.disjoint_eq_lem_40 hξ]
  exact ((CombinatoricsGraphNs306.combinatorics_graph_prop_lem_30 h).comp (continuous_id.div_const ξ) (fun _ _ st => div_le_div_of_nonneg_right st hξ.le)
    fun t => ⟨t * ξ, mul_div_cancel_right₀ t hξ.ne'⟩).combinatorics_graph_eq_lem_2312
theorem ConvexMeasureNs1992.add (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I') (hd : Disjoint I I') : (x.add x').ConvexMeasureNs1992 (I ∪ I') :=
  CombinatoricsGraphNs306.combinatorics_graph_eq_of_disjoint_lem_2 h h' hd ▸ ((CombinatoricsGraphNs306.combinatorics_graph_prop_lem_30 h).convex_measure_prop_lem_8 (CombinatoricsGraphNs306.combinatorics_graph_prop_lem_30 h')).combinatorics_graph_eq_lem_2312
theorem ConvexMeasureNs1992.move (h : x.ConvexMeasureNs1992 I) {g : Equiv.Perm (ConvexMeasureStruct2 N)} (h₁ : (coreArithmeticDef_826 I).move g = coreArithmeticDef_826 I')
    (h₂ : (IsTensorLiouvilleLtPred I).move g = IsTensorLiouvilleLtPred I') : (x.move g).ConvexMeasureNs1992 I' := by
  rw [← CombinatoricsGraphNs306.combinatorics_graph_eq_lem_180 h, CombinatoricsGraphNs306.combinatorics_graph_eq_lem_988 h₂]
  exact ((CombinatoricsGraphNs306.combinatorics_graph_prop_lem_30 h).move h₁).combinatorics_graph_eq_lem_2312
theorem CombinatoricsGraphNs34.move (h : x.CombinatoricsGraphNs34) {g : Equiv.Perm (ConvexMeasureStruct2 N)} (hg : ConvexMeasureNs1526 g) : (x.move g).CombinatoricsGraphNs34 :=
  CombinatoricsGraphNs422.combinatorics_graph_prop_lem_1432 h hg (hg.imp fun _ => Renaming.core_arithmetic_eq_lem_90)
theorem ConvexMeasureNs1992.convex_measure_eq_of_disjoint_lem_18 (h : x.ConvexMeasureNs1992 I') {g : Equiv.Perm (ConvexMeasureStruct2 N)} (hg : Renaming g I)
    (hd : Disjoint I I') : x.move g = x := by
  rw [← CombinatoricsGraphNs306.combinatorics_graph_eq_lem_180 h, CombinatoricsGraphNs306.combinatorics_graph_eq_lem_988 (CombinatoricsGraphNs306.combinatorics_graph_eq_of_disjoint_lem_34 hg hd)]
  congr 1
  exact funext fun t => hg.convex_measure_eq_of_disjoint_lem_18 hd (CombinatoricsGraphNs306.combinatorics_graph_eq_lem_1532 x I' t)
theorem ConvexMeasureNs1992.lift (h : x.ConvexMeasureNs1992 I) {ϱ : ℝ} (h_lt_hyp_82 : 0 ≤ ϱ) : (x.lift ϱ I).ConvexMeasureNs1992 I :=
  ((CombinatoricsGraphNs306.combinatorics_graph_prop_lem_30 h).comp (continuous_sub_right ϱ) (fun _ _ st => sub_le_sub_right st ϱ)
    fun t => ⟨t + ϱ, add_sub_cancel_right t ϱ⟩).combinatorics_graph_eq_lem_2312
theorem ConvexMeasureNs1992.convex_measure_eq_lem_2282 (h : x.ConvexMeasureNs1992 I) : ∀ᶠ ϱ : ℝ in atTop, (x.lift ϱ I).Chain2 := by
  obtain ⟨t₀, ht₀⟩ := (CombinatoricsGraphNs306.combinatorics_graph_prop_lem_30 h).low
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (-t₀)] with ϱ h₀ h₁
  refine ⟨⟨I, h.lift h₀⟩, fun t ht => (ite_eq_left ht).trans (CombinatoricsGraphNs306.combinatorics_graph_subset_lem_18 ?_)⟩
  exact ((CombinatoricsGraphNs306.combinatorics_graph_prop_lem_30 h).mono (by linarith)).trans ht₀
theorem add_comm' (x x' : ConvexMeasureNs406 N) : x.add x' = x'.add x :=
  funext fun t => by rw [add, add, sup_comm, inf_comm]
theorem convex_measure_eq_lem_310 (x : ConvexMeasureNs406 N) : x.add mvpoly_poly_eq_lem_20 = x := by
  funext t
  simp only [add, CombinatoricsGraphNs422.combinatorics_graph_le_lem]
  split_ifs
  exacts [sup_bot_eq _, inf_top_eq _]
theorem convex_measure_eq_lem_7410 (x : ConvexMeasureNs406 N) : x.tensorLiouvilleDef_6 1 = x :=
  funext fun t => congrArg x (div_one t)
theorem core_arithmetic_eq_lem_11424 (ξ val_fld_48 : ℝ) (x : ConvexMeasureNs406 N) : (x.tensorLiouvilleDef_6 val_fld_48).tensorLiouvilleDef_6 ξ = x.tensorLiouvilleDef_6 (ξ * val_fld_48) :=
  funext fun t => congrArg x (div_div t ξ val_fld_48)
theorem convex_measure_lt_lem_300 {ξ : ℝ} (hξ : 0 < ξ) : (mvpoly_poly_eq_lem_20 : ConvexMeasureNs406 N).tensorLiouvilleDef_6 ξ = mvpoly_poly_eq_lem_20 := by
  funext t
  simp only [tensorLiouvilleDef_6, CombinatoricsGraphNs422.combinatorics_graph_le_lem, CombinatoricsGraphNs306.combinatorics_graph_iff_lem_194 hξ]
theorem combinatorics_graph_eq_lem_1658 {ξ : ℝ} (hξ : 0 < ξ) (x x' : ConvexMeasureNs406 N) : (x.add x').tensorLiouvilleDef_6 ξ = (x.tensorLiouvilleDef_6 ξ).add (x'.tensorLiouvilleDef_6 ξ) := by
  funext t
  simp only [tensorLiouvilleDef_6, add, CombinatoricsGraphNs306.combinatorics_graph_iff_lem_194 hξ]
theorem convex_measure_eq_lem_5404 (g : Equiv.Perm (ConvexMeasureStruct2 N)) (ξ : ℝ) (x : ConvexMeasureNs406 N) :
    (x.tensorLiouvilleDef_6 ξ).move g = (x.move g).tensorLiouvilleDef_6 ξ := rfl
theorem move_add (g : Equiv.Perm (ConvexMeasureStruct2 N)) (x x' : ConvexMeasureNs406 N) :
    (x.add x').move g = (x.move g).add (x'.move g) := by
  funext t
  simp only [move, add]
  split_ifs
  exacts [ConvexMeasureNs106.convex_measure_iff_lem_254 g _ _, ConvexMeasureNs106.convex_measure_eq_lem_182 g _ _]
theorem combinatorics_graph_eq_lem_5764 (g : Equiv.Perm (ConvexMeasureStruct2 N)) : (mvpoly_poly_eq_lem_20 : ConvexMeasureNs406 N).move g = mvpoly_poly_eq_lem_20 := by
  funext t
  simp only [move, CombinatoricsGraphNs422.combinatorics_graph_le_lem]
  split_ifs
  exacts [CombinatoricsGraphNs306.combinatorics_graph_eq_lem_2452 g, CombinatoricsGraphNs306.disjoint_eq_lem_72 g]
theorem convex_measure_eq_lem_6484 (g : Equiv.Perm (ConvexMeasureStruct2 N)) (Y : ConvexMeasureNs106 N) : (F Y).move g = F (Y.move g) := by
  funext t
  simp only [move, F]
  split_ifs
  exacts [CombinatoricsGraphNs306.combinatorics_graph_eq_lem_2452 g, rfl, CombinatoricsGraphNs306.disjoint_eq_lem_72 g]
theorem ConvexMeasureNs1992.val_eq_zero_of_mvpoly_poly_lem (h : x.ConvexMeasureNs1992 I) : x.lift 0 I = x := by
  simp only [CombinatoricsGraphNs306.combinatorics_graph_iff_lem_4, sub_zero]
  exact CombinatoricsGraphNs306.combinatorics_graph_eq_lem_180 h
theorem ConvexMeasureNs1992.convex_measure_eq_lem_108 (h : x.ConvexMeasureNs1992 I) (ϱ h_step_hyp_29182 : ℝ) : (x.lift ϱ I).lift h_step_hyp_29182 I = x.lift (ϱ + h_step_hyp_29182) I := by
  rw [CombinatoricsGraphNs306.combinatorics_graph_iff_lem_4 h_step_hyp_29182, CombinatoricsGraphNs306.combinatorics_graph_iff_lem_4 ϱ, CombinatoricsGraphNs306.combinatorics_graph_iff_lem_4, CombinatoricsGraphNs306.combinatorics_graph_eq_lem_4194 fun _ => CombinatoricsGraphNs306.combinatorics_graph_eq_lem_1532 x I _]
  simp only [sub_sub, add_comm h_step_hyp_29182 ϱ]
theorem disjoint_le_lem_20 : (ArtinGaloisNs2422 ⊤ I).lift 1 I = (mvpoly_poly_eq_lem_20 : ConvexMeasureNs406 N) := by
  rw [mvpoly_poly_eq_lem_20, CombinatoricsGraphNs306.convex_measure_eq_lem_5782 ⊤ I, CombinatoricsGraphNs306.combinatorics_graph_le_lem_2818, CombinatoricsGraphNs306.combinatorics_graph_iff_lem_4,
    CombinatoricsGraphNs306.combinatorics_graph_eq_lem_4194 (CombinatoricsGraphNs306.combinatorics_graph_le_lem_1930 le_top (-1) 0 neg_one_lt_zero.le).on]
  simp only [ite_self, sub_le_iff_le_add, neg_add_cancel]
theorem convex_measure_eq_of_disjoint_lem_26 (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I') (hd : Disjoint I I') {ϱ : ℝ} (h_lt_hyp_82 : 0 ≤ ϱ) :
    (x.add x').lift ϱ (I ∪ I') = (x.lift ϱ I).add (x'.lift ϱ I') := by
  rw [CombinatoricsGraphNs306.combinatorics_graph_eq_of_disjoint_lem_2 h h' hd, CombinatoricsGraphNs306.combinatorics_graph_iff_lem_4, CombinatoricsGraphNs306.combinatorics_graph_iff_lem_4, CombinatoricsGraphNs306.combinatorics_graph_iff_lem_4,
    CombinatoricsGraphNs306.combinatorics_graph_eq_lem_4194 ((CombinatoricsGraphNs306.combinatorics_graph_prop_lem_30 h).convex_measure_prop_lem_8 (CombinatoricsGraphNs306.combinatorics_graph_prop_lem_30 h')).on,
    CombinatoricsGraphNs306.combinatorics_graph_eq_of_disjoint_lem_46 (fun _ => CombinatoricsGraphNs306.combinatorics_graph_eq_lem_1532 x I _) (fun _ => CombinatoricsGraphNs306.combinatorics_graph_eq_lem_1532 x' I' _) hd]
theorem convex_measure_eq_lem_1484 {ξ : ℝ} (hξ : 0 < ξ) (ϱ : ℝ) (x : ConvexMeasureNs406 N) :
    (x.lift ϱ I).tensorLiouvilleDef_6 ξ = (x.tensorLiouvilleDef_6 ξ).lift (ξ * ϱ) I := by
  rw [CombinatoricsGraphNs306.combinatorics_graph_iff_lem_4, CombinatoricsGraphNs306.combinatorics_graph_iff_lem_4, CombinatoricsGraphNs306.disjoint_eq_lem_40 hξ]
  simp only [core_arithmetic_eq_lem_110, tensorLiouvilleDef_6, sub_div, mul_div_cancel_left₀ ϱ hξ.ne']
theorem convex_measure_eq_lem_5066 {g : Equiv.Perm (ConvexMeasureStruct2 N)} (hg : Renaming g I) (ϱ : ℝ) (x : ConvexMeasureNs406 N) :
    (x.lift ϱ I).move g = (x.move g).lift ϱ I := by
  rw [CombinatoricsGraphNs306.combinatorics_graph_iff_lem_4, CombinatoricsGraphNs306.combinatorics_graph_iff_lem_4, CombinatoricsGraphNs306.combinatorics_graph_eq_lem_988 hg.convex_measure_eq_lem_6970.2]
  simp only [core_arithmetic_eq_lem_110, move, ConvexMeasureNs106.convex_measure_iff_lem_254, hg.convex_measure_eq_lem_6970.1]

def core_arithmetic_prop_lem_8 {J : Type} (s : Finset J) (x : J → ConvexMeasureNs406 N) : ConvexMeasureNs406 N :=
  fun t => if t ≤ 0 then s.sup fun j => x j t else s.inf fun j => x j t
theorem convex_measure_eq_lem_6 {J : Type} (x : J → ConvexMeasureNs406 N) : core_arithmetic_prop_lem_8 ∅ x = mvpoly_poly_eq_lem_20 :=
  funext fun t => by rw [core_arithmetic_prop_lem_8, CombinatoricsGraphNs422.combinatorics_graph_le_lem, Finset.sup_empty, Finset.inf_empty]
theorem convex_measure_eq_lem_114 {J : Type} [DecidableEq J] (s : Finset J) (j : J) (x : J → ConvexMeasureNs406 N) :
    core_arithmetic_prop_lem_8 (insert j s) x = (x j).add (core_arithmetic_prop_lem_8 s x) := by
  funext t
  simp only [core_arithmetic_prop_lem_8, add, Finset.sup_insert, Finset.inf_insert]
  split_ifs <;> rfl
private theorem disjoint_prop_lem_28 {J : Type} [DecidableEq J] {s : Finset J} {j : J} {A : J → Finset N}
    (hj : j ∉ s) (hd : ((insert j s : Finset J) : Set J).PairwiseDisjoint A) : Disjoint (A j) (s.biUnion A) :=
  (Finset.disjoint_biUnion_right _ _ _).2 fun _ hi =>
    hd (Finset.mem_insert_self j s) (Finset.mem_insert_of_mem hi) fun e => hj (e ▸ hi)
theorem convex_measure_prop_of_disjoint_lem_14 {J : Type} (s : Finset J) (x : J → ConvexMeasureNs406 N) (A : J → Finset N) (h : ∀ j ∈ s, (x j).ConvexMeasureNs1992 (A j))
    (hd : (s : Set J).PairwiseDisjoint A) : (core_arithmetic_prop_lem_8 s x).ConvexMeasureNs1992 (s.biUnion A) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact convex_measure_eq_lem_6 x ▸ combinatorics_graph_prop_lem_654
  | insert j s hj ih =>
    rw [convex_measure_eq_lem_114, Finset.biUnion_insert]
    exact (h j (Finset.mem_insert_self j s)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) (hd.subset (Finset.subset_insert j s)))
      (disjoint_prop_lem_28 hj hd)
private theorem convex_measure_eq_lem_74 {J : Type} {s : Finset J} {x y : J → ConvexMeasureNs406 N} (h : ∀ j ∈ s, x j = y j) :
    core_arithmetic_prop_lem_8 s x = core_arithmetic_prop_lem_8 s y := by
  funext t
  rw [core_arithmetic_prop_lem_8, core_arithmetic_prop_lem_8, Finset.sup_congr rfl fun j hj => congrFun (h j hj) t,
    Finset.inf_congr rfl fun j hj => congrFun (h j hj) t]
private theorem sum_ne_zero_lem {J : Type} (s : Finset J) : core_arithmetic_prop_lem_8 s (fun _ => (mvpoly_poly_eq_lem_20 : ConvexMeasureNs406 N)) = mvpoly_poly_eq_lem_20 := by
  funext t
  simp only [core_arithmetic_prop_lem_8, CombinatoricsGraphNs422.combinatorics_graph_le_lem]
  split_ifs
  exacts [Finset.sup_bot s, Finset.inf_top s]
private theorem convex_measure_eq_lem_512 {J : Type} (s : Finset J) (x : J → ConvexMeasureNs406 N) {ξ : ℝ} (hξ : 0 < ξ) :
    core_arithmetic_prop_lem_8 s (fun j => (x j).tensorLiouvilleDef_6 ξ) = (core_arithmetic_prop_lem_8 s x).tensorLiouvilleDef_6 ξ := by
  funext t
  simp only [core_arithmetic_prop_lem_8, tensorLiouvilleDef_6, CombinatoricsGraphNs306.combinatorics_graph_iff_lem_194 hξ]
private theorem convex_measure_eq_lem_48 {J : Type} (s : Finset J) (x y : J → ConvexMeasureNs406 N) :
    core_arithmetic_prop_lem_8 s (fun j => (x j).add (y j)) = (core_arithmetic_prop_lem_8 s x).add (core_arithmetic_prop_lem_8 s y) := by
  funext t
  simp only [core_arithmetic_prop_lem_8, add]
  split_ifs
  exacts [Finset.sup_sup, Finset.inf_inf]
private theorem disjoint_exists_lem_54 (ξ val_fld_48 : ℝ) (x : ConvexMeasureNs406 N) : (x.tensorLiouvilleDef_6 val_fld_48).tensorLiouvilleDef_6 ξ = (x.tensorLiouvilleDef_6 ξ).tensorLiouvilleDef_6 val_fld_48 := by
  rw [core_arithmetic_eq_lem_11424, core_arithmetic_eq_lem_11424, mul_comm]
private theorem convex_measure_mem_of_disjoint_lem {J : Type} (s : Finset J) (A : J → Finset N)
    (hd : (s : Set J).PairwiseDisjoint A) (g : J → Equiv.Perm (ConvexMeasureStruct2 N)) (hg : ∀ j ∈ s, Renaming (g j) (A j)) :
    ∃ g', Renaming g' (s.biUnion A) ∧ ∀ x : J → ConvexMeasureNs406 N, (∀ j ∈ s, (x j).ConvexMeasureNs1992 (A j)) →
      core_arithmetic_prop_lem_8 s (fun j => (x j).move (g j)) = (core_arithmetic_prop_lem_8 s x).move g' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.mvpoly_poly_eq_lem _, fun x _ => by rw [convex_measure_eq_lem_6, convex_measure_eq_lem_6, ideal_eq_lem_112]⟩
  | insert j s hj ih =>
    have hds := hd.subset (Finset.subset_insert j s)
    have hdj := disjoint_prop_lem_28 hj hd
    have h_ne_zero_hyp_298 := hg j (Finset.mem_insert_self j s)
    obtain ⟨g', hg', hx⟩ := ih hds fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.biUnion_insert]
    refine ⟨g j * g', (h_ne_zero_hyp_298.mono Finset.subset_union_left).mul (hg'.mono Finset.subset_union_right), fun x h => ?_⟩
    have hs : ∀ i ∈ s, (x i).ConvexMeasureNs1992 (A i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h_prod_mem_hyp_4 := (convex_measure_prop_of_disjoint_lem_14 s x A hs hds).move hg'.convex_measure_eq_lem_6970.1 hg'.convex_measure_eq_lem_6970.2
    rw [convex_measure_eq_lem_114, convex_measure_eq_lem_114, hx x hs, move_mul, move_add, move_add,
      (h j (Finset.mem_insert_self j s)).convex_measure_eq_of_disjoint_lem_18 hg' hdj.symm, h_prod_mem_hyp_4.convex_measure_eq_of_disjoint_lem_18 h_ne_zero_hyp_298 hdj]

end ConvexMeasureNs406

structure CoreArithmeticModelNs6 (Q : ConvexMeasureNs406 N → Prop) : Prop where
  plus : ∀ {x}, Q x → x.CombinatoricsGraphNs34
  zero : Q ConvexMeasureNs406.mvpoly_poly_eq_lem_20
  scale : ∀ {x} {ξ : ℝ}, Q x → 0 < ξ → Q (x.tensorLiouvilleDef_6 ξ)
  add : ∀ {x x' I I'}, Q x → Q x' → x.ConvexMeasureNs1992 I → x'.ConvexMeasureNs1992 I' → Disjoint I I' → Q (x.add x')
  move : ∀ {x g}, Q x → ConvexMeasureNs1526 g → Q (x.move g)
theorem convex_measure_eq_lem_2768 : CoreArithmeticModelNs6 (ConvexMeasureNs406.Chain2 : ConvexMeasureNs406 N → Prop) := by
  refine ⟨And.left, ConvexMeasureNs406.convex_measure_lt_lem_286 (I := ∅) le_top, fun h hξ => ⟨h.1.imp fun _ h => h.tensorLiouvilleDef_6 hξ, fun t ht => ?_⟩,
    fun hx hx' h h' hd => ⟨⟨_, h.add h' hd⟩, fun t ht => ?_⟩, fun h hg => ⟨h.1.move hg, fun t ht => ?_⟩⟩
  · exact h.2 _ ((CombinatoricsGraphNs306.combinatorics_graph_iff_lem_194 hξ).2 ht)
  · rw [ConvexMeasureNs406.add, ite_eq_left ht, hx.2 t ht, hx'.2 t ht, sup_idem]
  · rw [ConvexMeasureNs406.move, h.2 t ht, CombinatoricsGraphNs306.combinatorics_graph_eq_lem_2452]
theorem convex_measure_eq_lem_7592 : CoreArithmeticModelNs6 (ConvexMeasureNs406.CombinatoricsGraphNs34 : ConvexMeasureNs406 N → Prop) :=
  ⟨id, ⟨∅, ConvexMeasureNs406.combinatorics_graph_prop_lem_654⟩, fun h hξ => h.imp fun _ h => h.tensorLiouvilleDef_6 hξ, fun _ _ h h' hd => ⟨_, h.add h' hd⟩,
    fun h hg => h.move hg⟩

namespace ConvexMeasureNs406
variable {I : Finset CombinatoricsGraphNs16} {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16}
def convexMeasureDef_762 (l : List (ConvexMeasureNs406 CombinatoricsGraphNs16)) : ConvexMeasureNs406 CombinatoricsGraphNs16 := l.foldr ConvexMeasureNs406.add ConvexMeasureNs406.mvpoly_poly_eq_lem_20
theorem abs_lt_lem_82 {n : ℕ} (x : Fin n → ConvexMeasureNs406 CombinatoricsGraphNs16) : convexMeasureDef_762 (List.ofFn x) = core_arithmetic_prop_lem_8 Finset.univ x := by
  induction n with
  | zero => exact (convex_measure_eq_lem_6 x).symm
  | succ n ih =>
    rw [List.ofFn_succ, convexMeasureDef_762, List.foldr_cons, ← convexMeasureDef_762, ih, Fin.univ_succ]
    funext t
    simp only [core_arithmetic_prop_lem_8, add, Finset.sup_cons, Finset.inf_cons, Finset.sup_map, Finset.inf_map]
    split_ifs <;> rfl
theorem ConvexMeasureNs1992.IsSumEqPred (h : x.ConvexMeasureNs1992 I) (c : ℕ) : (x.IsSumEqPred c).ConvexMeasureNs1992 (I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c)) := by
  obtain ⟨g, h₁, h₂, hg⟩ := convex_measure_eq_lem_6410 c I
  exact hg x h ▸ h.move h₁ h₂
theorem convex_measure_eq_lem_2200 (c : ℕ) : (mvpoly_poly_eq_lem_20 : ConvexMeasureNs406 CombinatoricsGraphNs16).IsSumEqPred c = mvpoly_poly_eq_lem_20 := by
  obtain ⟨g, -, -, hg⟩ := convex_measure_eq_lem_6410 c ∅
  rw [hg _ combinatorics_graph_prop_lem_654, combinatorics_graph_eq_lem_5764]
theorem disjoint_eq_lem_58 (c : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (x : ConvexMeasureNs406 CombinatoricsGraphNs16) : (x.tensorLiouvilleDef_6 ξ).IsSumEqPred c = (x.IsSumEqPred c).tensorLiouvilleDef_6 ξ := by
  funext t
  simp only [IsSumEqPred, tensorLiouvilleDef_6, CombinatoricsGraphNs306.combinatorics_graph_iff_lem_194 hξ]
theorem convex_measure_eq_of_disjoint_lem_46 (c : ℕ) {I' : Finset CombinatoricsGraphNs16} (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I') (hd : Disjoint I I') :
    (x.add x').IsSumEqPred c = (x.IsSumEqPred c).add (x'.IsSumEqPred c) := by
  obtain ⟨g, -, -, hg⟩ := convex_measure_eq_lem_6410 c (I ∪ I')
  rw [hg _ (h.add h' hd), hg _ (h.convex_measure_eq_lem_60 Finset.subset_union_left),
    hg _ (h'.convex_measure_eq_lem_60 Finset.subset_union_right), move_add]
end ConvexMeasureNs406

structure ConvexMeasureNs2000 (m : ℕ) where
  I : Fin m → Finset CombinatoricsGraphNs16
  lin_indep_submodule_disjoint_exists_lem : Pairwise fun j j' => Disjoint (I j) (I j')
  q : Fin m → ℕ
  pos : ∀ j, 0 < q j
  g : ∀ j, Fin (q j) → SchemesCurvesNs400 CombinatoricsGraphNs16
  I' : ∀ j, Fin (q j) → Finset CombinatoricsGraphNs16
  core_arithmetic_exists_lem_1016 : ∀ j k, ConvexMeasureNs106.move (g j k).1 (coreArithmeticDef_826 (I j)) = coreArithmeticDef_826 (I' j k)
  prop_fld_552 : ∀ j k, ConvexMeasureNs106.move (g j k).1 (IsTensorLiouvilleLtPred (I j)) = IsTensorLiouvilleLtPred (I' j k)
  val_fld_254 : Pairwise fun a b : Σ j, Fin (q j) => Disjoint (I' a.1 a.2) (I' b.1 b.2)

def ConvexMeasureNs2000.pow {m : ℕ} (c : ConvexMeasureNs2000 m) (x : Fin m → ConvexMeasureNs406 CombinatoricsGraphNs16) : ConvexMeasureNs406 CombinatoricsGraphNs16 :=
  ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn fun j =>
    (ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn fun k => (x j).move (c.g j k).1)).tensorLiouvilleDef_6 (1 / √(c.q j)))

namespace ConvexMeasureNs2000
variable {m : ℕ} (c : ConvexMeasureNs2000 m) {x : Fin m → ConvexMeasureNs406 CombinatoricsGraphNs16}
private theorem log_lt_of_prime_lem (j : Fin m) : 0 < 1 / √(c.q j : ℝ) :=
  one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))
theorem convex_measure_eq_lem_7032 (h : ∀ j, (x j).ConvexMeasureNs1992 (c.I j)) : (c.pow x).CombinatoricsGraphNs34 ∧ (ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn x)).CombinatoricsGraphNs34 := by
  simp only [pow, ConvexMeasureNs406.abs_lt_lem_82]
  refine ⟨⟨_, ConvexMeasureNs406.convex_measure_prop_of_disjoint_lem_14 _ _ (fun j => Finset.univ.biUnion (c.I' j)) (fun j _ => ?_) fun j _ j' _ ne => ?_⟩,
    ⟨_, ConvexMeasureNs406.convex_measure_prop_of_disjoint_lem_14 _ _ c.I (fun j _ => h j) fun _ _ _ _ ne => c.lin_indep_submodule_disjoint_exists_lem ne⟩⟩
  · refine (ConvexMeasureNs406.convex_measure_prop_of_disjoint_lem_14 _ _ _ (fun k _ => (h j).move (c.core_arithmetic_exists_lem_1016 j k) (c.prop_fld_552 j k)) fun k _ k' _ ne => ?_).tensorLiouvilleDef_6
      (c.log_lt_of_prime_lem j)
    exact c.val_fld_254 (i := ⟨j, k⟩) (j := ⟨j, k'⟩) fun e => ne (by simpa using e)
  · refine (Finset.disjoint_biUnion_left _ _ _).2 fun k _ => (Finset.disjoint_biUnion_right _ _ _).2 fun k' _ => ?_
    exact c.val_fld_254 (i := ⟨j, k⟩) (j := ⟨j', k'⟩) fun e => ne (congrArg Sigma.fst e)
theorem convex_measure_eq_lem_2150 {ξ : ℝ} (hξ : 0 < ξ) (x : Fin m → ConvexMeasureNs406 CombinatoricsGraphNs16) :
    c.pow (fun j => (x j).tensorLiouvilleDef_6 ξ) = (c.pow x).tensorLiouvilleDef_6 ξ ∧
      ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn fun j => (x j).tensorLiouvilleDef_6 ξ) = (ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn x)).tensorLiouvilleDef_6 ξ := by
  simp only [pow, ConvexMeasureNs406.abs_lt_lem_82, ConvexMeasureNs406.convex_measure_eq_lem_5404, ConvexMeasureNs406.convex_measure_eq_lem_512 _ _ hξ, ConvexMeasureNs406.disjoint_exists_lem_54 _ ξ, and_self]
theorem convex_measure_eq_lem_78 : c.pow (fun _ => ConvexMeasureNs406.mvpoly_poly_eq_lem_20) = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 ∧
    ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn fun _ : Fin m => ConvexMeasureNs406.mvpoly_poly_eq_lem_20) = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 := by
  simp only [pow, ConvexMeasureNs406.abs_lt_lem_82, ConvexMeasureNs406.combinatorics_graph_eq_lem_5764, ConvexMeasureNs406.sum_ne_zero_lem, ConvexMeasureNs406.convex_measure_lt_lem_300 (c.log_lt_of_prime_lem _),
    and_self]
end ConvexMeasureNs2000

structure ConvexMeasureNs1854 where
  s : Finset ℕ
  w : ℕ → ℝ
  pos : ∀ c ∈ s, 0 < w c
  sq : ∑ c ∈ s, w c ^ 2 = 1

namespace ConvexMeasureNs1854
variable (W : ConvexMeasureNs1854) {I I' : Finset CombinatoricsGraphNs16} {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16}
def MatrixLinearNs98 (x : ConvexMeasureNs406 CombinatoricsGraphNs16) : ConvexMeasureNs406 CombinatoricsGraphNs16 := ConvexMeasureNs406.core_arithmetic_prop_lem_8 W.s fun c => (x.IsSumEqPred c).tensorLiouvilleDef_6 (W.w c)
def core_arithmetic_le_lem_6 (I : Finset CombinatoricsGraphNs16) : Finset CombinatoricsGraphNs16 := W.s.biUnion fun c => I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c)
private theorem disjoint_eq_lem_60 (I : Finset CombinatoricsGraphNs16) :
    (W.s : Set ℕ).PairwiseDisjoint fun c => I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c) := fun c _ c' _ ne => by
  refine Finset.disjoint_left.2 fun n hn hn' => ?_
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hn
  obtain ⟨b, -, e⟩ := Finset.mem_image.1 hn'
  exact ne (CombinatoricsGraphNs16.matrix_linear_iff_lem_848 e).1.symm
theorem disjoint_eq_lem_48 (h : x.ConvexMeasureNs1992 I) : (W.MatrixLinearNs98 x).ConvexMeasureNs1992 (W.core_arithmetic_le_lem_6 I) :=
  ConvexMeasureNs406.convex_measure_prop_of_disjoint_lem_14 _ _ _ (fun c hc => (h.IsSumEqPred c).tensorLiouvilleDef_6 (W.pos c hc)) (W.disjoint_eq_lem_60 I)
theorem disjoint_zmod_eq_lem_2 (h : Disjoint I I') : Disjoint (W.core_arithmetic_le_lem_6 I) (W.core_arithmetic_le_lem_6 I') := by
  refine Finset.disjoint_left.2 fun n hn hn' => ?_
  simp only [core_arithmetic_le_lem_6, Finset.mem_biUnion, Finset.mem_image] at hn hn'
  obtain ⟨c, -, a, ha, rfl⟩ := hn
  obtain ⟨c', -, b, hb, e⟩ := hn'
  exact Finset.disjoint_left.1 h ha ((CombinatoricsGraphNs16.matrix_linear_iff_lem_848 e).2 ▸ hb)
theorem mvpoly_poly_submodule_eq_zero_lem_2 : W.MatrixLinearNs98 ConvexMeasureNs406.mvpoly_poly_eq_lem_20 = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 :=
  (ConvexMeasureNs406.convex_measure_eq_lem_74 fun c hc => by rw [ConvexMeasureNs406.convex_measure_eq_lem_2200, ConvexMeasureNs406.convex_measure_lt_lem_300 (W.pos c hc)]).trans
    (ConvexMeasureNs406.sum_ne_zero_lem W.s)
theorem disjoint_eq_lem_32 {ξ : ℝ} (hξ : 0 < ξ) (x : ConvexMeasureNs406 CombinatoricsGraphNs16) : W.MatrixLinearNs98 (x.tensorLiouvilleDef_6 ξ) = (W.MatrixLinearNs98 x).tensorLiouvilleDef_6 ξ :=
  (ConvexMeasureNs406.convex_measure_eq_lem_74 fun c _ => by rw [ConvexMeasureNs406.disjoint_eq_lem_58 c hξ, ConvexMeasureNs406.disjoint_exists_lem_54]).trans (ConvexMeasureNs406.convex_measure_eq_lem_512 W.s _ hξ)
theorem convex_measure_eq_of_disjoint_lem_70 (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I') (hd : Disjoint I I') :
    W.MatrixLinearNs98 (x.add x') = (W.MatrixLinearNs98 x).add (W.MatrixLinearNs98 x') :=
  (ConvexMeasureNs406.convex_measure_eq_lem_74 fun c hc => by rw [ConvexMeasureNs406.convex_measure_eq_of_disjoint_lem_46 c h h' hd, ConvexMeasureNs406.combinatorics_graph_eq_lem_1658 (W.pos c hc)]).trans
    (ConvexMeasureNs406.convex_measure_eq_lem_48 W.s _ _)
theorem artin_galois_eq_lem_5160 {g : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)} (hg : Renaming g I) :
    ∃ g', ConvexMeasureNs1526 g' ∧ ∀ x : ConvexMeasureNs406 CombinatoricsGraphNs16, x.ConvexMeasureNs1992 I → W.MatrixLinearNs98 (x.move g) = (W.MatrixLinearNs98 x).move g' := by
  choose r h₁ h₂ hr using fun c => convex_measure_eq_lem_6410 c I
  obtain ⟨g', hg', hsum⟩ := ConvexMeasureNs406.convex_measure_mem_of_disjoint_lem W.s _ (W.disjoint_eq_lem_60 I)
    (fun c => (r c).1 * g * (r c).1⁻¹) fun c _ => CombinatoricsGraphNs306.combinatorics_graph_prop_lem_1588 hg (h₁ c) (h₂ c)
  refine ⟨g', ⟨_, hg'⟩, fun x hx => ?_⟩
  rw [MatrixLinearNs98, MatrixLinearNs98, ← hsum _ fun c hc => (hx.IsSumEqPred c).tensorLiouvilleDef_6 (W.pos c hc)]
  refine ConvexMeasureNs406.convex_measure_eq_lem_74 fun c _ => ?_
  rw [ConvexMeasureNs406.convex_measure_eq_lem_5404, hr c _ (hx.move hg.convex_measure_eq_lem_6970.1 hg.convex_measure_eq_lem_6970.2), hr c x hx, ← ConvexMeasureNs406.move_mul,
    ← ConvexMeasureNs406.move_mul, inv_mul_cancel_right]
end ConvexMeasureNs1854

end PlacedTensorLiouville
