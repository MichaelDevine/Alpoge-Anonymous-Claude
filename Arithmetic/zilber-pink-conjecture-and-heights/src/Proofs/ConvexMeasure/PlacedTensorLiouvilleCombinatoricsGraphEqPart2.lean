module
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart34
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMonoPart2
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs306FiniteCombinatoricsGraphLt
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs306ConvexMeasureNs504Part2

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
theorem combinatorics_graph_eq_zero_lem_530 (I : Finset N) : artinGaloisDef_934 I (⊤ : ConvexMeasureNs106 N) = 0 := CombinatoricsGraphNs306.combinatorics_graph_eq_zero_lem_530 I
theorem combinatorics_graph_eq_zero_lem_470 (I : Finset N) {Y Y' : ConvexMeasureNs106 N} (h : Y ≤ Y') : artinGaloisDef_934 I Y' ≤ artinGaloisDef_934 I Y := CombinatoricsGraphNs306.combinatorics_graph_eq_zero_lem_470 I h
theorem log_le_lem_810 (I : Finset N) (Y : ConvexMeasureNs106 N) : 0 ≤ artinGaloisDef_934 I Y := (combinatorics_graph_eq_zero_lem_530 I).symm.le.trans (combinatorics_graph_eq_zero_lem_470 I le_top)
theorem combinatorics_graph_eq_lem_1228 {I : Finset N} {Y Y' : ConvexMeasureNs106 N} (hY : Y.ArtinGaloisNs2186 I) (h : Y ≤ Y') (e : artinGaloisDef_934 I Y ≤ artinGaloisDef_934 I Y') :
    Y = Y' := CombinatoricsGraphNs306.combinatorics_graph_eq_lem_1228 hY h e
theorem combinatorics_graph_eq_lem_4932 {I I' : Finset N} (h : I ⊆ I') {Y : ConvexMeasureNs106 N} (hY : Y.ArtinGaloisNs2186 I) : artinGaloisDef_934 I' Y = artinGaloisDef_934 I Y :=
  CombinatoricsGraphNs306.combinatorics_graph_eq_lem_4932 h hY
theorem combinatorics_graph_eq_of_disjoint_lem_6 {I I' : Finset N} (h : Disjoint I I') {Y Y' : ConvexMeasureNs106 N} (hY : Y.ArtinGaloisNs2186 I)
    (hY' : Y'.ArtinGaloisNs2186 I') : artinGaloisDef_934 (I ∪ I') (Y ⊓ Y') = artinGaloisDef_934 I Y + artinGaloisDef_934 I' Y' := CombinatoricsGraphNs306.combinatorics_graph_eq_of_disjoint_lem_6 h hY hY'

namespace ConvexMeasureNs406
open CombinatoricsGraphNs306
variable {I I' : Finset N} {x x' y : ConvexMeasureNs406 N}
theorem ConvexMeasureNs1992.convex_measure_eq_lem_60 (h : x.ConvexMeasureNs1992 I) (le : I ⊆ I') : x.ConvexMeasureNs1992 I' := CombinatoricsGraphNs422.combinatorics_graph_prop_lem_668 h le
theorem ConvexMeasureNs1992.convex_measure_eq_lem_2 (h : x.ConvexMeasureNs1992 I) (h' : x.ConvexMeasureNs1992 I') : x.ConvexMeasureNs1992 (I ∩ I') := combinatorics_graph_eq_lem_5598 h h'
theorem CoreArithmeticStruct82 {κ : Type} [Finite κ] (x : κ → ConvexMeasureNs406 N) (h : ∀ i, (x i).CombinatoricsGraphNs34) : ∃ I, ∀ i, (x i).ConvexMeasureNs1992 I := by
  have := Fintype.ofFinite κ
  choose I hI using h
  exact ⟨Finset.univ.biUnion I, fun i => (hI i).convex_measure_eq_lem_60 (Finset.subset_biUnion_of_mem I (Finset.mem_univ i))⟩
theorem convex_measure_eq_lem_6660 {Y : ConvexMeasureNs106 N} (h : Y.ArtinGaloisNs2186 I) : (F Y).ConvexMeasureNs1992 I := by
  rw [convex_measure_eq_lem_5782 Y I]; exact (combinatorics_graph_le_lem_1930 h 0 1 zero_le_one).combinatorics_graph_eq_lem_2312
theorem convex_measure_eq_lem_4354 {Y : ConvexMeasureNs106 N} (h : Y.ArtinGaloisNs2186 I) : (ArtinGaloisNs2422 Y I).ConvexMeasureNs1992 I := by
  rw [combinatorics_graph_le_lem_2818 Y I]; exact (combinatorics_graph_le_lem_1930 h (-1) 0 (by norm_num)).combinatorics_graph_eq_lem_2312
theorem combinatorics_graph_prop_lem_654 : (mvpoly_poly_eq_lem_20 : ConvexMeasureNs406 N).ConvexMeasureNs1992 I := CombinatoricsGraphNs422.combinatorics_graph_prop_lem_654.convex_measure_eq_lem_60 (Finset.empty_subset I)
theorem convex_measure_lt_lem_286 {Y : ConvexMeasureNs106 N} (h : Y.ArtinGaloisNs2186 I) : (F Y).Chain2 :=
  ⟨⟨I, convex_measure_eq_lem_6660 h⟩, fun t ht => by simp [F, ht]⟩
theorem ConvexMeasureNs1992.tensorLiouvilleDef_6 (h : x.ConvexMeasureNs1992 I) {ξ : ℝ} (hξ : 0 < ξ) : (x.tensorLiouvilleDef_6 ξ).ConvexMeasureNs1992 I := by
  rw [← combinatorics_graph_eq_lem_180 h, disjoint_eq_lem_40 hξ]
  exact ((combinatorics_graph_prop_lem_30 h).comp (continuous_id.div_const ξ) (fun a b hab => div_le_div_of_nonneg_right hab hξ.le)
    fun t => ⟨t * ξ, by simp [hξ.ne']⟩).combinatorics_graph_eq_lem_2312
theorem ConvexMeasureNs1992.add (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I') (hd : Disjoint I I') : (x.add x').ConvexMeasureNs1992 (I ∪ I') := by
  rw [combinatorics_graph_eq_of_disjoint_lem_2 h h' hd]; exact ((combinatorics_graph_prop_lem_30 h).convex_measure_prop_lem_8 (combinatorics_graph_prop_lem_30 h')).combinatorics_graph_eq_lem_2312
theorem ConvexMeasureNs1992.move (h : x.ConvexMeasureNs1992 I) {g : Equiv.Perm (ConvexMeasureStruct2 N)} (h₁ : (coreArithmeticDef_826 I).move g = coreArithmeticDef_826 I')
    (h₂ : (IsTensorLiouvilleLtPred I).move g = IsTensorLiouvilleLtPred I') : (x.move g).ConvexMeasureNs1992 I' := by
  rw [← combinatorics_graph_eq_lem_180 h, combinatorics_graph_eq_lem_988 h₂]; exact ((combinatorics_graph_prop_lem_30 h).move h₁).combinatorics_graph_eq_lem_2312
theorem CombinatoricsGraphNs34.move (h : x.CombinatoricsGraphNs34) {g : Equiv.Perm (ConvexMeasureStruct2 N)} (hg : ConvexMeasureNs1526 g) : (x.move g).CombinatoricsGraphNs34 := by
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := hg
  exact CombinatoricsGraphNs422.combinatorics_graph_prop_lem_1432 h ⟨J, matrix_eq_zero_lem_168⟩ ⟨J, matrix_eq_zero_lem_168.core_arithmetic_eq_lem_90⟩
theorem ConvexMeasureNs1992.convex_measure_eq_of_disjoint_lem_18 (h : x.ConvexMeasureNs1992 I') {g : Equiv.Perm (ConvexMeasureStruct2 N)} (hg : Renaming g I)
    (hd : Disjoint I I') : x.move g = x := by
  funext t
  show ConvexMeasureNs106.move g (x t) = x t
  rcases lt_or_ge 0 t with ht | ht
  · exact Renaming.convex_measure_eq_of_disjoint_lem_18 hg hd (h.pos t ht)
  · rw [h.neg t ht, ConvexMeasureNs106.convex_measure_eq_lem_182, Renaming.convex_measure_eq_of_disjoint_lem_18 hg hd (combinatorics_graph_eq_lem_1532 x I' t), combinatorics_graph_eq_of_disjoint_lem_34 hg hd]
theorem ConvexMeasureNs1992.lift (h : x.ConvexMeasureNs1992 I) {ϱ : ℝ} (h_lt_hyp_82 : 0 ≤ ϱ) : (x.lift ϱ I).ConvexMeasureNs1992 I := by
  rw [combinatorics_graph_iff_lem_4]
  exact ((combinatorics_graph_prop_lem_30 h).comp (continuous_id.sub continuous_const) (fun a b hab => sub_le_sub_right hab ϱ)
    fun t => ⟨t + ϱ, by simp⟩).combinatorics_graph_eq_lem_2312
theorem ConvexMeasureNs1992.convex_measure_eq_lem_2282 (h : x.ConvexMeasureNs1992 I) : ∀ᶠ ϱ : ℝ in atTop, (x.lift ϱ I).Chain2 := by
  obtain ⟨t₀, ht₀⟩ := h.low
  filter_upwards [eventually_ge_atTop (max 0 (-t₀))] with ϱ h_lt_hyp_82
  refine ⟨⟨I, h.lift (le_of_max_le_left h_lt_hyp_82)⟩, fun t ht => ?_⟩
  have hs : x (t - ϱ) = ⊥ := le_bot_iff.1 (ht₀ ▸ h.mono (by linarith [le_of_max_le_right h_lt_hyp_82]))
  simp only [ConvexMeasureNs406.lift, ht, ↓reduceIte, ConvexMeasureNs406.core_arithmetic_eq_lem_110, hs, bot_sup_eq, combinatorics_graph_le_lem_2908]
theorem add_comm' (x x' : ConvexMeasureNs406 N) : x.add x' = x'.add x := by
  funext t; simp only [ConvexMeasureNs406.add]; rw [sup_comm, inf_comm]
theorem convex_measure_eq_lem_310 (x : ConvexMeasureNs406 N) : x.add mvpoly_poly_eq_lem_20 = x := by
  funext t; simp only [ConvexMeasureNs406.add, CombinatoricsGraphNs422.combinatorics_graph_le_lem]; split_ifs <;> simp
theorem convex_measure_eq_lem_7410 (x : ConvexMeasureNs406 N) : x.tensorLiouvilleDef_6 1 = x := by funext t; simp [ConvexMeasureNs406.tensorLiouvilleDef_6]
theorem core_arithmetic_eq_lem_11424 (ξ val_fld_48 : ℝ) (x : ConvexMeasureNs406 N) : (x.tensorLiouvilleDef_6 val_fld_48).tensorLiouvilleDef_6 ξ = x.tensorLiouvilleDef_6 (ξ * val_fld_48) := by
  funext t; simp only [ConvexMeasureNs406.tensorLiouvilleDef_6, div_div]
theorem convex_measure_lt_lem_300 {ξ : ℝ} (hξ : 0 < ξ) : (mvpoly_poly_eq_lem_20 : ConvexMeasureNs406 N).tensorLiouvilleDef_6 ξ = mvpoly_poly_eq_lem_20 := by
  funext t; simp only [ConvexMeasureNs406.tensorLiouvilleDef_6, CombinatoricsGraphNs422.combinatorics_graph_le_lem, combinatorics_graph_iff_lem_194 hξ]
theorem combinatorics_graph_eq_lem_1658 {ξ : ℝ} (hξ : 0 < ξ) (x x' : ConvexMeasureNs406 N) : (x.add x').tensorLiouvilleDef_6 ξ = (x.tensorLiouvilleDef_6 ξ).add (x'.tensorLiouvilleDef_6 ξ) := by
  funext t; simp only [ConvexMeasureNs406.tensorLiouvilleDef_6, ConvexMeasureNs406.add, combinatorics_graph_iff_lem_194 hξ]
theorem convex_measure_eq_lem_5404 (g : Equiv.Perm (ConvexMeasureStruct2 N)) (ξ : ℝ) (x : ConvexMeasureNs406 N) :
    (x.tensorLiouvilleDef_6 ξ).move g = (x.move g).tensorLiouvilleDef_6 ξ := rfl
theorem move_add (g : Equiv.Perm (ConvexMeasureStruct2 N)) (x x' : ConvexMeasureNs406 N) :
    (x.add x').move g = (x.move g).add (x'.move g) := by
  funext t; simp only [ConvexMeasureNs406.move, ConvexMeasureNs406.add]; split_ifs <;> simp only [ConvexMeasureNs106.convex_measure_iff_lem_254, ConvexMeasureNs106.convex_measure_eq_lem_182]
theorem combinatorics_graph_eq_lem_5764 (g : Equiv.Perm (ConvexMeasureStruct2 N)) : (mvpoly_poly_eq_lem_20 : ConvexMeasureNs406 N).move g = mvpoly_poly_eq_lem_20 := by
  funext t; simp only [ConvexMeasureNs406.move, CombinatoricsGraphNs422.combinatorics_graph_le_lem]; split_ifs <;> simp only [combinatorics_graph_eq_lem_2452, disjoint_eq_lem_72]
theorem convex_measure_eq_lem_6484 (g : Equiv.Perm (ConvexMeasureStruct2 N)) (Y : ConvexMeasureNs106 N) : (F Y).move g = F (Y.move g) := by
  funext t; simp only [ConvexMeasureNs406.move, ConvexMeasureNs406.F]; split_ifs <;> simp only [combinatorics_graph_eq_lem_2452, disjoint_eq_lem_72]
theorem ConvexMeasureNs1992.val_eq_zero_of_mvpoly_poly_lem (h : x.ConvexMeasureNs1992 I) : x.lift 0 I = x := by
  rw [combinatorics_graph_iff_lem_4]; simp only [sub_zero]; exact combinatorics_graph_eq_lem_180 h
theorem ConvexMeasureNs1992.convex_measure_eq_lem_108 (h : x.ConvexMeasureNs1992 I) (ϱ h_step_hyp_29182 : ℝ) : (x.lift ϱ I).lift h_step_hyp_29182 I = x.lift (ϱ + h_step_hyp_29182) I := by
  rw [combinatorics_graph_iff_lem_4 h_step_hyp_29182 I, combinatorics_graph_iff_lem_4 ϱ I x, combinatorics_graph_iff_lem_4 (ϱ + h_step_hyp_29182) I x, combinatorics_graph_eq_lem_4194 fun t => combinatorics_graph_eq_lem_1532 x I _]
  congr 1; funext t; simp only [sub_sub, add_comm h_step_hyp_29182 ϱ]
theorem disjoint_le_lem_20 : (ArtinGaloisNs2422 ⊤ I).lift 1 I = (mvpoly_poly_eq_lem_20 : ConvexMeasureNs406 N) := by
  funext t
  simp only [ConvexMeasureNs406.lift, ConvexMeasureNs406.core_arithmetic_eq_lem_110, ConvexMeasureNs406.ArtinGaloisNs2422, CombinatoricsGraphNs422.combinatorics_graph_le_lem]
  split_ifs <;> first | (exfalso; linarith) | (simp [combinatorics_graph_le_lem_2908]; done) |
    simpa using combinatorics_graph_eq_lem_2346 (I := I) (Y := (⊤ : ConvexMeasureNs106 N)) le_top
theorem convex_measure_eq_of_disjoint_lem_26 (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I') (hd : Disjoint I I') {ϱ : ℝ} (h_lt_hyp_82 : 0 ≤ ϱ) :
    (x.add x').lift ϱ (I ∪ I') = (x.lift ϱ I).add (x'.lift ϱ I') := by
  rw [combinatorics_graph_eq_of_disjoint_lem_2 h h' hd, combinatorics_graph_iff_lem_4 ϱ (I ∪ I'), combinatorics_graph_eq_lem_4194 fun t => combinatorics_graph_eq_lem_4990 (combinatorics_graph_eq_lem_1532 x I t) (combinatorics_graph_eq_lem_1532 x' I' t),
    combinatorics_graph_iff_lem_4 ϱ I x, combinatorics_graph_iff_lem_4 ϱ I' x', combinatorics_graph_eq_of_disjoint_lem_46 (fun t => combinatorics_graph_eq_lem_1532 x I _) (fun t => combinatorics_graph_eq_lem_1532 x' I' _) hd]
theorem convex_measure_eq_lem_1484 {ξ : ℝ} (hξ : 0 < ξ) (ϱ : ℝ) (x : ConvexMeasureNs406 N) :
    (x.lift ϱ I).tensorLiouvilleDef_6 ξ = (x.tensorLiouvilleDef_6 ξ).lift (ξ * ϱ) I := by
  funext t
  have e : (t - ξ * ϱ) / ξ = t / ξ - ϱ := by field_simp
  simp only [ConvexMeasureNs406.tensorLiouvilleDef_6, ConvexMeasureNs406.lift, ConvexMeasureNs406.core_arithmetic_eq_lem_110, combinatorics_graph_iff_lem_194 hξ, e]
theorem convex_measure_eq_lem_5066 {g : Equiv.Perm (ConvexMeasureStruct2 N)} (hg : Renaming g I) (ϱ : ℝ) (x : ConvexMeasureNs406 N) :
    (x.lift ϱ I).move g = (x.move g).lift ϱ I := by
  funext t
  simp only [ConvexMeasureNs406.move, ConvexMeasureNs406.lift, ConvexMeasureNs406.core_arithmetic_eq_lem_110]
  split_ifs <;> simp only [ConvexMeasureNs106.convex_measure_eq_lem_182, ConvexMeasureNs106.convex_measure_iff_lem_254, (Renaming.convex_measure_eq_lem_6970 hg).1, (Renaming.convex_measure_eq_lem_6970 hg).2]

def core_arithmetic_prop_lem_8 {J : Type} (s : Finset J) (x : J → ConvexMeasureNs406 N) : ConvexMeasureNs406 N :=
  fun t => if t ≤ 0 then s.sup fun j => x j t else s.inf fun j => x j t
theorem convex_measure_eq_lem_6 {J : Type} (x : J → ConvexMeasureNs406 N) : core_arithmetic_prop_lem_8 ∅ x = mvpoly_poly_eq_lem_20 := by
  funext t; simp only [core_arithmetic_prop_lem_8, Finset.sup_empty, Finset.inf_empty, CombinatoricsGraphNs422.combinatorics_graph_le_lem]
theorem convex_measure_eq_lem_114 {J : Type} [DecidableEq J] (s : Finset J) (j : J) (x : J → ConvexMeasureNs406 N) :
    core_arithmetic_prop_lem_8 (insert j s) x = (x j).add (core_arithmetic_prop_lem_8 s x) := by
  funext t; simp only [core_arithmetic_prop_lem_8, ConvexMeasureNs406.add, Finset.sup_insert, Finset.inf_insert]; split_ifs <;> rfl
private theorem disjoint_prop_lem_28 {J : Type} [DecidableEq J] {s : Finset J} {j : J} {A : J → Finset N}
    (hj : j ∉ s) (hd : ((insert j s : Finset J) : Set J).PairwiseDisjoint A) : Disjoint (A j) (s.biUnion A) :=
  (Finset.disjoint_biUnion_right _ _ _).2 fun i hi =>
    hd (by simp) (by simp [hi]) fun e => hj (e ▸ hi)
theorem convex_measure_prop_of_disjoint_lem_14 {J : Type} (s : Finset J) (x : J → ConvexMeasureNs406 N) (A : J → Finset N) (h : ∀ j ∈ s, (x j).ConvexMeasureNs1992 (A j))
    (hd : (s : Set J).PairwiseDisjoint A) : (core_arithmetic_prop_lem_8 s x).ConvexMeasureNs1992 (s.biUnion A) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [convex_measure_eq_lem_6]; exact combinatorics_graph_prop_lem_654
  | insert j s hj ih =>
    rw [convex_measure_eq_lem_114, Finset.biUnion_insert]
    exact (h j (by simp)).add (ih (fun i hi => h i (by simp [hi]))
      (hd.subset (by simp))) (disjoint_prop_lem_28 hj hd)
private theorem convex_measure_eq_lem_74 {J : Type} {s : Finset J} {x y : J → ConvexMeasureNs406 N} (h : ∀ j ∈ s, x j = y j) :
    core_arithmetic_prop_lem_8 s x = core_arithmetic_prop_lem_8 s y := by
  funext t; simp only [core_arithmetic_prop_lem_8]; rw [Finset.sup_congr rfl fun j hj => congrFun (h j hj) t,
    Finset.inf_congr rfl fun j hj => congrFun (h j hj) t]
private theorem sum_ne_zero_lem {J : Type} (s : Finset J) : core_arithmetic_prop_lem_8 s (fun _ => (mvpoly_poly_eq_lem_20 : ConvexMeasureNs406 N)) = mvpoly_poly_eq_lem_20 := by
  funext t; simp only [core_arithmetic_prop_lem_8, CombinatoricsGraphNs422.combinatorics_graph_le_lem]; split_ifs <;> simp
private theorem convex_measure_eq_lem_512 {J : Type} (s : Finset J) (x : J → ConvexMeasureNs406 N) {ξ : ℝ} (hξ : 0 < ξ) :
    core_arithmetic_prop_lem_8 s (fun j => (x j).tensorLiouvilleDef_6 ξ) = (core_arithmetic_prop_lem_8 s x).tensorLiouvilleDef_6 ξ := by
  funext t; simp only [core_arithmetic_prop_lem_8, ConvexMeasureNs406.tensorLiouvilleDef_6, combinatorics_graph_iff_lem_194 hξ]
private theorem convex_measure_eq_lem_48 {J : Type} (s : Finset J) (x y : J → ConvexMeasureNs406 N) :
    core_arithmetic_prop_lem_8 s (fun j => (x j).add (y j)) = (core_arithmetic_prop_lem_8 s x).add (core_arithmetic_prop_lem_8 s y) := by
  funext t; simp only [core_arithmetic_prop_lem_8, ConvexMeasureNs406.add]
  split_ifs
  · exact Finset.sup_sup
  · exact Finset.inf_inf
private theorem disjoint_exists_lem_54 (ξ val_fld_48 : ℝ) (x : ConvexMeasureNs406 N) : (x.tensorLiouvilleDef_6 val_fld_48).tensorLiouvilleDef_6 ξ = (x.tensorLiouvilleDef_6 ξ).tensorLiouvilleDef_6 val_fld_48 := by
  rw [core_arithmetic_eq_lem_11424, core_arithmetic_eq_lem_11424, mul_comm]
private theorem convex_measure_mem_of_disjoint_lem {J : Type} (s : Finset J) (A : J → Finset N)
    (hd : (s : Set J).PairwiseDisjoint A) (g : J → Equiv.Perm (ConvexMeasureStruct2 N)) (hg : ∀ j ∈ s, Renaming (g j) (A j)) :
    ∃ g', Renaming g' (s.biUnion A) ∧ ∀ x : J → ConvexMeasureNs406 N, (∀ j ∈ s, (x j).ConvexMeasureNs1992 (A j)) →
      core_arithmetic_prop_lem_8 s (fun j => (x j).move (g j)) = (core_arithmetic_prop_lem_8 s x).move g' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.mvpoly_poly_eq_lem _, fun x _ => by rw [convex_measure_eq_lem_6, convex_measure_eq_lem_6, ConvexMeasureNs406.ideal_eq_lem_112]⟩
  | insert j s hj ih =>
    obtain ⟨g'', h_step_hyp_62804, e⟩ := ih (hd.subset (by simp)) fun i hi => hg i (by simp [hi])
    have hdj := disjoint_prop_lem_28 hj hd
    have h_ne_zero_hyp_298 := hg j (by simp)
    rw [Finset.biUnion_insert]
    refine ⟨g j * g'', (h_ne_zero_hyp_298.mono Finset.subset_union_left).mul (h_step_hyp_62804.mono Finset.subset_union_right),
      fun x hx => ?_⟩
    have hS := convex_measure_prop_of_disjoint_lem_14 s x A (fun i hi => hx i (by simp [hi])) (hd.subset (by simp))
    have hxj := hx j (by simp)
    rw [convex_measure_eq_lem_114, convex_measure_eq_lem_114, e x fun i hi => hx i (by simp [hi]), ConvexMeasureNs406.move_mul, move_add,
      hxj.convex_measure_eq_of_disjoint_lem_18 h_step_hyp_62804 hdj.symm, move_add,
      (hS.move (Renaming.convex_measure_eq_lem_6970 h_step_hyp_62804).1 (Renaming.convex_measure_eq_lem_6970 h_step_hyp_62804).2).convex_measure_eq_of_disjoint_lem_18 h_ne_zero_hyp_298 hdj]

end ConvexMeasureNs406

structure CoreArithmeticModelNs6 (Q : ConvexMeasureNs406 N → Prop) : Prop where
  plus : ∀ {x}, Q x → x.CombinatoricsGraphNs34
  zero : Q ConvexMeasureNs406.mvpoly_poly_eq_lem_20
  scale : ∀ {x} {ξ : ℝ}, Q x → 0 < ξ → Q (x.tensorLiouvilleDef_6 ξ)
  add : ∀ {x x' I I'}, Q x → Q x' → x.ConvexMeasureNs1992 I → x'.ConvexMeasureNs1992 I' → Disjoint I I' → Q (x.add x')
  move : ∀ {x g}, Q x → ConvexMeasureNs1526 g → Q (x.move g)
theorem convex_measure_eq_lem_2768 : CoreArithmeticModelNs6 (ConvexMeasureNs406.Chain2 : ConvexMeasureNs406 N → Prop) where
  plus h := h.1
  zero := ConvexMeasureNs406.convex_measure_lt_lem_286 (I := ∅) le_top
  scale {x ξ} h hξ := ⟨h.1.elim fun I hI => ⟨I, hI.tensorLiouvilleDef_6 hξ⟩, fun t ht =>
    h.2 _ ((CombinatoricsGraphNs306.combinatorics_graph_iff_lem_194 hξ).2 ht)⟩
  add h h' hI hI' hd := ⟨⟨_, hI.add hI' hd⟩, fun t ht => by simp [ConvexMeasureNs406.add, ht, h.2 t ht, h'.2 t ht]⟩
  move h hg := ⟨h.1.move hg, fun t ht => by simp [ConvexMeasureNs406.move, h.2 t ht, CombinatoricsGraphNs306.combinatorics_graph_eq_lem_2452]⟩
theorem convex_measure_eq_lem_7592 : CoreArithmeticModelNs6 (ConvexMeasureNs406.CombinatoricsGraphNs34 : ConvexMeasureNs406 N → Prop) where
  plus h := h
  zero := ⟨∅, ConvexMeasureNs406.combinatorics_graph_prop_lem_654⟩
  scale h hξ := h.elim fun I hI => ⟨I, hI.tensorLiouvilleDef_6 hξ⟩
  add _ _ hI hI' hd := ⟨_, hI.add hI' hd⟩
  move h hg := h.move hg

namespace ConvexMeasureNs406
variable {I : Finset CombinatoricsGraphNs16} {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16}
def convexMeasureDef_762 (l : List (ConvexMeasureNs406 CombinatoricsGraphNs16)) : ConvexMeasureNs406 CombinatoricsGraphNs16 := l.foldr ConvexMeasureNs406.add ConvexMeasureNs406.mvpoly_poly_eq_lem_20
theorem abs_lt_lem_82 {n : ℕ} (x : Fin n → ConvexMeasureNs406 CombinatoricsGraphNs16) : convexMeasureDef_762 (List.ofFn x) = core_arithmetic_prop_lem_8 Finset.univ x := by
  induction n with
  | zero => simp [convexMeasureDef_762, convex_measure_eq_lem_6]
  | succ n ih =>
    rw [List.ofFn_succ]
    show (x 0).add (convexMeasureDef_762 (List.ofFn fun i => x i.succ)) = _
    rw [ih, Fin.univ_succ, Finset.cons_eq_insert, convex_measure_eq_lem_114]
    congr 1; funext t; simp only [core_arithmetic_prop_lem_8, Finset.sup_map, Finset.inf_map]; rfl
theorem ConvexMeasureNs1992.IsSumEqPred (h : x.ConvexMeasureNs1992 I) (c : ℕ) : (x.IsSumEqPred c).ConvexMeasureNs1992 (I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c)) := by
  obtain ⟨g, h₁, h₂, h₃⟩ := convex_measure_eq_lem_6410 c I
  rw [h₃ x h]; exact h.move h₁ h₂
theorem convex_measure_eq_lem_2200 (c : ℕ) : (mvpoly_poly_eq_lem_20 : ConvexMeasureNs406 CombinatoricsGraphNs16).IsSumEqPred c = mvpoly_poly_eq_lem_20 := by
  obtain ⟨g, -, -, h₃⟩ := convex_measure_eq_lem_6410 c ∅
  rw [h₃ _ CombinatoricsGraphNs422.combinatorics_graph_prop_lem_654, combinatorics_graph_eq_lem_5764]
theorem disjoint_eq_lem_58 (c : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (x : ConvexMeasureNs406 CombinatoricsGraphNs16) : (x.tensorLiouvilleDef_6 ξ).IsSumEqPred c = (x.IsSumEqPred c).tensorLiouvilleDef_6 ξ := by
  funext t; simp only [ConvexMeasureNs406.IsSumEqPred, ConvexMeasureNs406.tensorLiouvilleDef_6, CombinatoricsGraphNs306.combinatorics_graph_iff_lem_194 hξ]
theorem convex_measure_eq_of_disjoint_lem_46 (c : ℕ) {I' : Finset CombinatoricsGraphNs16} (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I') (hd : Disjoint I I') :
    (x.add x').IsSumEqPred c = (x.IsSumEqPred c).add (x'.IsSumEqPred c) := by
  obtain ⟨g, -, -, h₃⟩ := convex_measure_eq_lem_6410 c (I ∪ I')
  rw [h₃ _ (h.add h' hd), h₃ _ (h.convex_measure_eq_lem_60 Finset.subset_union_left),
    h₃ _ (h'.convex_measure_eq_lem_60 Finset.subset_union_right), move_add]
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
open ConvexMeasureNs406
variable {m : ℕ} (c : ConvexMeasureNs2000 m) {x : Fin m → ConvexMeasureNs406 CombinatoricsGraphNs16}
private theorem log_lt_of_prime_lem (j : Fin m) : 0 < 1 / √(c.q j : ℝ) :=
  one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))
theorem convex_measure_eq_lem_7032 (h : ∀ j, (x j).ConvexMeasureNs1992 (c.I j)) : (c.pow x).CombinatoricsGraphNs34 ∧ (ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn x)).CombinatoricsGraphNs34 := by
  refine ⟨⟨Finset.univ.biUnion fun j => Finset.univ.biUnion (c.I' j), ?_⟩, ⟨Finset.univ.biUnion c.I, ?_⟩⟩
  · rw [ConvexMeasureNs2000.pow, abs_lt_lem_82]
    refine convex_measure_prop_of_disjoint_lem_14 _ _ (fun j => Finset.univ.biUnion (c.I' j)) (fun j _ => ?_) ?_
    · rw [abs_lt_lem_82]
      exact (convex_measure_prop_of_disjoint_lem_14 _ _ _ (fun k _ => (h j).move (c.core_arithmetic_exists_lem_1016 j k) (c.prop_fld_552 j k))
        fun k _ k' _ hk => @c.val_fld_254 ⟨j, k⟩ ⟨j, k'⟩ fun e => hk (eq_of_heq (Sigma.mk.inj_iff.1 e).2)).tensorLiouvilleDef_6
          (c.log_lt_of_prime_lem j)
    · intro j _ j' _ hj
      simp only [Function.onFun, Finset.disjoint_biUnion_left, Finset.disjoint_biUnion_right]
      exact fun k _ k' _ => @c.val_fld_254 ⟨j, k'⟩ ⟨j', k⟩ fun e => hj (congrArg Sigma.fst e)
  · rw [abs_lt_lem_82]; exact convex_measure_prop_of_disjoint_lem_14 _ _ c.I (fun j _ => h j) fun j _ j' _ hj => c.lin_indep_submodule_disjoint_exists_lem hj
theorem convex_measure_eq_lem_2150 {ξ : ℝ} (hξ : 0 < ξ) (x : Fin m → ConvexMeasureNs406 CombinatoricsGraphNs16) :
    c.pow (fun j => (x j).tensorLiouvilleDef_6 ξ) = (c.pow x).tensorLiouvilleDef_6 ξ ∧
      ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn fun j => (x j).tensorLiouvilleDef_6 ξ) = (ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn x)).tensorLiouvilleDef_6 ξ := by
  refine ⟨?_, by rw [abs_lt_lem_82, abs_lt_lem_82, convex_measure_eq_lem_512 _ _ hξ]⟩
  simp only [ConvexMeasureNs2000.pow, abs_lt_lem_82]
  rw [← convex_measure_eq_lem_512 _ _ hξ]
  refine convex_measure_eq_lem_74 fun j _ => ?_
  rw [disjoint_exists_lem_54 ξ, ← convex_measure_eq_lem_512 _ _ hξ]; rfl
theorem convex_measure_eq_lem_78 : c.pow (fun _ => ConvexMeasureNs406.mvpoly_poly_eq_lem_20) = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 ∧
    ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn fun _ : Fin m => ConvexMeasureNs406.mvpoly_poly_eq_lem_20) = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 := by
  refine ⟨?_, by rw [abs_lt_lem_82, sum_ne_zero_lem]⟩
  simp only [ConvexMeasureNs2000.pow, abs_lt_lem_82, combinatorics_graph_eq_lem_5764, sum_ne_zero_lem]
  rw [convex_measure_eq_lem_74 fun j _ => convex_measure_lt_lem_300 (c.log_lt_of_prime_lem j), sum_ne_zero_lem]
end ConvexMeasureNs2000

structure ConvexMeasureNs1854 where
  s : Finset ℕ
  w : ℕ → ℝ
  pos : ∀ c ∈ s, 0 < w c
  sq : ∑ c ∈ s, w c ^ 2 = 1

namespace ConvexMeasureNs1854
open ConvexMeasureNs406
variable (W : ConvexMeasureNs1854) {I I' : Finset CombinatoricsGraphNs16} {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16}
def MatrixLinearNs98 (x : ConvexMeasureNs406 CombinatoricsGraphNs16) : ConvexMeasureNs406 CombinatoricsGraphNs16 := ConvexMeasureNs406.core_arithmetic_prop_lem_8 W.s fun c => (x.IsSumEqPred c).tensorLiouvilleDef_6 (W.w c)
def core_arithmetic_le_lem_6 (I : Finset CombinatoricsGraphNs16) : Finset CombinatoricsGraphNs16 := W.s.biUnion fun c => I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c)
private theorem disjoint_eq_lem_60 (I : Finset CombinatoricsGraphNs16) :
    (W.s : Set ℕ).PairwiseDisjoint fun c => I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c) := by
  intro c _ c' _ hc
  simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨n, -, rfl⟩ ⟨n', -, e⟩
  exact hc (CombinatoricsGraphNs16.matrix_linear_iff_lem_848 e).1.symm
theorem disjoint_eq_lem_48 (h : x.ConvexMeasureNs1992 I) : (W.MatrixLinearNs98 x).ConvexMeasureNs1992 (W.core_arithmetic_le_lem_6 I) :=
  convex_measure_prop_of_disjoint_lem_14 _ _ _ (fun c hc => (h.IsSumEqPred c).tensorLiouvilleDef_6 (W.pos c hc)) (W.disjoint_eq_lem_60 I)
theorem disjoint_zmod_eq_lem_2 (h : Disjoint I I') : Disjoint (W.core_arithmetic_le_lem_6 I) (W.core_arithmetic_le_lem_6 I') := by
  simp only [core_arithmetic_le_lem_6, Finset.disjoint_left, Finset.mem_biUnion, Finset.mem_image]
  rintro _ ⟨c, -, n, hn, rfl⟩ ⟨c', -, n', hn', e⟩
  exact Finset.disjoint_left.1 h hn ((CombinatoricsGraphNs16.matrix_linear_iff_lem_848 e).2 ▸ hn')
theorem mvpoly_poly_submodule_eq_zero_lem_2 : W.MatrixLinearNs98 ConvexMeasureNs406.mvpoly_poly_eq_lem_20 = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 := by
  rw [MatrixLinearNs98, convex_measure_eq_lem_74 fun c hc => by rw [convex_measure_eq_lem_2200, convex_measure_lt_lem_300 (W.pos c hc)], sum_ne_zero_lem]
theorem disjoint_eq_lem_32 {ξ : ℝ} (hξ : 0 < ξ) (x : ConvexMeasureNs406 CombinatoricsGraphNs16) : W.MatrixLinearNs98 (x.tensorLiouvilleDef_6 ξ) = (W.MatrixLinearNs98 x).tensorLiouvilleDef_6 ξ := by
  rw [MatrixLinearNs98, MatrixLinearNs98, ← convex_measure_eq_lem_512 _ _ hξ]
  exact convex_measure_eq_lem_74 fun c _ => by rw [disjoint_eq_lem_58 c hξ, disjoint_exists_lem_54]
theorem convex_measure_eq_of_disjoint_lem_70 (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I') (hd : Disjoint I I') :
    W.MatrixLinearNs98 (x.add x') = (W.MatrixLinearNs98 x).add (W.MatrixLinearNs98 x') := by
  rw [MatrixLinearNs98, MatrixLinearNs98, MatrixLinearNs98, ← convex_measure_eq_lem_48]
  exact convex_measure_eq_lem_74 fun c hc => by rw [convex_measure_eq_of_disjoint_lem_46 c h h' hd, combinatorics_graph_eq_lem_1658 (W.pos c hc)]
theorem artin_galois_eq_lem_5160 {g : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)} (hg : Renaming g I) :
    ∃ g', ConvexMeasureNs1526 g' ∧ ∀ x : ConvexMeasureNs406 CombinatoricsGraphNs16, x.ConvexMeasureNs1992 I → W.MatrixLinearNs98 (x.move g) = (W.MatrixLinearNs98 x).move g' := by
  choose e h₁ h₂ h₃ using fun c => convex_measure_eq_lem_6410 c I
  obtain ⟨g', hg', he⟩ := convex_measure_mem_of_disjoint_lem W.s _ (W.disjoint_eq_lem_60 I) (fun c => (e c).1 * g * (e c).1⁻¹)
    fun c _ => CombinatoricsGraphNs306.combinatorics_graph_prop_lem_1588 hg (h₁ c) (h₂ c)
  refine ⟨g', ⟨_, hg'⟩, fun x hx => ?_⟩
  have hxg := hx.move (Renaming.convex_measure_eq_lem_6970 hg).1 (Renaming.convex_measure_eq_lem_6970 hg).2
  rw [MatrixLinearNs98, MatrixLinearNs98, ← he _ fun c hc => (hx.IsSumEqPred c).tensorLiouvilleDef_6 (W.pos c hc)]
  refine convex_measure_eq_lem_74 fun c _ => ?_
  rw [h₃ c _ hxg, h₃ c _ hx, convex_measure_eq_lem_5404, ← ConvexMeasureNs406.move_mul, ← ConvexMeasureNs406.move_mul, inv_mul_cancel_right]
end ConvexMeasureNs1854

end PlacedTensorLiouville
