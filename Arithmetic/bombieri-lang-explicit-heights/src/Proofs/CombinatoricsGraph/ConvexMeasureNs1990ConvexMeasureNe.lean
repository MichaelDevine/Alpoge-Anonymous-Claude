module

public import Proofs.ConvexMeasure.ConvexMeasureNs1990ConvexMeasureNs54
public import Proofs.CombinatoricsGraph.ConvexMeasureNs1990CoreArithmetic1216

@[expose] public section

open Set
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs1990
open ConvexMeasureNs406
set_option linter.unusedSectionVars false
variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {I I' D : Finset N} {x x' y y' : ConvexMeasureNs406 N} {Y Y' : ConvexMeasureNs106 N}

def convex_measure_ne_zero_lem_166 (I : Finset N) (x : ConvexMeasureNs406 N) (t : ℝ) : ℝ := artinGaloisDef_934 I (x.core_arithmetic_eq_lem_110 I t)

theorem combinatorics_graph_eq_lem_4082 (x : ConvexMeasureNs406 N) (I : Finset N) : x.artinGaloisDef_40 I = IsAbsIffPred46 (convex_measure_ne_zero_lem_166 I x) := rfl

theorem combinatorics_graph_prop_lem_824 (h : x.ConvexMeasureNs1992 I) : ConvexMeasureNs54 (artinGaloisDef_934 I (coreArithmeticDef_826 I)) (convex_measure_ne_zero_lem_166 I x) where
  anti _ _ st := combinatorics_graph_eq_zero_lem_470 I (mono_lt_lem_2 h st)
  left t := (h.left t).imp fun _ sum_ne_zero_of_abs_lem => ⟨sum_ne_zero_of_abs_lem.1, fun s hs => by rw [convex_measure_ne_zero_lem_166, convex_measure_ne_zero_lem_166, ConvexMeasureNs406.core_arithmetic_eq_lem_110, sum_ne_zero_of_abs_lem.2 s hs, ConvexMeasureNs406.core_arithmetic_eq_lem_110]⟩
  low := h.low.imp fun a ha t ht => by
    rw [convex_measure_ne_zero_lem_166, ConvexMeasureNs406.core_arithmetic_eq_lem_110, le_bot_iff.1 ((h.mono ht).trans_eq ha), bot_sup_eq]
  high := h.high.imp fun b hb t ht => by
    rw [convex_measure_ne_zero_lem_166, ConvexMeasureNs406.core_arithmetic_eq_lem_110, top_le_iff.1 (hb.ge.trans (h.mono ht)), top_sup_eq, combinatorics_graph_eq_zero_lem_530]

theorem integral_eq_lem_2 {u v : ℝ → ℝ} (h : ∀ r ∈ Ioc 0 (artinGaloisDef_934 I (coreArithmeticDef_826 I)), u r = v r) :
    ∫ r in (0 : ℝ)..artinGaloisDef_934 I (coreArithmeticDef_826 I), u r = ∫ r in (0 : ℝ)..artinGaloisDef_934 I (coreArithmeticDef_826 I), v r :=
  intervalIntegral.integral_congr_ae (.of_forall fun r hr => h r (by rwa [uIoc_of_le (log_le_lem_810 _ _)] at hr))

section WittSubspaceNs138
variable {r : ℝ}

theorem combinatorics_graph_mem_lem_116 (x : ConvexMeasureNs406 N) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) : (x.tensorLiouvilleDef_6 ξ).artinGaloisDef_40 I r = ξ * x.artinGaloisDef_40 I r := by
  rw [ConvexMeasureNs406.artinGaloisDef_40, ConvexMeasureNs406.artinGaloisDef_40, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg hξ.le]
  congr 1
  ext t
  rw [mem_smul_set_iff_inv_smul_mem₀ hξ.ne', smul_eq_mul, inv_mul_eq_div]
  rfl

theorem combinatorics_graph_eq_lem_6134 (h : x.ConvexMeasureNs1992 I) (ϱ : ℝ) (hr : r ∈ Ioc 0 (artinGaloisDef_934 I (coreArithmeticDef_826 I))) :
    (x.lift ϱ I).artinGaloisDef_40 I r = ϱ + x.artinGaloisDef_40 I r :=
  abs_le_lem_242 (e := convex_measure_ne_zero_lem_166 I (x.lift ϱ I)) fun t => by
    rw [convex_measure_ne_zero_lem_166, combinatorics_graph_le_lem_1844, ← sub_le_iff_le_add', combinatorics_graph_eq_lem_4082, (combinatorics_graph_prop_lem_824 h).convex_measure_iff_lem_366 hr, convex_measure_ne_zero_lem_166]

theorem combinatorics_graph_eq_lem_5512 {a : ℝ} (h : ∀ t, x.core_arithmetic_eq_lem_110 I t = if t ≤ a then coreArithmeticDef_826 I else ⊤)
    (hr : r ∈ Ioc 0 (artinGaloisDef_934 I (coreArithmeticDef_826 I))) : x.artinGaloisDef_40 I r = a :=
  abs_le_lem_242 (e := convex_measure_ne_zero_lem_166 I x) fun t => by
    rw [convex_measure_ne_zero_lem_166, h]
    split_ifs with ht
    · exact iff_of_true hr.2 ht
    · exact iff_of_false (by rw [combinatorics_graph_eq_zero_lem_530]; exact hr.1.not_ge) ht

theorem combinatorics_graph_le_lem_3052 (h : Y.ArtinGaloisNs2186 I) (hr : r ∈ Ioc 0 (artinGaloisDef_934 I (coreArithmeticDef_826 I))) :
    (F Y).artinGaloisDef_40 I r = if r ≤ artinGaloisDef_934 I Y then 1 else 0 :=
  abs_le_lem_242 (e := convex_measure_ne_zero_lem_166 I (F Y)) fun t => by
    rw [convex_measure_ne_zero_lem_166, combinatorics_graph_le_lem_1252 h]
    split_ifs with h₀ hY h₁ hY h₁
    · exact iff_of_true hr.2 (h₀.trans zero_le_one)
    · exact iff_of_true hr.2 h₀
    · exact iff_of_true ‹_› ‹_›
    · exact iff_of_false ‹_› ‹_›
    · exact iff_of_false (by rw [combinatorics_graph_eq_zero_lem_530]; exact hr.1.not_ge) ‹_›
    · exact iff_of_false (by rw [combinatorics_graph_eq_zero_lem_530]; exact hr.1.not_ge) ‹_›

theorem combinatorics_graph_eq_zero_lem_258 {g : Equiv.Perm (ConvexMeasureStruct2 N)} (hg : Renaming g I) : (x.move g).artinGaloisDef_40 I = x.artinGaloisDef_40 I := by
  funext r
  simp only [ConvexMeasureNs406.artinGaloisDef_40, combinatorics_graph_eq_lem_4178 hg, (hg.combinatorics_graph_eq_lem_2218 (combinatorics_graph_eq_lem_1532 x I _)).2]

end WittSubspaceNs138

theorem combinatorics_graph_eq_zero_lem_522 (x : ConvexMeasureNs406 N) : integralDef_18 I x mvpoly_poly_eq_lem_20 = 0 := by
  rw [integralDef_18, integral_eq_lem_2 (v := fun _ => 0) fun r hr => by rw [combinatorics_graph_eq_lem_5512 combinatorics_graph_le_lem_558 hr, mul_zero],
    intervalIntegral.integral_zero]

theorem combinatorics_graph_eq_lem_4840 (h : Y.ArtinGaloisNs2186 I) (le : Y ≤ Y') : integralDef_18 I (F Y) (F Y') = artinGaloisDef_934 I Y' := by
  have h' : Y'.ArtinGaloisNs2186 I := h.trans le
  have val : ∀ r ∈ Ioc 0 (artinGaloisDef_934 I (coreArithmeticDef_826 I)), (F Y).artinGaloisDef_40 I r * (F Y').artinGaloisDef_40 I r =
      indicator {r | r ≤ artinGaloisDef_934 I Y'} (fun _ => (1 : ℝ)) r := fun r hr => by
    rw [combinatorics_graph_le_lem_3052 h hr, combinatorics_graph_le_lem_3052 h' hr, indicator_apply]
    by_cases hr' : r ≤ artinGaloisDef_934 I Y'
    · simp [hr', hr'.trans (combinatorics_graph_eq_zero_lem_470 I le)]
    · simp [hr']
  rw [integralDef_18, integral_eq_lem_2 val, intervalIntegral.integral_indicator ⟨log_le_lem_810 _ _, combinatorics_graph_eq_zero_lem_470 I h'⟩]
  simp

theorem combinatorics_graph_eq_of_disjoint_lem_22 (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I') (hd : Disjoint I I') (t : ℝ) :
    convex_measure_ne_zero_lem_166 (I ∪ I') (x.add x') t = convex_measure_ne_zero_lem_166 I x t + convex_measure_ne_zero_lem_166 I' x' t := by
  rw [convex_measure_ne_zero_lem_166, combinatorics_graph_eq_of_disjoint_lem_16 h h' hd, combinatorics_graph_eq_of_disjoint_lem_6 hd (combinatorics_graph_eq_lem_1532 _ _ _) (combinatorics_graph_eq_lem_1532 _ _ _), convex_measure_ne_zero_lem_166, convex_measure_ne_zero_lem_166]

theorem combinatorics_graph_eq_of_disjoint_lem_44 (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I') (hd : Disjoint I I') :
    integralDef_18 (I ∪ I') (x.add x') (x.add x') = integralDef_18 I x x + integralDef_18 I' x' x' :=
  (combinatorics_graph_prop_lem_824 h).integral_eq_lem_158 (combinatorics_graph_prop_lem_824 h') (combinatorics_graph_prop_lem_824 (h.add h' hd)) (combinatorics_graph_eq_of_disjoint_lem_22 h h' hd)

theorem combinatorics_graph_le_of_disjoint_lem (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I) (hd : Disjoint I D) (hc : CombinatoricsGraphNs962 (I ∪ D) x x')
    (hD : artinGaloisDef_934 D (coreArithmeticDef_826 D) ≠ 0) {s t : ℝ} (hs : s ≤ 0) (ht : ¬t ≤ 0) : x.core_arithmetic_eq_lem_110 I s ≤ x'.core_arithmetic_eq_lem_110 I t := by
  have comp := hc.2.2 s t
  rw [combinatorics_graph_eq_of_disjoint_lem_48 h hd, combinatorics_graph_eq_of_disjoint_lem_48 h' hd, combinatorics_graph_le_lem_558, combinatorics_graph_le_lem_558, ite_eq_left hs, ite_eq_right ht, inf_top_eq] at comp
  rcases comp with le | le
  · exact combinatorics_graph_le_of_disjoint_lem_4 (combinatorics_graph_eq_lem_1532 _ _ _) (combinatorics_graph_eq_lem_1532 _ _ _) hd le
  · have top : ⊤ ≤ coreArithmeticDef_826 D := combinatorics_graph_le_of_disjoint_lem_4 le_top le_rfl hd.symm
      (inf_le_right.trans ((combinatorics_graph_eq_lem_1532 x' I t).trans (le.trans inf_le_right)))
    exact absurd (by rw [top_le_iff.1 top, combinatorics_graph_eq_zero_lem_530]) hD

theorem disjoint_eq_lem_20 (h : CombinatoricsGraphNs962 I x x') : CombinatoricsGraphNs962 I x' x := ⟨h.2.1, h.1, fun s t => (h.2.2 t s).symm⟩

theorem combinatorics_graph_eq_of_disjoint_lem_28 (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I) (hd : Disjoint I D) (hc : CombinatoricsGraphNs962 (I ∪ D) x x') :
    integralDef_18 (I ∪ D) x x' = integralDef_18 I x x' := by
  have h_eq_hyp_9804 : (mvpoly_poly_eq_lem_20 : ConvexMeasureNs406 N).ConvexMeasureNs1992 D := combinatorics_graph_prop_lem_654
  have more : ∀ {y : ConvexMeasureNs406 N}, y.ConvexMeasureNs1992 I → ∀ t, convex_measure_ne_zero_lem_166 (I ∪ D) y t = convex_measure_ne_zero_lem_166 I y t + convex_measure_ne_zero_lem_166 D mvpoly_poly_eq_lem_20 t := fun hy t => by
    rw [← combinatorics_graph_eq_of_disjoint_lem_22 hy h_eq_hyp_9804 hd, convex_measure_eq_lem_310]
  have drop : ∀ t, convex_measure_ne_zero_lem_166 D (mvpoly_poly_eq_lem_20 : ConvexMeasureNs406 N) t = if t ≤ 0 then artinGaloisDef_934 D (coreArithmeticDef_826 D) else 0 := fun t => by
    rw [convex_measure_ne_zero_lem_166, combinatorics_graph_le_lem_558, apply_ite (artinGaloisDef_934 D), combinatorics_graph_eq_zero_lem_530]
  rw [← add_zero (integralDef_18 I x x'), ← combinatorics_graph_eq_zero_lem_522 (I := D) mvpoly_poly_eq_lem_20]
  refine (ConvexMeasureNs54.integral_eq_lem_4 (combinatorics_graph_prop_lem_824 h) (combinatorics_graph_prop_lem_824 h') (combinatorics_graph_prop_lem_824 h_eq_hyp_9804) (combinatorics_graph_prop_lem_824 h_eq_hyp_9804) (combinatorics_graph_prop_lem_824 hc.1)
    (combinatorics_graph_prop_lem_824 hc.2.1) fun s t => ?_ :)
  have pos := log_le_lem_810 D (coreArithmeticDef_826 D)
  rw [more h, more h', drop, drop]
  by_cases hD : artinGaloisDef_934 D (coreArithmeticDef_826 D) = 0
  · simp [hD]
  split_ifs with hs ht ht
  · rw [min_self, min_add_add_right]
  · have le : convex_measure_ne_zero_lem_166 I x' t ≤ convex_measure_ne_zero_lem_166 I x s := combinatorics_graph_eq_zero_lem_470 I (combinatorics_graph_le_of_disjoint_lem h h' hd hc hD hs ht)
    rw [min_eq_right le, min_eq_right pos, min_eq_right (add_le_add le pos)]
  · have le : convex_measure_ne_zero_lem_166 I x s ≤ convex_measure_ne_zero_lem_166 I x' t := combinatorics_graph_eq_zero_lem_470 I (combinatorics_graph_le_of_disjoint_lem h' h hd (disjoint_eq_lem_20 hc) hD ht hs)
    rw [min_eq_left le, min_eq_left pos, min_eq_left (add_le_add le pos)]
  · rw [min_self, min_add_add_right]

theorem combinatorics_graph_eq_lem_866 (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I) (le : I ⊆ I') (hc : CombinatoricsGraphNs962 I' x x') :
    integralDef_18 I' x x' = integralDef_18 I x x' := by
  rw [← Finset.union_sdiff_of_subset le] at hc ⊢
  exact combinatorics_graph_eq_of_disjoint_lem_28 h h' Finset.disjoint_sdiff hc

theorem tendsto_eq_lem_276 (h : x.ConvexMeasureNs1992 I) : CombinatoricsGraphNs962 I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun st => mono_lt_lem_2 h st) fun core_arithmetic_eq_lem_17954 => mono_lt_lem_2 h core_arithmetic_eq_lem_17954⟩

theorem combinatorics_graph_eq_lem_5532 (h : x.ConvexMeasureNs1992 I) (h₀ : integralDef_18 I x x = 0) : x = mvpoly_poly_eq_lem_20 := by
  obtain ⟨above, below⟩ := (combinatorics_graph_prop_lem_824 h).convex_measure_eq_zero_of_integral_lem h₀
  funext t
  rw [CombinatoricsGraphNs422.combinatorics_graph_le_lem]
  split_ifs with ht
  · rw [h.neg t ht, ← combinatorics_graph_eq_lem_1228 (Y := coreArithmeticDef_826 I) le_rfl (combinatorics_graph_eq_lem_1532 x I t) (below t ht).ge, combinatorics_graph_le_lem_2908]
  · rw [← combinatorics_graph_eq_lem_5412 h (not_le.1 ht)]
    exact combinatorics_graph_eq_lem_1228 (combinatorics_graph_eq_lem_1532 x I t) le_top ((above t (not_le.1 ht)).trans (combinatorics_graph_eq_zero_lem_530 I).symm).le

end PlacedTensorLiouville.ConvexMeasureNs1990
