module
public import Proofs.ConvexMeasure.ConvexMeasureNs1990ConvexMeasureNs54Part2
public import Proofs.CombinatoricsGraph.ConvexMeasureNs1990CoreArithmetic1216Part2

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
  anti _ _ hst := combinatorics_graph_eq_zero_lem_470 I (mono_lt_lem_2 h hst)
  left t := by
    obtain ⟨ε, hε, hs⟩ := h.left t
    exact ⟨ε, hε, fun s hs' => by simp only [convex_measure_ne_zero_lem_166, ConvexMeasureNs406.core_arithmetic_eq_lem_110, hs s hs']⟩
  low :=
    let ⟨a, ha⟩ := h.low
    ⟨a, fun t ht => by simp [convex_measure_ne_zero_lem_166, ConvexMeasureNs406.core_arithmetic_eq_lem_110, le_bot_iff.1 ((h.mono ht).trans ha.le)]⟩
  high :=
    let ⟨b, hb⟩ := h.high
    ⟨b, fun t ht => by simp [convex_measure_ne_zero_lem_166, ConvexMeasureNs406.core_arithmetic_eq_lem_110, top_le_iff.1 (hb.ge.trans (h.mono ht)), combinatorics_graph_eq_zero_lem_530]⟩

theorem integral_eq_lem_2 {u v : ℝ → ℝ} (h : ∀ r ∈ Ioc 0 (artinGaloisDef_934 I (coreArithmeticDef_826 I)), u r = v r) :
    ∫ r in (0 : ℝ)..artinGaloisDef_934 I (coreArithmeticDef_826 I), u r = ∫ r in (0 : ℝ)..artinGaloisDef_934 I (coreArithmeticDef_826 I), v r := by
  simp only [intervalIntegral.integral_of_le (log_le_lem_810 I (coreArithmeticDef_826 I))]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun r hr => h r hr

section WittSubspaceNs138
variable {r : ℝ}

theorem combinatorics_graph_mem_lem_116 (x : ConvexMeasureNs406 N) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) : (x.tensorLiouvilleDef_6 ξ).artinGaloisDef_40 I r = ξ * x.artinGaloisDef_40 I r :=
  by
  open Pointwise in
  have e : {t | r ≤ artinGaloisDef_934 I ((x.tensorLiouvilleDef_6 ξ).core_arithmetic_eq_lem_110 I t)} = ξ • {t | r ≤ artinGaloisDef_934 I (x.core_arithmetic_eq_lem_110 I t)} := by
    ext t
    simp [Set.mem_smul_set_iff_inv_smul_mem₀ hξ.ne', ConvexMeasureNs406.core_arithmetic_eq_lem_110, ConvexMeasureNs406.tensorLiouvilleDef_6, div_eq_inv_mul]
  show sSup {t | r ≤ artinGaloisDef_934 I ((x.tensorLiouvilleDef_6 ξ).core_arithmetic_eq_lem_110 I t)} = ξ * sSup {t | r ≤ artinGaloisDef_934 I (x.core_arithmetic_eq_lem_110 I t)}
  open Pointwise in rw [e, Real.sSup_smul_of_nonneg hξ.le, smul_eq_mul]

theorem combinatorics_graph_eq_lem_6134 (h : x.ConvexMeasureNs1992 I) (ϱ : ℝ) (hr : r ∈ Ioc 0 (artinGaloisDef_934 I (coreArithmeticDef_826 I))) :
    (x.lift ϱ I).artinGaloisDef_40 I r = ϱ + x.artinGaloisDef_40 I r := by
  rw [combinatorics_graph_eq_lem_4082, combinatorics_graph_eq_lem_4082]
  refine abs_le_lem_242 fun t => ?_
  show r ≤ artinGaloisDef_934 I ((x.lift ϱ I).core_arithmetic_eq_lem_110 I t) ↔ _
  rw [combinatorics_graph_le_lem_1844]
  exact ((combinatorics_graph_prop_lem_824 h).convex_measure_iff_lem_366 hr (t - ϱ)).symm.trans sub_le_iff_le_add'

theorem combinatorics_graph_eq_lem_5512 {a : ℝ} (h : ∀ t, x.core_arithmetic_eq_lem_110 I t = if t ≤ a then coreArithmeticDef_826 I else ⊤)
    (hr : r ∈ Ioc 0 (artinGaloisDef_934 I (coreArithmeticDef_826 I))) : x.artinGaloisDef_40 I r = a := by
  rw [combinatorics_graph_eq_lem_4082]
  refine abs_le_lem_242 fun t => ?_
  simp only [convex_measure_ne_zero_lem_166, h]
  split_ifs with ht <;> simp [ht, combinatorics_graph_eq_zero_lem_530, hr.1, hr.2]

theorem combinatorics_graph_le_lem_3052 (h : Y.ArtinGaloisNs2186 I) (hr : r ∈ Ioc 0 (artinGaloisDef_934 I (coreArithmeticDef_826 I))) :
    (F Y).artinGaloisDef_40 I r = if r ≤ artinGaloisDef_934 I Y then 1 else 0 := by
  rw [combinatorics_graph_eq_lem_4082]
  refine abs_le_lem_242 fun t => ?_
  simp only [convex_measure_ne_zero_lem_166, combinatorics_graph_le_lem_1252 h]
  split_ifs <;> (try rw [combinatorics_graph_eq_zero_lem_530]) <;> constructor <;> intro <;> linarith [hr.1, hr.2]

theorem combinatorics_graph_eq_zero_lem_258 {g : Equiv.Perm (ConvexMeasureStruct2 N)} (hg : Renaming g I) : (x.move g).artinGaloisDef_40 I = x.artinGaloisDef_40 I := by
  funext r
  simp only [ConvexMeasureNs406.artinGaloisDef_40, combinatorics_graph_eq_lem_4178 hg, (hg.combinatorics_graph_eq_lem_2218 (combinatorics_graph_eq_lem_1532 x I _)).2]

end WittSubspaceNs138

theorem combinatorics_graph_eq_zero_lem_522 (x : ConvexMeasureNs406 N) : integralDef_18 I x mvpoly_poly_eq_lem_20 = 0 := by
  have hz : ∀ r ∈ Ioc 0 (artinGaloisDef_934 I (coreArithmeticDef_826 I)), x.artinGaloisDef_40 I r * (mvpoly_poly_eq_lem_20 : ConvexMeasureNs406 N).artinGaloisDef_40 I r = 0 :=
    fun r hr => by rw [combinatorics_graph_eq_lem_5512 (a := 0) combinatorics_graph_le_lem_558 hr, mul_zero]
  show ∫ r in (0 : ℝ)..artinGaloisDef_934 I (coreArithmeticDef_826 I), x.artinGaloisDef_40 I r * (mvpoly_poly_eq_lem_20 : ConvexMeasureNs406 N).artinGaloisDef_40 I r = 0
  rw [integral_eq_lem_2 hz]
  simp

theorem combinatorics_graph_eq_lem_4840 (h : Y.ArtinGaloisNs2186 I) (le : Y ≤ Y') : integralDef_18 I (F Y) (F Y') = artinGaloisDef_934 I Y' := by
  have h' : Y'.ArtinGaloisNs2186 I := le_trans h le
  have hc : artinGaloisDef_934 I Y' ≤ artinGaloisDef_934 I Y := combinatorics_graph_eq_zero_lem_470 I le
  have key : ∀ r ∈ Ioc 0 (artinGaloisDef_934 I (coreArithmeticDef_826 I)),
      (F Y).artinGaloisDef_40 I r * (F Y').artinGaloisDef_40 I r = (Iic (artinGaloisDef_934 I Y')).indicator 1 r := fun r hr => by
    rw [combinatorics_graph_le_lem_3052 h hr, combinatorics_graph_le_lem_3052 h' hr, indicator_apply]
    split_ifs <;> simp_all <;> linarith
  show ∫ r in (0 : ℝ)..artinGaloisDef_934 I (coreArithmeticDef_826 I), (F Y).artinGaloisDef_40 I r * (F Y').artinGaloisDef_40 I r = _
  rw [integral_eq_lem_2 key, intervalIntegral.integral_of_le (log_le_lem_810 _ _),
    MeasureTheory.integral_indicator_one measurableSet_Iic,
    MeasureTheory.measureReal_restrict_apply measurableSet_Iic, Iic_inter_Ioc_of_le (hc.trans (combinatorics_graph_eq_zero_lem_470 I h)),
    Real.volume_real_Ioc_of_le (log_le_lem_810 _ _), sub_zero]

theorem combinatorics_graph_eq_of_disjoint_lem_22 (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I') (hd : Disjoint I I') (t : ℝ) :
    convex_measure_ne_zero_lem_166 (I ∪ I') (x.add x') t = convex_measure_ne_zero_lem_166 I x t + convex_measure_ne_zero_lem_166 I' x' t := by
  simp only [convex_measure_ne_zero_lem_166, combinatorics_graph_eq_of_disjoint_lem_16 h h' hd, combinatorics_graph_eq_of_disjoint_lem_6 hd (combinatorics_graph_eq_lem_1532 _ _ _) (combinatorics_graph_eq_lem_1532 _ _ _)]

theorem combinatorics_graph_eq_of_disjoint_lem_44 (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I') (hd : Disjoint I I') :
    integralDef_18 (I ∪ I') (x.add x') (x.add x') = integralDef_18 I x x + integralDef_18 I' x' x' :=
  (combinatorics_graph_prop_lem_824 h).integral_eq_lem_158 (combinatorics_graph_prop_lem_824 h') (combinatorics_graph_prop_lem_824 (h.add h' hd)) (combinatorics_graph_eq_of_disjoint_lem_22 h h' hd)

theorem combinatorics_graph_le_of_disjoint_lem (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I) (hd : Disjoint I D) (hc : CombinatoricsGraphNs962 (I ∪ D) x x')
    (hD : artinGaloisDef_934 D (coreArithmeticDef_826 D) ≠ 0) {s t : ℝ} (hs : s ≤ 0) (ht : ¬t ≤ 0) : x.core_arithmetic_eq_lem_110 I s ≤ x'.core_arithmetic_eq_lem_110 I t := by
  have hxs : x.core_arithmetic_eq_lem_110 (I ∪ D) s = x.core_arithmetic_eq_lem_110 I s ⊓ coreArithmeticDef_826 D := by simp [combinatorics_graph_eq_of_disjoint_lem_48 h hd, combinatorics_graph_le_lem_558, hs]
  have hxt : x'.core_arithmetic_eq_lem_110 (I ∪ D) t = x'.core_arithmetic_eq_lem_110 I t := by simp [combinatorics_graph_eq_of_disjoint_lem_48 h' hd, combinatorics_graph_le_lem_558, ht]
  rcases hc.2.2 s t with hle | hle <;> rw [hxs, hxt] at hle
  · exact combinatorics_graph_le_of_disjoint_lem_4 (combinatorics_graph_eq_lem_1532 _ _ _) (combinatorics_graph_eq_lem_1532 _ _ _) hd hle
  ·
    have hIE : coreArithmeticDef_826 I ≤ coreArithmeticDef_826 D := le_trans (le_trans (combinatorics_graph_eq_lem_1532 x' I t) hle) inf_le_right
    have e := combinatorics_graph_eq_of_disjoint_lem_6 hd (Y := coreArithmeticDef_826 I) (Y' := coreArithmeticDef_826 D) le_rfl le_rfl
    rw [inf_eq_left.2 hIE, combinatorics_graph_eq_lem_4932 Finset.subset_union_left (Y := coreArithmeticDef_826 I) le_rfl] at e
    exact absurd (by linarith) hD

theorem disjoint_eq_lem_20 (h : CombinatoricsGraphNs962 I x x') : CombinatoricsGraphNs962 I x' x := by
  exact ⟨h.2.1, h.1, fun s t => (h.2.2 t s).symm⟩

theorem combinatorics_graph_eq_of_disjoint_lem_28 (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I) (hd : Disjoint I D) (hc : CombinatoricsGraphNs962 (I ∪ D) x x') :
    integralDef_18 (I ∪ D) x x' = integralDef_18 I x x' := by
  have artinGaloisDef_144 : 0 ≤ artinGaloisDef_934 D (coreArithmeticDef_826 D) := log_le_lem_810 _ _
  have hf : ∀ s, convex_measure_ne_zero_lem_166 D mvpoly_poly_eq_lem_20 s = if s ≤ 0 then artinGaloisDef_934 D (coreArithmeticDef_826 D) else 0 := fun s => by
    split_ifs with hs <;> simp [convex_measure_ne_zero_lem_166, combinatorics_graph_le_lem_558, hs, combinatorics_graph_eq_zero_lem_530]
  have hg : ∀ y : ConvexMeasureNs406 N, y.ConvexMeasureNs1992 I → ∀ s, convex_measure_ne_zero_lem_166 (I ∪ D) y s = convex_measure_ne_zero_lem_166 I y s + convex_measure_ne_zero_lem_166 D mvpoly_poly_eq_lem_20 s :=
    fun y hy s => by
    simp only [convex_measure_ne_zero_lem_166, combinatorics_graph_eq_of_disjoint_lem_48 hy hd, combinatorics_graph_eq_of_disjoint_lem_6 hd (combinatorics_graph_eq_lem_1532 _ _ _) (combinatorics_graph_eq_lem_1532 _ _ _)]
  have h_eq_hyp_7932 := combinatorics_graph_eq_zero_lem_522 (I := D) (mvpoly_poly_eq_lem_20 : ConvexMeasureNs406 N)
  simp only [ConvexMeasureNs406.integralDef_18, combinatorics_graph_eq_lem_4082] at h_eq_hyp_7932 ⊢
  have hz := combinatorics_graph_prop_lem_824 (x := mvpoly_poly_eq_lem_20) (I := D) combinatorics_graph_prop_lem_654
  rw [ConvexMeasureNs54.integral_eq_lem_4 (combinatorics_graph_prop_lem_824 h) (combinatorics_graph_prop_lem_824 h') hz hz (combinatorics_graph_prop_lem_824 (h.convex_measure_eq_lem_60 Finset.subset_union_left))
    (combinatorics_graph_prop_lem_824 (h'.convex_measure_eq_lem_60 Finset.subset_union_left)) ?_, h_eq_hyp_7932, add_zero]
  intro s t
  rw [hg x h, hg x' h', hf, hf]
  rcases eq_or_ne (artinGaloisDef_934 D (coreArithmeticDef_826 D)) 0 with hF | hF
  · simp [hF]
  by_cases hs : s ≤ 0 <;> by_cases ht : t ≤ 0 <;> simp only [hs, ht, ↓reduceIte, convex_measure_ne_zero_lem_166, min_def] <;>
    split_ifs <;> first
    | linarith
    | linarith [combinatorics_graph_eq_zero_lem_470 I (combinatorics_graph_le_of_disjoint_lem h h' hd hc hF hs ht)]
    | linarith [combinatorics_graph_eq_zero_lem_470 I (combinatorics_graph_le_of_disjoint_lem h' h hd (disjoint_eq_lem_20 hc) hF ht hs)]

theorem combinatorics_graph_eq_lem_866 (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I) (le : I ⊆ I') (hc : CombinatoricsGraphNs962 I' x x') :
    integralDef_18 I' x x' = integralDef_18 I x x' := by
  rw [← Finset.union_sdiff_of_subset le] at hc ⊢
  exact combinatorics_graph_eq_of_disjoint_lem_28 h h' Finset.disjoint_sdiff hc

theorem tendsto_eq_lem_276 (h : x.ConvexMeasureNs1992 I) : CombinatoricsGraphNs962 I x x := by
  exact ⟨h, h, fun s t => (le_total s t).imp (mono_lt_lem_2 h ·) (mono_lt_lem_2 h ·)⟩

theorem combinatorics_graph_eq_lem_5532 (h : x.ConvexMeasureNs1992 I) (h₀ : integralDef_18 I x x = 0) : x = mvpoly_poly_eq_lem_20 := by
  obtain ⟨hp, hn⟩ := (combinatorics_graph_prop_lem_824 h).convex_measure_eq_zero_of_integral_lem h₀
  funext t
  by_cases ht : t ≤ 0
  · have e : coreArithmeticDef_826 I = x.core_arithmetic_eq_lem_110 I t := combinatorics_graph_eq_lem_1228 le_rfl (combinatorics_graph_eq_lem_1532 x I t) (hn t ht).ge
    rw [h.neg t ht, ← e, combinatorics_graph_le_lem_2908]
    simp [ConvexMeasureNs406.mvpoly_poly_eq_lem_20, ConvexMeasureNs406.F, ht]
  · have ht' : 0 < t := not_le.1 ht
    rw [← combinatorics_graph_eq_lem_5412 h ht', combinatorics_graph_eq_lem_1228 (combinatorics_graph_eq_lem_1532 x I t) le_top (by rw [combinatorics_graph_eq_zero_lem_530]; exact (hp t ht').le)]
    simp [ConvexMeasureNs406.mvpoly_poly_eq_lem_20, ConvexMeasureNs406.F, ht]

end PlacedTensorLiouville.ConvexMeasureNs1990
