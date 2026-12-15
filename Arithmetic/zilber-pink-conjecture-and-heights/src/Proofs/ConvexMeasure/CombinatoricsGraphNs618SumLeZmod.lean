module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod324
import Proofs.CoreArithmetic.CombinatoricsGraphNs618ConeAbsLe1556

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (N : Finset (OnePoint (ZMod p)))

private theorem sum_le_of_zmod_lem_44 (z : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p)) (u : M.F) :
    ∑ v ∈ N, tensorLiouvilleDef_126 (z v) u ≤ tensorLiouvilleDef_126 (zmodDef_6 p N z s) u := by
  have h := sum_le_lem_424 p (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) (fun v => z (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v))
    (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s) u
  rw [Finset.sum_map] at h
  simpa only [ConvexMeasureFrameNs.zmod_mem_lem_34, zmodDef_6] using h

private theorem convex_measure_mem_of_abs_lem_2 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {𝒦 : Set X} (h_step_hyp_13302 : CoreArithmeticNs488 𝒦)
    {x : X} (hx : x ∈ 𝒦) : ∀ l : List X, (∀ y ∈ l, y ∈ 𝒦) →
      l.foldr (· ⊞₂ ·) 0 ∈ 𝒦 ∧ tensorLiouvilleDef_126 x (l.foldr (· ⊞₂ ·) 0) = (l.map (tensorLiouvilleDef_126 x)).sum
  | [], _ => ⟨h_step_hyp_13302.zero, by simp⟩
  | y :: l, hl => by
    have hy : y ∈ 𝒦 := hl y (by simp)
    obtain ⟨hm, he⟩ := convex_measure_mem_of_abs_lem_2 h_step_hyp_13302 hx l fun w hw => hl w (by simp [hw])
    refine ⟨h_step_hyp_13302.box y hy _ hm, ?_⟩
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    rw [h_step_hyp_13302.add y hy _ hm x hx, he]

private theorem artin_galois_le_lem_2566 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (z : X) :
    ∀ l : List X, (l.map (tensorLiouvilleDef_126 z)).sum ≤ tensorLiouvilleDef_126 z (l.foldr (· ⊞₂ ·) 0)
  | [] => by simp
  | y :: l => by
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    exact (add_le_add (le_refl _) (artin_galois_le_lem_2566 z l)).trans (convex_measure_le_lem_3684 z y _)

theorem convex_measure_prop_of_zmod_lem_106 (z : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p)) :
    (zmodDef_324 N z).convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s) = zmodDef_6 p N z s := by
  rw [zmodDef_324, convex_measure_eq_lem_6696]
  rfl

theorem convex_measure_prop_of_zmod_lem_242 (z : OnePoint (ZMod p) → M.F) :
    ConvexMeasureNs1422.ConvexMeasureNs996 (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) (fun v => z (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) (zmodDef_324 N z) :=
  convex_measure_eq_lem_3984 p _ _

theorem sum_le_of_zmod_lem_36 (z : OnePoint (ZMod p) → M.F) (u : M.F) :
    ∑ w ∈ N, tensorLiouvilleDef_126 (z w) u ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) (zmodDef_324 N z) := by
  have H := (convex_measure_prop_of_zmod_lem_242 N z).le (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) (by simp [ConvexMeasureNs1422.ConvexMeasureNs310, ConvexMeasureNs1422.convex_measure_eq_zero_lem_86])
  rw [ConvexMeasureNs1422.sum_le_lem_1438, Finset.sum_map] at H
  simpa only [ConvexMeasureFrameNs.zmod_mem_lem_34] using H

theorem sum_le_of_zmod_lem_30 (z r : OnePoint (ZMod p) → M.F) :
    norm_integral_eq_of_measurable_lem (zmodDef_324 N z) ^ 2 + ∑ v ∈ N, ∑ w ∈ N, tensorLiouvilleDef_126 (z w) (r v) ≤
      ConvexMeasureNs1422.PolynomialRingsLemmasNs (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) (fun v => z (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v) ⊞₂
        r (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) (zmodDef_324 N z) := by
  have e := (convex_measure_prop_of_zmod_lem_242 N z).eq
  unfold ConvexMeasureNs1422.PolynomialRingsLemmasNs at e ⊢
  rw [Finset.sum_map] at e ⊢
  simp only [ConvexMeasureFrameNs.zmod_mem_lem_34] at e ⊢
  have key : ∀ v ∈ N, ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (z v) (zmodDef_324 N z) + ∑ w ∈ N, tensorLiouvilleDef_126 (z w) (r v) ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (z v ⊞₂ r v) (zmodDef_324 N z) := fun v _ =>
    (add_le_add (le_refl _) (sum_le_of_zmod_lem_36 N z (r v))).trans (ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 _ _ _ _)
  have hs := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib] at hs
  linarith

theorem sum_le_of_zmod_lem_14 (z r : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p)) :
    norm_integral_eq_of_measurable_lem (zmodDef_6 p N z s) ^ 2 + ∑ v ∈ N, ∑ w ∈ N, tensorLiouvilleDef_126 (z w) (r v) ≤ tensorLiouvilleDef_126 (zmodDef_6 p N z s) (zmodDef_6 p N (fun v => z v ⊞₂ r v) s) := by
  have h1 := sum_le_of_zmod_lem_30 N z r
  have h2 : ConvexMeasureNs1422.PolynomialRingsLemmasNs (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) (fun v => z (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v) ⊞₂
      r (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) (zmodDef_324 N z) ≤ tensorLiouvilleDef_126 (zmodDef_324 N z) (zmodDef_324 N fun v => z v ⊞₂ r v) :=
    (convex_measure_prop_of_zmod_lem_242 N fun v => z v ⊞₂ r v).le (zmodDef_324 N z) (convex_measure_prop_of_zmod_lem_242 N z).fin
  have h3 := ConvexMeasureNs1422.convex_measure_le_lem_186 (zmodDef_324 N z) (zmodDef_324 N fun v => z v ⊞₂ r v) (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s)
  rw [convex_measure_prop_of_zmod_lem_106, convex_measure_prop_of_zmod_lem_106] at h3
  have h4 : norm_integral_eq_of_measurable_lem (zmodDef_6 p N z s) = norm_integral_eq_of_measurable_lem (zmodDef_324 N z) := by rw [← convex_measure_prop_of_zmod_lem_106 N z s, ConvexMeasureNs1422.convex_measure_eq_lem_4080]
  rw [h4]
  linarith

theorem sum_le_of_zmod_lem_50 (z z' : OnePoint (ZMod p) → M.F) :
    ∑ v ∈ N, ∑ w ∈ N, tensorLiouvilleDef_126 (z v) (z' w) ≤ tensorLiouvilleDef_126 (zmodDef_324 N z) (zmodDef_324 N z') := by
  haveI : Infinite (OnePoint (AlgClosureLoc6 p)) :=
    Infinite.of_injective (fun x : AlgClosureLoc6 p => (x : OnePoint (AlgClosureLoc6 p))) OnePoint.coe_injective
  have matrix_linear_exists_lem_288 : ∀ s : OnePoint (AlgClosureLoc6 p), ∑ v ∈ N, ∑ w ∈ N, tensorLiouvilleDef_126 (z v) (z' w) ≤
      tensorLiouvilleDef_126 ((zmodDef_324 N z).convex_measure_eq_lem_120 s) ((zmodDef_324 N z').convex_measure_eq_lem_120 s) := by
    intro s
    simp only [zmodDef_324, convex_measure_eq_lem_6696]
    refine le_trans ?_ (sum_le_lem_424 p _ _ s _)
    rw [Finset.sum_map]
    refine Finset.sum_le_sum fun v _ => ?_
    simp only [ConvexMeasureFrameNs.zmod_mem_lem_34]
    have h := sum_le_lem_424 p (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) (fun v => z' (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) s (z v)
    rw [Finset.sum_map] at h
    simp only [ConvexMeasureFrameNs.zmod_mem_lem_34] at h
    rw [Finset.sum_congr rfl fun w _ => convex_measure_eq_lem_500 (z v) (z' w), convex_measure_eq_lem_500 (z v)]
    exact h
  exact ge_of_tendsto (ConvexMeasureNs1422.tendsto_eq_lem_522 _ _) (Filter.Eventually.of_forall matrix_linear_exists_lem_288)

private theorem convex_measure_eq_zero_lem_810 (s : OnePoint (AlgClosureLoc6 p)) : (0 : CurveReduction p M).convex_measure_eq_lem_120 s = 0 := by
  simpa using ConvexMeasureNs1422.convex_measure_le_lem_1786 (0 : CurveReduction p M) s 0

private theorem convex_measure_mem_of_abs_lem_4 {ι : Type} (t : Finset ι) (ξ : ι → CurveReduction p M) (s : OnePoint (AlgClosureLoc6 p)) {𝒦 : Set M.F}
    (h_step_hyp_13302 : CoreArithmeticNs488 𝒦) (hK : ∀ i ∈ t, (ξ i).convex_measure_eq_lem_120 s ∈ 𝒦)
    (h : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → tensorLiouvilleDef_126 ((ξ i).convex_measure_eq_lem_120 s) ((ξ j).convex_measure_eq_lem_120 s) ≤ tensorLiouvilleDef_126 (ξ i) (ξ j)) :
    ∀ l : List ι, l.Nodup → (∀ i ∈ l, i ∈ t) →
      ((l.map ξ).foldr (· ⊞₂ ·) 0).convex_measure_eq_lem_120 s = (l.map fun i => (ξ i).convex_measure_eq_lem_120 s).foldr (· ⊞₂ ·) 0
  | [], _, _ => by simpa using convex_measure_eq_zero_lem_810 s
  | a :: l, hnd, hl => by
    have ha : a ∈ t := hl a (by simp)
    have hl' : ∀ i ∈ l, i ∈ t := fun i hi => hl i (by simp [hi])
    have ih := convex_measure_mem_of_abs_lem_4 t ξ s h_step_hyp_13302 hK h l (List.nodup_cons.1 hnd).2 hl'
    have hna : a ∉ l := (List.nodup_cons.1 hnd).1
    simp only [List.map_cons, List.foldr_cons]
    rw [ConvexMeasureNs1422.convex_measure_eq_lem_4980 _ _ _ ?_, ih]
    rw [ih]
    have hmem : ∀ y ∈ l.map (fun i => (ξ i).convex_measure_eq_lem_120 s), y ∈ 𝒦 := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      exact hK i (hl' i hi)
    rw [(convex_measure_mem_of_abs_lem_2 h_step_hyp_13302 (hK a ha) _ hmem).2, List.map_map]
    refine le_trans ?_ (artin_galois_le_lem_2566 (ξ a) (l.map ξ))
    rw [List.map_map]
    refine List.sum_le_sum fun i hi => ?_
    exact h a ha i (hl' i hi) fun e => hna (by rw [e]; exact hi)

theorem convex_measure_eq_lem_2060 {ι : Type} (t : Finset ι) (ξ : ι → CurveReduction p M) (s : OnePoint (AlgClosureLoc6 p))
    (matrix_linear_exists_of_mvpoly_poly_lem_80 : ∃ 𝒦 : Set M.F, CoreArithmeticNs488 𝒦 ∧ ∀ i ∈ t, (ξ i).convex_measure_eq_lem_120 s ∈ 𝒦)
    (h : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → tensorLiouvilleDef_126 ((ξ i).convex_measure_eq_lem_120 s) ((ξ j).convex_measure_eq_lem_120 s) ≤ tensorLiouvilleDef_126 (ξ i) (ξ j)) :
    (core_arithmetic_prop_lem_1546 t ξ).convex_measure_eq_lem_120 s = core_arithmetic_prop_lem_1546 t fun i => (ξ i).convex_measure_eq_lem_120 s := by
  obtain ⟨𝒦, h_step_hyp_13302, hK⟩ := matrix_linear_exists_of_mvpoly_poly_lem_80
  exact convex_measure_mem_of_abs_lem_4 t ξ s h_step_hyp_13302 hK h t.toList t.nodup_toList fun i hi => Finset.mem_toList.1 hi

private theorem convex_measure_prop_of_abs_lem_14 {ι : Type} (ξ : ι → CurveReduction p M) (N' : Finset (OnePoint (AlgClosureLoc6 p))) (z : OnePoint (AlgClosureLoc6 p) → M.F) :
    ∀ l : List ι, (∀ i ∈ l, (ξ i).ConvexMeasureNs310) →
      ((l.map ξ).foldr (· ⊞₂ ·) 0).ConvexMeasureNs310 ∧
        (l.map fun i => ConvexMeasureNs1422.PolynomialRingsLemmasNs N' z (ξ i)).sum ≤ ConvexMeasureNs1422.PolynomialRingsLemmasNs N' z ((l.map ξ).foldr (· ⊞₂ ·) 0)
  | [], _ => by
    have h0 : (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) (0 : M.F)).ConvexMeasureNs310 := by simp [ConvexMeasureNs1422.ConvexMeasureNs310, ConvexMeasureNs1422.convex_measure_eq_zero_lem_86]
    have hf : (0 : CurveReduction p M).ConvexMeasureNs310 := by simpa using ConvexMeasureNs1422.ConvexMeasureNs310.smul h0 0
    refine ⟨hf, ?_⟩
    have hd := ConvexMeasureNs1422.sum_mem_lem_910 N' z 0 (0 : CurveReduction p M)
    simp only [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, NNReal.coe_zero, zero_mul] at hd
    simp only [List.map_nil, List.foldr_nil, List.sum_nil]
    exact le_of_eq hd.symm
  | a :: l, hl => by
    obtain ⟨hf, hd⟩ := convex_measure_prop_of_abs_lem_14 ξ N' z l fun i hi => hl i (by simp [hi])
    have ha : (ξ a).ConvexMeasureNs310 := hl a (by simp)
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact ⟨ConvexMeasureNs1422.ConvexMeasureNs310.box ha hf, (add_le_add (le_refl _) hd).trans (ConvexMeasureNs1422.convex_measure_le_lem_2942 N' z ha hf)⟩

theorem sum_le_lem_1296 {ι : Type} (t : Finset ι) (ξ : ι → CurveReduction p M) (hfin : ∀ i ∈ t, (ξ i).ConvexMeasureNs310)
    (N' : Finset (OnePoint (AlgClosureLoc6 p))) (z : OnePoint (AlgClosureLoc6 p) → M.F) :
    (core_arithmetic_prop_lem_1546 t ξ).ConvexMeasureNs310 ∧ ∑ i ∈ t, ConvexMeasureNs1422.PolynomialRingsLemmasNs N' z (ξ i) ≤ ConvexMeasureNs1422.PolynomialRingsLemmasNs N' z (core_arithmetic_prop_lem_1546 t ξ) := by
  obtain ⟨hf, hd⟩ := convex_measure_prop_of_abs_lem_14 ξ N' z t.toList fun i hi => hfin i (Finset.mem_toList.1 hi)
  refine ⟨hf, ?_⟩
  rw [← Finset.sum_map_toList]
  exact hd

theorem card_eq_of_sum_zmod_lem {z : OnePoint (ZMod p) → M.F} {V : M.F} (s : OnePoint (ZMod p))
    (hV : tensorLiouvilleDef_126 V (zmodDef_6 p N z s) ≤ ∑ v ∈ N, tensorLiouvilleDef_126 V (z v)) :
    zmodDef_6 p N (fun v => z v ⊞₂ V) s = zmodDef_6 p N z s ⊞₂ (N.card : ℝ≥0) • V := by
  set k : ℝ≥0 := (N.card : ℝ≥0) with hk
  obtain ⟨N', d, V', hd, hbot⟩ := sum_zmod_exists_lem_2 (p := p) V
  have e1 := hbot N z s hV
  have u1 : norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => z v ⊞₂ V) s) ≤ norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => d.convexMeasureDef_370 (z v ⊞₂ V)) s) :=
    convex_measure_le_lem_4202 p _ _ _ d _
  have h_eq_hyp_1016 : ∀ v, d.convexMeasureDef_370 (z v ⊞₂ V) = d.convexMeasureDef_370 (z v) ⊞₂ (1 : ℝ≥0) • d.convexMeasureDef_370 V := fun v => by
    simpa using hd.tensor_liouville_eq_lem_366 (z v) 1
  have core_arithmetic_eq_lem_20322 : zmodDef_6 p N (fun v => d.convexMeasureDef_370 (z v ⊞₂ V)) s = zmodDef_6 p N (fun v => d.convexMeasureDef_370 (z v)) s ⊞₂ k • d.convexMeasureDef_370 V := by
    simp only [h_eq_hyp_1016]
    have hk' := sum_mem_lem_820 p (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) (fun v => d.convexMeasureDef_370 (z (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)))
      (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s) hd.matrix_linear_eq_lem_3368 (fun v _ => hd.polynomial_rings_prop_lem_2038 _) (fun _ => 1)
    simp only [Finset.sum_const, Finset.card_map, nsmul_eq_mul, mul_one] at hk'
    exact hk'
  have wittMvpolyPolyDef_84 : norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => d.convexMeasureDef_370 (z v)) s ⊞₂ k • d.convexMeasureDef_370 V) = norm_integral_eq_of_measurable_lem (zmodDef_6 p N z s ⊞₂ k • V) := by
    rw [← e1, ← hd.tensor_liouville_eq_lem_366, d.convex_measure_eq_lem_6048]
  have mvpoly_poly_ideal_exists_lem_42 : norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => z v ⊞₂ V) s) ≤ norm_integral_eq_of_measurable_lem (zmodDef_6 p N z s ⊞₂ k • V) := by
    rw [← wittMvpolyPolyDef_84, ← core_arithmetic_eq_lem_20322]
    exact u1
  have t1 := sum_le_of_zmod_lem_14 N z (fun _ => V) s
  simp only [Finset.sum_const, nsmul_eq_mul] at t1
  have t2 := sum_le_of_zmod_lem_44 N (fun v => z v ⊞₂ V) s V
  have matrix_linear_le_lem_2088 : ∀ v ∈ N, tensorLiouvilleDef_126 V (z v) + norm_integral_eq_of_measurable_lem V ^ 2 ≤ tensorLiouvilleDef_126 (z v ⊞₂ V) V := fun v _ => by
    rw [convex_measure_eq_lem_500 (z v ⊞₂ V), ← convex_measure_eq_zero_lem_266 V]
    exact convex_measure_le_lem_3684 V (z v) V
  have matrix_linear_lt_lem_352 := Finset.sum_le_sum matrix_linear_le_lem_2088
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at matrix_linear_lt_lem_352
  have hsq : norm_integral_eq_of_measurable_lem (zmodDef_6 p N z s ⊞₂ k • V) ^ 2 =
      norm_integral_eq_of_measurable_lem (zmodDef_6 p N z s) ^ 2 + (k : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem V ^ 2 + 2 * (k * tensorLiouvilleDef_126 V (zmodDef_6 p N z s)) := by
    rw [convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, convex_measure_eq_lem_500]
    ring
  have hsym : ∑ w ∈ N, tensorLiouvilleDef_126 (z w) V = ∑ w ∈ N, tensorLiouvilleDef_126 V (z w) := Finset.sum_congr rfl fun w _ => convex_measure_eq_lem_500 _ _
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := k.2
  refine convex_measure_eq_lem_7478 mvpoly_poly_ideal_exists_lem_42 ?_
  rw [hsq, convex_measure_eq_lem_5064, convex_measure_eq_lem_500 (zmodDef_6 p N (fun v => z v ⊞₂ V) s) (zmodDef_6 p N z s)]
  rw [hsym] at t1
  have : (k : ℝ) = N.card := by simp [hk]
  rw [this] at hsq ⊢ core_arithmetic_exists_lem_758
  nlinarith [mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ 2 * N.card),
    mul_le_mul_of_nonneg_left (matrix_linear_lt_lem_352.trans t2) (by positivity : (0 : ℝ) ≤ N.card)]

variable {W : primeZmodDef_40 p} [W.IsDense]

theorem card_eq_of_zmod_lem_20 {Γ Δ : Type} {Z₁ : towerBound → Γ} {Z₂ : towerBound → Δ} (hi : Indep Z₁ Z₂) {x : W.M.F} (hx : ConvexMeasureConeNs14 x)
    (hx₁ : ConvexMeasureConeNs2 Z₁ x) {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, ConvexMeasureConeNs2 Z₂ (y v)) (s : OnePoint (ZMod p)) :
    zmodDef_6 p N (fun v => x ⊞₂ y v) s = (N.card : ℝ≥0) • x ⊞₂ zmodDef_6 p N y s := by
  have hfix : ConvexMeasureConeNs2 Z₂ (zmodDef_6 p N y s) := by
    refine ConvexMeasureNs688.core_arithmetic_prop_of_prime_lem_54 (fun v core_arithmetic_eq_lem_15176 => ?_) _
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
    simpa only [ConvexMeasureFrameNs.zmod_mem_lem_34] using hy w hw
  have h0 : tensorLiouvilleDef_126 x (zmodDef_6 p N y s) = 0 := convex_measure_eq_zero_lem_192 hi hx hx₁ hfix
  have hV : tensorLiouvilleDef_126 x (zmodDef_6 p N y s) ≤ ∑ v ∈ N, tensorLiouvilleDef_126 x (y v) := by
    rw [h0, Finset.sum_eq_zero fun v core_arithmetic_eq_lem_15176 => convex_measure_eq_zero_lem_192 hi hx hx₁ (hy v core_arithmetic_eq_lem_15176)]
  have e := card_eq_of_sum_zmod_lem N s hV
  rw [convex_measure_eq_lem_5090] at e
  simpa only [convex_measure_eq_lem_5090 x] using e

end AnalyticZeroFree.Cone
