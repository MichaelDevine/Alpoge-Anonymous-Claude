module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618PrimeZmodLt
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CombinatoricsGraphLt
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableEq68

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : towerBound → ZMod (p ^ n)}

theorem convex_measure_eq_lem_180 (ha : ConvexMeasureNs1910 n a) : ConvexMeasureStruct116 (primeZmodDef_20 S n a) := by
  refine ⟨fun g E hE => ?_, fun E hE => ((S.abs_prop_lem_10 hE).2 _ (zmod_eq_lem_782 S ha)).1⟩
  rw [abs_eq_lem_598, abs_eq_lem_598, abs_eq_lem_178]
  exact convex_measure_eq_lem_5068 fun m hm => (S.convex_measure_le_lem_3974 (convex_measure_eq_lem_476 ha m) (Finset.mem_range.1 hm)).eqv g E hE

theorem abs_mem_lem_258 (ha : ConvexMeasureNs1910 n a) : Cone (S.complex_analytic_eq_lem_98 n E) (primeZmodDef_20 S n a E) := by
  exact zmod_eq_lem_782 S ha

theorem convex_measure_eq_lem_6886 (ha : ConvexMeasureNs1910 n a) (hb : ConvexMeasureNs1910 n b) (hE : MatrixLinearNs1134 E) :
    primeZmodDef_20 S n (a + b) E = primeZmodDef_20 S n a E ⊞₂ primeZmodDef_20 S n b E := by
  have hK := (S.abs_prop_lem_10 hE).1
  rw [abs_eq_lem_598, abs_eq_lem_598, abs_eq_lem_598, ← hK.convex_measure_eq_lem_5844 (fun m hm => convex_measure_eq_lem_7010 S ha (Finset.mem_range.1 hm))
    (fun m hm => convex_measure_eq_lem_7010 S hb (Finset.mem_range.1 hm))]
  refine convex_measure_eq_lem_5068 fun m hm => ?_
  rw [convex_measure_mem_lem_132 ha hb m]
  exact S.convex_measure_eq_lem_5582 (convex_measure_eq_lem_476 ha m) (convex_measure_eq_lem_476 hb m) (Finset.mem_range.1 hm) hE

theorem artin_galois_mem_lem_746 (ha : ConvexMeasureNs1910 n a) (t : ℝ≥0) (hE : MatrixLinearNs1134 E) : primeZmodDef_20 S n (t • a) E = t • primeZmodDef_20 S n a E := by
  rw [abs_eq_lem_598, abs_eq_lem_598, convex_measure_eq_lem_336]
  refine convex_measure_eq_lem_5068 fun m hm => ?_
  rw [convex_measure_eq_zero_lem_278 t m]
  exact S.matrix_linear_eq_lem_7334 (convex_measure_eq_lem_476 ha m) t (Finset.mem_range.1 hm) hE

theorem artin_galois_eq_zero_lem_536 (hE : MatrixLinearNs1134 E) : primeZmodDef_20 S n 0 E = 0 := by
  rw [abs_eq_lem_598]
  refine convex_measure_eq_zero_lem_840 fun m hm => ?_
  have : IsZmodEqPred32 (0 : ℕ → ℝ → ℝ≥0) p m = 0 := by funext μ; simp [IsZmodEqPred32, AnalyticZeroFree.core_arithmetic_prop_lem_2]
  rw [this]
  exact convex_measure_eq_zero_lem_642 S _ (Finset.mem_range.1 hm) hE

theorem convex_measure_eq_lem_6076 (ha : ConvexMeasureNs1910 n a) (hb : ConvexMeasureNs1910 n b) (hE : MatrixLinearNs1134 E) :
    tensorLiouvilleDef_126 (primeZmodDef_20 S n a E) (primeZmodDef_20 S n b E) = matrixMatrixDef_4 p n a b := by
  have hK := (S.abs_prop_lem_10 hE).1
  have eL : tensorLiouvilleDef_126 (primeZmodDef_20 S n a E) (primeZmodDef_20 S n b E) = ∑ m' ∈ Finset.range n, ∑ m ∈ Finset.range n,
      (((min (m' + 1) (m + 1) : ℕ) : ℝ) * primeIntegralPrimeDef p (IsZmodEqPred32 b p m') (IsZmodEqPred32 a p m)) := by
    rw [show primeZmodDef_20 S n b E = core_arithmetic_prop_lem_1546 (Finset.range n) (fun m => S.G (IsZmodEqPred32 b p m) n (m + 1) E) from rfl,
      hK.abs_sum_le_lem_160 (zmod_eq_lem_782 S ha) (fun m hm => convex_measure_eq_lem_7010 S hb (Finset.mem_range.1 hm))]
    refine Finset.sum_congr rfl fun m' hm' => ?_
    rw [convex_measure_eq_lem_500, abs_eq_lem_598, hK.abs_sum_le_lem_160 (convex_measure_eq_lem_7010 S hb (Finset.mem_range.1 hm'))
      (fun m hm => convex_measure_eq_lem_7010 S ha (Finset.mem_range.1 hm))]
    refine Finset.sum_congr rfl fun m hm => ?_
    exact S.gram _ _ n _ _ E (convex_measure_eq_lem_476 hb m') (convex_measure_eq_lem_476 ha m) (Finset.mem_range.1 hm') (Finset.mem_range.1 hm) hE
  rw [eL]
  simp only [primeIntegralPrimeDef, matrixMatrixDef_4]
  rw [← integral_finset_sum _ (fun i _ => core_arithmetic_le_lem_102 (convex_measure_eq_lem_460 ha i).1 (convex_measure_eq_lem_460 hb i).1)]
  have combinatoricsGraphDef_556 : ∀ m' m, (((min (m' + 1) (m + 1) : ℕ) : ℝ) * ∫ μ, ((IsZmodEqPred32 b p m' μ : ℝ) * IsZmodEqPred32 a p m μ) ∂zmodDef_38 p) =
      ∫ μ, (((min (m' + 1) (m + 1) : ℕ) : ℝ) * ((IsZmodEqPred32 b p m' μ : ℝ) * IsZmodEqPred32 a p m μ)) ∂zmodDef_38 p := fun m' m =>
    (integral_const_mul _ _).symm
  simp only [combinatoricsGraphDef_556]
  rw [Finset.sum_congr rfl fun m' _ => (integral_finset_sum _ fun m _ =>
    (core_arithmetic_le_lem_102 (convex_measure_eq_lem_476 hb m').1 (convex_measure_eq_lem_476 ha m).1).const_mul _).symm]
  rw [← integral_finset_sum _ fun m' _ => integrable_finset_sum _ fun m _ =>
    (core_arithmetic_le_lem_102 (convex_measure_eq_lem_476 hb m').1 (convex_measure_eq_lem_476 ha m).1).const_mul _]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [convex_measure_eq_lem_5970 ha, convex_measure_eq_lem_5970 hb]
  have h := sum_mem_lem_1384 (fun i => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b i) μ : ℝ)) (fun i => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i) μ : ℝ)) n
  simp only [measurable_exists_lem_2 ha, measurable_exists_lem_2 hb, NNReal.coe_zero, sub_zero] at h
  rw [← Finset.sum_congr rfl fun i _ => mul_comm _ _, ← h]
  refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun m _ => ?_
  rw [Nat.succ_min_succ]
  push_cast
  ring

theorem convex_measure_eq_lem_4504 (ha : ConvexMeasureNs1910 n a) (hb : ConvexMeasureNs1910 n b) (hE : MatrixLinearNs1134 E) :
    dist (primeZmodDef_20 S n a E) (primeZmodDef_20 S n b E) ^ 2 = finrankSubmoduleLogDef p n a b := by
  rw [abs_le_lem_16, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, convex_measure_eq_lem_6076 S ha ha hE, convex_measure_eq_lem_6076 S hb hb hE, convex_measure_eq_lem_6076 S ha hb hE]
  simp only [matrixMatrixDef_4, finrankSubmoduleLogDef]
  rw [Finset.sum_congr rfl fun i _ => convex_measure_eq_lem_7548 (convex_measure_eq_lem_460 ha i).1 (convex_measure_eq_lem_460 hb i).1]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

theorem convex_measure_eq_lem_4676 (ha : ConvexMeasureNs1910 n a) (hE : MatrixLinearNs1134 E) : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W E) (primeZmodDef_20 S n a E) = mass_2 p n a := by
  have hK := (S.abs_prop_lem_10 hE).1
  have hF : IsMvpolyPolyIdealEqZeroPred12 W E ∈ artin_galois_mem_lem_1062 S n E := Cone.gen (Or.inr (Or.inr rfl))
  rw [abs_eq_lem_598, hK.abs_sum_le_lem_160 hF (fun m hm => convex_measure_eq_lem_7010 S ha (Finset.mem_range.1 hm))]
  rw [Finset.sum_congr rfl fun m hm => S.convex_measure_eq_lem_2468 (convex_measure_eq_lem_476 ha m) (Finset.mem_range.1 hm) hE]
  simp only [primeIntegralPrimeDef_2, mass_2]
  rw [← integral_finset_sum _ (fun i _ => matrix_linear_exists_lem_1090 (convex_measure_eq_lem_460 ha i).1)]
  rw [Finset.sum_congr rfl fun m _ => (integral_const_mul (((m + 1 : ℕ) : ℝ)) _).symm]
  rw [← integral_finset_sum _ fun m _ => (matrix_linear_exists_lem_1090 (convex_measure_eq_lem_476 ha m).1).const_mul _]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [convex_measure_eq_lem_5970 ha]
  have h := sum_mem_lem_2182 (fun i => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i) μ : ℝ)) n
  simp only [measurable_exists_lem_2 ha, NNReal.coe_zero, sub_zero] at h
  rw [h]
  refine Finset.sum_congr rfl fun m _ => ?_
  push_cast
  ring

theorem convex_measure_eq_lem_1614 {Δ : Type} {Z : towerBound → Δ} (ha : ConvexMeasureNs1910 n a) (hE : MatrixLinearNs1134 E) (IsConvexMeasureExistsPred82 : Indep E Z) :
    tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 E Z)) (primeZmodDef_20 S n a E) = mass_2 p n a := by
  have hx := (S.abs_prop_lem_10 hE).2 _ (zmod_eq_lem_782 S ha)
  have hF : Cone (S.complex_analytic_eq_lem_98 n E) (IsMvpolyPolyIdealEqZeroPred12 W E) := Cone.gen (Or.inr (Or.inr rfl))
  have hxF := (S.abs_prop_lem_10 hE).2 _ (Cone.box (zmod_eq_lem_782 S ha) hF)
  have h := (convex_measure_eq_lem_7626 IsConvexMeasureExistsPred82 hx.1 (convex_measure_eq_lem_3042 hE.1) hxF.1 hx.2 (convex_measure_eq_lem_6708 hE.1) ((closed_abs_eq_lem_2 Z).1.zero)
    (convex_measure_eq_lem_6708 IsConvexMeasureExistsPred82.2.1)).2.1
  rw [convex_measure_eq_lem_2852, convex_measure_eq_zero_lem_578, add_zero, ← (convex_measure_eq_zero_lem_1022 IsConvexMeasureExistsPred82).1] at h
  rw [convex_measure_eq_lem_500, h, convex_measure_eq_lem_500, convex_measure_eq_lem_4676 S ha hE]

theorem convex_measure_eq_of_zmod_lem_574 (ha : ConvexMeasureNs1910 n a) (β : (ZMod (p ^ n))ˣ) (hE : MatrixLinearNs1134 E) :
    primeZmodDef_20 S n a (fun ω => β * E ω) = primeZmodDef_20 S n a E := by
  rw [abs_eq_lem_598, abs_eq_lem_598]
  exact convex_measure_eq_lem_5068 fun m hm => S.convex_measure_eq_of_zmod_lem_152 (j := m + 1) (convex_measure_eq_lem_476 ha m) (Finset.mem_range.1 hm) β hE

theorem convex_measure_eq_lem_1510 (ha : ConvexMeasureNs1910 n a) (hE : MatrixLinearNs1134 E) : primeZmodDef_20 S n a (fun ω => -E ω) = primeZmodDef_20 S n a E := by
  have h := convex_measure_eq_of_zmod_lem_574 S ha (-1) hE
  simpa using h

theorem convex_measure_eq_lem_5850 {j : ℕ} (ha : ConvexMeasureNs1910 j a) (hj : j ≤ n) (hE : MatrixLinearNs1134 E) :
    ConvexMeasureConeNs2 (zmodZmodDef p j ∘ E) (primeZmodDef_20 S n a E) ∧ primeZmodDef_20 S n a E = primeZmodDef_20 S j a (zmodZmodDef p j ∘ E) := by
  have h_exp_le_hyp_114 : MatrixLinearNs1134 (zmodZmodDef p j ∘ E) := ConvexMeasureNs1282.convex_measure_le_lem_882 hj hE
  have e : primeZmodDef_20 S n a E = primeZmodDef_20 S j a (zmodZmodDef p j ∘ E) := by
    rw [abs_eq_lem_598, CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_394 (S.abs_prop_lem_10 hE).1 hj
      (fun m hm => Cone.gen (Or.inl ⟨_, _, convex_measure_eq_lem_476 ha m, lt_of_lt_of_le hm hj, rfl⟩))]
    · refine convex_measure_eq_lem_5068 fun m hm => ?_
      rw [← S.convex_measure_eq_zero_lem_166 (Finset.mem_range.1 hm) hj]
    · intro m hm hmn
      have : IsZmodEqPred32 a p m = 0 := by
        funext μ
        simp [IsZmodEqPred32, AnalyticZeroFree.core_arithmetic_prop_lem_2, ha.2.2.2 m hm, ha.2.2.2 (m + 1) (by omega)]
      rw [this]
      exact convex_measure_eq_zero_lem_642 S _ hmn hE
  refine ⟨?_, e⟩
  rw [e]
  exact ((S.abs_prop_lem_10 h_exp_le_hyp_114).2 _ (zmod_eq_lem_782 S ha)).2

theorem convex_measure_eq_of_measurable_lem_34 {γ : ℝ → ℝ≥0} {j : ℕ} (h_step_hyp_26646 : Measurable γ) (h_le_hyp_5350 : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) (hj : j ≤ n)
    (hE : MatrixLinearNs1134 E) :
    primeZmodDef_20 S n (IsPrimeZmodLtPred4 j γ) E = S.G (AnalyticZeroFree.core_arithmetic_prop_lem_2 p γ) n j E := by
  have hst := convex_measure_prop_of_measurable_lem_60 (n := n) h_step_hyp_26646 h_le_hyp_5350 hj
  obtain ⟨B, hB⟩ := h_le_hyp_5350
  have hpf : CombinatoricsGraphNs812 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p γ) := measurable_sum_mem_lem h_step_hyp_26646 ⟨B, hB⟩
  rcases j with _ | k
  · rw [S.convex_measure_eq_zero_lem_32 hpf hE, abs_eq_lem_598]
    refine convex_measure_eq_zero_lem_840 fun m hm => ?_
    have : IsZmodEqPred32 (IsPrimeZmodLtPred4 0 γ) p m = 0 := by funext μ; simp [IsZmodEqPred32, AnalyticZeroFree.core_arithmetic_prop_lem_2, IsPrimeZmodLtPred4]
    rw [this]
    exact convex_measure_eq_zero_lem_642 S _ (Finset.mem_range.1 hm) hE
  · rw [abs_eq_lem_598, (S.abs_prop_lem_10 hE).1.convex_measure_eq_lem_1656 (Finset.mem_range.2 hj) (convex_measure_eq_lem_7010 S hst hj)]
    · rw [convex_measure_eq_lem_7092, if_pos rfl]
    · intro m hm artin_galois_eq_lem_782
      rw [convex_measure_eq_lem_7092, if_neg artin_galois_eq_lem_782]
      exact convex_measure_eq_zero_lem_642 S _ (Finset.mem_range.1 hm) hE

theorem convex_measure_eq_lem_392 (ha : ConvexMeasureNs1910 n a) (h1 : a 1 = 0) (hn : 1 ≤ n) (hE : MatrixLinearNs1134 E) :
    primeZmodDef_20 S n a E = D.zmod_eq_of_measurable_lem_2 (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a 0)) (zmodZmodDef_58 p 0 ∘ E) := by
  have h_exp_le_hyp_114 : MatrixLinearNs1134 (zmodZmodDef p 1 ∘ E) := ConvexMeasureNs1282.convex_measure_le_lem_882 hn hE
  have hpf := convex_measure_eq_lem_460 (p := p) ha 0
  have hd : ∀ m, IsZmodEqPred32 a p m = if m = 0 then AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a 0) else 0 := by
    intro m
    funext μ
    rcases m with _ | m
    · simp [IsZmodEqPred32, h1]
    · have h0 : ∀ i, 1 ≤ i → a i = 0 := by
        intro i hi
        induction i with
        | zero => omega
        | succ i ih =>
          rcases Nat.eq_zero_or_pos i with rfl | hi'
          · exact h1
          · funext x; exact le_antisymm ((ha.2.2.1 i x).trans (by rw [ih hi'])) bot_le
      simp [IsZmodEqPred32, AnalyticZeroFree.core_arithmetic_prop_lem_2, h0 (m + 1) (by omega), h0 (m + 2) (by omega)]
  rw [abs_eq_lem_598, (S.abs_prop_lem_10 hE).1.convex_measure_eq_lem_1656 (Finset.mem_range.2 hn) (convex_measure_eq_lem_7010 S ha hn)]
  · rw [hd, if_pos rfl]
    have h_step_hyp_47996 := S.sum_ne_zero_of_abs_lem (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a 0)) 1 (zmodZmodDef p 1 ∘ E) hpf h_exp_le_hyp_114
    have hX : matrixDerivDef_4 W 1 (zmodZmodDef p 1 ∘ E) = 0 := by
      simp only [matrixDerivDef_4, Finset.range_one, convex_measure_mem_lem_64]
      haveI : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
      rw [show zmodZmodDef p 0 ∘ (zmodZmodDef p 1 ∘ E) = fun _ => (0 : ZMod (p ^ 0)) from funext fun _ => Subsingleton.elim _ _]
      exact convex_measure_eq_zero_lem_312 _
    rw [hX, convex_measure_iff_lem_106] at h_step_hyp_47996
    change S.Z (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a 0)) 1 (zmodZmodDef p 1 ∘ E) = _
    rw [h_step_hyp_47996]
    simp only [convexMeasureDef_818, Finset.range_one, convex_measure_mem_lem_64]
    congr 1
    funext ω
    simp only [Function.comp, zmodZmodDef_58, zmodZmodDef, pow_zero, Nat.div_one, ZMod.val_natCast]
    rw [pow_one, ZMod.natCast_mod]
  · intro m hm hm0
    rw [hd, if_neg hm0]
    exact convex_measure_eq_zero_lem_642 S _ (Finset.mem_range.1 hm) hE

theorem convex_measure_eq_lem_1766 (hW : IsConvexMeasureIffPred8) {j : ℕ} (hj : j ≤ n) (hE : MatrixLinearNs1134 E) :
    primeZmodDef_20 S n (IsPrimeZmodLtPred4 j 1) E = IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef p j ∘ E) := by
  rw [convex_measure_eq_of_measurable_lem_34 S (γ := 1) measurable_const ⟨1, fun _ => le_rfl⟩ hj hE]
  have h_exp_le_hyp_114 : MatrixLinearNs1134 (zmodZmodDef p j ∘ E) := ConvexMeasureNs1282.convex_measure_le_lem_882 hj hE
  rw [show AnalyticZeroFree.core_arithmetic_prop_lem_2 p 1 = primeDef_52 p from rfl, ← S.convex_measure_eq_zero_lem_166 le_rfl hj]
  change S.G (primeDef_52 p) j j (zmodZmodDef p j ∘ E) = IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef p j ∘ E)
  have hpf := convex_measure_subset_lem_40 (p := p)
  have matrix_linear_eq_lem_7668 : primeIntegralPrimeDef p (primeDef_52 p) (primeDef_52 p) = primeIntegralPrimeDef_2 p (primeDef_52 p) := by
    simp only [primeIntegralPrimeDef, primeIntegralPrimeDef_2]
    congr 1
    funext μ
    simp only [primeDef_52, Set.indicator]
    split_ifs <;> simp
  have diff_on_diff_exists_lem_8 : primeIntegralPrimeDef_2 p (primeDef_52 p) = Real.log p := by
    have h1 : ∀ᵐ μ ∂zmodDef_38 p, μ ∉ (Set.Ico (1 : ℝ) p)ᶜ := measure_eq_zero_iff_ae_notMem.1 ArtinGaloisNs1612.convex_measure_eq_zero_lem_476
    have h2 := ArtinGaloisNs1612.cont_lt_lem (p := p) (Set.countable_singleton (1 : ℝ))
    have hI : ∀ᵐ μ ∂zmodDef_38 p, (primeDef_52 p μ : ℝ) = 1 := by
      filter_upwards [h1, h2] with μ hμ hμ'
      simp only [Set.mem_compl_iff, not_not] at hμ
      have h_step_hyp_37714 : μ ∈ matrix_linear_eq_lem_80 p := by
        rw [hW.1 p]
        exact ⟨lt_of_le_of_ne hμ.1 (fun h => hμ' (Set.mem_singleton_iff.2 h.symm)), hμ.2⟩
      simp [primeDef_52, Set.indicator_of_mem h_step_hyp_37714]
    simp only [primeIntegralPrimeDef_2]
    rw [integral_congr_ae hI, integral_const, smul_eq_mul, mul_one, ← D.convex_measure_eq_lem_2316 (by have := S.val_fld_5902; omega)]
    exact D.log_eq_zero_lem_28.2.2
  have hd : dist (S.G (primeDef_52 p) j j (zmodZmodDef p j ∘ E)) (IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef p j ∘ E)) ^ 2 = 0 := by
    rw [abs_le_lem_16, ← convex_measure_eq_zero_lem_266,
      show tensorLiouvilleDef_126 (S.G (primeDef_52 p) j j (zmodZmodDef p j ∘ E)) (S.G (primeDef_52 p) j j (zmodZmodDef p j ∘ E)) = _ from
        S.gram _ _ j j j _ hpf hpf le_rfl le_rfl h_exp_le_hyp_114,
      convex_measure_eq_lem_500 (S.G (primeDef_52 p) j j (zmodZmodDef p j ∘ E)) (IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef p j ∘ E)), S.convex_measure_eq_lem_2468 hpf le_rfl h_exp_le_hyp_114,
      convex_measure_eq_lem_5852 h_exp_le_hyp_114.1, h_exp_le_hyp_114.H, ZMod.card, Nat.cast_pow, Real.log_pow, matrix_linear_eq_lem_7668, diff_on_diff_exists_lem_8, min_self]
    ring
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hd)

theorem core_arithmetic_lt_lem_72 (ha : ConvexMeasureNs1910 n a) (hE : MatrixLinearNs1134 E) {u : W.M.F} (hu : ConvexMeasureNs956 u) : 0 ≤ tensorLiouvilleDef_126 (primeZmodDef_20 S n a E) u := by
  rw [convex_measure_eq_lem_500]
  refine le_trans ?_ (abs_sum_le_lem_160 u _ _)
  refine Finset.sum_nonneg fun m hm => ?_
  rw [convex_measure_eq_lem_500]
  have hj := Finset.mem_range.1 hm
  exact convex_measure_le_lem_1746 (S.convex_measure_le_lem_3974 (convex_measure_eq_lem_476 ha m) hj) (S.convex_measure_prop_lem_922 (convex_measure_eq_lem_476 ha m) (convex_measure_eq_lem_476 ha m) le_rfl le_rfl hj) hE hu

end AnalyticZeroFree.Cone
