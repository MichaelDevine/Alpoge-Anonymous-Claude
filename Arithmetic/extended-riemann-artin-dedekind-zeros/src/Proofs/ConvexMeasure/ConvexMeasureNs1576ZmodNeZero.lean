module
public import Proofs.CoreArithmetic.FilterZmod308
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEqPart2
public import Proofs.CombinatoricsGraph.FilterFieldAbsSumLe
public import Proofs.ConvexMeasure.ConeMeasurableEq68
public import Proofs.ConvexMeasure.ConeConvexMeasureLePart2
public import Proofs.ConvexMeasure.ArtinGaloisNs1612ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs2046ConvexMeasureEqPart4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1576

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r n : ℕ}

theorem zmod_ne_zero_of_inj_lem : Function.Injective fun v : Fin 3 => Node2.IsSubmoduleIffPred p (polynomial_rings_dvd_of_mvpoly_poly_lem v) := by
  intro i j h
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  fin_cases i <;> fin_cases j <;> simp [Node2.IsSubmoduleIffPred, polynomial_rings_dvd_of_mvpoly_poly_lem] at h ⊢
  all_goals first | exact h1 (by linear_combination h) | exact h1 (by linear_combination -h)

theorem convex_measure_eq_lem_914 (v : Fin 3) : zmodDef_330 p (Node2.IsSubmoduleIffPred p (polynomial_rings_dvd_of_mvpoly_poly_lem v)) = v := by
  have hinj := zmod_ne_zero_of_inj_lem (p := p)
  unfold zmodDef_330
  split_ifs with h0 h1
  · exact (hinj h0).symm
  · exact (hinj h1).symm
  · fin_cases v
    · exact absurd rfl h0
    · exact absurd rfl h1
    · rfl

theorem sum_mem_lem_2020 {β : Type*} [AddCommMonoid β] (f : Fin 3 → β) :
    ∑ x ∈ zmodDef_308 p, f (zmodDef_330 p x) = ∑ v, f v := by
  classical
  unfold zmodDef_308
  rw [Finset.sum_image (fun a _ b _ h => zmod_ne_zero_of_inj_lem h)]
  exact Finset.sum_congr rfl fun v _ => by rw [convex_measure_eq_lem_914]

theorem card_zmod_mem_lem_8 : (zmodDef_308 p).card = 3 := by
  classical
  unfold zmodDef_308
  rw [Finset.card_image_of_injective _ zmod_ne_zero_of_inj_lem]
  simp

theorem convex_measure_eq_of_zmod_lem_8 {x : OnePoint (ZMod p)} (hx : x ∈ zmodDef_308 p) : Node2.IsSubmoduleIffPred p (polynomial_rings_dvd_of_mvpoly_poly_lem (zmodDef_330 p x)) = x := by
  classical
  unfold zmodDef_308 at hx
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
  rw [convex_measure_eq_lem_914]

def zmodZmodDef_216 (p : ℕ) (x : OnePoint (ZMod p)) : Node2 :=
  open Classical in
  if x ∈ zmodDef_308 p then polynomial_rings_dvd_of_mvpoly_poly_lem (zmodDef_330 p x) else Option.map (fun k : ZMod p => ((k.val : ℕ) : ℤ)) x

theorem measurable_abs_zmod_eq_lem (x : OnePoint (ZMod p)) : Node2.IsSubmoduleIffPred p (zmodZmodDef_216 p x) = x := by
  classical
  unfold zmodZmodDef_216
  split_ifs with hx
  · exact convex_measure_eq_of_zmod_lem_8 hx
  · cases x with
    | infty => rfl
    | coe k =>
      show ((((k.val : ℕ) : ℤ) : ZMod p) : OnePoint (ZMod p)) = (k : OnePoint (ZMod p))
      simp

theorem convex_measure_eq_of_measurable_lem_146 {J : Set ℝ} (matrix_eq_zero_lem_168 : MeasurableSet J) (t : ℝ≥0) :
    AnalyticZeroFree.ConvexMeasureNs1910 n (t • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n (J.indicator fun _ => (1 : ℝ≥0))) := by
  refine ⟨fun m => ?_, ⟨t, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, Pi.smul_def]
    split_ifs
    · exact (measurable_const.indicator matrix_eq_zero_lem_168).const_smul t
    · simpa using measurable_const
  · simp only [Pi.smul_apply, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, smul_eq_mul]
    split_ifs
    · by_cases h : μ ∈ J <;> simp [Set.indicator, h]
    · simp
  · simp only [Pi.smul_apply, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, smul_eq_mul]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact absurd (by omega) ‹¬ m < n› | simp
  · funext μ
    simp [AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, show ¬ m < n by omega]

theorem measurable_exists_lem : AnalyticZeroFree.ConvexMeasureNs1910 n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem convex_measure_eq_lem_7354 (γ : ℝ → ℝ≥0) (s t : ℝ≥0) :
    AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (s • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n γ) (t • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n γ) =
      n * ((s : ℝ) * t * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p γ) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p γ)) := by
  unfold AnalyticZeroFree.Cone.matrixMatrixDef_4
  rw [Finset.sum_congr rfl (g := fun _ => (s : ℝ) * t * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p γ) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p γ)),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  intro i hi
  have hi' : i < n := Finset.mem_range.1 hi
  simp only [Pi.smul_apply, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, if_pos hi', primeIntegralPrimeDef, ← integral_const_mul]
  congr 1
  funext μ
  by_cases h : μ ∈ matrix_linear_eq_lem_80 p <;> simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, h] <;> ring

theorem sum_mem_lem_642 (r : ℕ) : ∑ i : Fin (r + 1), (((r - (i : ℕ) : ℕ) : ℝ)) = r * (r + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (((r - i : ℕ) : ℝ))) (r + 1), ← Nat.cast_sum]
  have h1 : ∑ j ∈ Finset.range (r + 1), (r - j) = ∑ j ∈ Finset.range (r + 1), j := by
    have := Finset.sum_range_reflect (fun j => j) (r + 1)
    simpa using this
  have h2 := Finset.sum_range_id_mul_two (r + 1)
  rw [h1]
  have h3 : ((∑ j ∈ Finset.range (r + 1), j : ℕ) : ℝ) * 2 = (r + 1) * r := by
    exact_mod_cast h2
  linarith

theorem sum_mem_lem_1678 (r : ℕ) : ∑ i : Fin (r + 1), ConvexMeasureNs188.rho r i = 0 := by
  unfold ConvexMeasureNs188.rho
  rw [Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) (r + 1)]
  have h2 := Finset.sum_range_id_mul_two (r + 1)
  have h3 : ((∑ j ∈ Finset.range (r + 1), j : ℕ) : ℝ) * 2 = (r + 1) * r := by
    exact_mod_cast h2
  push_cast at h3
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith

theorem convex_measure_le_lem_350 (r : ℕ) (i : Fin (r + 1)) : ConvexMeasureNs188.rho r i ^ 2 ≤ (r : ℝ) ^ 2 := by
  unfold ConvexMeasureNs188.rho
  have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
  have matrix_linear_eq_zero_lem_1390 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  nlinarith

theorem log_sum_le_lem_158 : (∀ v, 0 ≤ polynomial_rings_exists_lem_10 v ∧ polynomial_rings_exists_lem_10 v ≤ 1) ∧ ∑ v, polynomial_rings_exists_lem_10 v = 2 := by
  refine ⟨fun v => ?_, ?_⟩
  · fin_cases v <;> simp [polynomial_rings_exists_lem_10, A] <;> norm_num
  · simp [polynomial_rings_exists_lem_10, A, Fin.sum_univ_three]; norm_num

theorem log_eq_lem_44 : (zmodDef_38 p).real Set.univ = Real.log p := by
  have h1 : (zmodDef_38 p).real Set.univ = ((zmodDef_38 p).map Real.log).real Set.univ := by
    rw [measureReal_def, measureReal_def, Measure.map_apply Real.measurable_log MeasurableSet.univ,
      Set.preimage_univ]
  rw [h1, ConvexMeasureNs2046.measurable_log_eq_lem, measureReal_restrict_apply_univ, Real.volume_real_Ico]
  have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  simp [max_eq_left this]

theorem integral_eq_lem_184 (γ : ℝ → ℝ≥0) :
    ∫ μ in matrix_linear_eq_lem_80 p, (γ μ : ℝ) * γ μ ∂zmodDef_38 p = primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p γ) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p γ) := by
  unfold primeIntegralPrimeDef
  rw [← integral_indicator AnalyticZeroFree.Cone.measurable_eq_lem_68]
  congr 1
  funext μ
  by_cases h : μ ∈ matrix_linear_eq_lem_80 p <;> simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, h]

theorem log_le_of_measurable_lem (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hp : 7 ≤ p) {core_arithmetic_eq_of_matrix_lem_476 : ℝ≥0} {J : Set ℝ} (matrix_eq_zero_lem_168 : MeasurableSet J)
    (h_step_hyp_21432 : J ⊆ Set.Ici (2 * (core_arithmetic_eq_of_matrix_lem_476 : ℝ)) ∩ matrix_linear_eq_lem_80 p) {j : ℕ} (hj : j < n) :
    primeZmodDef_44 p r (zmodDef_308 p)
        (fun x => (core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 (zmodDef_330 p x)).toNNReal) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n (J.indicator fun _ => (1 : ℝ≥0)))
        (fun _ => 0) j ≤
      (r + 1) * r ^ 2 * Real.log p + (r + 1) * ((r : ℝ) * core_arithmetic_eq_of_matrix_lem_476) ^ 2 *
        primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (J.indicator fun _ => (1 : ℝ≥0))) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (J.indicator fun _ => (1 : ℝ≥0))) := by
  classical
  set γ : ℝ → ℝ≥0 := J.indicator fun _ => (1 : ℝ≥0) with hγ
  set ω : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0 :=
    fun x => (core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 (zmodDef_330 p x)).toNNReal) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n γ with h_step_hyp_9616
  have := ArtinGaloisNs1612.measurable_integral_le_lem (p := p)
  have h_step_hyp_26646 : Measurable γ := measurable_const.indicator matrix_eq_zero_lem_168
  have h_step_hyp_25540 : ∀ μ, (γ μ : ℝ) = if μ ∈ J then 1 else 0 := fun μ => by
    by_cases h : μ ∈ J <;> simp [hγ, h]
  have hω : ∀ v μ, (ω v j μ : ℝ) = core_arithmetic_eq_of_matrix_lem_476 * polynomial_rings_exists_lem_10 (zmodDef_330 p v) * γ μ := fun v μ => by
    simp [h_step_hyp_9616, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, hj, Real.coe_toNNReal _ (log_sum_le_lem_158.1 _).1]
  have hS : ∀ μ, ∑ v ∈ zmodDef_308 p, (ω v j μ : ℝ) = 2 * core_arithmetic_eq_of_matrix_lem_476 * γ μ := fun μ => by
    simp_rw [hω]
    rw [sum_mem_lem_2020 (fun k => (core_arithmetic_eq_of_matrix_lem_476 : ℝ) * polynomial_rings_exists_lem_10 k * γ μ), ← Finset.sum_mul, ← Finset.mul_sum, log_sum_le_lem_158.2]
    ring
  have hK : ∀ μ, ∑ v ∈ zmodDef_308 p, ((((fun _ => (0 : ℕ → ℝ → ℝ≥0)) v j μ : ℝ≥0) : ℝ) + r * (ω v j μ : ℝ) / 2) =
      r * core_arithmetic_eq_of_matrix_lem_476 * γ μ := fun μ => by
    simp only [Pi.zero_apply, NNReal.coe_zero, zero_add]
    rw [← Finset.sum_div, ← Finset.mul_sum, hS]
    ring
  have hg : ∀ μ ∈ matrix_linear_eq_lem_80 p, (AnalyticZeroFree.Cone.zmodZmodDef_270 (zmodDef_308 p) ω j μ : ℝ) ≤ 1 := fun μ hμ' => by
    have hμ := AnalyticZeroFree.Cone.convex_measure_le_lem_700 hW hμ'
    have hμ0 : 0 < μ := lt_trans one_pos hμ.1
    have hsum : ∑ v ∈ zmodDef_308 p, ω v j μ / μ.toNNReal ≤ 1 := by
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [← Finset.sum_div, hS, Real.coe_toNNReal _ hμ0.le, h_step_hyp_25540]
      split_ifs with h
      · rw [div_le_one hμ0]
        have := (h_step_hyp_21432 h).1
        simp only [Set.mem_Ici] at this
        linarith
      · simp
    have h_eq_hyp_6180 : ∀ v ∈ zmodDef_308 p, 2 * (ω v j μ / μ.toNNReal) ≤ ∑ u ∈ zmodDef_308 p, ω u j μ / μ.toNNReal := by
      intro v _
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [← Finset.sum_div, hS, hω, Real.coe_toNNReal _ hμ0.le]
      have h1 := (log_sum_le_lem_158.2 ▸ log_sum_le_lem_158).1 (zmodDef_330 p v)
      have h_le_hyp_8336 : (0 : ℝ) ≤ γ μ := NNReal.coe_nonneg _
      have h_ne_zero_hyp_608 : (0 : ℝ) ≤ core_arithmetic_eq_of_matrix_lem_476 := NNReal.coe_nonneg _
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hμ0.le
      nlinarith [mul_nonneg h_ne_zero_hyp_608 h_le_hyp_8336, h1.1, h1.2]
    have hd := combinatorics_graph_le_of_card_sum_lem hp card_zmod_mem_lem_8 hsum h_eq_hyp_6180
    unfold AnalyticZeroFree.Cone.zmodZmodDef_270
    push_cast
    rw [Real.coe_toNNReal _ hμ0.le]
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    calc μ * (zmodZmodDef_106 (zmodDef_308 p) fun v => ω v j μ / μ.toNNReal : ℝ) ≤ μ * (1 / p) :=
          mul_le_mul_of_nonneg_left hd hμ0.le
      _ ≤ 1 := by rw [mul_one_div, div_le_one hp0]; exact hμ.2.le
  unfold primeZmodDef_44
  have h_step_hyp_13628 : Integrable (fun μ => (γ μ : ℝ) * γ μ) (zmodDef_38 p |>.restrict (matrix_linear_eq_lem_80 p)) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun μ => ?_)
    · exact ((measurable_coe_nnreal_real.comp h_step_hyp_26646).mul (measurable_coe_nnreal_real.comp h_step_hyp_26646)).aestronglyMeasurable
    · rw [h_step_hyp_25540]; split_ifs <;> simp
  have hint : Integrable (fun μ => ((r : ℝ) + 1) * r ^ 2 + (r + 1) * ((r : ℝ) * core_arithmetic_eq_of_matrix_lem_476) ^ 2 * ((γ μ : ℝ) * γ μ))
      (zmodDef_38 p |>.restrict (matrix_linear_eq_lem_80 p)) :=
    (integrable_const _).add (h_step_hyp_13628.const_mul _)
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun μ => Finset.sum_nonneg fun i _ => sq_nonneg _) hint
    (ae_restrict_of_forall_mem AnalyticZeroFree.Cone.measurable_eq_lem_68 fun μ hμ => ?_)) ?_
  · simp only
    rw [hK μ]
    have hg0 : (0 : ℝ) ≤ AnalyticZeroFree.Cone.zmodZmodDef_270 (zmodDef_308 p) ω j μ := NNReal.coe_nonneg _
    have hg1 := hg μ hμ
    set g : ℝ := (AnalyticZeroFree.Cone.zmodZmodDef_270 (zmodDef_308 p) ω j μ : ℝ)
    have matrix_linear_eq_lem_5150 : ∀ i : Fin (r + 1), (g * ConvexMeasureNs188.rho r i + r * core_arithmetic_eq_of_matrix_lem_476 * γ μ) ^ 2 =
        g ^ 2 * ConvexMeasureNs188.rho r i ^ 2 + 2 * g * (r * core_arithmetic_eq_of_matrix_lem_476 * γ μ) * ConvexMeasureNs188.rho r i + (r * core_arithmetic_eq_of_matrix_lem_476 * γ μ) ^ 2 := fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => matrix_linear_eq_lem_5150 i, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, sum_mem_lem_1678, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have norm_le_lem_480 : ∑ i : Fin (r + 1), ConvexMeasureNs188.rho r i ^ 2 ≤ (r + 1) * r ^ 2 := by
      refine le_trans (Finset.sum_le_sum fun i _ => convex_measure_le_lem_350 r i) ?_
      simp
    have hg2 : g ^ 2 ≤ 1 := by nlinarith
    have h_sum_le_hyp_94 : 0 ≤ ∑ i : Fin (r + 1), ConvexMeasureNs188.rho r i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    push_cast
    nlinarith [mul_le_mul hg2 norm_le_lem_480 h_sum_le_hyp_94 zero_le_one]
  · rw [integral_add (integrable_const _) (h_step_hyp_13628.const_mul _),
      integral_const, integral_const_mul, integral_eq_lem_184, smul_eq_mul, measureReal_restrict_apply_univ]
    have hm : (zmodDef_38 p).real (matrix_linear_eq_lem_80 p) ≤ Real.log p :=
      log_eq_lem_44 (p := p) ▸ measureReal_mono (Set.subset_univ _)
    have hc : (0 : ℝ) ≤ (r + 1) * r ^ 2 := by positivity
    nlinarith

end ArtinDedekindLSeries.ConvexMeasureNs1576
