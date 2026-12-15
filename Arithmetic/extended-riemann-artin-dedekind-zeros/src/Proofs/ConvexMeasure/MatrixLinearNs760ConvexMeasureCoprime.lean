module
public import Proofs.CoreArithmetic.MatrixLinearNs760ArtinGaloisStruct152
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureNs2144
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1702MeasurablePrimeLe
public import Proofs.CoreArithmetic.CoreArithmeticNs2318MetricConvexMeasureEqPart2

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.MatrixLinearNs760
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} {r n : ℕ}
variable (S : WittSubspaceNs1120 D) {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)} {σ : AbsAbsStruct r}

theorem convex_measure_prop_of_coprime_zmod_lem (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hn : 1 ≤ n) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (hσ : IsConvexMeasureEqPred56 n σ)
    (h_step_hyp_6148 : IsConvexMeasureLePred148 p σ) (f g : (ZMod p)[X]) (hfg : IsCoprime f g) (hδ : 1 ≤ natDegDef_16 f g)
    (N : Finset (OnePoint (ZMod p))) (e : OnePoint (ZMod p) → ℕ)
    (he : ∀ v ∈ N, e v ≠ 0 → zmodZmodDef_8 f g (linear_recurrence_le_lem p v) = linear_recurrence_le_lem p v ∧ e v ≤ IsZmodExistsPred14 f g (linear_recurrence_le_lem p v))
    (y y₀ : OnePoint (ZMod p) → AbsAbsStruct r) (hy : ∀ v, IsConvexMeasureEqPred56 n (y v)) (hy0 : ∀ v, e v = 0 → y v = 0)
    (hy₀ : ∀ v, IsConvexMeasureEqPred56 n (y₀ v)) (h_step_hyp_33060 : ∀ v, ConvexMeasureNs1216 p (y₀ v))
    (val_fld_2332 : ∀ v (i : Fin r) (l : ℕ), ∀ μ ∈ matrix_linear_eq_lem_80 p, (∃ i' l', σ i' l' μ ≠ 0) →
      y v i.castSucc l μ ≤ y v i.succ l μ + ((e v : ℝ) * μ).toNNReal)
    (ℓ h_prime_hyp : OnePoint (ZMod p) → Node2) (hℓ : ∀ v, (ℓ v).IsSubmoduleIffPred p = v) (h_ne_zero_hyp_1496 : ∀ v, (h_prime_hyp v).IsSubmoduleIffPred p = v)
    (h_step_hyp_41434 : ∀ v, ℓ v = none → ConvexMeasureNs1216 p (y v)) (u : OnePoint (ZMod p) → W.M.F) (hu : ∀ v, ConvexMeasureNs956 (u v))
    (s t : Node2) (ht : linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (t.IsSubmoduleIffPred p) = zmodZmodDef_8 f g (linear_recurrence_le_lem p (s.IsSubmoduleIffPred p))) :
    ∑ v ∈ N, (primeSumPrimeDef p n (y v) σ + primePrimeDef_12 p n (y₀ v) σ) - natDegDef_16 f g * sumPrimeDef_10 p n σ ≤
      tensorLiouvilleDef_126 (zmodDef_6 p N (fun v => IsAbsZmodPropPred8 S n (y v) Z (ℓ v) ⊞₂ IsAbsZmodPropPred8 S n (y₀ v) Z (h_prime_hyp v) ⊞₂ u v) (s.IsSubmoduleIffPred p))
        (IsAbsZmodPropPred8 S n σ Z t) := by
  classical
  set z : OnePoint (ZMod p) → W.M.F :=
    fun v => IsAbsZmodPropPred8 S n (y v) Z (ℓ v) ⊞₂ IsAbsZmodPropPred8 S n (y₀ v) Z (h_prime_hyp v) ⊞₂ u v with hz
  set L : ℝ := ∑ v ∈ N, (primeSumPrimeDef p n (y v) σ + primePrimeDef_12 p n (y₀ v) σ) - (natDegDef_16 f g : ℝ) * sumPrimeDef_10 p n σ with hL
  set hh : W.M.F := zmodDef_6 p N z (s.IsSubmoduleIffPred p) with h_step_hyp_32114
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set E : ℝ := ∑ v ∈ N, ((e v : ℝ) + 1) with hE
  have h_step_hyp_4904 : 0 ≤ E := Finset.sum_nonneg fun v _ => by positivity
  have h_ne_zero_hyp_608 : (0 : ℝ) ≤ (natDegDef_16 f g : ℝ) := by positivity
  have hK : 0 < E + (natDegDef_16 f g : ℝ) + norm_integral_eq_of_measurable_lem hh + 1 := by
    have := convex_measure_eq_zero_lem_728 hh; linarith
  set δ : ℝ := ε / (E + (natDegDef_16 f g : ℝ) + norm_integral_eq_of_measurable_lem hh + 1) with h_step_hyp_59250
  have prop_fld_1140 : 0 < δ := div_pos hε hK
  have h_le_hyp_11792 : (E + (natDegDef_16 f g : ℝ) + norm_integral_eq_of_measurable_lem hh + 1) * δ = ε := by
    rw [h_step_hyp_59250]; field_simp
  set y' : OnePoint (ZMod p) → AbsAbsStruct r := fun v => ((e v : ℝ≥0)⁻¹) • y v with hy'
  have h_step_hyp_17418 : ∀ v, IsConvexMeasureEqPred56 n (y' v) := fun v i => AnalyticZeroFree.ConvexMeasureNs1702.combinatorics_graph_eq_lem_3096 (hy v i) _
  have hyy' : ∀ v, (e v : ℝ≥0) • y' v = y v := by
    intro v
    show (e v : ℝ≥0) • ((e v : ℝ≥0)⁻¹ • y v) = y v
    by_cases h0 : e v = 0
    · rw [hy0 v h0, h0]; simp
    · rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast h0), one_smul]
  have h_step_hyp_27264 : ∀ v (i : Fin r) (l : ℕ), ∀ μ ∈ matrix_linear_eq_lem_80 p, (∃ i' l', σ i' l' μ ≠ 0) →
      y' v i.castSucc l μ ≤ y' v i.succ l μ + μ.toNNReal := by
    intro v i l μ hμ coeff_ne_zero_of_val_lem
    simp only [hy', Pi.smul_apply, smul_eq_mul]
    by_cases h0 : e v = 0
    · simp [h0]
    · have h := val_fld_2332 v i l μ hμ coeff_ne_zero_of_val_lem
      have hm : ((e v : ℝ) * μ).toNNReal = (e v : ℝ≥0) * μ.toNNReal := by
        rw [Real.toNNReal_mul (Nat.cast_nonneg _)]; simp
      rw [hm] at h
      calc (e v : ℝ≥0)⁻¹ * y v i.castSucc l μ
          ≤ (e v : ℝ≥0)⁻¹ * (y v i.succ l μ + (e v : ℝ≥0) * μ.toNNReal) := by gcongr
        _ = (e v : ℝ≥0)⁻¹ * y v i.succ l μ + μ.toNNReal := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast h0), one_mul]
  have h_step_hyp_22528 : ∀ v, ℓ v = none → ConvexMeasureNs1216 p (y' v) := by
    intro v core_arithmetic_eq_lem_15176 i j μ hμ
    simp only [hy', Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h_step_hyp_41434 v core_arithmetic_eq_lem_15176 i j μ hμ) zero_le
  have hgr : ∀ v, primeSumPrimeDef p n (y v) σ = (e v : ℝ) * primeSumPrimeDef p n (y' v) σ := by
    intro v
    rw [← convex_measure_eq_lem_1360 S (hy v) hσ IsConvexMeasureExistsPred82 (some 0), ← hyy' v, convex_measure_eq_lem_6202 S (h_step_hyp_17418 v) _ IsConvexMeasureExistsPred82, convex_measure_eq_lem_1146,
      convex_measure_eq_lem_1360 S (h_step_hyp_17418 v) hσ IsConvexMeasureExistsPred82]
    simp
  let polynomialRingsDef_766 : OnePoint (ZMod p) ⊕ OnePoint (ZMod p) → AbsAbsStruct r := Sum.elim y' y₀
  have h_step_hyp_19990 : ∀ j, IsConvexMeasureEqPred56 n (polynomialRingsDef_766 j) := by
    rintro (v | v)
    · exact h_step_hyp_17418 v
    · exact hy₀ v
  obtain ⟨c⟩ := convex_measure_nonempty_lem_18 S hW hn IsConvexMeasureExistsPred82 hσ h_step_hyp_6148 polynomialRingsDef_766 h_step_hyp_19990 prop_fld_1140
  obtain ⟨η, h_ne_zero_hyp_2080, h_step_hyp_58334, h_step_hyp_16218, h_step_hyp_31408, h_step_hyp_27898, -⟩ := ArtinGaloisStruct152 f g hfg hδ c.convex_measure_eq_lem_2858
  have hinj : Function.Injective (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) := (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p).injective
  have hcon : ∀ v ∈ N, primeSumPrimeDef p n (y v) σ - (e v : ℝ) * δ ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (IsAbsZmodPropPred8 S n (y v) Z (ℓ v)) η := by
    intro v core_arithmetic_eq_lem_15176
    by_cases h0 : e v = 0
    · have witt_subspace_eq_zero_lem_174 : IsAbsZmodPropPred8 S n (y v) Z (ℓ v) = 0 := by
        rw [← hyy' v, convex_measure_eq_lem_6202 S (h_step_hyp_17418 v) _ IsConvexMeasureExistsPred82, h0, Nat.cast_zero, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]
      rw [witt_subspace_eq_zero_lem_174, ConvexMeasureNs1422.convex_measure_eq_zero_lem_968, hgr v, h0]; simp
    · obtain ⟨hfix, hle⟩ := he v core_arithmetic_eq_lem_15176 h0
      have h_step_hyp_14068 : 0 < IsZmodExistsPred14 f g (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) := lt_of_lt_of_le (Nat.pos_of_ne_zero h0) hle
      have h1 := c.con (Sum.inl v) (h_step_hyp_27264 v) (ℓ v) (h_step_hyp_22528 v)
      simp only [polynomialRingsDef_766, Sum.elim_inl] at h1
      rw [hℓ v] at h1
      have core_arithmetic_eq_lem_23628 := h_step_hyp_31408 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (IsAbsZmodPropPred8 S n (y' v) Z (ℓ v))
      rw [hfix] at core_arithmetic_eq_lem_23628
      set R : ℕ := IsZmodExistsPred14 f g (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) with h_eq_hyp_7114
      set a : ℝ≥0 := (e v : ℝ≥0) / (R : ℝ≥0) with ha
      have h_ne_zero_hyp_1972 : (R : ℝ≥0) ≠ 0 := by exact_mod_cast h_step_hyp_14068.ne'
      have polynomial_rings_lt_lem_106 : a ≤ 1 := by
        rw [ha]; exact div_le_one_of_le₀ (by exact_mod_cast hle) zero_le
      have h_mem_hyp_1580 : a * (R : ℝ≥0) = (e v : ℝ≥0) := by rw [ha, div_mul_cancel₀ _ h_ne_zero_hyp_1972]
      have h_eq_hyp_478 : (a : ℝ) * (R : ℝ) = (e v : ℝ) := by exact_mod_cast h_mem_hyp_1580
      have h_eq_hyp_8450 := ConvexMeasureNs1422.matrix_linear_eq_lem_7412 (ξ := η) (s := linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) 0
        ((R : ℝ≥0) • IsAbsZmodPropPred8 S n (y' v) Z (ℓ v)) (a : ℝ) ⟨a.2, by exact_mod_cast polynomial_rings_lt_lem_106⟩
      beta_reduce at h_eq_hyp_8450
      rw [CoreArithmeticNs2318.core_arithmetic_eq_lem_25250 _ polynomial_rings_lt_lem_106, smul_smul, h_mem_hyp_1580, ConvexMeasureNs1422.convex_measure_eq_zero_lem_968,
        ← convex_measure_eq_lem_6202 S (h_step_hyp_17418 v) (e v : ℝ≥0) IsConvexMeasureExistsPred82, hyy' v] at h_eq_hyp_8450
      have h7 : (a : ℝ) * ((R : ℝ) * (primeSumPrimeDef p n (y' v) σ - δ)) ≤
          (a : ℝ) * ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) ((R : ℝ≥0) • IsAbsZmodPropPred8 S n (y' v) Z (ℓ v)) η :=
        mul_le_mul_of_nonneg_left
          (le_trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) core_arithmetic_eq_lem_23628) a.2
      have h_dvd_hyp_98 : (a : ℝ) * ((R : ℝ) * (primeSumPrimeDef p n (y' v) σ - δ)) =
          (e v : ℝ) * primeSumPrimeDef p n (y' v) σ - (e v : ℝ) * δ := by
        rw [← mul_assoc, h_eq_hyp_478]; ring
      rw [hgr v]
      linarith
  have coreArithmeticDef_2740 : ∀ v ∈ N, primeSumPrimeDef p n (y v) σ + primePrimeDef_12 p n (y₀ v) σ - ((e v : ℝ) + 1) * δ ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (z v) η := by
    intro v core_arithmetic_eq_lem_15176
    have h1 := hcon v core_arithmetic_eq_lem_15176
    have h2 := c.gen (Sum.inr v) (h_step_hyp_33060 v) (h_prime_hyp v)
    have h3 := c.pos (u v) (hu v)
    simp only [polynomialRingsDef_766, Sum.elim_inr] at h2
    rw [← h_step_hyp_27898] at h2 h3
    have h4 := ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 (ξ := η) (s := linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (z := IsAbsZmodPropPred8 S n (y v) Z (ℓ v))
      (z' := IsAbsZmodPropPred8 S n (y₀ v) Z (h_prime_hyp v))
    have h5 := ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 (ξ := η) (s := linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v)
      (z := IsAbsZmodPropPred8 S n (y v) Z (ℓ v) ⊞₂ IsAbsZmodPropPred8 S n (y₀ v) Z (h_prime_hyp v)) (z' := u v)
    simp only [hz]
    linarith
  set N' : Finset (OnePoint (AlgClosureLoc6 p)) := N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) with hN'
  set z' : OnePoint (AlgClosureLoc6 p) → W.M.F := fun w => z (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) w) with hz'
  have h_eq_hyp_7932 : ∀ v, z' (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) = z v := fun v => by
    simp only [hz']
    rw [Function.leftInverse_invFun hinj v]
  have h_step_hyp_31798 : L - E * δ - (natDegDef_16 f g : ℝ) * δ ≤ ConvexMeasureNs1422.PolynomialRingsLemmasNs N' z' η := by
    have hsum : ∑ v ∈ N, (primeSumPrimeDef p n (y v) σ + primePrimeDef_12 p n (y₀ v) σ - ((e v : ℝ) + 1) * δ) ≤
        ∑ v ∈ N, ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (z v) η := Finset.sum_le_sum coreArithmeticDef_2740
    have h_step_hyp_47186 : ConvexMeasureNs1422.PolynomialRingsLemmasNs N' z' η = ∑ v ∈ N, ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (z v) η - η.matrix_linear_le_lem_12 := by
      simp only [ConvexMeasureNs1422.PolynomialRingsLemmasNs, hN', Finset.sum_map, h_eq_hyp_7932]
    have h_le_hyp_566 : ∑ v ∈ N, ((e v : ℝ) + 1) * δ = E * δ := by rw [hE, Finset.sum_mul]
    rw [Finset.sum_sub_distrib, h_le_hyp_566] at hsum
    have matrix_linear_eq_lem_5466 : η.matrix_linear_le_lem_12 ≤ (natDegDef_16 f g : ℝ) * (sumPrimeDef_10 p n σ + δ) :=
      le_trans h_step_hyp_16218 (mul_le_mul_of_nonneg_left c.matrix_linear_le_lem_882 h_ne_zero_hyp_608)
    rw [mul_add] at matrix_linear_eq_lem_5466
    rw [h_step_hyp_47186, hL]
    linarith
  have hle := (convex_measure_eq_lem_3984 p N' z').le η h_ne_zero_hyp_2080
  have h_step_hyp_26934 := ConvexMeasureNs1422.convex_measure_le_lem_186 (ξ := η) (η := submoduleDef p N' z') (s := linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (s.IsSubmoduleIffPred p))
  have hCf : (submoduleDef p N' z').convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (s.IsSubmoduleIffPred p)) = hh := by
    rw [convex_measure_eq_lem_6696]; rfl
  have h_step_hyp_56530 : η.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (s.IsSubmoduleIffPred p)) = c.η.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (t.IsSubmoduleIffPred p)) := by
    rw [h_step_hyp_58334, ← ht]
  rw [hCf, h_step_hyp_56530] at h_step_hyp_26934
  have h_step_hyp_47996 := c.zmod_le_fld_6 t
  have hlip := abs_le_lem_896 hh (c.η.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (t.IsSubmoduleIffPred p))) (IsAbsZmodPropPred8 S n σ Z t)
  rw [convex_measure_eq_lem_500 hh, convex_measure_eq_lem_500 hh] at hlip
  have h_eq_hyp_7488 := (abs_le.1 hlip).2
  have hm : norm_integral_eq_of_measurable_lem hh * dist (c.η.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (t.IsSubmoduleIffPred p))) (IsAbsZmodPropPred8 S n σ Z t) ≤ norm_integral_eq_of_measurable_lem hh * δ :=
    mul_le_mul_of_nonneg_left h_step_hyp_47996 (convex_measure_eq_zero_lem_728 _)
  rw [convex_measure_eq_lem_500]
  nlinarith [h_le_hyp_11792]

end ArtinDedekindLSeries.MatrixLinearNs760
