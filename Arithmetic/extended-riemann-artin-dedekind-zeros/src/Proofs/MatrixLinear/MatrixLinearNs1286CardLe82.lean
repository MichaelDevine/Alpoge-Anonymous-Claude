module

public import Proofs.CoreArithmetic.CoreArithmeticNs810SumLeFin
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure650
public import Proofs.CoreArithmetic.CoreArithmeticNs2200ConvexMeasureNs1330
public import Proofs.MatrixLinear.CoreArithmeticNs2200MatrixLinearCard
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureLt
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesLogExpIff
public import Proofs.ConvexMeasure.ConvexMeasureNs1038ZmodEqPrime
public import Proofs.CoreArithmetic.ConvexMeasureNs1038LogLt56
public import Proofs.ConvexMeasure.ConeConvexMeasureEqPart4
public import Proofs.ConvexMeasure.ConeConvexMeasureNs2250
public import Proofs.MatrixLinear.AnalyticZeroFreeZmodEq1002
public import Proofs.ConvexMeasure.ConvexMeasureNs1348DerivNormEventually
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeMatrixLinearEq

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.MatrixLinearNs1286

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs810 ArtinDedekindLSeries.ConvexMeasureNs1038

theorem card_le_lem_82 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {Θ : ℝ}
    {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ}
    {Hn J ϖ lam : ℝ} {t : ℝ≥0} {wi : ℤ},
    MatrixLinearNs104 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t → ConvexMeasureNs1330 c Θ sc h η (Fintype.card σ) → (m : ℝ) ≤ Θ →
    sc.T ^ c ≤ (t : ℝ) → ArtinGaloisStruct162 a ν Hn wi →
    ∀ π, IsCoreArithmeticPropPred88 w sc ν a wi t (convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.up π)) (convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.lo π))
      (convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f) (e.up π)) (convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f) (e.lo π))
      (Θ * Real.sqrt η / 2) := by
  refine ⟨1, ?_⟩
  intro w sc h η m k₀ k₁ Θ σ Pl h_step_hyp_49496 _ _ _ _ e f A q a k ν Hn J ϖ lam t wi hH h_le_hyp_8786 h_le_hyp_6188 h_tendsto_hyp_58 h_step_hyp_29500 π
  classical
  have h_lt_hyp_1032 : 0 < η := hH.val_fld_6058
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < t := by exact_mod_cast hH.convex_measure_le_lem_750
  have infPlaceFinPlaceDiscrDef : 0 < h := lt_of_lt_of_le matrix_linear_exists_lem_1318 hH.matrix_linear_le_lem_810
  have h_le_hyp_10286 : 1 ≤ Θ := by
    have val_fld_5644 : (3 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hH.polynomial_rings_exists_lem_300.1
    have h_eq_hyp_1590 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hl : 1 ≤ Real.log sc.T := by
      rw [Real.le_log_iff_exp_le (by linarith)]; linarith
    linarith [h_le_hyp_8786.log_le_lem_1572]
  have h_le_hyp_6070 : η ≤ 1 := by
    have h1 := h_le_hyp_8786.prop_fld_1322
    have h2 : Θ ^ (-((1 : ℕ) : ℝ)) ≤ 1 := by
      rw [Nat.cast_one, Real.rpow_neg_one]; exact inv_le_one_of_one_le₀ h_le_hyp_10286
    linarith
  have prop_fld_1940 : 3 ≤ k := hH.artin_galois_le_lem_1336
  have hA2 : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hH.ideal_prime_card_le_lem_2
  have hsa : ConvexMeasureNs1910 sc.n (convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.up π)) :=
    convex_measure_exists_lem_366 (AbelianHeightsNs136.measurable_lt_lem_22 (hH.ok _) h η) hH.combinatorics_graph_le_lem_680
  have polynomial_rings_eq_lem_5442 : ConvexMeasureNs1910 sc.n (convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.lo π)) :=
    convex_measure_exists_lem_366 (AbelianHeightsNs136.measurable_lt_lem_22 (hH.ok _) h η) hH.combinatorics_graph_le_lem_680
  have hX : ConvexMeasureNs1910 sc.n (convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f) (e.up π)) :=
    convex_measure_exists_lem_366 (AbelianHeightsNs136.measurable_lt_lem_22 (convex_measure_prop_lem_1672 hH _) h η) hH.combinatorics_graph_le_lem_680
  have hY : ConvexMeasureNs1910 sc.n (convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f) (e.lo π)) :=
    convex_measure_exists_lem_366 (AbelianHeightsNs136.measurable_lt_lem_22 (convex_measure_prop_lem_1672 hH _) h η) hH.combinatorics_graph_le_lem_680
  have hint : ∀ j μ, convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.lo π) j μ ≤ convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.up π) j μ ∧
      convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.up π) (j + 1) μ ≤ convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.lo π) j μ := by
    intro j μ
    rcases le_or_gt μ 0 with hμ | hμ
    · simp [log_eq_zero_lem_22 _ hμ]
    · rw [log_lt_lem_56 _ _ hμ, log_lt_lem_56 _ _ hμ, log_lt_lem_56 _ _ hμ]
      obtain ⟨p1, p2⟩ := hH.CombinatoricsGraphNs350 π (⌈Real.log (μ / h) / η⌉ - 1)
      constructor
      · apply mul_le_mul_of_nonneg_left _ bot_le
        split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
      · apply mul_le_mul_of_nonneg_left _ bot_le
        split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  have h_step_hyp_26178 : ∀ j μ, (t • convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.lo π)) j μ ≤ (t • convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.up π)) j μ ∧
      (t • convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.up π)) (j + 1) μ ≤ (t • convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.lo π)) j μ := by
    intro j μ
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_le_mul_of_nonneg_left (hint j μ).1 bot_le, mul_le_mul_of_nonneg_left (hint j μ).2 bot_le⟩
  have val_fld_2332 : ∀ j μ, (t • convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.up π)) j μ = (t • convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.lo π)) j μ ∨
      (2 * μ / k ≤ ((t • convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.up π)) j μ : ℝ) - (t • convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.lo π)) j μ ∧
        ((t • convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.up π)) j μ : ℝ) - (t • convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.lo π)) j μ ≤ μ) := by
    intro j μ
    rcases le_or_gt μ 0 with hμ | hμ
    · left; simp [log_eq_zero_lem_22 _ hμ]
    simp only [Pi.smul_apply, smul_eq_mul, log_lt_lem_56 _ _ hμ]
    obtain ⟨p1, p2⟩ := hH.CombinatoricsGraphNs350 π (⌈Real.log (μ / h) / η⌉ - 1)
    by_cases hu : j < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1) <;>
      by_cases hl : j < f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1)
    · left; simp [hu, hl]
    · right
      have hD : j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧
          f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1) := by omega
      obtain ⟨-, h_step_hyp_7726, h_step_hyp_31348, -⟩ := log_exp_le_lem_178 hH π j hμ hD
      simp only [hu, hl, if_true, if_false, mul_one, mul_zero, NNReal.coe_mul, NNReal.coe_zero, sub_zero]
      have hA1 : (A : ℝ) ≤ 1 := by exact_mod_cast hH.core_arithmetic_le_lem_2526
      have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have val_fld_4140 : lam = k * (t : ℝ) := hH.log_abs_sum_mem_lem_4
      have h_le_hyp_7998 : 16 * h ≤ lam := hH.convex_measure_le_lem_2478
      constructor
      · rw [div_le_iff₀ core_arithmetic_exists_lem_758]
        have : (t : ℝ) * A * k = A * lam := by rw [val_fld_4140]; ring
        rw [this]
        nlinarith
      · have : (t : ℝ) * A ≤ t := by nlinarith
        linarith [hH.matrix_linear_le_lem_810]
    · exfalso; omega
    · left; simp [hu, hl]
  obtain ⟨h_le_hyp_6578, artin_galois_eq_lem_10008, h_step_hyp_15880⟩ := convex_measure_prop_lem_724 (k := k) (combinatorics_graph_eq_lem_3096 hsa t) (combinatorics_graph_eq_lem_3096 polynomial_rings_eq_lem_5442 t) h_step_hyp_26178 val_fld_2332
  have hfin : η / 4 * Real.sqrt (m * Real.log (2 * h / h)) + η / 4 * Real.sqrt (m * Real.log (2 * h / h)) ≤
      Θ * Real.sqrt η / 2 := by
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log (2 * h / h) = Real.log 2 := by rw [mul_div_assoc, div_self infPlaceFinPlaceDiscrDef.ne', mul_one]
    rw [polynomial_rings_mem_of_mvpoly_poly_lem_170]
    have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have h_log_le_hyp_998 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hsq : Real.sqrt (m * Real.log 2) ≤ Real.sqrt Θ :=
      Real.sqrt_le_sqrt (by nlinarith)
    have val_fld_128 : Real.sqrt η * Real.sqrt η = η := Real.mul_self_sqrt h_lt_hyp_1032.le
    have h_ne_zero_hyp_1552 : Real.sqrt Θ * Real.sqrt Θ = Θ := Real.mul_self_sqrt (by linarith)
    have h_lt_hyp_964 : Real.sqrt η ≤ 1 := Real.sqrt_le_one.mpr h_le_hyp_6070
    have h_supp_hyp_8 : 1 ≤ Real.sqrt Θ := Real.one_le_sqrt.mpr h_le_hyp_10286
    have h_sqrt_le_hyp_6 : 0 ≤ Real.sqrt η := Real.sqrt_nonneg η
    have key : η * Real.sqrt Θ ≤ Θ * Real.sqrt η := by
      have hle : Real.sqrt η ≤ Real.sqrt Θ := le_trans h_lt_hyp_964 h_supp_hyp_8
      have e1 : η * Real.sqrt Θ = Real.sqrt η * (Real.sqrt η * Real.sqrt Θ) := by
        linear_combination (-Real.sqrt Θ) * val_fld_128
      have e2 : Θ * Real.sqrt η = Real.sqrt Θ * (Real.sqrt η * Real.sqrt Θ) := by
        linear_combination (-Real.sqrt η) * h_ne_zero_hyp_1552
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right hle (mul_nonneg h_sqrt_le_hyp_6 (Real.sqrt_nonneg Θ))
    calc η / 4 * Real.sqrt (m * Real.log 2) + η / 4 * Real.sqrt (m * Real.log 2)
        = η * Real.sqrt (m * Real.log 2) / 2 := by ring
      _ ≤ η * Real.sqrt Θ / 2 := by gcongr
      _ ≤ Θ * Real.sqrt η / 2 := by linarith
  refine convex_measure_prop_of_prime_lem_38 _ _ (by norm_num) _ fun P h7 => ?_
  intro E₁ E₂ hU h_inj_hyp_216 ha0 _ z hz
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI := (w.core P).dense
  have hcone : ∀ (b : ℕ → ℝ → ℝ≥0) (E : towerBound → ZMod ((P : ℕ) ^ sc.n)),
      w.cone_2 P sc.n b E = (w.core P).convexMeasureDef_4 (primeZmodDef_20 (w.sys P h7) sc.n b E) := fun b E => by
    simp only [CombinatoricsGraphNs232.cone_2, dif_pos h7]
  have h_inj_hyp_136 : Function.Injective fun v => ((ν v : ℤ) : ZMod (P : ℕ)) := by
    intro v v' h_eq_hyp_9068
    apply h_inj_hyp_216
    have := congrArg (algebraMap (ZMod (P : ℕ)) (AlgebraicClosure (ZMod (P : ℕ)))) h_eq_hyp_9068
    simpa [map_intCast] using this
  have hNcard : (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))).card = k := by
    rw [Finset.card_image_of_injective _ (fun v v' h_eq_hyp_9068 => h_inj_hyp_136 (OnePoint.coe_injective h_eq_hyp_9068))]
    simp
  have h_supp_mem_hyp_66 : ((a : ℕ) : ZMod (P : ℕ)) ≠ 0 := by
    intro h0
    apply ha0
    have := congrArg (algebraMap (ZMod (P : ℕ)) (AlgebraicClosure (ZMod (P : ℕ)))) h0
    simpa [map_natCast] using this
  have h_step_hyp_53834 : MatrixLinearNs1134 (fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
      (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω) := by
    have haU : IsUnit ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) := by
      have hnd : ¬ (P : ℕ) ∣ a := fun hd => h_supp_mem_hyp_66 ((ZMod.natCast_eq_zero_iff a P).2 hd)
      have hcop : Nat.Coprime a ((P : ℕ) ^ sc.n) :=
        Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd P.2).2 hnd).symm
      exact ⟨ZMod.unitOfCoprime a hcop, ZMod.coe_unitOfCoprime a hcop⟩
    have hg : IsUnit (!![((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)),
        ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) * ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) + 1; 0, 1]) := by
      rw [Matrix.isUnit_iff_isUnit_det]
      simpa [Matrix.det_fin_two_of] using haU
    have h := (ConvexMeasureNs878.sum_zmod_eq_lem_24 hU hg).computable_eq_lem_10
    convert h using 1
    funext ω
    simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_two]
    ring
  have polynomial_rings_le_lem_644 : MatrixLinearNs1134 E₂ := hU.snd
  have witt_subspace_prop_lem_538 : ∀ v, z (((ν v : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) =
      (w.core P).convexMeasureDef_4 (Cone.zmodDef_164 (w.sys P h7) sc.n (t • convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.up π))
        (t • convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.lo π)) E₁ E₂ (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) := by
    intro v
    have hF := zmod_eq_lem_272 (p := (P : ℕ)) E₁ E₂ (ν v)
    have hL := Cone.ConvexMeasureNs1348.ConvexMeasureNs2250.deriv_norm_eventually_lem hF hU
    rw [hz v, Cone.convex_measure_eq_of_zmod_lem_466 (w.sys P h7) (combinatorics_graph_eq_lem_3096 hsa t) (combinatorics_graph_eq_lem_3096 polynomial_rings_eq_lem_5442 t)
      (fun m' μ _ => h_step_hyp_26178 m' μ) hU hF, hcone, hcone, Cone.artin_galois_mem_lem_746 (w.sys P h7) hsa t hL.computable_eq_lem_10,
      Cone.artin_galois_mem_lem_746 (w.sys P h7) polynomial_rings_eq_lem_5442 t hL.snd, ← CoreArithmeticNs3666.convex_measure_eq_lem_5054, Core.convex_measure_eq_zero_lem_566, Core.convex_measure_eq_lem_510]
  have h_step_hyp_26934 := zmod_eq_of_prime_lem_60 (w.core P) ν
    (fun u => Cone.zmodDef_164 (w.sys P h7) sc.n (t • convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.up π))
        (t • convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.lo π)) E₁ E₂ u) z witt_subspace_prop_lem_538
    ((wi : ZMod (P : ℕ)) + ((a : ℕ) : ZMod (P : ℕ))⁻¹)
  have matrix_linear_exists_lem_288 : ((((wi : ℤ) : PrimeZmodPrimeStruct P) + ((a : ℕ) : PrimeZmodPrimeStruct P)⁻¹ : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) =
      ((algebraMap (ZMod (P : ℕ)) (AlgebraicClosure (ZMod (P : ℕ)))
        ((wi : ZMod (P : ℕ)) + ((a : ℕ) : ZMod (P : ℕ))⁻¹) : AlgebraicClosure (ZMod (P : ℕ))) :
          OnePoint (AlgebraicClosure (ZMod (P : ℕ)))) := by
    simp [map_add, map_inv₀, map_intCast, map_natCast]
  have hcs := Cone.convex_measure_prop_of_card_zmod_lem_4 (w.sys P h7) w.matrix_linear_mem_lem_64 (combinatorics_graph_eq_lem_3096 hsa t) (combinatorics_graph_eq_lem_3096 polynomial_rings_eq_lem_5442 t)
    (fun i μ _ => h_step_hyp_26178 i μ) (by rw [hNcard]; exact prop_fld_1940) (fun m' μ _ => by rw [hNcard]; exact val_fld_2332 m' μ) hU
    (ConvexMeasureNs72.convex_measure_eq_lem_6748 hU.1) (y := fun _ => (0 : (w.core P).W'.M.F)) (fun _ _ => zmod_eventually_lem_12 _)
    (((wi : ZMod (P : ℕ)) + ((a : ℕ) : ZMod (P : ℕ))⁻¹ : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))
  simp only [convex_measure_eq_lem_2852] at hcs
  rw [hNcard, show zmodDef_6 (P : ℕ) _ (fun _ => (0 : (w.core P).W'.M.F)) _ = 0 from CombinatoricsGraphNs730.matrix_linear_eq_zero_lem_1662 _ _,
    convex_measure_eq_lem_2852] at hcs
  rw [matrix_linear_exists_lem_288, h_step_hyp_26934, hcs, ← Core.convex_measure_eq_zero_lem_566, smul_smul]
  have core_arithmetic_eq_lem_17526 : ((k : ℝ≥0) * t)⁻¹ * (k : ℝ≥0) = t⁻¹ := by
    have core_arithmetic_exists_lem_758 : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    field_simp
  rw [core_arithmetic_eq_lem_17526, zmod_eq_lem_152 (w.sys P h7) h_le_hyp_6578 artin_galois_eq_lem_10008 (fun i μ _ => h_step_hyp_15880 i μ) hU wi a h_supp_mem_hyp_66, CoreArithmeticNs3666.convex_measure_eq_lem_5054,
    ← Cone.artin_galois_mem_lem_746 (w.sys P h7) h_le_hyp_6578 _ h_step_hyp_53834, ← Cone.artin_galois_mem_lem_746 (w.sys P h7) artin_galois_eq_lem_10008 _ polynomial_rings_le_lem_644, hcone, hcone, ← Core.convex_measure_eq_lem_510,
    (w.core P).convex_measure_eq_lem_1636.dist_eq]
  refine (convex_measure_eq_lem_7224 _ _ _ _).trans (le_trans (add_le_add ?_ ?_) hfin)
  · exact log_sqrt_le_of_prime_abs_lem (w.sys P h7) (combinatorics_graph_eq_lem_3096 h_le_hyp_6578 _) hX h_step_hyp_53834 infPlaceFinPlaceDiscrDef (by linarith) (by linarith)
      (fun i μ => (abs_le_lem_1982 hH π i μ).1) (fun i μ coeff_ne_zero_of_val_lem => (abs_le_lem_1982 hH π i μ).2 coeff_ne_zero_of_val_lem)
  · exact log_sqrt_le_of_prime_abs_lem (w.sys P h7) (combinatorics_graph_eq_lem_3096 artin_galois_eq_lem_10008 _) hY polynomial_rings_le_lem_644 infPlaceFinPlaceDiscrDef (by linarith) (by linarith)
      (fun i μ => (abs_le_lem_92 hH π i μ).1) (fun i μ coeff_ne_zero_of_val_lem => (abs_le_lem_92 hH π i μ).2 coeff_ne_zero_of_val_lem)

end ArtinDedekindLSeries.CoreArithmeticNs2200.MatrixLinearNs1286
