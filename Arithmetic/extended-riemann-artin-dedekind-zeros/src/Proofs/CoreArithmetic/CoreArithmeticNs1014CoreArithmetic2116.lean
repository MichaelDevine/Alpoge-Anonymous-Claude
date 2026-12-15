module

public import Proofs.CoreArithmetic.CoreArithmeticNs436CoreArithmeticStruct188
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmeticNs2922
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ArtinGaloisMem
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureNs848
public import Proofs.CoreArithmetic.CoreArithmeticNs436LogLe94
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.CoreArithmetic.CoreArithmeticNs2902ZmodPred16
public import Proofs.CoreArithmetic.CoreArithmeticNs3970CoreArithmetic1508
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs1080SqrtCardAbs

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs716.CoreArithmeticNs1014

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.CoreArithmeticNs130

theorem core_arithmetic_prop_lem_2116 (hH : IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (n m : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ]
      [Nonempty τ] (M N e : ℕ) (P : τ → AbelianHeightsNs136) (U : ℝ),
    CoreArithmeticNs436.CoreArithmeticStruct188 ce c Θ B x sc h η n m τ M N e P (fun _ => e) U →
    ∀ {D R o ε δ : ℝ}, 0 ≤ D → N * D ≤ h * sc.T → 0 ≤ R → R ≤ Θ ^ 2 → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) →
      0 ≤ ε → ε ≤ 1 → 0 ≤ δ → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ s : AbelianHeightsNs16 w sc h η P (fun _ => 2 ^ e) D R o ε,
      ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (fun α => (P α).convex_measure_eq_lem_2594 h η) s.y (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) δ →
    ∃ y : ConvexMeasureNs1988 w (∀ k : τ × Fin N, ZMod (2 ^ e)),
      WittSubspaceNs42 y (Θ ^ 5 * Real.sqrt N) (N * D + h) (Real.sqrt N * o + 1 / sc.T) ∧
      (∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (2 ^ e) ((P α).convex_measure_eq_lem_2594 h η)) (X : towerBound → ∀ k : τ × Fin N, ZMod (2 ^ e)), MatrixLinearNs1134 X →
        dist (y.Y X) (w.zmodDef_132 N J fun k ω => X ω k) ≤
          (ε + ConvexMeasureNs1482.tendstoDef sc 6) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ)) ∧
      ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (fun k : τ × Fin N => (P k.1).convex_measure_eq_lem_2594 h η) y (3 * sc.n * Real.log sc.Y)
        (U - 20 * Real.log sc.T) (δ + ConvexMeasureNs1482.tendstoDef sc 6) := by
  obtain ⟨h_step_hyp_53090, H₁⟩ := CoreArithmeticNs3970.core_arithmetic_prop_lem_1508 hH
  obtain ⟨h_step_hyp_60790, H₂⟩ := CoreArithmeticNs436.log_le_lem_94 hH 0
  obtain ⟨h_step_hyp_46334, H₃⟩ := CoreArithmeticNs436.log_exists_lem_58 0
  refine ⟨max h_step_hyp_53090 (max h_step_hyp_60790 h_step_hyp_46334), fun ce hce => ?_⟩
  obtain ⟨c₁, H₁'⟩ := H₁ ce (le_trans (le_max_left _ _) hce)
  obtain ⟨c₂, H₂'⟩ := H₂ ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce)
  obtain ⟨c₃, h_step_hyp_34998⟩ := H₃ ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce)
  refine ⟨max c₁ (max c₂ c₃), fun c hc => ?_⟩
  intro Θ B x w sc h η n m τ _ _ _ M N e P U hN D R o ε δ hD0 h_eq_hyp_3928 h_step_hyp_14068 h_step_hyp_12692 h_le_hyp_1724 h_le_hyp_14604 hε0 prop_fld_734 prop_fld_1244 hU s h_step_hyp_46372
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have infPlaceFinPlaceDiscrDef : 0 < h := lt_of_lt_of_le (pow_pos val_fld_2864 _) hN.prime_val_lt_lem_2.prop_fld_1688
  obtain ⟨polynomial_rings_exists_lem_300, -⟩ := h_step_hyp_34998 c (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc) Θ B x w sc h η n m τ
    M N e P (fun _ => e) U infPlaceFinPlaceDiscrDef hN.step.coeff_eq_lem_930 (by linarith [hN.step.convex_measure_le_lem_2342]) hN
  obtain ⟨-, -, -, h_mem_hyp_2654, h_le_hyp_8546, h_lt_hyp_44, -⟩ :=
    H₂' c (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc) Θ B x w sc h η n m τ M N e P (fun _ => e) U hN
  obtain ⟨s', h_step_hyp_45080, h_step_hyp_30496⟩ := H₁' c (le_trans (le_max_left _ _) hc) Θ B x w sc h η n m τ M N e P U hN hD0 h_eq_hyp_3928 h_step_hyp_14068
    h_step_hyp_12692 h_le_hyp_1724 h_le_hyp_14604 hε0 prop_fld_734 prop_fld_1244 hU s h_step_hyp_46372
  have hQ : ∀ α, ∃ (Q : ℕ) (_ : NeZero Q), ((2 ^ e : ℕ) : ℝ) * sc.T ^ 10 ≤ Q ∧
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧ Nonempty (w.ConvexMeasureNs1206 sc Q ((P α).convex_measure_eq_lem_2594 h η)) := fun α =>
    ⟨2 ^ (e + 2 * sc.n), inferInstance, (h_le_hyp_8546 α).1, (h_le_hyp_8546 α).2.2.2,
      h_mem_hyp_2654 α (2 ^ (e + 2 * sc.n)) le_rfl (Nat.le_mul_of_pos_right _ (by positivity))⟩
  have h_le_hyp_314 : 2 / sc.T ≤ ConvexMeasureNs1482.tendstoDef sc 6 := by
    unfold ConvexMeasureNs1482.tendstoDef
    have h1 : sc.T ^ (-(1 / 2 : ℝ)) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 6)) :=
      Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    have h2 : 2 / sc.T ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg val_fld_2864.le, ← Real.sqrt_eq_rpow, div_le_iff₀ val_fld_2864]
      have hs : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt val_fld_2864.le
      have h_ne_zero_hyp_1336 : 10 ≤ Real.sqrt sc.T := by
        rw [show (10 : ℝ) = Real.sqrt (10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith [sc.artin_galois_le_lem_1846])
      have h_lt_hyp_1232 : 0 < Real.sqrt sc.T := by linarith
      have h_sum_hyp_338 : (Real.sqrt sc.T)⁻¹ * sc.T = Real.sqrt sc.T := by
        rw [inv_mul_eq_div, div_eq_iff h_lt_hyp_1232.ne']
        exact hs.symm
      rw [h_sum_hyp_338]
      linarith
    linarith
  have h_le_hyp_8772 : o₁ sc ≤ ConvexMeasureNs1482.tendstoDef sc 6 := by
    unfold o₁ ConvexMeasureNs1482.tendstoDef
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  refine ⟨CoreArithmeticNs2902.IsZmodPropPred8 N s.y, ?_, fun J X hX => ?_, ?_⟩
  · have := convex_measure_prop_lem_496 (PolynomialRingsNs52.convex_measure_eq_lem_4216 (CoreArithmeticNs2902.IsZmodPropPred16 N τ (2 ^ e))) s'.rat
    rw [h_step_hyp_45080] at this
    exact this
  · refine (CombinatoricsGraphNs1080.combinatorics_graph_prop_of_log_lem polynomial_rings_exists_lem_300 N s hε0 (h_lt_hyp_44 (Classical.arbitrary τ)) hQ J X hX).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  · have := CoreArithmeticNs2902.core_arithmetic_eq_lem_17250 (p := fun α => (P α).convex_measure_eq_lem_2594 h η) h_step_hyp_30496
    rw [h_step_hyp_45080] at this
    exact convex_measure_prop_lem_32 le_rfl (by linarith) this

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs716.CoreArithmeticNs1014
