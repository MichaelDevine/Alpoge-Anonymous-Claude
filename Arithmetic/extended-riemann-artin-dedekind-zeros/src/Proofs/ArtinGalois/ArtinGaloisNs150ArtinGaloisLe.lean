module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ArtinGalois.SchemesCurvesNs564Index
public import Proofs.ConvexMeasure.ArtinGaloisNs1624ConvexMeasureLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticEq
public import Proofs.ArtinGalois.ArtinGaloisNs1136ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs334WittSubspaceLe
public import Proofs.ArtinGalois.ArtinGaloisNs2426ArtinGaloisLt
public import Proofs.ArtinGalois.ArtinGaloisNs274SqrtLe56
public import Proofs.ArtinGalois.ArtinGaloisNs630SqrtCardSum
public import Proofs.ArtinGalois.ArtinGaloisNs2872LogSqrtLe
public import Proofs.ArtinGalois.ArtinGaloisNs504CoreArithmeticLe

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs150

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem artin_galois_le_lem_3626 (hH : AnalyticZeroFree.Field.Quantitative.IsExpGaloisExistsPred L) :
    ∀ (k' : ℕ) (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
    ∀ (p : R.supp) (b : Fin ArtinGaloisNs846.I) (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ), (∀ V j, 0 ≤ σ V j) →
      (∀ V j, σ V j ≤ ((ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2 : ℕ) : ℝ) * (2 * ArtinGaloisNs846.a₀) / (R.L' p).P) →
    haveI := ArtinGaloisNs846.val_fld_724
    ∀ X : towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q, MatrixLinearNs1134 X →
      (Real.sqrt (R.L' p).N₁)⁻¹ * ∑ k : {k : R.ArtinGaloisNs1844 // R.absDef_362 k = b}, ∑ τ, ∑ j ∈ Finset.range (R.L' p).CoreArithmeticNs2718,
          norm_integral_eq_of_measurable_lem ((R.L' p).ℛ.matrix_linear_exists_lem_470 ((R.L' p).IsSubmoduleIffPred (SchemesCurvesNs564.artinGaloisDef_1080 τ j ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S k.1) τ j))) ArtinGaloisNs846.q X) *
            norm_integral_eq_of_measurable_lem ((R.L' p).prodDef_2 (σ ((R.L' p).IsLogExpLePred8 (τ, j))) (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2) X) +
        (R.L' p).g.β * ((R.L' p).Z ^ k')⁻¹ ≤ ArtinGaloisNs846.card_le_lem_296 p.1 * ArtinGaloisNs846.x ^ (-8 : ℝ) / 2 := by
  classical
  intro k' β₀ A a K₀ Q cH
  obtain ⟨matrixDef_284, hR⟩ := ArtinGaloisNs2426.artin_galois_le_lem_2754 (L := L)
  obtain ⟨c₁, h₁⟩ := ArtinGaloisNs1672.core_arithmetic_eq_lem_24 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := artin_galois_le_lem_3048 (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max matrixDef_284 3) (max c₁ c₂), fun h_le_hyp_6298 hc convexMeasureDef_830 primitiveElementConstant c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ h_le_hyp_6298 (le_trans (by omega) hc) convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨x₂, hx₂⟩ := h₂ h_le_hyp_6298 (le_trans (by omega) hc) convexMeasureDef_830 primitiveElementConstant c B
  by_cases ha : 0 ≤ a
  swap
  · exact ⟨0, fun ArtinGaloisNs846 R => absurd R.prop_fld_306 ha⟩
  obtain ⟨x₃, h_step_hyp_52552, hx₃⟩ := ArtinGaloisNs2872.log_sqrt_le_lem_36 a ((a + 12) * cH + 10 * (a + 8))
    (40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))) (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ha
    (by positivity) (by positivity) (by positivity)
  refine ⟨max (max x₁ x₂) x₃, fun ArtinGaloisNs846 R hx p b σ h_le_hyp_11494 hσ X hX => ?_⟩
  have hx1 : x₁ ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : x₃ ≤ ArtinGaloisNs846.x := le_trans (le_max_right _ _) hx
  have h_step_hyp_39710 : (2 : ℝ) ≤ ArtinGaloisNs846.x := le_trans h_step_hyp_52552 hx3
  obtain ⟨h_step_hyp_21108, h_step_hyp_30600, -, -, h_step_hyp_14174, -, -, -, -, -, h_step_hyp_46922, -⟩ := hx₁ ArtinGaloisNs846 R hx1
  obtain ⟨hm1, h_mem_hyp_2948, -, -, hpc⟩ := hx₂ ArtinGaloisNs846 R hx2 p
  obtain ⟨hA1, hA2, val_fld_2980⟩ := hx₃ ArtinGaloisNs846.x hx3
  haveI := ArtinGaloisNs846.val_fld_724
  set E := R.L' p with hE
  have h_step_hyp_2238 : E.ConvexMeasureSitesNs2 matrixDef_284 := SchemesCurvesNs564.ConvexMeasureSitesNs2.mono (le_trans (by omega) hc) (R.prop_fld_1178 p.1 p.2)
  have h_step_hyp_10458 : E.ConvexMeasureSitesNs2 3 := SchemesCurvesNs564.ConvexMeasureSitesNs2.mono (le_trans (by omega) hc) (R.prop_fld_1178 p.1 p.2)
  have hmn : ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ≤ E.sc.n := by exact_mod_cast h_mem_hyp_2948.trans E.prop_fld_2272
  have h_le_hyp_4530 : 1 ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 := le_trans hm1 (Nat.div_le_self _ _)
  have hM : ∀ (τ : L ≃ₐ[ℚ] L) (u : ℝ), ∑ i ∈ Finset.range (E.CoreArithmeticNs2718 + 1),
      ∑ k : {k : R.ArtinGaloisNs1844 // R.absDef_362 k = b}, R.S k.1 (E.MatrixLinearNs718 ^ i * τ) (u + i * Real.log E.P) ≤
        (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) / 2 := by
    intro τ u
    calc _ = ∑ i ∈ Finset.range (E.CoreArithmeticNs2718 + 1), ∑ k ∈ Finset.univ.filter (fun k => R.absDef_362 k = b),
          R.S k (E.MatrixLinearNs718 ^ i * τ) (u + i * Real.log E.P) :=
          Finset.sum_congr rfl fun i _ => (ArtinGaloisNs1136.artin_galois_eq_of_sum_lem_10 R.absDef_362 b
            (fun k => R.S k (E.MatrixLinearNs718 ^ i * τ) (u + i * Real.log E.P))).symm
      _ ≤ _ := h_step_hyp_30600 p b τ u
  have prop_fld_1538 : (0 : ℝ) ≤ (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) / 2 := by positivity
  have h_val_hyp_300 : ∀ (k : {k : R.ArtinGaloisNs1844 // R.absDef_362 k = b}) (τ : L ≃ₐ[ℚ] L) (j : ℕ),
      E.flat ArtinGaloisNs846.a₀ (R.S k.1) τ j ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2 := by
    intro k τ j
    have h : (E.flat ArtinGaloisNs846.a₀ (R.S k.1) τ j : ℝ) ≤ (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) / 2 :=
      ArtinGaloisNs1136.artin_galois_le_of_log_sum_lem (h_step_hyp_21108 p b) prop_fld_1538 hM k τ j
    refine (Nat.le_div_iff_mul_le (by norm_num)).2 ?_
    exact_mod_cast (by linarith : (E.flat ArtinGaloisNs846.a₀ (R.S k.1) τ j : ℝ) * 2 ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106)
  have hdisj : ∀ k k' : {k : R.ArtinGaloisNs1844 // R.absDef_362 k = b}, k ≠ k' → ∀ τ j,
      E.flat ArtinGaloisNs846.a₀ (R.S k.1) τ j = 0 ∨ E.flat ArtinGaloisNs846.a₀ (R.S k'.1) τ j = 0 := by
    intro k k' h_le_hyp_916 τ j
    by_cases h : E.flat ArtinGaloisNs846.a₀ (R.S k.1) τ j = 0
    · exact Or.inl h
    · exact Or.inr (ArtinGaloisNs1136.artin_galois_eq_zero_lem_136 (h_step_hyp_21108 p b) h_le_hyp_916 τ j h)
  have hx0 : (0 : ℝ) < ArtinGaloisNs846.x := by linarith
  have h_step_hyp_8388 : (1 : ℝ) ≤ ArtinGaloisNs846.x := by linarith
  have hh : 0 < ArtinGaloisNs846.h := lt_of_lt_of_le (pow_pos (by linarith [R.prop_fld_1142]) _) R.prop_fld_1728
  have ha₀ : 0 < ArtinGaloisNs846.a₀ := by
    show 0 < ArtinGaloisNs846.h * ArtinGaloisNs846.x
    positivity
  have h_step_hyp_29356 : 5 ≤ E.P := E.core_arithmetic_le_lem_6742
  have h_lt_hyp_200 : (0 : ℝ) < E.P := by exact_mod_cast (by omega : 0 < E.P)
  have h_log_le_hyp_12 : 1 ≤ Real.log E.P := by
    rw [Real.le_log_iff_exp_le h_lt_hyp_200]
    have h5 : (5 : ℝ) ≤ E.P := by exact_mod_cast h_step_hyp_29356
    linarith [Real.exp_one_lt_d9]
  have h_le_hyp_8398 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_4.one_lt.le
  have hβ : E.g.β = ArtinGaloisNs846.a₀ / (R.q₀ : ℝ) ^ 3 := by
    rw [show E.g.β = R.β from R.prop_fld_414 p.1 p.2, R.β_eq]
    rfl
  have h_eq_hyp_1520 : (E.P : ℝ) ≤ (R.q₀ : ℝ) ^ 2 := by
    have hmem := (R.mem_supp p.1).1 p.2
    have hP : (E.P : ℕ) ≤ R.q₀ ^ 2 := by
      rcases hmem with h | h
      · exact h.2
      · have h1 := R.prop_fld_1034
        have h2 := R.val_fld_690
        have h3 : R.q₀ ≤ R.q₀ ^ 2 := Nat.le_self_pow (by norm_num) _
        show (p.1.1.P : ℕ) ≤ R.q₀ ^ 2
        omega
    exact_mod_cast hP
  have hη : 0 < E.g.η := E.g.val_fld_6058
  have hN2 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.prop_fld_1156
  have h_step_hyp_34784 : 0 < (E.N₁ : ℝ) * E.g.η := by positivity
  have h_exp_le_hyp_112 : ArtinGaloisNs846.x ^ (2 * (a + 30)) ≤ E.N₁ := by
    rw [show E.N₁ = ⌈ArtinGaloisNs846.x ^ (2 * (a + 30))⌉₊ from R.prop_fld_2336 p.1 p.2]
    exact Nat.le_ceil _
  have hm₁ : (E.m₁ : ℝ) ≤ Real.log E.P * ArtinGaloisNs846.x ^ (a + 30) + 1 := by
    rw [show E.m₁ = ⌈Real.log (p.1.1.P : ℕ) * ArtinGaloisNs846.x ^ (a + 30)⌉₊ from R.log_eq_fld p.1 p.2]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  obtain ⟨h_step_hyp_9322, h_step_hyp_59034⟩ := ArtinGaloisNs504.core_arithmetic_le_lem_2728 h_step_hyp_8388 ha h_exp_le_hyp_112 hm₁ h_log_le_hyp_12 E.IsConvexMeasureLePred64
  have h_lt_hyp_1648 : Real.log (2 * (R.q₀ : ℝ) ^ 3) ≤ 3 + 3 * ((a + 12) * cH + 10 * (a + 8)) * Real.log ArtinGaloisNs846.x :=
    ArtinGaloisNs504.log_eventually_lem_2 h_step_hyp_8388 h_le_hyp_8398 R.prop_fld_2394
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_lt_hyp_530 : (0 : ℝ) < E.Z := by linarith
  have h_step_hyp_8850 : ArtinGaloisNs846.x ^ (120 : ℝ) ≤ E.Z := by
    have h1 : ArtinGaloisNs846.x ^ (120 : ℝ) ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le h_step_hyp_8388 (by linarith)
    have h2 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := one_le_pow₀ h_le_hyp_8398
    have h3 := R.card_le_fld_14
    have h4 : 0 ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) := by positivity
    show ArtinGaloisNs846.x ^ (120 : ℝ) ≤ R.Z
    nlinarith
  have h_log_card_le_hyp_24 : Real.log E.Z ≤
      40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) * Real.log ArtinGaloisNs846.x := by
    have h := Real.log_le_log h_lt_hyp_530 R.schemes_curves_le_lem_160
    rwa [Real.log_rpow hx0] at h
  have h_log_hyp_534 : 0 ≤ Real.log ArtinGaloisNs846.x := Real.log_nonneg h_step_hyp_8388
  have h_step_hyp_14018 : (Fintype.card E.w.D : ℝ) * Real.log ArtinGaloisNs846.q ≤
      2 * (40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))) * ArtinGaloisNs846.x ^ 2 *
        Real.log ArtinGaloisNs846.x := by
    have hD : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ Real.log E.Z := by
      have h := Real.log_le_log (by positivity) E.pow_le
      rwa [Real.log_pow] at h
    have hD1 : (Fintype.card E.w.D : ℝ) ≤ Real.log E.Z := by
      have h0 : (0 : ℝ) ≤ Fintype.card E.w.D := by positivity
      exact le_trans (le_mul_of_one_le_right h0 h_log_le_hyp_12) hD
    have polynomial_rings_eq_lem_774 := ArtinGaloisNs846.log_eventually_lem_2
    have polynomial_rings_eq_lem_1442 : 0 ≤ Real.log ArtinGaloisNs846.q := le_trans (by positivity) ArtinGaloisNs846.log_le_fld_28
    have h0 : (0 : ℝ) ≤ Fintype.card E.w.D := by positivity
    calc (Fintype.card E.w.D : ℝ) * Real.log ArtinGaloisNs846.q ≤ Fintype.card E.w.D * (2 * ArtinGaloisNs846.x ^ 2) :=
          mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_774 h0
      _ ≤ (40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) * Real.log ArtinGaloisNs846.x) *
            (2 * ArtinGaloisNs846.x ^ 2) := mul_le_mul_of_nonneg_right (hD1.trans h_log_card_le_hyp_24) (by positivity)
      _ = _ := by ring
  have val_fld_1424 : (1 : ℝ) ≤ ((ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2 : ℕ) : ℝ) := by exact_mod_cast hm1
  have h_le_hyp_6994 : ((ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2 : ℕ) : ℝ) ≤ ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2 + 1 := by
    have h1 : ((ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2 : ℕ) : ℝ) ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 := by exact_mod_cast Nat.div_le_self _ _
    have h2 : (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) ≤ ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    linarith
  have hs : ((ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2 : ℕ) : ℝ) * (2 * ArtinGaloisNs846.a₀) / E.P ≤ ArtinGaloisNs846.card_le_lem_296 p.1 := by
    have h2 : ((ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2 : ℕ) : ℝ) * 2 ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 := by exact_mod_cast Nat.div_mul_le_self ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 2
    show _ ≤ (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) * ArtinGaloisNs846.a₀ / E.P
    rw [div_le_div_iff_of_pos_right h_lt_hyp_200, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 ha₀.le
  have h_le_hyp_3858 : 0 ≤ ArtinGaloisNs846.card_le_lem_296 p.1 := by
    show 0 ≤ (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) * ArtinGaloisNs846.a₀ / E.P
    positivity
  have val_fld_5644 : E.Z ^ 3 ≤ E.sc.T := h_step_hyp_10458.2.1
  have h_lt_hyp_1728 : 0 < E.sc.T := lt_of_lt_of_le (by positivity) val_fld_5644
  obtain ⟨Pm, h_step_hyp_1450⟩ : ∃ Pm : ℝ, Pm = ((ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2 : ℕ) : ℝ) * (((ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2 : ℕ) : ℝ) * (2 * ArtinGaloisNs846.a₀) / E.P) *
      Real.sqrt (Fintype.card E.w.D * Real.log ArtinGaloisNs846.q) := ⟨_, rfl⟩
  have hπ : ∀ (τ : L ≃ₐ[ℚ] L) (j : ℕ), norm_integral_eq_of_measurable_lem (E.prodDef_2 (σ (E.IsLogExpLePred8 (τ, j))) (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2) X) ≤ Pm := fun τ j =>
    h_step_hyp_1450 ▸ ArtinGaloisNs274.sqrt_le_lem_56 E _ (h_le_hyp_11494 _) (hσ _) X hX
  have hP0 : 0 ≤ Pm := le_trans (convex_measure_eq_zero_lem_728 _) (hπ 1 0)
  have hy : ∀ (k : {k : R.ArtinGaloisNs1844 // R.absDef_362 k = b}) (τ : L ≃ₐ[ℚ] L) (j : ℕ),
      norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (SchemesCurvesNs564.artinGaloisDef_1080 τ j (E.flat ArtinGaloisNs846.a₀ (R.S k.1) τ j))) ArtinGaloisNs846.q X) ≤
        Real.sqrt (E.flat ArtinGaloisNs846.a₀ (R.S k.1) τ j) * Real.sqrt (E.N₁ * E.g.η) + (E.sc.T)⁻¹ := by
    intro k τ j
    have h_eq_hyp_5914 : E.ArtinGaloisNs1154 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (E.IsSubmoduleIffPred (SchemesCurvesNs564.artinGaloisDef_1080 τ j (E.flat ArtinGaloisNs846.a₀ (R.S k.1) τ j))) ArtinGaloisNs846.q := by
      refine ⟨h_le_hyp_4530, hmn, h_mem_hyp_2948, SchemesCurvesNs564.ArtinGaloisNs1624.convex_measure_le_lem_3034 E (fun τ' j' => ?_), h_step_hyp_14174⟩
      unfold SchemesCurvesNs564.artinGaloisDef_1080
      split_ifs
      · exact (h_val_hyp_300 k τ j).trans (Nat.div_le_self _ _)
      · exact Nat.zero_le _
    have h := hR E h_step_hyp_2238 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ArtinGaloisNs846.q τ j _ X h_eq_hyp_5914 hX
    have hu : (Real.sqrt (E.flat ArtinGaloisNs846.a₀ (R.S k.1) τ j) * Real.sqrt (E.N₁ * E.g.η)) ^ 2 =
        (E.flat ArtinGaloisNs846.a₀ (R.S k.1) τ j : ℝ) * (E.N₁ * E.g.η) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt h_step_hyp_34784.le]
    have core_arithmetic_eq_lem_15176 : ((E.sc.T)⁻¹) ^ 2 = (E.sc.T ^ 2)⁻¹ := inv_pow _ _
    have hu0 : 0 ≤ Real.sqrt (E.flat ArtinGaloisNs846.a₀ (R.S k.1) τ j) * Real.sqrt (E.N₁ * E.g.η) := by positivity
    have abs_sum_le_lem_246 : 0 ≤ (E.sc.T)⁻¹ := inv_nonneg.2 h_lt_hyp_1728.le
    have hy0 := convex_measure_eq_zero_lem_728 (E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (SchemesCurvesNs564.artinGaloisDef_1080 τ j (E.flat ArtinGaloisNs846.a₀ (R.S k.1) τ j))) ArtinGaloisNs846.q X)
    calc _ = Real.sqrt (norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (SchemesCurvesNs564.artinGaloisDef_1080 τ j (E.flat ArtinGaloisNs846.a₀ (R.S k.1) τ j))) ArtinGaloisNs846.q X) ^ 2) :=
          (Real.sqrt_sq hy0).symm
      _ ≤ Real.sqrt ((Real.sqrt (E.flat ArtinGaloisNs846.a₀ (R.S k.1) τ j) * Real.sqrt (E.N₁ * E.g.η) + (E.sc.T)⁻¹) ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          rw [add_sq, hu, core_arithmetic_eq_lem_15176]
          linarith [mul_nonneg hu0 abs_sum_le_lem_246]
      _ = _ := Real.sqrt_sq (add_nonneg hu0 abs_sum_le_lem_246)
  have hsum : ∑ k : {k : R.ArtinGaloisNs1844 // R.absDef_362 k = b}, ∑ τ, ∑ j ∈ Finset.range E.CoreArithmeticNs2718,
      norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (SchemesCurvesNs564.artinGaloisDef_1080 τ j (E.flat ArtinGaloisNs846.a₀ (R.S k.1) τ j))) ArtinGaloisNs846.q X) *
        norm_integral_eq_of_measurable_lem (E.prodDef_2 (σ (E.IsLogExpLePred8 (τ, j))) (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2) X) ≤
      (∑ k : {k : R.ArtinGaloisNs1844 // R.absDef_362 k = b}, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.CoreArithmeticNs2718,
          Real.sqrt (E.flat ArtinGaloisNs846.a₀ (R.S k.1) τ j)) * (Real.sqrt (E.N₁ * E.g.η) * Pm) +
        (Fintype.card {k : R.ArtinGaloisNs1844 // R.absDef_362 k = b} : ℝ) * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) *
          ((E.CoreArithmeticNs2718 : ℝ) * ((E.sc.T)⁻¹ * Pm))) := by
    calc _ ≤ ∑ k : {k : R.ArtinGaloisNs1844 // R.absDef_362 k = b}, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.CoreArithmeticNs2718,
          (Real.sqrt (E.flat ArtinGaloisNs846.a₀ (R.S k.1) τ j) * (Real.sqrt (E.N₁ * E.g.η) * Pm) + (E.sc.T)⁻¹ * Pm) := by
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun j _ => ?_
          have h := mul_le_mul (hy k τ j) (hπ τ j) (convex_measure_eq_zero_lem_728 _)
            (add_nonneg (by positivity) (inv_nonneg.2 h_lt_hyp_1728.le))
          exact h.trans (le_of_eq (by ring))
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_range,
          Finset.card_univ, nsmul_eq_mul]
  have hq3 : (1 : ℝ) ≤ 2 * (R.q₀ : ℝ) ^ 3 := by
    have := one_le_pow₀ (n := 3) h_le_hyp_8398
    linarith
  have h_lt_hyp_1466 : 0 ≤ Real.log (2 * (R.q₀ : ℝ) ^ 3) / (E.N₁ * E.g.η) :=
    div_nonneg (Real.log_nonneg hq3) h_step_hyp_34784.le
  have h_card_hyp_132 := ArtinGaloisNs630.sqrt_card_sum_le_lem_2 (G := L ≃ₐ[ℚ] L) E.CoreArithmeticNs2718 (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2)
    (fun (k : {k : R.ArtinGaloisNs1844 // R.absDef_362 k = b}) τ j => E.flat ArtinGaloisNs846.a₀ (R.S k.1) τ j) _ h_val_hyp_300 hdisj
    (fun k τ j h => ArtinGaloisNs504.log_le_lem_630 E hβ ha₀ (by linarith) (hpc k.1 τ j h).2) h_lt_hyp_1466
  have hcard : (Fintype.card {k : R.ArtinGaloisNs1844 // R.absDef_362 k = b} : ℝ) ≤ E.Z :=
    le_trans (by exact_mod_cast Fintype.card_subtype_le _) h_step_hyp_46922
  have h_eq_hyp_3408 : (E.CoreArithmeticNs2718 : ℝ) ≤ E.Z := by
    have h1 : (E.g.K : ℝ) ≤ E.Z := E.core_arithmetic_ne_lem_180
    have h2 : (E.g.K : ℝ) = E.N₁ * E.CoreArithmeticNs2718 := by exact_mod_cast E.matrix_linear_eq_lem_10742
    have h3 : (0 : ℝ) ≤ E.CoreArithmeticNs2718 := Nat.cast_nonneg _
    rw [h2] at h1
    exact le_trans (le_mul_of_one_le_left h3 (by linarith)) h1
  have h_le_hyp_12022 : 0 ≤ (Real.sqrt E.N₁)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have h_le_hyp_2026 : 0 < Real.sqrt (E.N₁ * E.g.η) := Real.sqrt_pos.2 h_step_hyp_34784
  have hs0 : 0 ≤ ((ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2 : ℕ) : ℝ) * (2 * ArtinGaloisNs846.a₀) / E.P :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) h_lt_hyp_200.le
  have hsF : Real.sqrt ((ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2 : ℕ) : ℝ) ≤ ((ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2 : ℕ) : ℝ) :=
    (Real.sqrt_le_sqrt (by nlinarith : ((ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2 : ℕ) : ℝ) ≤ ((ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2 : ℕ) : ℝ) ^ 2)).trans_eq
      (Real.sqrt_sq (by linarith))
  have h_sqrt_eq_hyp_10 := Real.sqrt_le_sqrt h_step_hyp_14018
  have val_fld_5822 := ArtinGaloisNs504.core_arithmetic_le_lem_5772 (iN := (Real.sqrt E.N₁)⁻¹) (cN := Real.sqrt (E.N₁ * E.g.η)) (Pm := Pm)
    (Sf := ∑ k : {k : R.ArtinGaloisNs1844 // R.absDef_362 k = b}, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.CoreArithmeticNs2718,
      Real.sqrt (E.flat ArtinGaloisNs846.a₀ (R.S k.1) τ j))
    (J := Real.log (2 * (R.q₀ : ℝ) ^ 3) / (E.N₁ * E.g.η)) (L₀ := Real.log (2 * (R.q₀ : ℝ) ^ 3))
    h_le_hyp_12022 h_le_hyp_2026 h_card_hyp_132 (by rw [Real.mul_self_sqrt h_step_hyp_34784.le]) h_step_hyp_9322 (Nat.cast_nonneg _) (Real.log_nonneg hq3) h_lt_hyp_1648
    (Real.sqrt_nonneg _) hsF h_le_hyp_6994 h_step_hyp_1450 hs0 hs (Real.sqrt_nonneg _) h_sqrt_eq_hyp_10 hA1
  have h_le_hyp_1290 : E.Z⁻¹ ≤ ArtinGaloisNs846.x ^ (-120 : ℝ) := by
    rw [Real.rpow_neg hx0.le]
    exact inv_anti₀ (by positivity) h_step_hyp_8850
  have val_fld_6406 := ArtinGaloisNs504.artin_galois_le_lem_1420 (iN := (Real.sqrt E.N₁)⁻¹)
    (artinGaloisDef_324 := (Fintype.card {k : R.ArtinGaloisNs1844 // R.absDef_362 k = b} : ℝ)) (CoreArithmeticNs2718 := (E.CoreArithmeticNs2718 : ℝ)) (Pm := Pm)
    h_le_hyp_12022 h_step_hyp_59034 (Nat.cast_nonneg _) hcard (Nat.cast_nonneg _) (Nat.cast_nonneg _) h_eq_hyp_3408 val_fld_588 val_fld_5644 h_le_hyp_1290 h_step_hyp_1450
      (by linarith) h_le_hyp_6994 hs0 hs (Real.sqrt_nonneg _) h_sqrt_eq_hyp_10 hA2
  have h_step_hyp_38248 : E.g.β * (E.Z ^ k')⁻¹ ≤ ArtinGaloisNs846.card_le_lem_296 p.1 * (ArtinGaloisNs846.x ^ (-8 : ℝ) / 8) := by
    have hz : (E.Z ^ k')⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_588)
    have h_ne_zero_hyp_1696 : 0 ≤ E.g.β := E.g.val_fld_5168.le
    have h_norm_lt_hyp_98 : (0 : ℝ) < R.q₀ := by linarith
    have h80 : ((R.q₀ : ℝ))⁻¹ ≤ ArtinGaloisNs846.x ^ (-80 : ℝ) := by
      rw [Real.rpow_neg hx0.le]
      apply inv_anti₀ (by positivity)
      have hc0 : 0 ≤ (a + 12) * (cH : ℝ) := by positivity
      have h1 : ArtinGaloisNs846.x ^ (80 : ℝ) ≤ ArtinGaloisNs846.x ^ ((a + 12) * cH + 10 * (a + 8)) :=
        Real.rpow_le_rpow_of_exponent_le h_step_hyp_8388 (by linarith)
      exact h1.trans R.prop_fld_724
    have h_step_hyp_9096 : ArtinGaloisNs846.a₀ / (R.q₀ : ℝ) ^ 2 ≤ ArtinGaloisNs846.card_le_lem_296 p.1 := by
      show _ ≤ (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) * ArtinGaloisNs846.a₀ / E.P
      have hm : (1 : ℝ) ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 := by exact_mod_cast h_le_hyp_4530
      calc ArtinGaloisNs846.a₀ / (R.q₀ : ℝ) ^ 2 ≤ ArtinGaloisNs846.a₀ / E.P := div_le_div_of_nonneg_left ha₀.le h_lt_hyp_200 h_eq_hyp_1520
        _ ≤ (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) * ArtinGaloisNs846.a₀ / E.P := by
          rw [mul_div_assoc]
          exact le_mul_of_one_le_left (div_nonneg ha₀.le h_lt_hyp_200.le) hm
    have heq : E.g.β = ArtinGaloisNs846.a₀ / (R.q₀ : ℝ) ^ 2 * (R.q₀ : ℝ)⁻¹ := by
      rw [hβ]
      field_simp
      try ring
    calc E.g.β * (E.Z ^ k')⁻¹ ≤ E.g.β * 1 := mul_le_mul_of_nonneg_left hz h_ne_zero_hyp_1696
      _ = ArtinGaloisNs846.a₀ / (R.q₀ : ℝ) ^ 2 * (R.q₀ : ℝ)⁻¹ := by rw [mul_one, heq]
      _ ≤ ArtinGaloisNs846.card_le_lem_296 p.1 * ArtinGaloisNs846.x ^ (-80 : ℝ) := mul_le_mul h_step_hyp_9096 h80 (inv_nonneg.2 h_norm_lt_hyp_98.le) h_le_hyp_3858
      _ ≤ ArtinGaloisNs846.card_le_lem_296 p.1 * (ArtinGaloisNs846.x ^ (-8 : ℝ) / 8) := mul_le_mul_of_nonneg_left val_fld_2980 h_le_hyp_3858
  have h_lt_hyp_1500 : 0 ≤ ArtinGaloisNs846.card_le_lem_296 p.1 * ArtinGaloisNs846.x ^ (-8 : ℝ) := mul_nonneg h_le_hyp_3858 (Real.rpow_nonneg hx0.le _)
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hsum h_le_hyp_12022) le_rfl) ?_
  rw [mul_add]
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs150

end
