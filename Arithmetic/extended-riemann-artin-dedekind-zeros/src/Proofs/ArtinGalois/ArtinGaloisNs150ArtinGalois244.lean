module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticEq
public import Proofs.ArtinGalois.ArtinDedekindLSeriesBlockLogLt
public import Proofs.ArtinGalois.ArtinGaloisNs1136ArtinGaloisEq
public import Proofs.ArtinGalois.SchemesCurvesNs564Index
public import Proofs.ConvexMeasure.ArtinGaloisNs1624ConvexMeasureLt
public import Proofs.ConvexMeasure.ArtinGaloisNs2494ConvexMeasureLt
public import Proofs.ArtinGalois.ArtinGaloisNs1858SchemesCurvesEq
public import Proofs.ArtinGalois.ArtinGaloisNs334WittSubspaceLe
public import Proofs.ArtinGalois.ArtinGaloisNs150ArtinGaloisLe

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs150

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_244 (E : SchemesCurvesNs564 L) {m : ℕ} {s Λ : ℝ} (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ)
    (hA : 0 < (E.A : ℝ)) (h_le_hyp_11494 : ∀ V j, 0 ≤ σ V j) (hσ : ∀ V j, σ V j ≤ ((m / 2 : ℕ) : ℝ) * Λ / E.P)
    (h_mem_hyp_3406 : ((m / 2 : ℕ) : ℝ) * Λ / E.P ≤ E.A) (hs : ((m / 2 : ℕ) : ℝ) * Λ / E.P ≤ s)
    (h_mem_hyp_1824 : ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 σ (m / 2)))) :
    E.IsArtinGaloisExistsPred552 m s (E.IsArtinGaloisLtPred38 σ (m / 2)) := by
  classical
  have core_arithmetic_eq_lem_15176 : ∀ τ j d, ((E.IsArtinGaloisLtPred38 σ (m / 2) τ j d : ℝ≥0) : ℝ) =
      if j < E.CoreArithmeticNs2718 ∧ E.IsLogExpLePred8 (τ, j) = (τ, j) ∧ d < m / 2 then σ (τ, j) d / (E.A : ℝ) else 0 := by
    intro τ j d
    unfold SchemesCurvesNs564.IsArtinGaloisLtPred38
    split_ifs with h
    · exact Real.coe_toNNReal _ (div_nonneg (h_le_hyp_11494 _ _) hA.le)
    · rfl
  refine ⟨fun τ j d => ?_, fun τ j d hd => ?_, fun τ j d => ?_, h_mem_hyp_1824, ?_⟩
  · rw [← NNReal.coe_le_coe, core_arithmetic_eq_lem_15176, NNReal.coe_one]
    split_ifs
    · rw [div_le_one hA]
      exact (hσ _ _).trans h_mem_hyp_3406
    · norm_num
  · unfold SchemesCurvesNs564.IsArtinGaloisLtPred38
    rw [if_neg]
    rintro ⟨-, -, h⟩
    have := Nat.div_le_self m 2
    omega
  · rw [core_arithmetic_eq_lem_15176]
    split_ifs
    · rw [mul_div_cancel₀ _ hA.ne']
      exact (hσ _ _).trans hs
    · rw [mul_zero]
      exact ((h_le_hyp_11494 (τ, j) d).trans (hσ _ _)).trans hs
  · refine ⟨fun τ j => if j < E.CoreArithmeticNs2718 ∧ E.IsLogExpLePred8 (τ, j) = (τ, j) then m / 2 else 0, fun τ j => ?_,
      fun τ k μ => ?_, fun V => ?_⟩
    · dsimp only
      split_ifs
      · exact Nat.div_le_self m 2
      · exact Nat.zero_le _
    · unfold SchemesCurvesNs564.convex_measure_ne_zero_lem_166 SchemesCurvesNs564.IsSubmoduleIffPred
      dsimp only
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j < E.CoreArithmeticNs2718 ∧ E.IsLogExpLePred8 (τ, j) = (τ, j) ∧ k < m / 2
      · rw [if_pos (show k < (if j < E.CoreArithmeticNs2718 ∧ E.IsLogExpLePred8 (τ, j) = (τ, j) then m / 2 else 0) by
          rw [if_pos ⟨hj.1, hj.2.1⟩]; exact hj.2.2)]
        have h1 : E.IsArtinGaloisLtPred38 σ (m / 2) τ j k ≤ 1 := by
          rw [← NNReal.coe_le_coe, core_arithmetic_eq_lem_15176, if_pos hj, NNReal.coe_one, div_le_one hA]
          exact (hσ _ _).trans h_mem_hyp_3406
        calc E.IsArtinGaloisLtPred38 σ (m / 2) τ j k * (E.artinGaloisDef_566 j).indicator 1 μ
            ≤ 1 * (E.artinGaloisDef_566 j).indicator 1 μ := mul_le_mul_of_nonneg_right h1 bot_le
          _ = _ := one_mul _
      · have h0 : E.IsArtinGaloisLtPred38 σ (m / 2) τ j k = 0 := by rw [← NNReal.coe_eq_zero, core_arithmetic_eq_lem_15176, if_neg hj]
        rw [h0, zero_mul]
        exact bot_le
    · unfold SchemesCurvesNs564.sumDef_312
      dsimp only
      calc ∑ x ∈ (Finset.univ ×ˢ Finset.range E.CoreArithmeticNs2718).filter (fun x => E.IsLogExpLePred8 x = V),
            (if x.2 < E.CoreArithmeticNs2718 ∧ E.IsLogExpLePred8 (x.1, x.2) = (x.1, x.2) then m / 2 else 0)
          ≤ ∑ x ∈ (Finset.univ ×ˢ Finset.range E.CoreArithmeticNs2718).filter (fun x => E.IsLogExpLePred8 x = V),
              (if x = V then m / 2 else 0) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hxV := (Finset.mem_filter.1 hx).2
            split_ifs with h1 h2
            · exact le_refl _
            · exact absurd (by rw [← hxV]; exact h1.2.symm) h2
            · exact Nat.zero_le _
            · exact le_refl _
        _ ≤ m / 2 := by
            rw [Finset.sum_ite_eq']
            split_ifs
            · exact le_refl _
            · exact Nat.zero_le _

theorem artin_galois_le_lem_1772 (E : SchemesCurvesNs564 L) {s : ℝ} {v : SchemesCurvesNs564.ConvexMeasureNs1294 L} (hs : 0 ≤ s)
    (core_arithmetic_eq_lem_15176 : ∀ τ j d, (E.A : ℝ) * v τ j d ≤ s) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    (E.A : ℝ) * (E.convex_measure_ne_zero_lem_166 v τ k μ : ℝ) ≤ s := by
  classical
  by_cases h : ∃ j ∈ Finset.range E.CoreArithmeticNs2718, μ ∈ E.artinGaloisDef_566 j
  · obtain ⟨j, hj, hμ⟩ := h
    have he : E.convex_measure_ne_zero_lem_166 v τ k μ = v τ j k := by
      unfold SchemesCurvesNs564.convex_measure_ne_zero_lem_166
      rw [Finset.sum_eq_single_of_mem j hj]
      · rw [Set.indicator_of_mem hμ, Pi.one_apply, mul_one]
      · intro j' _ coeff_ne_zero_of_val_lem
        have hn : μ ∉ E.artinGaloisDef_566 j' := fun h' => coeff_ne_zero_of_val_lem (SchemesCurvesNs564.ArtinGaloisNs2494.ConvexMeasureNs1238.exp_mono_eq_lem_2 E h' hμ)
        rw [Set.indicator_of_notMem hn, mul_zero]
    rw [he]
    exact core_arithmetic_eq_lem_15176 τ j k
  · push_neg at h
    have he : E.convex_measure_ne_zero_lem_166 v τ k μ = 0 := by
      unfold SchemesCurvesNs564.convex_measure_ne_zero_lem_166
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Set.indicator_of_notMem (h j hj), mul_zero]
    rw [he, NNReal.coe_zero, mul_zero]
    exact hs

end ArtinDedekindLSeries.ArtinGaloisNs150

end

namespace ArtinDedekindLSeries.ArtinGaloisNs1858

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem matrixLinearDef_20 (hH : AnalyticZeroFree.Field.Quantitative.IsExpGaloisExistsPred L) :
    ∀ (k' : ℕ) (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
    ∀ p : R.supp, (∀ k, (R.L' p).ArtinGaloisNs1154 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ((R.L' p).IsSubmoduleIffPred ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S k))) ArtinGaloisNs846.q) ∧
    ∀ b : Fin ArtinGaloisNs846.I, ∃ v : SchemesCurvesNs564.ConvexMeasureNs1294 L,
      (R.L' p).IsArtinGaloisExistsPred552 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (ArtinGaloisNs846.card_le_lem_296 p.1) v ∧
      (R.L' p).ArtinGaloisNs1166 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2) ((R.L' p).Z ^ k')⁻¹ ((R.L' p).convex_measure_ne_zero_lem_166 v) ∧
      (∀ τ j μ, ((R.L' p).A : ℝ) * ((R.L' p).convex_measure_ne_zero_lem_166 v τ j μ : ℝ) ≤ ArtinGaloisNs846.card_le_lem_296 p.1) ∧
      ∀ (X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) (artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q'), R.IsArtinGaloisEqPred2044 X artinGaloisDef_1172 →
        haveI := ArtinGaloisNs846.val_fld_724
        ((R.L' p).A : ℝ) * sumDef_566 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ((R.L' p).convex_measure_ne_zero_lem_166 v) + (R.L' p).CoreArithmeticNs30 (R.sumDef_126 p.1 p.2 b) -
            ArtinGaloisNs846.card_le_lem_296 p.1 * ArtinGaloisNs846.x ^ (-8 : ℝ) / 2 ≤
          ∑ k ∈ Finset.univ.filter (fun k => R.absDef_362 k = b),
            (R.prop_fld_288 p.1).b (R.ℛ.matrix_linear_exists_lem_470 ((R.L' p).IsSubmoduleIffPred ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S k))) ArtinGaloisNs846.q (X k))
              ((R.prop_fld_288 p.1).nu_2 ((R.L' p).A • R.ℛ.matrix_linear_exists_lem_470 ((R.L' p).convex_measure_ne_zero_lem_166 v) ArtinGaloisNs846.q (X k))) := by
  classical
  intro k' β₀ A a K₀ Q cH
  obtain ⟨artinGaloisDef_324, hI⟩ := SchemesCurvesNs564.index hH 1 k'
  obtain ⟨c₁, h₁⟩ := ArtinGaloisNs1672.core_arithmetic_eq_lem_24 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := ArtinGaloisNs150.artin_galois_le_lem_3048 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := ArtinGaloisNs150.artin_galois_le_lem_3626 hH k' β₀ A a K₀ Q cH
  refine ⟨max (max artinGaloisDef_324 c₁) (max c₂ c₃), fun h_le_hyp_6298 hc convexMeasureDef_830 primitiveElementConstant c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ h_le_hyp_6298 (le_trans (by omega) hc) convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨x₂, hx₂⟩ := h₂ h_le_hyp_6298 (le_trans (by omega) hc) convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨x₃, hx₃⟩ := h₃ h_le_hyp_6298 (le_trans (by omega) hc) convexMeasureDef_830 primitiveElementConstant c B
  refine ⟨max (max x₁ x₂) (max x₃ 1), fun ArtinGaloisNs846 R hx p => ?_⟩
  have hx1 : x₁ ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : x₃ ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have h_le_hyp_7894 : (1 : ℝ) ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨h_step_hyp_21108, h_step_hyp_30600, -, -, h_step_hyp_14174, -, h_step_hyp_59220, -, -, -, h_step_hyp_46922, -⟩ := hx₁ ArtinGaloisNs846 R hx1
  obtain ⟨hm1, h_mem_hyp_2948, h_ne_zero_hyp_1368, h_step_hyp_55090, hpc⟩ := hx₂ ArtinGaloisNs846 R hx2 p
  have h_step_hyp_2238 : (R.L' p).ConvexMeasureSitesNs2 artinGaloisDef_324 := SchemesCurvesNs564.ConvexMeasureSitesNs2.mono (le_trans (by omega) hc) (R.prop_fld_1178 p.1 p.2)
  have hmn : ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ≤ (R.L' p).sc.n := by exact_mod_cast h_mem_hyp_2948.trans (R.L' p).prop_fld_2272
  have h_le_hyp_4530 : 1 ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 := le_trans hm1 (Nat.div_le_self _ _)
  have hM : ∀ (b : Fin ArtinGaloisNs846.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ), ∑ i ∈ Finset.range ((R.L' p).CoreArithmeticNs2718 + 1),
      ∑ k : {k : R.ArtinGaloisNs1844 // R.absDef_362 k = b}, R.S k.1 ((R.L' p).MatrixLinearNs718 ^ i * τ) (u + i * Real.log (R.L' p).P) ≤
        (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) / 2 := by
    intro b τ u
    calc _ = ∑ i ∈ Finset.range ((R.L' p).CoreArithmeticNs2718 + 1), ∑ k ∈ Finset.univ.filter (fun k => R.absDef_362 k = b),
          R.S k ((R.L' p).MatrixLinearNs718 ^ i * τ) (u + i * Real.log (R.L' p).P) :=
          Finset.sum_congr rfl fun i _ => (ArtinGaloisNs1136.artin_galois_eq_of_sum_lem_10 R.absDef_362 b
            (fun k => R.S k ((R.L' p).MatrixLinearNs718 ^ i * τ) (u + i * Real.log (R.L' p).P))).symm
      _ ≤ _ := h_step_hyp_30600 p b τ u
  have prop_fld_1538 : (0 : ℝ) ≤ (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) / 2 := by positivity
  have h_val_hyp_300 : ∀ (k : R.ArtinGaloisNs1844) (τ : L ≃ₐ[ℚ] L) (j : ℕ), (R.L' p).flat ArtinGaloisNs846.a₀ (R.S k) τ j ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2 := by
    intro k τ j
    have h : ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S k) τ j : ℝ) ≤ (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) / 2 :=
      ArtinGaloisNs1136.artin_galois_le_of_log_sum_lem (h_step_hyp_21108 p (R.absDef_362 k)) prop_fld_1538 (hM (R.absDef_362 k)) ⟨k, rfl⟩ τ j
    refine (Nat.le_div_iff_mul_le (by norm_num)).2 ?_
    exact_mod_cast (by linarith : ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S k) τ j : ℝ) * 2 ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106)
  have h_eq_hyp_5914 : ∀ k, (R.L' p).ArtinGaloisNs1154 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ((R.L' p).IsSubmoduleIffPred ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S k))) ArtinGaloisNs846.q := fun k =>
    ⟨h_le_hyp_4530, hmn, h_mem_hyp_2948, SchemesCurvesNs564.ArtinGaloisNs1624.convex_measure_le_lem_3034 (R.L' p) (fun τ j => (h_val_hyp_300 k τ j).trans (Nat.div_le_self _ _)), h_step_hyp_14174⟩
  refine ⟨h_eq_hyp_5914, fun b => ?_⟩
  have hh : 0 < ArtinGaloisNs846.h := lt_of_lt_of_le (pow_pos (by linarith [R.prop_fld_1142]) _) R.prop_fld_1728
  have ha₀ : 0 ≤ ArtinGaloisNs846.a₀ := by
    show 0 ≤ ArtinGaloisNs846.h * ArtinGaloisNs846.x
    exact mul_nonneg hh.le (by linarith)
  have h_le_hyp_6862 : 0 ≤ 2 * ArtinGaloisNs846.a₀ := by linarith
  have hcard : (Fintype.card {k : R.ArtinGaloisNs1844 // R.absDef_362 k = b} : ℝ) ≤ (R.L' p).Z ^ 1 := by
    rw [pow_one]
    exact le_trans (by exact_mod_cast Fintype.card_subtype_le _) h_step_hyp_46922
  have hdisj : ∀ k k' : {k : R.ArtinGaloisNs1844 // R.absDef_362 k = b}, k ≠ k' → ∀ τ j,
      (R.L' p).flat ArtinGaloisNs846.a₀ (R.S k.1) τ j = 0 ∨ (R.L' p).flat ArtinGaloisNs846.a₀ (R.S k'.1) τ j = 0 := by
    intro k k' h_le_hyp_916 τ j
    by_cases h : (R.L' p).flat ArtinGaloisNs846.a₀ (R.S k.1) τ j = 0
    · exact Or.inl h
    · exact Or.inr (ArtinGaloisNs1136.artin_galois_eq_zero_lem_136 (h_step_hyp_21108 p b) h_le_hyp_916 τ j h)
  have h_eq_hyp_7156 : ∀ k : {k : R.ArtinGaloisNs1844 // R.absDef_362 k = b}, ∀ x y : (L ≃ₐ[ℚ] L) × ℕ,
      (R.L' p).flat ArtinGaloisNs846.a₀ (R.S k.1) x.1 x.2 ≠ 0 → (R.L' p).flat ArtinGaloisNs846.a₀ (R.S k.1) y.1 y.2 ≠ 0 →
        (R.L' p).IsLogExpLePred8 x = (R.L' p).IsLogExpLePred8 y → x = y :=
    fun k x y hx hy ht => SchemesCurvesNs564.artin_galois_eq_lem_3044 (h_step_hyp_21108 p b) k hx hy ht
  have h_step_hyp_1300 : ∀ V, (R.L' p).sumDef_312
      (SchemesCurvesNs564.sumDef_508 fun k : {k : R.ArtinGaloisNs1844 // R.absDef_362 k = b} => (R.L' p).flat ArtinGaloisNs846.a₀ (R.S k.1)) V ≤
        ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2 := by
    intro V
    have h : ((R.L' p).sumDef_312
        (SchemesCurvesNs564.sumDef_508 fun k : {k : R.ArtinGaloisNs1844 // R.absDef_362 k = b} => (R.L' p).flat ArtinGaloisNs846.a₀ (R.S k.1)) V : ℝ) ≤
          (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) / 2 := ArtinGaloisNs1136.sum_le_of_log_lem (h_step_hyp_21108 p b) (hM b) V
    refine (Nat.le_div_iff_mul_le (by norm_num)).2 ?_
    exact_mod_cast (by linarith : ((R.L' p).sumDef_312
      (SchemesCurvesNs564.sumDef_508  fun k : {k : R.ArtinGaloisNs1844 // R.absDef_362 k = b} => (R.L' p).flat ArtinGaloisNs846.a₀ (R.S k.1)) V : ℝ) * 2 ≤
        ArtinGaloisNs846.mvpolyPolyMvpolyDef_106)
  obtain ⟨σ, h_le_hyp_11494, h_step_hyp_2640, h_mem_hyp_1824, h_abs_mem_hyp_16, h_eq_hyp_1326⟩ := hI (R.L' p) h_step_hyp_2238 (ι := {k : R.ArtinGaloisNs1844 // R.absDef_362 k = b})
    (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2) ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2) (fun k => (R.L' p).flat ArtinGaloisNs846.a₀ (R.S k.1)) (2 * ArtinGaloisNs846.a₀) hcard hm1
    (Nat.div_le_self _ _) (Nat.div_le_self _ _) h_mem_hyp_2948 hmn (fun k τ j => h_val_hyp_300 k.1 τ j)
    (fun k τ j h => (hpc k.1 τ j h).1) hdisj h_eq_hyp_7156 h_step_hyp_1300 (fun k τ j h => (hpc k.1 τ j h).2) h_step_hyp_55090 h_le_hyp_6862
  have hP : (0 : ℝ) < (R.L' p).P := by
    have h5 : 5 ≤ (R.L' p).P := (R.L' p).core_arithmetic_le_lem_6742
    exact_mod_cast (by omega : 0 < (R.L' p).P)
  have hs : ((ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2 : ℕ) : ℝ) * (2 * ArtinGaloisNs846.a₀) / (R.L' p).P ≤ ArtinGaloisNs846.card_le_lem_296 p.1 := by
    have h2 : ((ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2 : ℕ) : ℝ) * 2 ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 := by exact_mod_cast Nat.div_mul_le_self ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 2
    show _ ≤ (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) * ArtinGaloisNs846.a₀ / (R.L' p).P
    rw [div_le_div_iff_of_pos_right hP]
    nlinarith
  have h_eq_hyp_834 := ArtinGaloisNs150.artin_galois_prop_lem_244 (R.L' p) σ h_ne_zero_hyp_1368 h_le_hyp_11494 h_step_hyp_2640 h_step_hyp_55090 hs h_mem_hyp_1824
  refine ⟨(R.L' p).IsArtinGaloisLtPred38 σ (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2), h_eq_hyp_834, h_abs_mem_hyp_16,
    ArtinGaloisNs150.artin_galois_le_lem_1772 (R.L' p) (le_trans (le_trans (h_le_hyp_11494 (1, 0) 0) (h_step_hyp_2640 _ _)) hs) h_eq_hyp_834.2.2.1,
    fun X artinGaloisDef_1172 h_ideal_le_hyp_2 => ?_⟩
  haveI := ArtinGaloisNs846.val_fld_724
  have h_step_hyp_7792 : ∀ k, MatrixLinearNs1134 (X k) := by
    have h1 : MatrixLinearNs1134 fun o k => X k o := (convex_measure_iff_lem_102.1 h_ideal_le_hyp_2).1
    exact ((convex_measure_iff_lem_316 (E := X)).1 h1).1
  obtain ⟨MatrixLinearNs766, h_step_hyp_61424, -⟩ := sum_eq_zero_of_submodule_card_lem (convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) (ConvexMeasureNs72.measurable_abs_eq_lem_2 ())
  have h_step_hyp_2786 : (R.L' p).ArtinGaloisNs1154 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ((R.L' p).convex_measure_ne_zero_lem_166 ((R.L' p).IsArtinGaloisLtPred38 σ (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2))) ArtinGaloisNs846.q :=
    ⟨h_le_hyp_4530, hmn, h_mem_hyp_2948, h_mem_hyp_1824, h_step_hyp_14174⟩
  have h_eq_hyp_5034 : (R.L' p).IsArtinGaloisLePred72 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (2 * (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2)) ArtinGaloisNs846.q := by
    have h := ((h_step_hyp_59220 p).1)
    refine ⟨h.1, le_trans ?_ h.2.1, h.2.2⟩
    gcongr
    · have h5 : 5 ≤ (R.L' p).P := (R.L' p).core_arithmetic_le_lem_6742
      exact_mod_cast (by omega : 1 ≤ (R.L' p).P)
    · exact Nat.mul_div_le ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 2
  have hm := h_eq_hyp_1326 ArtinGaloisNs846.q MatrixLinearNs766 h_step_hyp_14174 h_eq_hyp_5034 (h_step_hyp_59220 p).2.2.2 h_step_hyp_61424
  have hl := hx₃ ArtinGaloisNs846 R hx3 p b σ h_le_hyp_11494 h_step_hyp_2640 MatrixLinearNs766 h_step_hyp_61424
  have hsum : (∑ k ∈ Finset.univ.filter (fun k => R.absDef_362 k = b),
      (R.prop_fld_288 p.1).b (R.ℛ.matrix_linear_exists_lem_470 ((R.L' p).IsSubmoduleIffPred ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S k))) ArtinGaloisNs846.q (X k))
        ((R.prop_fld_288 p.1).nu_2 ((R.L' p).A • R.ℛ.matrix_linear_exists_lem_470 ((R.L' p).convex_measure_ne_zero_lem_166 ((R.L' p).IsArtinGaloisLtPred38 σ (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2))) ArtinGaloisNs846.q (X k)))) =
      ∑ k : {k : R.ArtinGaloisNs1844 // R.absDef_362 k = b},
        (R.L' p).S.b ((R.L' p).ℛ.matrix_linear_exists_lem_470 ((R.L' p).IsSubmoduleIffPred ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S k.1))) ArtinGaloisNs846.q MatrixLinearNs766)
          ((R.L' p).S.nu_2 ((R.L' p).A • (R.L' p).ℛ.matrix_linear_exists_lem_470 ((R.L' p).convex_measure_ne_zero_lem_166 ((R.L' p).IsArtinGaloisLtPred38 σ (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2))) ArtinGaloisNs846.q MatrixLinearNs766)) := by
    rw [ArtinGaloisNs1136.artin_galois_eq_of_sum_lem_10 R.absDef_362 b]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact schemes_curves_eq_lem_2 (R.L' p) (h_eq_hyp_5914 k.1) h_step_hyp_2786 (R.L' p).A h_step_hyp_61424 (h_step_hyp_7792 k.1)
  have hidx : (R.L' p).CoreArithmeticNs30 (R.sumDef_126 p.1 p.2 b) = (R.L' p).CoreArithmeticNs30
      (SchemesCurvesNs564.sumDef_508 fun k : {k : R.ArtinGaloisNs1844 // R.absDef_362 k = b} => (R.L' p).flat ArtinGaloisNs846.a₀ (R.S k.1)) := by
    congr 1
    funext τ j
    exact ArtinGaloisNs1136.artin_galois_eq_of_sum_lem_10 R.absDef_362 b _
  rw [hidx, hsum]
  refine le_trans ?_ hm
  linarith [hl]

end ArtinDedekindLSeries.ArtinGaloisNs1858
