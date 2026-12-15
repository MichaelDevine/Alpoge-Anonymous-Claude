module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticEq
public import Proofs.ArtinGalois.ArtinGaloisNs606ArtinGaloisLePart2
public import Proofs.ArtinGalois.ArtinGaloisNs2576ArtinGaloisEq
public import Proofs.ConvexMeasure.ArtinGaloisNs1624ConvexMeasureLt

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs414.ArtinGaloisNs606

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem artin_galois_le_lem_1588 (hH : AnalyticZeroFree.Field.Quantitative.IsExpGaloisExistsPred L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
    ∀ p ∈ R.artinGaloisDef_78, ∀ (X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) (artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q'), R.IsArtinGaloisEqPred2044 X artinGaloisDef_1172 →
      haveI := ArtinGaloisNs846.val_fld_724
      ∑ k, (R.prop_fld_288 p.1).b (R.ℛ.matrix_linear_exists_lem_470 ((R.L' p).IsSubmoduleIffPred ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S k))) ArtinGaloisNs846.q (X k))
          ((R.prop_fld_288 p.1).nu_2 (R.artinGaloisDef_656 X artinGaloisDef_1172)) - ArtinGaloisNs846.I * ArtinGaloisNs846.a₀ * ArtinGaloisNs846.x ^ (-8 : ℝ) / 4 ≤
        (R.prop_fld_288 p.1).b (core_arithmetic_prop_lem_1546 Finset.univ fun k => R.ℛ.matrix_linear_exists_lem_470 ((R.L' p).IsSubmoduleIffPred ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S k))) ArtinGaloisNs846.q (X k))
          ((R.prop_fld_288 p.1).nu_2 (R.artinGaloisDef_656 X artinGaloisDef_1172)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := ArtinGaloisNs1672.core_arithmetic_eq_lem_24 (L := L) β₀ A a K₀ Q cH
  obtain ⟨mvpoly_poly_eq_lem_1628, hP⟩ := artin_galois_le_lem_2870 (L := L) β₀ A a K₀ Q cH
  obtain ⟨artinGaloisDef_92, hB⟩ := ArtinDedekindLSeries.ArtinGaloisNs736.sum_eq_zero_of_card_lem (L := L) 1 2
  refine ⟨max (max cF 0) (max mvpoly_poly_eq_lem_1628 artinGaloisDef_92), ?_⟩
  intro h_le_hyp_6298 h_le_hyp_5986 convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨polynomial_rings_eq_lem_7034, hxF⟩ := hF h_le_hyp_6298 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h_le_hyp_5986) convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨polynomialRingsDef_206, hxP⟩ := hP h_le_hyp_6298 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h_le_hyp_5986) convexMeasureDef_830 primitiveElementConstant c B
  have h_eq_hyp_5226 : artinGaloisDef_92 ≤ h_le_hyp_6298 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h_le_hyp_5986
  refine ⟨max (max polynomial_rings_eq_lem_7034 3) (max polynomialRingsDef_206 3), ?_⟩
  intro ArtinGaloisNs846 R hx p hp X artinGaloisDef_1172 h_ideal_le_hyp_2
  haveI := ArtinGaloisNs846.val_fld_724
  have h_le_hyp_2488 : polynomial_rings_eq_lem_7034 ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have h_val_lt_hyp_32 : polynomialRingsDef_206 ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx3 : (3 : ℝ) ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx2 : (2 : ℝ) ≤ ArtinGaloisNs846.x := by linarith
  have hx0 : (0 : ℝ) < ArtinGaloisNs846.x := by linarith
  have hx1 : (1 : ℝ) ≤ ArtinGaloisNs846.x := by linarith
  obtain ⟨h_step_hyp_21108, h_step_hyp_30600, -, -, h_step_hyp_14174, -, -, -, -, -, hcard, -⟩ := hxF ArtinGaloisNs846 R h_le_hyp_2488
  have matrix_linear_exists_lem_288 := hxP ArtinGaloisNs846 R h_val_lt_hyp_32 p hp X artinGaloisDef_1172 h_ideal_le_hyp_2
  have hS0 : ∀ k τ u, 0 ≤ R.S k τ u := fun k τ u => (h_step_hyp_21108 p (R.absDef_362 k)).nonneg ⟨k, rfl⟩ τ u
  have h_le_hyp_13786 : ∀ k τ u, R.S k τ u ≤ (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) / 2 := by
    intro k τ u
    have h := h_step_hyp_30600 p (R.absDef_362 k) τ u
    have h0 : ∑ k' ∈ Finset.univ.filter (fun k' => R.absDef_362 k' = R.absDef_362 k),
          R.S k' ((R.L' p).MatrixLinearNs718 ^ 0 * τ) (u + ((0 : ℕ) : ℝ) * Real.log (R.L' p).P) ≤
        ∑ i ∈ Finset.range ((R.L' p).CoreArithmeticNs2718 + 1), ∑ k' ∈ Finset.univ.filter (fun k' => R.absDef_362 k' = R.absDef_362 k),
          R.S k' ((R.L' p).MatrixLinearNs718 ^ i * τ) (u + i * Real.log (R.L' p).P) :=
      Finset.single_le_sum (f := fun i : ℕ => ∑ k' ∈ Finset.univ.filter (fun k' => R.absDef_362 k' = R.absDef_362 k),
          R.S k' ((R.L' p).MatrixLinearNs718 ^ i * τ) (u + (i : ℝ) * Real.log (R.L' p).P))
        (fun i _ => Finset.sum_nonneg fun k' _ => hS0 _ _ _) (Finset.mem_range.2 (Nat.succ_pos _))
    have h1 : R.S k τ u ≤ ∑ k' ∈ Finset.univ.filter (fun k' => R.absDef_362 k' = R.absDef_362 k),
          R.S k' ((R.L' p).MatrixLinearNs718 ^ 0 * τ) (u + ((0 : ℕ) : ℝ) * Real.log (R.L' p).P) := by
      simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero]
      exact Finset.single_le_sum (f := fun k' => R.S k' τ u) (fun k' _ => hS0 _ _ _)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
    linarith
  have matrix_linear_exists_of_mvpoly_poly_lem_80 : ∀ k τ j, (R.L' p).flat ArtinGaloisNs846.a₀ (R.S k) τ j ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 := by
    intro k τ j
    show ⌊sInf ((fun μ => R.S k τ (Real.log (ArtinGaloisNs846.a₀ / μ))) '' (R.L' p).artinGaloisDef_566 j)⌋₊ ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106
    have hs : sInf ((fun μ => R.S k τ (Real.log (ArtinGaloisNs846.a₀ / μ))) '' (R.L' p).artinGaloisDef_566 j) ≤ (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) := by
      rcases Set.eq_empty_or_nonempty ((fun μ => R.S k τ (Real.log (ArtinGaloisNs846.a₀ / μ))) '' (R.L' p).artinGaloisDef_566 j)
        with he | ⟨y, hy⟩
      · rw [he, Real.sInf_empty]
        exact Nat.cast_nonneg _
      · have hb : BddBelow ((fun μ => R.S k τ (Real.log (ArtinGaloisNs846.a₀ / μ))) '' (R.L' p).artinGaloisDef_566 j) :=
          ⟨0, by rintro _ ⟨μ, -, rfl⟩; exact hS0 _ _ _⟩
        refine (csInf_le hb hy).trans ?_
        obtain ⟨μ, -, rfl⟩ := hy
        have h1 := h_le_hyp_13786 k τ (Real.log (ArtinGaloisNs846.a₀ / μ))
        have h2 : (0 : ℝ) ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 := Nat.cast_nonneg _
        linarith
    exact (Nat.floor_mono hs).trans (Nat.floor_natCast _).le
  have h_le_hyp_9648 : (100 : ℝ) ≤ R.Z := R.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < R.Z := by linarith
  have hh : 0 < ArtinGaloisNs846.h := lt_of_lt_of_le (pow_pos h_diff_hyp _) R.prop_fld_1728
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_4.one_lt.le
  have h_le_hyp_7810 : (0 : ℝ) < (R.q₀ : ℝ) ^ 3 := by positivity
  have ha0 : ArtinGaloisNs846.a₀ = ArtinGaloisNs846.h * ArtinGaloisNs846.x := rfl
  have hβ : R.β = ArtinGaloisNs846.a₀ / (R.q₀ : ℝ) ^ 3 := by rw [R.β_eq, ha0]
  have h_lt_hyp_2008 : 0 < ArtinGaloisNs846.a₀ := by rw [ha0]; exact mul_pos hh hx0
  have h_ne_zero_hyp_1696 : 0 ≤ R.β := by rw [hβ]; positivity
  have h_step_hyp_3454 : R.β ≤ ArtinGaloisNs846.a₀ := by rw [hβ]; exact div_le_self h_lt_hyp_2008.le (one_le_pow₀ polynomial_rings_eq_lem_774)
  have h_lt_hyp_672 : (R.L' p).g.β = R.β := R.prop_fld_414 p.1 p.2
  have hA : ((R.L' p).A : ℝ) = R.β * R.Z := by
    unfold SchemesCurvesNs564.A
    rw [h_lt_hyp_672]
    show ((R.β * R.Z).toNNReal : ℝ) = R.β * R.Z
    rw [Real.coe_toNNReal _ (mul_nonneg h_ne_zero_hyp_1696 h_diff_hyp.le)]
  have h_card_hyp_30 : 1 ≤ convexMeasureDef_830 := by
    have hT : (100 : ℝ) ≤ R.Z ^ convexMeasureDef_830 := R.prop_fld_284 ▸ R.sc'.artin_galois_le_lem_1846
    have hgen : ∀ n : ℕ, (100 : ℝ) ≤ R.Z ^ n → 1 ≤ n := by
      intro n hn
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        norm_num at hn
      · exact h
    exact hgen convexMeasureDef_830 hT
  have h_step_hyp_17890 : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos_iff.2 ⟨1⟩
  have hq3 : (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    pow_le_pow_right₀ polynomial_rings_eq_lem_774 (by omega)
  have hI1 : (1 : ℝ) ≤ ArtinGaloisNs846.I := by exact_mod_cast R.I_pos
  have h_step_hyp_59778 : Real.sqrt ArtinGaloisNs846.I ≤ ArtinGaloisNs846.I := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ ArtinGaloisNs846.I by linarith), Real.sqrt_nonneg (ArtinGaloisNs846.I : ℝ)]
  have hxa : (ArtinGaloisNs846.I : ℝ) * ArtinGaloisNs846.x ^ 4 ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) := by
    have h1 : (ArtinGaloisNs846.I : ℝ) * ArtinGaloisNs846.x ^ 4 ≤ ArtinGaloisNs846.x ^ a * ArtinGaloisNs846.x ^ 4 :=
      mul_le_mul_of_nonneg_right ArtinGaloisNs846.matrix_linear_mem_lem_1192 (by positivity)
    have h2 : ArtinGaloisNs846.x ^ a * ArtinGaloisNs846.x ^ 4 = ArtinGaloisNs846.x ^ (a + 4) := by
      rw [Real.rpow_add hx0, ← Real.rpow_natCast]
      norm_num
    have h3 : ArtinGaloisNs846.x ^ (a + 4) ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.prop_fld_306])
    linarith
  have h_eq_hyp_322 : Real.sqrt ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ 4 * (R.q₀ : ℝ) ^ 3 ≤ R.Z := by
    calc Real.sqrt ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ 4 * (R.q₀ : ℝ) ^ 3 ≤ ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ 4 * (R.q₀ : ℝ) ^ 3 := by gcongr
      _ ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) * (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
        mul_le_mul hxa hq3 (by positivity) (by positivity)
      _ = (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * ArtinGaloisNs846.x ^ (4 * (a + 30)) := mul_comm _ _
      _ ≤ R.Z := R.card_le_fld_14
  have h_le_hyp_13496 : ArtinGaloisNs846.x ^ 120 ≤ R.Z := by
    have h_step_hyp_59316 : ArtinGaloisNs846.x ^ (4 * (a + 30)) ≤ R.Z :=
      le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ polynomial_rings_eq_lem_774)) R.card_le_fld_14
    have h_step_hyp_48090 : ArtinGaloisNs846.x ^ ((120 : ℕ) : ℝ) ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith [R.prop_fld_306])
    rw [Real.rpow_natCast] at h_step_hyp_48090
    linarith
  have matrix_linear_iff_lem_194 : ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 = ⌈ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2⌉₊ := rfl
  have h_log_le_hyp_998 : 0 < Real.log ArtinGaloisNs846.x := Real.log_pos (by linarith)
  have h_log_hyp_534 : Real.log ArtinGaloisNs846.x ≤ ArtinGaloisNs846.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have h_eq_hyp_3992 : 1 ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 := by
    rw [matrix_linear_iff_lem_194]
    exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have h_mem_hyp_2948 : (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) ≤ (R.L' p).Z := by
    show (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) ≤ R.Z
    rw [matrix_linear_iff_lem_194]
    have hy0 : 0 ≤ ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2 := by positivity
    have hc := Nat.ceil_lt_add_one hy0
    have hy : ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2 ≤ ArtinGaloisNs846.x ^ 3 := by
      have : Real.log ArtinGaloisNs846.x ^ 2 ≤ ArtinGaloisNs846.x ^ 2 := pow_le_pow_left₀ h_log_le_hyp_998.le h_log_hyp_534 2
      nlinarith
    have h_le_hyp_12110 : (2 : ℝ) ≤ ArtinGaloisNs846.x ^ 117 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hx2 117)
    have h_le_hyp_5940 : (1 : ℝ) ≤ ArtinGaloisNs846.x ^ 3 := one_le_pow₀ hx1
    have h120 : ArtinGaloisNs846.x ^ 3 + 1 ≤ ArtinGaloisNs846.x ^ 120 := by
      rw [show ArtinGaloisNs846.x ^ 120 = ArtinGaloisNs846.x ^ 3 * ArtinGaloisNs846.x ^ 117 by ring]
      nlinarith
    linarith
  have h_eq_hyp_5914 : ∀ k, (R.L' p).ArtinGaloisNs1154 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ((R.L' p).IsSubmoduleIffPred ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S k))) ArtinGaloisNs846.q := by
    intro k
    refine ⟨h_eq_hyp_3992, ?_, h_mem_hyp_2948, ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1624.convex_measure_le_lem_3034 (R.L' p) (matrix_linear_exists_of_mvpoly_poly_lem_80 k), h_step_hyp_14174⟩
    have h := h_mem_hyp_2948.trans R.prop_fld_2272
    exact_mod_cast h
  have hU : MatrixLinearNs1134 (fun o => ((fun k => X k o), fun b => artinGaloisDef_1172 b o)) := h_ideal_le_hyp_2
  have h_step_hyp_53842 : (R.L' p).IsArtinGaloisPropPred54 (q := fun _ : R.ArtinGaloisNs1844 => ArtinGaloisNs846.q) X :=
    PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E := fun o k => X k o) (E' := fun o b => artinGaloisDef_1172 b o) hU
  have hdist : dist ((R.prop_fld_288 p.1).nu_2 (R.artinGaloisDef_656 X artinGaloisDef_1172)) Chain2.o ≤ ((R.L' p).A : ℝ) * (R.L' p).sc.T := by
    rw [hA]
    show _ ≤ R.β * R.Z * R.sc'.T
    rw [R.prop_fld_284]
    have e1 : ArtinGaloisNs846.a₀ * Real.sqrt ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ 4 =
        R.β * (Real.sqrt ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ 4 * (R.q₀ : ℝ) ^ 3) := by
      rw [hβ, div_mul_eq_mul_div, eq_div_iff h_le_hyp_7810.ne']
      ring
    calc dist ((R.prop_fld_288 p.1).nu_2 (R.artinGaloisDef_656 X artinGaloisDef_1172)) Chain2.o ≤ ArtinGaloisNs846.a₀ * Real.sqrt ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ 4 := matrix_linear_exists_lem_288.2
      _ = R.β * (Real.sqrt ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ 4 * (R.q₀ : ℝ) ^ 3) := e1
      _ ≤ R.β * R.Z := mul_le_mul_of_nonneg_left h_eq_hyp_322 h_ne_zero_hyp_1696
      _ ≤ R.β * R.Z * R.Z ^ convexMeasureDef_830 := le_mul_of_one_le_right (mul_nonneg h_ne_zero_hyp_1696 h_diff_hyp.le) (one_le_pow₀ (by linarith))
  have h_sum_hyp_8 : ((R.L' p).A : ℝ) * ((R.L' p).Z ^ 2)⁻¹ ≤ ArtinGaloisNs846.I * ArtinGaloisNs846.a₀ * ArtinGaloisNs846.x ^ (-8 : ℝ) / 4 := by
    rw [hA]
    show R.β * R.Z * (R.Z ^ 2)⁻¹ ≤ _
    have e2 : R.β * R.Z * (R.Z ^ 2)⁻¹ = R.β / R.Z := by
      field_simp <;> ring
    rw [e2, Real.rpow_neg hx0.le, show ((8 : ℝ)) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h_le_hyp_12144 : (4 : ℝ) ≤ ArtinGaloisNs846.x ^ 112 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hx2 112)
    have h_dvd_hyp_98 : 4 * ArtinGaloisNs846.x ^ 8 ≤ ArtinGaloisNs846.x ^ 120 := by
      rw [show ArtinGaloisNs846.x ^ 120 = ArtinGaloisNs846.x ^ 8 * ArtinGaloisNs846.x ^ 112 by ring]
      nlinarith [pow_pos hx0 8]
    have h4 : 4 * ArtinGaloisNs846.x ^ 8 ≤ ArtinGaloisNs846.I * R.Z := h_dvd_hyp_98.trans (h_le_hyp_13496.trans (le_mul_of_one_le_left h_diff_hyp.le hI1))
    have h_le_hyp_6580 : ArtinGaloisNs846.x ^ 8 ≠ 0 := (pow_pos hx0 8).ne'
    have hy0 : 0 ≤ (ArtinGaloisNs846.x ^ 8)⁻¹ := inv_nonneg.2 (pow_pos hx0 8).le
    have h_step_hyp_19990 : ArtinGaloisNs846.a₀ * (ArtinGaloisNs846.x ^ 8 * (ArtinGaloisNs846.x ^ 8)⁻¹) = ArtinGaloisNs846.a₀ := by rw [mul_inv_cancel₀ h_le_hyp_6580, mul_one]
    have hint := mul_le_mul_of_nonneg_left h4 (show 0 ≤ ArtinGaloisNs846.a₀ * (ArtinGaloisNs846.x ^ 8)⁻¹ / 4 by positivity)
    have hbz : R.β / R.Z ≤ ArtinGaloisNs846.a₀ / R.Z := div_le_div_of_nonneg_right h_step_hyp_3454 h_diff_hyp.le
    refine hbz.trans ?_
    rw [div_le_iff₀ h_diff_hyp]
    linarith [hint, h_step_hyp_19990]
  have h_step_hyp_2238 : (R.L' p).ConvexMeasureSitesNs2 artinGaloisDef_92 := (R.prop_fld_1178 p.1 p.2).mono h_eq_hyp_5226
  have h_card_hyp_100 : (Fintype.card R.ArtinGaloisNs1844 : ℝ) ≤ (R.L' p).Z ^ 1 := by rw [pow_one]; exact hcard
  have key := hB (R.L' p) h_step_hyp_2238 (ν := R.ArtinGaloisNs1844) ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (fun k => (R.L' p).IsSubmoduleIffPred ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S k)))
    (fun _ => ArtinGaloisNs846.q) X h_card_hyp_100 h_eq_hyp_5914 h_step_hyp_53842 ((R.prop_fld_288 p.1).nu_2 (R.artinGaloisDef_656 X artinGaloisDef_1172)) matrix_linear_exists_lem_288.1 hdist
  have artin_galois_eq_lem_4406 : ∑ k, (R.prop_fld_288 p.1).b (R.ℛ.matrix_linear_exists_lem_470 ((R.L' p).IsSubmoduleIffPred ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S k))) ArtinGaloisNs846.q (X k))
          ((R.prop_fld_288 p.1).nu_2 (R.artinGaloisDef_656 X artinGaloisDef_1172)) - ((R.L' p).A : ℝ) * ((R.L' p).Z ^ 2)⁻¹ ≤
        (R.prop_fld_288 p.1).b (core_arithmetic_prop_lem_1546 Finset.univ fun k => R.ℛ.matrix_linear_exists_lem_470 ((R.L' p).IsSubmoduleIffPred ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S k))) ArtinGaloisNs846.q (X k))
          ((R.prop_fld_288 p.1).nu_2 (R.artinGaloisDef_656 X artinGaloisDef_1172)) := key
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs414.ArtinGaloisNs606
