module
public import Proofs.ConvexMeasure.ConvexMeasureNs1182BlocksCoreArithmeticEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1182

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34 ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1312

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem convex_measure_le_lem_1832 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, PolynomialRingsNs52.IsInjNeZeroPred ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ X : towerBound → Box Q, MatrixLinearNs1134 X →
      norm_integral_eq_of_measurable_lem ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R fun v => IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v)).Y X) ≤
        √(∑ π, norm_integral_eq_of_measurable_lem ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R fun v =>
              IsZmodZmodEqPred6 abelianHeightsDef_530 (fun i => (J (injDef_22 e π i)).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v)).Y
              (fun o i => X o (injDef_22 e π i))) ^ 2 +
          ∑ i, norm_integral_eq_of_measurable_lem ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2) +
          (sc.T ^ c₁)⁻¹ + 60 * Fintype.card σ / σ' := by
  refine ⟨c₁ + 4, ?_⟩
  intro c hc w sc g h_le_hyp_14146 hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi h_exp_hyp_76 J k ν hν hk h_mem_hyp_2636
    h_step_hyp_12624 σ' hσ1 h_le_hyp_11510 h_le_hyp_4526 hΛ R hR1 h_le_hyp_668 s hs h_exp_le_hyp_142 X hX
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 : sc.T ≤ sc.G := sc.polynomial_rings_le_lem_1844
  have he0 : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have h_ideal_eq_hyp_18 : sc.e ≤ (sc.T ^ c)⁻¹ := h_le_hyp_14146.1.1
  have h_step_hyp_16530 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have h_le_hyp_11494 : (0 : ℝ) < σ' := by linarith
  have h_lt_hyp_774 : (0 : ℝ≥0) < σ' := by exact_mod_cast h_le_hyp_11494
  have core_arithmetic_exists_lem_758 : 0 < k := by omega
  have h_card_hyp_152 : Fintype.card (Pl ⊕ h_step_hyp_49496) ≤ Fintype.card σ := by
    rw [← Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have h_le_hyp_5486 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_card_le_hyp_302 : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans h_le_hyp_5486
  set M := max 1 (Fintype.card (Pl ⊕ h_step_hyp_49496)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have h_step_hyp_13306 : (M : ℝ) ≤ sc.G := by
    have : (M : ℝ) ≤ max 1 (Fintype.card σ : ℝ) := by
      rw [hM, Nat.cast_max, Nat.cast_one]
      exact max_le_max le_rfl (by exact_mod_cast h_card_hyp_152)
    exact this.trans (max_le (by linarith) (by linarith))
  set R' := R / M with hR'
  have h_eq_hyp_1778 : Fintype.card (Pl ⊕ h_step_hyp_49496) * R' ≤ R :=
    (Nat.mul_le_mul_right _ (le_max_right _ _)).trans (by rw [mul_comm]; exact Nat.div_mul_le_self R M)
  have h_le_hyp_8868 : R' ≤ R := Nat.div_le_self R M
  have h_le_hyp_3284 : 2 * sc.G ≤ (R' : ℝ) / σ' := by
    rw [le_div_iff₀ h_le_hyp_11494]
    have h_le_hyp_64 : 100 ≤ sc.G := by linarith
    have hlt : (R : ℝ) < R' * M + M := by exact_mod_cast Nat.lt_div_mul_add (by omega : 0 < M)
    have h1 : (R' : ℝ) * M ≤ R' * sc.G := mul_le_mul_of_nonneg_left h_step_hyp_13306 (by positivity)
    have h2 : (σ' * sc.G ^ 4 - 1) * sc.G < (R' : ℝ) * sc.G := by nlinarith
    have h3 : (σ' : ℝ) * sc.G ^ 4 - 1 < R' := lt_of_mul_lt_mul_right h2 (by linarith)
    have val_fld_4718 : 100 * sc.G ≤ sc.G ^ 2 := by nlinarith
    have val_fld_2790 : 2 * sc.G + 1 ≤ sc.G ^ 4 := by
      have : sc.G ^ 2 ≤ sc.G ^ 4 := by
        rw [show sc.G ^ 4 = sc.G ^ 2 * sc.G ^ 2 by ring]
        nlinarith
      linarith
    have h4 : (σ' : ℝ) * (2 * sc.G + 1) ≤ σ' * sc.G ^ 4 := mul_le_mul_of_nonneg_left val_fld_2790 h_le_hyp_11494.le
    nlinarith
  set matrixLinearDef_602 : ∀ α, ConvexMeasureNs1988 w (ZMod (Q α)) := fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988 with h_ne_zero_hyp_1870
  set X' : towerBound → ∀ x, IsAbsZmodPropPred e Q x := fun o => IsMvpolyPolyEqPred34 e Q (X o) with h_step_hyp_40104
  have hX' : MatrixLinearNs1134 X' := convex_measure_eq_lem_2242 e hX
  have hUx : ∀ x, MatrixLinearNs1134 (fun o => X' o x) := fun x => (convex_measure_iff_lem_316.mp hX').1 x
  set z : Fin k → ∀ x, ConvexMeasureNs1988 w (IsAbsZmodPropPred e Q x) := fun v => IsAbsZmodZmodEqPred e matrixLinearDef_602 (ν v) with hz
  set o : ℝ := 2 * sc.e with ho
  have h_step_hyp_2664 : ∀ v x, PolynomialRingsNs52.WittSubspaceNs982 (z v x) ((R' : ℝ) / σ') o := by
    intro v x
    rcases x with π | j
    · exact convex_measure_eq_lem_1610 (fun i => J (injDef_22 e π i)) (ν v) h_le_hyp_3284
    · exact convex_measure_prop_lem_838 (J (e (.inr j))) (by linarith [h_le_hyp_3284, h_step_hyp_47444, hT])
  have hA : (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R fun v => IsZmodZmodEqPred6 e matrixLinearDef_602 (ν v)).Y X =
      (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R fun v => ConvexMeasureNs1988.coreArithmeticDef_34 (z v)).Y X' := convex_measure_eq_of_inj_zmod_lem_2 e matrixLinearDef_602 hν (s, 1) σ' R X hX
  have hB := PolynomialRingsNs52.card_eq_of_inj_lem hν hs core_arithmetic_exists_lem_758 h_lt_hyp_774 h_eq_hyp_1778 z h_step_hyp_2664 X' hX'
  let F' : ∀ x, ConvexMeasureNs1988 w (IsAbsZmodPropPred e Q x) := fun x => match x with
    | .inl π => PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R fun v => z v (.inl π)
    | .inr j => matrixLinearDef_602 (e (.inr j))
  have h_step_hyp_29228 : ∀ x, dist ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R' fun v => z v x).Y (fun o => X' o x))
      ((F' x).Y (fun o => X' o x)) ≤ 4 * o + 22 / σ' := by
    intro x
    have h4 : 4 / (σ' : ℝ) ≤ 22 / σ' := div_le_div_of_nonneg_right (by norm_num) h_le_hyp_11494.le
    have h_le_hyp_1724 : 0 ≤ o := by positivity
    rcases x with π | j
    · have := PolynomialRingsNs52.convex_measure_prop_of_inj_lem_2 hν hs core_arithmetic_exists_lem_758 h_lt_hyp_774 h_le_hyp_8868 (fun v => z v (.inl π))
        (fun v => h_step_hyp_2664 v (.inl π)) _ (hUx (.inl π))
      exact this.trans (by linarith)
    · have := PolynomialRingsNs52.convex_measure_eq_of_inj_lem_52 hν hs core_arithmetic_exists_lem_758 h_lt_hyp_774 (y := matrixLinearDef_602 (e (.inr j))) (h_step_hyp_2664 ⟨0, core_arithmetic_exists_lem_758⟩ (.inr j)) _
        (hUx (.inr j))
      exact this.trans (by linarith)
  have hBC : dist ((ConvexMeasureNs1988.coreArithmeticDef_34 fun x => PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R' fun v => z v x).Y X') ((ConvexMeasureNs1988.coreArithmeticDef_34 F').Y X') ≤
      Fintype.card (Pl ⊕ h_step_hyp_49496) * (4 * o + 22 / σ') := by
    refine (sum_le_lem_206 _ _ _).trans ?_
    calc ∑ x ∈ Finset.univ, dist ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R' fun v => z v x).Y (fun o => X' o x))
          ((F' x).Y (fun o => X' o x)) ≤ ∑ _x ∈ (Finset.univ : Finset (Pl ⊕ h_step_hyp_49496)), (4 * o + 22 / σ') :=
          Finset.sum_le_sum fun x _ => h_step_hyp_29228 x
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_step_hyp_15040 : norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 F').Y X') ^ 2 = ∑ x, norm_integral_eq_of_measurable_lem ((F' x).Y (fun o => X' o x)) ^ 2 := by
    rw [show (ConvexMeasureNs1988.coreArithmeticDef_34 F').Y X' = artin_galois_lt_of_sum_lem (Finset.univ : Finset (Pl ⊕ h_step_hyp_49496)).toList
      (fun x => (F' x).Y (fun o => X' o x)) from rfl,
      convex_measure_eq_lem_5742 hX' _ (fun x => (F' x).mean _ (hUx x)) (fun x => (F' x).fix _ (hUx x)) _
        (Finset.nodup_toList _), Finset.sum_map_toList]
  have hsum : ∑ x, norm_integral_eq_of_measurable_lem ((F' x).Y (fun o => X' o x)) ^ 2 =
      ∑ π, norm_integral_eq_of_measurable_lem ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R fun v =>
              IsZmodZmodEqPred6 abelianHeightsDef_530 (fun i => (J (injDef_22 e π i)).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v)).Y
              (fun o i => X o (injDef_22 e π i))) ^ 2 +
          ∑ i, norm_integral_eq_of_measurable_lem ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2 :=
    Fintype.sum_sum_type _
  have h_step_hyp_50554 : norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 F').Y X') = √(∑ π, norm_integral_eq_of_measurable_lem ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R fun v =>
                 IsZmodZmodEqPred6 abelianHeightsDef_530 (fun i => (J (injDef_22 e π i)).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v)).Y
                 (fun o i => X o (injDef_22 e π i))) ^ 2 +
          ∑ i, norm_integral_eq_of_measurable_lem ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2) := by
    rw [← hsum, ← h_step_hyp_15040]
    exact (Real.sqrt_sq dist_nonneg).symm
  have hAB := hB
  have h_eq_hyp_6180 : norm_integral_eq_of_measurable_lem ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R fun v => IsZmodZmodEqPred6 e matrixLinearDef_602 (ν v)).Y X) ≤
      norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 F').Y X') + dist ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R fun v => ConvexMeasureNs1988.coreArithmeticDef_34 (z v)).Y X')
        ((ConvexMeasureNs1988.coreArithmeticDef_34 fun x => PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R' fun v => z v x).Y X') +
      dist ((ConvexMeasureNs1988.coreArithmeticDef_34 fun x => PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R' fun v => z v x).Y X') ((ConvexMeasureNs1988.coreArithmeticDef_34 F').Y X') := by
    rw [hA]
    show dist _ 0 ≤ dist _ 0 + _ + _
    linarith [dist_triangle ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R fun v => ConvexMeasureNs1988.coreArithmeticDef_34 (z v)).Y X')
      ((ConvexMeasureNs1988.coreArithmeticDef_34 fun x => PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R' fun v => z v x).Y X') 0,
      dist_triangle ((ConvexMeasureNs1988.coreArithmeticDef_34 fun x => PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R' fun v => z v x).Y X') ((ConvexMeasureNs1988.coreArithmeticDef_34 F').Y X') 0]
  have val_fld_2864 : 0 < sc.T := by linarith
  have hfin : 12 * sc.T * (sc.T ^ c)⁻¹ ≤ (sc.T ^ c₁)⁻¹ := convex_measure_le_lem_1686 sc.T hT hc
  have h_mem_hyp_1262 : (Fintype.card (Pl ⊕ h_step_hyp_49496) : ℝ) ≤ Fintype.card σ := by exact_mod_cast h_card_hyp_152
  have h_card_le_hyp : (0 : ℝ) ≤ Fintype.card (Pl ⊕ h_step_hyp_49496) := by positivity
  have h_sum_hyp_8 : ((2 * o + 22 / σ') * Fintype.card (Pl ⊕ h_step_hyp_49496)) + Fintype.card (Pl ⊕ h_step_hyp_49496) * (4 * o + 22 / σ') ≤
      (sc.T ^ c₁)⁻¹ + 60 * Fintype.card σ / σ' := by
    have e1 : (Fintype.card (Pl ⊕ h_step_hyp_49496) : ℝ) * sc.e ≤ sc.T * (sc.T ^ c)⁻¹ :=
      mul_le_mul (h_mem_hyp_1262.trans h_card_le_hyp_302) h_ideal_eq_hyp_18 he0.le val_fld_2864.le
    have e2 : 44 * (Fintype.card (Pl ⊕ h_step_hyp_49496) : ℝ) / σ' ≤ 60 * Fintype.card σ / σ' :=
      div_le_div_of_nonneg_right (by linarith) h_le_hyp_11494.le
    have matrix_linear_eq_lem_9940 : ((2 * o + 22 / σ') * Fintype.card (Pl ⊕ h_step_hyp_49496)) + Fintype.card (Pl ⊕ h_step_hyp_49496) * (4 * o + 22 / σ') =
        12 * (Fintype.card (Pl ⊕ h_step_hyp_49496) * sc.e) + 44 * Fintype.card (Pl ⊕ h_step_hyp_49496) / σ' := by
      rw [ho]
      field_simp
      ring
    rw [matrix_linear_eq_lem_9940]
    linarith
  calc norm_integral_eq_of_measurable_lem ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R fun v => IsZmodZmodEqPred6 e matrixLinearDef_602 (ν v)).Y X)
      ≤ norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 F').Y X') + ((2 * o + 22 / σ') * Fintype.card (Pl ⊕ h_step_hyp_49496)) +
          Fintype.card (Pl ⊕ h_step_hyp_49496) * (4 * o + 22 / σ') := by linarith [h_eq_hyp_6180, hAB, hBC]
    _ ≤ _ := by rw [h_step_hyp_50554]; linarith [h_sum_hyp_8]

end ArtinDedekindLSeries.ConvexMeasureNs1182

