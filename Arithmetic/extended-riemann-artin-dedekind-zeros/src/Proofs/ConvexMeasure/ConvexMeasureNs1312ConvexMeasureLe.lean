module
public import Proofs.ConvexMeasure.ConvexMeasureNs1312AbelianHeights530
public import Proofs.ConvexMeasure.ConvexMeasureNs1060CoreArithmeticNs230
public import Proofs.ConvexMeasure.ConvexMeasureNs1060LawsSumLe600
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesPointsInj72
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs128CardEq632
public import Proofs.ConvexMeasure.PolynomialRingsNs50ExpExistsPrimePart2
public import Proofs.CoreArithmetic.AnalyticZeroFreeMono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1312

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.ConvexMeasureNs1060

theorem convex_measure_le_lem_178 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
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
    ∀ (B' : towerBound → Box Q) (Z : towerBound → Box N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z) →
      tensorLiouvilleDef_126 ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R fun v => IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v)).Y
               (fun o => IsZmodZmodEqPred20 (B' o) (Z o))) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤
        ∑ π, tensorLiouvilleDef_126 ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R fun v =>
              IsZmodZmodEqPred6 abelianHeightsDef_530 (fun i => (J (injDef_22 e π i)).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v)).Y
              (fun o => IsZmodZmodEqPred20 (fun i => B' o (injDef_22 e π i)) (fun i => Z o (injDef_22 e π i))))
            (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o i => B' o (injDef_22 e π i)) +
          (sc.T ^ c₁)⁻¹ + 60 * Fintype.card σ * √(∑ α, Real.log (Q α)) / σ' := by
  classical
  obtain ⟨cf, hcf⟩ := ArtinDedekindLSeries.PolynomialRingsNs50.exp_exists_of_prime_lem_8 hS (c₁ + 2)
  refine ⟨max cf (c₁ + 10), ?_⟩
  intro c hc w sc g h_step_hyp_6722 hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi h_exp_hyp_76 J k ν hν prop_fld_1940 h_mem_hyp_2636
    h_step_hyp_12624 σ' hσ' h_step_hyp_35748 h_le_hyp_4526 hΛ R hR1 h_le_hyp_668 s matrix_linear_exists_lem_288 hs B' Z h_step_hyp_11636
  have h_le_hyp_5200 : cf ≤ c := le_trans (le_max_left _ _) hc
  have h_le_hyp_8410 : c₁ + 10 ≤ c := le_trans (le_max_right _ _) hc
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  set J' : ∀ α, ConvexMeasureNs1988 w (ZMod (Q α)) := fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988 with hJ'
  set X : towerBound → Box Q := fun o => IsZmodZmodEqPred20 (B' o) (Z o) with h_step_hyp_53260
  have hX : MatrixLinearNs1134 X := PolynomialRingsNs52.convex_measure_eq_lem_5558 convex_measure_eq_lem_6780 (mvpoly_poly_eq_lem_28 B' Z) h_step_hyp_11636
  set CombinatoricsGraphNs270 := fun o => split e Q (X o) with h_step_hyp_24990
  have hXs : MatrixLinearNs1134 CombinatoricsGraphNs270 := convex_measure_eq_lem_2132 e Q hX
  obtain ⟨h_step_hyp_21228, h_step_hyp_36328⟩ := (convex_measure_iff_lem_316 (E := fun x o => CombinatoricsGraphNs270 o x)).mp hXs

  set t : ℝ≥0 := σ' with h_step_hyp_45322
  have ht : 0 < t := lt_of_lt_of_le one_pos hσ'
  have core_arithmetic_eq_lem_1284 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast hσ'
  have h_card_le_hyp_88 : Fintype.card σ = 2 * Fintype.card Pl + Fintype.card h_step_hyp_49496 := by
    rw [← Fintype.card_congr e, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  have hn : Fintype.card (Pl ⊕ h_step_hyp_49496) = Fintype.card Pl + Fintype.card h_step_hyp_49496 := Fintype.card_sum
  have h_step_hyp_29554 : (Fintype.card σ : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) := hC.card_le
  have h_le_hyp_13692 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_norm_le_hyp_6 : (Fintype.card (Pl ⊕ h_step_hyp_49496) : ℝ) ≤ Fintype.card σ := by
    rw [hn, h_card_le_hyp_88]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card Pl) : (0 : ℝ) ≤ _)]
  have h_le_hyp_8126 : (Fintype.card (Pl ⊕ h_step_hyp_49496) : ℝ) ≤ sc.T := le_trans h_norm_le_hyp_6 (le_trans h_step_hyp_29554 h_le_hyp_13692)
  set R' := R / Fintype.card (Pl ⊕ h_step_hyp_49496) with h_step_hyp_42748
  have h_eq_hyp_1778 : Fintype.card (Pl ⊕ h_step_hyp_49496) * R' ≤ R := Nat.mul_div_le R _
  have h_le_hyp_8868 : R' ≤ R := Nat.div_le_self R _
  have core_arithmetic_prop_lem_2620 : ∀ v x, PolynomialRingsNs52.WittSubspaceNs982 (core_arithmetic_eq_lem_304 e J' (ν v) x) (R' / t) (2 * sc.e) := by
    intro v x
    have hn1 : 1 ≤ Fintype.card (Pl ⊕ h_step_hyp_49496) := Fintype.card_pos_iff.mpr ⟨x⟩
    exact convex_measure_eq_lem_316 e J (ν v) x ht (convex_measure_le_lem_694 hT sc.polynomial_rings_le_lem_1844 core_arithmetic_eq_lem_1284 hn1 h_le_hyp_8126 hR1)
  have core_arithmetic_exists_lem_758 : 0 < k := by omega
  have hpi := PolynomialRingsNs52.card_eq_of_inj_lem hν matrix_linear_exists_lem_288 core_arithmetic_exists_lem_758 ht h_eq_hyp_1778 (fun v => core_arithmetic_eq_lem_304 e J' (ν v)) core_arithmetic_prop_lem_2620 CombinatoricsGraphNs270 hXs
  set cc : Pl ⊕ h_step_hyp_49496 → w.A.M.F := fun x =>
    (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) t R' fun v => core_arithmetic_eq_lem_304 e J' (ν v) x).Y fun o => CombinatoricsGraphNs270 o x with hcc
  set mvpoly_poly_det_exists_lem_2 : Pl ⊕ h_step_hyp_49496 → w.A.M.F := Sum.elim
      (fun π => (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) t R fun v => core_arithmetic_eq_lem_304 e J' (ν v) (Sum.inl π)).Y fun o => CombinatoricsGraphNs270 o (Sum.inl π))
      (fun i => (J' (e (Sum.inr i))).Y fun o => CombinatoricsGraphNs270 o (Sum.inr i)) with h_diff_on_diff_hyp_6
  have hcd : ∀ x, dist (cc x) (mvpoly_poly_det_exists_lem_2 x) ≤
      Sum.elim (fun _ => 4 * (2 * sc.e) + 4 / (t : ℝ)) (fun _ => 2 * (2 * sc.e) + 22 / (t : ℝ)) x := by
    rintro (π | i)
    · exact PolynomialRingsNs52.convex_measure_prop_of_inj_lem_2 hν matrix_linear_exists_lem_288 core_arithmetic_exists_lem_758 ht h_le_hyp_8868 (fun v => core_arithmetic_eq_lem_304 e J' (ν v) (Sum.inl π))
        (fun v => core_arithmetic_prop_lem_2620 v _) _ (h_step_hyp_21228 (Sum.inl π))
    · exact PolynomialRingsNs52.convex_measure_eq_of_inj_lem_52 hν matrix_linear_exists_lem_288 core_arithmetic_exists_lem_758 ht (J' (e (Sum.inr i))) (core_arithmetic_prop_lem_2620 ⟨0, core_arithmetic_exists_lem_758⟩ (Sum.inr i)) _
        (h_step_hyp_21228 (Sum.inr i))
  have h_step_hyp_2236 : ∀ x, ConvexMeasureConeNs2 (fun o => CombinatoricsGraphNs270 o x) (cc x) ∧ (cc x).integrable_integral_eq_of_tendsto_lem = 0 := fun x =>
    ⟨(PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) t R' fun v => core_arithmetic_eq_lem_304 e J' (ν v) x).fix _ (h_step_hyp_21228 x),
      (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) t R' fun v => core_arithmetic_eq_lem_304 e J' (ν v) x).mean _ (h_step_hyp_21228 x)⟩
  have h_step_hyp_23668 : ∀ x, ConvexMeasureConeNs2 (fun o => CombinatoricsGraphNs270 o x) (mvpoly_poly_det_exists_lem_2 x) ∧ (mvpoly_poly_det_exists_lem_2 x).integrable_integral_eq_of_tendsto_lem = 0 := by
    rintro (π | i)
    · exact ⟨(PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) t R fun v => core_arithmetic_eq_lem_304 e J' (ν v) (Sum.inl π)).fix _ (h_step_hyp_21228 _),
        (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) t R fun v => core_arithmetic_eq_lem_304 e J' (ν v) (Sum.inl π)).mean _ (h_step_hyp_21228 _)⟩
    · exact ⟨(J' (e (Sum.inr i))).fix _ (h_step_hyp_21228 (Sum.inr i)), (J' (e (Sum.inr i))).mean _ (h_step_hyp_21228 (Sum.inr i))⟩
  have prod_prop_lem := sum_le_lem_600 h_step_hyp_36328 h_step_hyp_2236 h_step_hyp_23668
  have h_step_hyp_28838 := sum_eq_lem_100 e B' Z h_step_hyp_11636 mvpoly_poly_det_exists_lem_2 h_step_hyp_23668
  have hβ : (1 : ℝ) ≤ g.β * sc.T := by
    have h1 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ val_fld_5822
    have h2 : sc.T ^ c ≤ g.β := h_step_hyp_6722.2.2.2.1
    nlinarith
  have h_le_hyp_4472 : (g.β * sc.T) ^ cf ≤ sc.G := le_trans (pow_le_pow_right₀ hβ h_le_hyp_5200) hG
  have h_step_hyp_54020 : ∀ i : h_step_hyp_49496, tensorLiouvilleDef_126 (mvpoly_poly_det_exists_lem_2 (Sum.inr i)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => split e Q (B' o) (Sum.inr i)) ≤
      (sc.T ^ (c₁ + 2))⁻¹ := by
    intro i
    have h_step_hyp_18170 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => B' o (e (Sum.inr i))) (fun o => Z o (e (Sum.inr i)))) := by
      let f : Box Q × Box N →+ ZMod (Q (e (Sum.inr i))) × ZMod (N (e (Sum.inr i))) :=
        (Pi.evalAddMonoidHom (fun β => ZMod (Q β)) (e (Sum.inr i))).prodMap
          (Pi.evalAddMonoidHom (fun β => ZMod (N β)) (e (Sum.inr i)))
      have hf : CoreArithmeticNs118 f := convex_measure_prop_of_surj_lem_8 f (by
        rintro ⟨y₁, y₂⟩
        exact ⟨(Function.update 0 (e (Sum.inr i)) y₁, Function.update 0 (e (Sum.inr i)) y₂), by simp [f]⟩)
      exact PolynomialRingsNs52.convex_measure_eq_lem_5558 hf _ h_step_hyp_11636
    have hN' : (q₀ : ℝ) ^ m * sc.T ^ cf ≤ N (e (Sum.inr i)) :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 h_le_hyp_5200) (by positivity)) (hC.convex_measure_le_lem_1188 _)
    have hQ' : (N (e (Sum.inr i)) : ℝ) * sc.T ^ 10 ≤ Q (e (Sum.inr i)) :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by omega)) (by positivity)) (hC.prop_fld_278 _)
    have diff_on_diff_exists_lem_8 : Real.log (Q (e (Sum.inr i))) ≤ sc.T / 2 := by linarith [hC.log_fld_2 (e (Sum.inr i))]
    have key := hcf w sc g (AnalyticZeroFree.ConvexMeasureNs326.mono h_le_hyp_5200 h_step_hyp_6722) h_le_hyp_4472 q₀ hC.prime hC.artin_galois_le_lem_2970 l L hC.contNormDef hC.log_exp_le_lem_162
      (st (e (Sum.inr i))) m hC.depth (hC.convex_measure_eq_lem_2594 _) (hC.le_one _) (hC.tiles _) (hC.supp _) (N (e (Sum.inr i))) hN'
      (Q (e (Sum.inr i))) hQ' diff_on_diff_exists_lem_8 (J (e (Sum.inr i))) _ _ h_step_hyp_18170
    have h_coeff_eq_hyp_48 : mvpolyPolyDef_12 (fun o => B' o (e (Sum.inr i))) (core_arithmetic_iff_lem_206 fun o => Z o (e (Sum.inr i))) = fun o => CombinatoricsGraphNs270 o (Sum.inr i) := by
      funext o
      simp [mvpolyPolyDef_12, core_arithmetic_iff_lem_206, CombinatoricsGraphNs270, X, split, IsZmodZmodEqPred20]
    rw [h_coeff_eq_hyp_48] at key
    exact key

  have hB' : MatrixLinearNs1134 B' := (convex_measure_iff_lem_102.mp h_step_hyp_11636).1
  have h_ne_zero_hyp_980 := log_sum_eq_lem_14 (w := w) B' hB'
  have hLHS := convex_measure_eq_of_inj_zmod_lem_6 e hν (s, 1) t R J' X hX
  have hdist : dist ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) t R fun v => ConvexMeasureNs1988.coreArithmeticDef_34 (core_arithmetic_eq_lem_304 e J' (ν v))).Y CombinatoricsGraphNs270) (core_arithmetic_prop_lem_1546 Finset.univ mvpoly_poly_det_exists_lem_2) ≤
      (2 * (2 * sc.e) + 22 / (t : ℝ)) * Fintype.card (Pl ⊕ h_step_hyp_49496) + ∑ x, dist (cc x) (mvpoly_poly_det_exists_lem_2 x) :=
    le_trans (dist_triangle _ (core_arithmetic_prop_lem_1546 Finset.univ cc) _) (add_le_add hpi prod_prop_lem)
  have hsum : ∑ x, dist (cc x) (mvpoly_poly_det_exists_lem_2 x) ≤ Fintype.card Pl * (4 * (2 * sc.e) + 4 / (t : ℝ)) +
      Fintype.card h_step_hyp_49496 * (2 * (2 * sc.e) + 22 / (t : ℝ)) := by
    calc ∑ x, dist (cc x) (mvpoly_poly_det_exists_lem_2 x) ≤ ∑ x, Sum.elim (fun _ : Pl => 4 * (2 * sc.e) + 4 / (t : ℝ))
          (fun _ : h_step_hyp_49496 => 2 * (2 * sc.e) + 22 / (t : ℝ)) x := Finset.sum_le_sum fun x _ => hcd x
      _ = _ := by
        rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_sum_hyp_286 : ∑ i : h_step_hyp_49496, tensorLiouvilleDef_126 (mvpoly_poly_det_exists_lem_2 (Sum.inr i)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => split e Q (B' o) (Sum.inr i)) ≤
      Fintype.card h_step_hyp_49496 * (sc.T ^ (c₁ + 2))⁻¹ := by
    calc _ ≤ ∑ _i : h_step_hyp_49496, (sc.T ^ (c₁ + 2))⁻¹ := Finset.sum_le_sum fun i _ => h_step_hyp_54020 i
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hip := abs_le_lem_896 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')
    ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) t R fun v => ConvexMeasureNs1988.coreArithmeticDef_34 (core_arithmetic_eq_lem_304 e J' (ν v))).Y CombinatoricsGraphNs270) (core_arithmetic_prop_lem_1546 Finset.univ mvpoly_poly_det_exists_lem_2)
  rw [h_ne_zero_hyp_980] at hip
  have hS0 : 0 ≤ ∑ α, Real.log (Q α) := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q α)))
  have h_step_hyp_40362 : √(∑ α, Real.log (Q α)) ^ 2 ≤ (Fintype.card σ : ℕ) * sc.T := by
    rw [Real.sq_sqrt hS0]
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.log_fld_2 α
      _ = Fintype.card σ * (sc.T / 100) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by nlinarith [(Nat.cast_nonneg (Fintype.card σ) : (0 : ℝ) ≤ _)]
  have h_le_hyp_14604 : 2 * sc.e ≤ 2 * (sc.T ^ c)⁻¹ := by linarith [h_step_hyp_6722.1.1]
  have he0 : 0 ≤ 2 * sc.e := by linarith [sc.polynomial_rings_lt_lem_40]
  have h_sum_hyp_8 := core_arithmetic_le_lem_4212 (p := Fintype.card Pl) (i := Fintype.card h_step_hyp_49496) hT core_arithmetic_eq_lem_1284 he0 h_le_hyp_14604 h_le_hyp_8410 h_card_le_hyp_88 h_step_hyp_29554
    (Real.sqrt_nonneg _) h_step_hyp_40362
  have h_log_sqrt_eq_hyp := Real.sqrt_nonneg (∑ α, Real.log (Q α))
  have h_card_eq_hyp_68 : (Fintype.card (Pl ⊕ h_step_hyp_49496) : ℝ) = Fintype.card Pl + Fintype.card h_step_hyp_49496 := by
    rw [hn]; push_cast; ring
  rw [h_card_eq_hyp_68] at hdist
  have h_step_hyp_39236 : tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ mvpoly_poly_det_exists_lem_2) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') =
      ∑ π, tensorLiouvilleDef_126 ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) t R fun v =>
                   IsZmodZmodEqPred6 abelianHeightsDef_530 (fun i => (J (injDef_22 e π i)).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v)).Y
                   (fun o => IsZmodZmodEqPred20 (fun i => B' o (injDef_22 e π i)) (fun i => Z o (injDef_22 e π i))))
            (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o i => B' o (injDef_22 e π i)) +
        ∑ i : h_step_hyp_49496, tensorLiouvilleDef_126 (mvpoly_poly_det_exists_lem_2 (Sum.inr i)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => split e Q (B' o) (Sum.inr i)) := by
    rw [h_step_hyp_28838, Fintype.sum_sum_type]
    rfl
  rw [hLHS, convex_measure_eq_lem_500]
  rw [convex_measure_eq_lem_500] at h_step_hyp_39236
  have h_step_hyp_12426 : 0 ≤ dist ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) t R fun v => ConvexMeasureNs1988.coreArithmeticDef_34 (core_arithmetic_eq_lem_304 e J' (ν v))).Y CombinatoricsGraphNs270) (core_arithmetic_prop_lem_1546 Finset.univ mvpoly_poly_det_exists_lem_2) :=
    dist_nonneg
  have hmul : √(∑ α, Real.log (Q α)) * dist ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) t R fun v => ConvexMeasureNs1988.coreArithmeticDef_34 (core_arithmetic_eq_lem_304 e J' (ν v))).Y CombinatoricsGraphNs270)
      (core_arithmetic_prop_lem_1546 Finset.univ mvpoly_poly_det_exists_lem_2) ≤ √(∑ α, Real.log (Q α)) * ((2 * (2 * sc.e) + 22 / (t : ℝ)) *
        (Fintype.card Pl + Fintype.card h_step_hyp_49496) + (Fintype.card Pl * (4 * (2 * sc.e) + 4 / (t : ℝ)) +
          Fintype.card h_step_hyp_49496 * (2 * (2 * sc.e) + 22 / (t : ℝ)))) :=
    mul_le_mul_of_nonneg_left (by linarith) h_log_sqrt_eq_hyp
  have hab := le_abs_self (tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')
    ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) t R fun v => ConvexMeasureNs1988.coreArithmeticDef_34 (core_arithmetic_eq_lem_304 e J' (ν v))).Y CombinatoricsGraphNs270) -
      tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') (core_arithmetic_prop_lem_1546 Finset.univ mvpoly_poly_det_exists_lem_2))
  linarith

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1312
