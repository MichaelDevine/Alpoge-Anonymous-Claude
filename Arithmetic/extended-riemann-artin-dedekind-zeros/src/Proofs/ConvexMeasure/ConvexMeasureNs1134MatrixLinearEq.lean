module
public import Proofs.ConvexMeasure.ConvexMeasureNs1506ZmodEqPrime
public import Proofs.ConvexMeasure.ConvexMeasureNs628ConvexMeasureAbs
public import Proofs.ConvexMeasure.ConvexMeasureNs382ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureTargetNsTargetConvexMeasureLe
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1134

open AnalyticZeroFree AnalyticZeroFree.Cone PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34 ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs440
open ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureTargetNs

open Classical in
theorem matrix_linear_eq_lem_1110 {ω : ConvexMeasureNs10} {ε : ℝ} (hε : 0 ≤ ε) {R : Nat.Primes → Prop} (h : ∀ P ∈ ω.S, R P) :
    ω.ConvexMeasureNs2124 ε R := by
  unfold ConvexMeasureNs10.ConvexMeasureNs2124
  rw [Finset.filter_false_of_mem (fun P hP => not_not.2 (h P hP)), Finset.sum_empty]
  exact hε

open Classical in
theorem convex_measure_le_lem_726 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (CoreArithmeticNs2996 : ℝ), 2 ≤ CoreArithmeticNs2996 → IsConvexMeasureLePred28 e N 1 CoreArithmeticNs2996 → ∀ Θ : ℝ, (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (B' : towerBound → Box Q) (Z : towerBound → Box N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z) → ∀ v : ℤ, (v = 0 ∨ v = 1) →
      sc.ω.ConvexMeasureNs2124 (sc.T ^ c₁)⁻¹ fun P => ∀ (h_step_hyp_8564 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime],
        ∀ E : σ → towerBound → ZMod ((P : ℕ) ^ sc.n), CombinatoricsGraphNs150 sc.τ E (fun α => core_arithmetic_iff_lem_206 fun o => IsZmodZmodEqPred20 (B' o) (Z o) α) →
          ∃ ev : (w.core P).W'.M.F, ConvexMeasureNs956 ev ∧
            dist (w.A.primeDef_126 P (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred40 e v Z) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred40 e v B')))
              ((w.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_1546 Finset.univ
                (fun π => zmodDef_164 (w.sys P h_step_hyp_8564) sc.n (IsPrimeZmodLtPred4 sc.n fun _ => 1) 0 (E (e.up π)) (E (e.lo π))
                  (((v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ⊞₂ ev)) ≤
              √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + (sc.T ^ c₁)⁻¹ := by
  classical
  refine ⟨8 * c₁ + 64, ?_⟩
  intro c hc w sc g h_step_hyp_6722 hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC CoreArithmeticNs2996 matrix_eq_zero_lem_168 val_fld_2332 Θ hΘ B' Z hU v core_arithmetic_eq_lem_15176
  apply matrix_linear_eq_lem_1110 (inv_nonneg.2 (pow_nonneg (by linarith [sc.artin_galois_le_lem_1846]) _))
  intro P h_step_hyp_36616 h_step_hyp_8564 _ E hE
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have hβ : sc.T ^ c ≤ g.β := h_step_hyp_6722.2.2.2.1
  have h_mem_hyp_3552 : sc.T ^ c ≤ (g.β * sc.T) ^ c := by
    apply pow_le_pow_left₀ val_fld_2864.le
    have : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) hβ
    nlinarith
  have h_step_hyp_59844 : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine le_trans hC.card_le ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_card_le_hyp_10 : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    exact_mod_cast Fintype.card_le_of_injective (fun π => e.up π) (inj_eq_lem_320 e)
  have h_step_hyp_49020 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P h_step_hyp_36616).2
  have hloc : ∀ {Γ : Type} (f : Box Q × Box N → Γ), Loc (fun o => f (B' o, Z o)) := by
    intro Γ f
    obtain ⟨I, hI⟩ := hU.1
    exact ⟨I, fun x y hxy => congrArg f (hI hxy)⟩
  let Φ : Box Q × Box N ≃ Box Q × Box N :=
    (Equiv.prodComm _ _).trans ((Equiv.prodShear (Equiv.refl (Box N))
      (fun z => Equiv.addRight (fun α => (((z α).val : ℕ) : ZMod (Q α))))).trans (Equiv.prodComm _ _))
  have h_step_hyp_11636 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) Z) := hU.comp (convex_measure_eq_lem_4216 Φ)
  have val_fld_454 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (IsZmodEqPred40 e v fun o => IsZmodZmodEqPred20 (B' o) (Z o)) (IsZmodEqPred40 e v Z)) := by
    have h2 := h_step_hyp_11636.comp (convex_measure_eq_lem_4216 ((e.wittSubspaceDef_454 (q := Q) v).prodCongr (e.wittSubspaceDef_454 (q := N) v)))
    exact h2.comp (zmod_eq_lem_124 e (Q := Q) (N := N))
  have h_le_hyp_10358 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (IsZmodEqPred40 e v Z) (IsZmodEqPred40 e v B')) := by
    have h1 := hU.comp (convex_measure_eq_lem_4216 (Equiv.prodComm (Box Q) (Box N)))
    have h2 := h1.comp (convex_measure_eq_lem_4216 ((e.wittSubspaceDef_454 (q := N) v).prodCongr (e.wittSubspaceDef_454 (q := Q) v)))
    exact h2.comp (zmod_eq_lem_124 e (Q := N) (N := Q))
  have h_ne_zero_hyp_1696 : 0 < g.β := lt_of_lt_of_le (pow_pos val_fld_2864 c) hβ
  have h_lt_hyp_1398 : (0 : ℝ) < (g.β * sc.T) ^ c := pow_pos (mul_pos h_ne_zero_hyp_1696 val_fld_2864) c
  have h_card_le_hyp_284 : (Fintype.card Pl : ℝ) ≤ sc.T := h_card_le_hyp_10.trans h_step_hyp_59844
  have h_mem_hyp_1064 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ val_fld_5822
  have h_cont_hyp_236 : ((g.β * sc.T) ^ c)⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ (by positivity) h_mem_hyp_3552
  have hLHS : w.A.primeDef_126 P (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred40 e v Z) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred40 e v B')) =
      IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) (mvpoly_poly_eq_lem_28 (IsZmodEqPred40 e v Z) (IsZmodEqPred40 e v B')) := by
    rw [← (convex_measure_eq_zero_lem_1022 (W := w.A.toConvexMeasureNs210) h_le_hyp_10358.mvpoly_poly_val_le_lem).1, convex_measure_eq_lem_3152 (A := w.A) P h_le_hyp_10358.1]
  have h_log_hyp_132 : IsConvexMeasureLePred28 e N (|v| * CoreArithmeticNs2996) 1 := by
    intro π
    have h1 := val_fld_2332 π
    rcases core_arithmetic_eq_lem_15176 with rfl | rfl
    · simp
    · simpa using h1
  have h_le_hyp_14216 : (100 : ℝ) ≤ sc.T ^ (c₁ + 2) := le_trans hT (le_self_pow₀ val_fld_5822 (by omega))
  have h_le_hyp_7574 : ∀ α, (N α : ℝ) * (sc.T ^ (c₁ + 2)) ^ 8 ≤ Q α := by
    intro α
    have h_dvd_hyp_98 : (sc.T ^ (c₁ + 2)) ^ 8 ≤ sc.T ^ c := by
      rw [← pow_mul]; exact pow_le_pow_right₀ val_fld_5822 (by omega)
    exact le_trans (mul_le_mul_of_nonneg_left h_dvd_hyp_98 (Nat.cast_nonneg _)) (hC.prop_fld_278 α)
  have d1 := ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs628.convex_measure_prop_of_abs_lem_20 (w.A.res P) e v matrix_eq_zero_lem_168 h_le_hyp_14216 h_log_hyp_132 h_le_hyp_7574 B' Z hU
  have h_eq_hyp_1930 : ∑ π : Pl, ((((P : ℕ) ^ sc.n : ℕ) : ℝ)) / (Q (e.up π) : ℝ) ≤
      Fintype.card Pl * ((g.β * sc.T) ^ c)⁻¹ := by
    calc ∑ π : Pl, ((((P : ℕ) ^ sc.n : ℕ) : ℝ)) / (Q (e.up π) : ℝ) ≤ ∑ h_step_hyp_26946 : Pl, ((g.β * sc.T) ^ c)⁻¹ := by
          apply Finset.sum_le_sum
          intro π _
          have h_ne_zero_hyp_604 : (0 : ℝ) < Q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
          have hq := hC.prop_fld_720 (e.up π)
          have hpn : (((P : ℕ) : ℝ)) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_hyp_49020 _
          rw [div_le_iff₀ h_ne_zero_hyp_604, inv_mul_eq_div, le_div_iff₀ h_lt_hyp_1398]
          push_cast
          nlinarith
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_card_le_hyp_288 : (Fintype.card Pl : ℝ) * ((g.β * sc.T) ^ c)⁻¹ ≤ 3 * sc.T * (sc.T ^ c)⁻¹ := by
    have h0 : (0 : ℝ) ≤ ((g.β * sc.T) ^ c)⁻¹ := by positivity
    have h1 : (0 : ℝ) ≤ (sc.T ^ c)⁻¹ := by positivity
    nlinarith
  obtain ⟨h_step_hyp_49324, hfB⟩ := artin_galois_le_lem_336 hT hc (by positivity) h_card_le_hyp_288
  have h_ne_zero_hyp_604 : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have val_fld_4070 : ∀ α, (0 : ℝ) < N α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hcard : Real.log (Fintype.card ((∀ π, ZMod (Q (e.up π))) × (∀ π, ZMod (N (e.up π))))) ≤ sc.T ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
    simp only [ZMod.card]
    push_cast
    rw [Real.log_mul (Finset.prod_ne_zero_iff.2 fun π _ => (h_ne_zero_hyp_604 _).ne')
      (Finset.prod_ne_zero_iff.2 fun π _ => (val_fld_4070 _).ne'),
      Real.log_prod (fun π _ => (h_ne_zero_hyp_604 _).ne'), Real.log_prod (fun π _ => (val_fld_4070 _).ne')]
    have hb : ∀ π : Pl, Real.log (Q (e.up π)) + Real.log (N (e.up π)) ≤ 2 * (sc.T / 100) := by
      intro π
      have h_ne_zero_hyp_118 : (N (e.up π) : ℝ) ≤ Q (e.up π) := by
        have := hC.prop_fld_278 (e.up π)
        nlinarith [val_fld_4070 (e.up π)]
      have := Real.log_le_log (val_fld_4070 _) h_ne_zero_hyp_118
      have := hC.log_fld_2 (e.up π)
      linarith
    have hs := Finset.sum_le_sum fun (π : Pl) (_ : π ∈ Finset.univ) => hb π
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    nlinarith
  obtain ⟨k, ComplexAnalyticNs166, h_supp_mem_hyp_58, d2⟩ := ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs382.zmod_exists_of_log_card_lem (w.A.res P) ((P : ℕ) ^ sc.n)
    (IsZmodEqPred40 e v fun o => IsZmodZmodEqPred20 (B' o) (Z o)) (IsZmodEqPred40 e v Z) val_fld_454 h_eq_hyp_1930 h_step_hyp_49324 hcard
  have h_step_hyp_30378 : IsConvexMeasureLePred28 e Q (|v| * (g.β * sc.T) ^ c) 1 := by
    intro π
    have h1 := hC.val_fld_5682 π
    have hH := hC.convex_measure_eq_zero_lem_708
    have hx : (0 : ℝ) ≤ (g.β * sc.T) ^ c * Q (e.lo π) := mul_nonneg h_lt_hyp_1398.le (h_ne_zero_hyp_604 _).le
    rcases core_arithmetic_eq_lem_15176 with rfl | rfl
    · simp
    · simp only [abs_one, Int.cast_one, one_mul, mul_one] at h1 ⊢
      nlinarith
  have val_fld_3706 : MatrixLinearNs1134 (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) := h_step_hyp_11636.computable_eq_lem_10
  have hpr := card_zmod_ne_of_abs_lem e (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) val_fld_3706 v h_lt_hyp_1398 h_step_hyp_30378 E hE
  have h_step_hyp_34098 : (Fintype.card Pl : ℝ) * (1 / (g.β * sc.T) ^ c + 2 * sc.τ) ≤ 3 * sc.T * (sc.T ^ c)⁻¹ := by
    have he := h_step_hyp_6722.1.1
    have he0 := sc.polynomial_rings_lt_lem_40
    have h_ideal_eq_hyp_18 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one val_fld_2864]
      have := sc.tot_deg_le_lem_36
      have : 1 / sc.T ≤ 1 := by rw [div_le_one val_fld_2864]; linarith
      linarith
    have h_le_hyp_10768 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one (by positivity) h_ideal_eq_hyp_18 (by norm_num)
    have hτ1 : sc.e / sc.T ≤ sc.e := div_le_self he0.le val_fld_5822
    have hτ := sc.prop_fld_2020
    have hinv : 1 / (g.β * sc.T) ^ c ≤ (sc.T ^ c)⁻¹ := by rw [one_div]; exact h_cont_hyp_236
    have hsum : 1 / (g.β * sc.T) ^ c + 2 * sc.τ ≤ 3 * (sc.T ^ c)⁻¹ := by linarith
    have hpos : 0 ≤ 1 / (g.β * sc.T) ^ c + 2 * sc.τ := by
      have := sc.core_arithmetic_lt_lem_244
      positivity
    calc (Fintype.card Pl : ℝ) * (1 / (g.β * sc.T) ^ c + 2 * sc.τ) ≤ sc.T * (3 * (sc.T ^ c)⁻¹) :=
          mul_le_mul h_card_le_hyp_284 hsum hpos val_fld_2864.le
      _ = 3 * sc.T * (sc.T ^ c)⁻¹ := by ring
  obtain ⟨h_step_hyp_53690, hfC⟩ := artin_galois_le_lem_336 hT hc (by have := sc.core_arithmetic_lt_lem_244; positivity) h_step_hyp_34098
  have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast (Fact.out : (P : ℕ).Prime).pos
  have h_mem_hyp_2698 : Real.log (Fintype.card (Pl → ZMod ((P : ℕ) ^ sc.n))) ≤ sc.T ^ 2 := by
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    have diff_on_diff_exists_lem_8 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log hP0 h_step_hyp_49020
    have hnl := sc.log_le_fld_60
    have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    have h_le_hyp_10786 : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T := le_trans (mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 core_arithmetic_le_lem_1142) hnl
    have h_le_hyp_7330 : 0 ≤ Real.log ((P : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Fact.out : (P : ℕ).Prime).one_lt.le)
    have h_le_hyp_13368 : 0 ≤ (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) := mul_nonneg core_arithmetic_le_lem_1142 h_le_hyp_7330
    calc (Fintype.card Pl : ℝ) * ((sc.n : ℝ) * Real.log ((P : ℕ) : ℝ)) ≤ sc.T * sc.T :=
          mul_le_mul h_card_le_hyp_284 h_le_hyp_10786 h_le_hyp_13368 val_fld_2864.le
      _ = sc.T ^ 2 := by ring
  have h_step_hyp_50292 : Loc (fun o π => (((IsZmodEqPred40 e v (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) o π).val : ℕ) :
      ZMod ((P : ℕ) ^ sc.n))) :=
    hloc (fun p π => (((e.wittSubspaceDef_454 v (IsZmodZmodEqPred20 p.1 p.2) (e.up π)).val : ℕ) : ZMod ((P : ℕ) ^ sc.n)))
  have h_step_hyp_49566 : Loc (fun o π => E (e.up π) o + (v : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo π) o) :=
    hE.1.1.comp (fun PolynomialRingsNs1928 π => PolynomialRingsNs1928 (e.up π) + (v : ZMod ((P : ℕ) ^ sc.n)) * PolynomialRingsNs1928 (e.lo π))
  have d3 := AnalyticZeroFree.convex_measure_le_of_log_card_lem_4 (w.A.res P) h_step_hyp_50292 h_step_hyp_49566 hpr h_step_hyp_53690 h_mem_hyp_2698
  have artin_galois_eq_lem_4258 : ((((v : ZMod (P : ℕ))).val : ℕ) : ZMod ((P : ℕ) ^ sc.n)) = (v : ZMod ((P : ℕ) ^ sc.n)) := by
    haveI : Fact (1 < (P : ℕ)) := ⟨(Fact.out : (P : ℕ).Prime).one_lt⟩
    rcases core_arithmetic_eq_lem_15176 with rfl | rfl
    · simp
    · simp [ZMod.val_one]
  refine ⟨IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' ComplexAnalyticNs166, ConvexMeasureConeNs2.convex_measure_eq_lem_7594 (convex_measure_eq_lem_6708 h_supp_mem_hyp_58) h_supp_mem_hyp_58, ?_⟩
  rw [hLHS, zmod_eq_of_prime_lem_90 w P h_step_hyp_8564 sc.n e E hE.1 (v : ZMod (P : ℕ)) ComplexAnalyticNs166 h_supp_mem_hyp_58, artin_galois_eq_lem_4258]
  refine le_trans (dist_triangle _ (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P)
    (mvpoly_poly_eq_lem_28 (IsZmodEqPred40 e v fun o => IsZmodZmodEqPred20 (B' o) (Z o)) (IsZmodEqPred40 e v Z))) _) ?_
  refine le_trans (add_le_add d1 (le_trans (dist_triangle _ _ _) (add_le_add d2
    (convex_measure_le_lem_72 (w.A.res P) _ _ _ d3)))) ?_
  have hA : √(Fintype.card σ : ℝ) * (4 * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996)) ≤
      √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) := by
    refine polynomial_rings_le_lem_278 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ?_
    rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α⟩⟩
    · left; simp [Fintype.card_eq_zero]
    · right
      exact convex_measure_le_of_log_lem_2 hT (by omega) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (N α)))
        (hC.prop_fld_278 α) (hΘ α)
  have h_step_hyp_26376 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ val_fld_5822 (by norm_num)
  have hsq : √(Fintype.card σ : ℝ) ≤ sc.T :=
    (Real.sqrt_le_sqrt (h_step_hyp_59844.trans h_step_hyp_26376)).trans_eq (Real.sqrt_sq val_fld_2864.le)
  exact exp_le_lem_592 hT (Real.sqrt_nonneg _) hsq hA hfB hfC

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1134
