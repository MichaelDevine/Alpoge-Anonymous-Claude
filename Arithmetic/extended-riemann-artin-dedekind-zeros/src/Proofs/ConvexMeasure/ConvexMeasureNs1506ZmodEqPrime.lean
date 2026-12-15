module

public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart3
public import Proofs.ConvexMeasure.ConvexMeasureNs440Zmod364
public import Proofs.ConvexMeasure.AnalyticZeroFreeFamilyArtinGalois72
public import Proofs.ConvexMeasure.ConeSubmoduleLe94
public import Proofs.MatrixLinear.CoreArithmeticNs962ZmodEq400Part2
public import Proofs.ConvexMeasure.ConvexMeasureNs984ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1924ConvexMeasureMatrix
public import Proofs.ConvexMeasure.ConvexMeasureNs1890ConvexMeasureLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1506

open AnalyticZeroFree AnalyticZeroFree.Cone PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34 ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs440

private theorem zmod_eq_of_prime_lem_64 {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}
    (S : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D) {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c)
    (h : ∀ m, ∀ μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p, a (m + 1) μ ≤ c m μ) {E₁ E₂ : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (v : ℤ) :
    zmodDef_164 S n a c E₁ E₂ (((v : ZMod p)) : OnePoint (ZMod p)) =
      primeZmodDef_20 S n a (fun ω => E₁ ω + (v : ZMod (p ^ n)) * E₂ ω) ⊞₂ primeZmodDef_20 S n c E₂ := by
  rw [zmod_eq_lem_1078 S ha hc h hE (v' := (((v : ZMod p).val : ℕ) : ℤ)) (by simp)]
  simp only [Int.cast_natCast]
  rfl

open Classical in
theorem convex_measure_le_lem_4044 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ s : ℤ, (|s| : ℝ) ≤ H →
    ∀ (B' : towerBound → Box Q) (Z : towerBound → Box N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z) →
      sc.ω.ConvexMeasureNs2124 (sc.T ^ c₁)⁻¹ fun P => ∀ (h_step_hyp_8564 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime],
        ∀ E : σ → towerBound → ZMod ((P : ℕ) ^ sc.n), CombinatoricsGraphNs150 sc.τ E (fun α => core_arithmetic_iff_lem_206 fun o => IsZmodZmodEqPred20 (B' o) (Z o) α) →
          (∀ v : Fin k, ∃ norm_sum_le_lem_4 : (w.core P).W'.M.F, ConvexMeasureNs956 norm_sum_le_lem_4 ∧
            dist (w.A.primeDef_126 P ((zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v) N).Y (mvpoly_poly_eq_lem_28 B' Z)))
              ((w.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_1546 Finset.univ (Sum.elim
                (fun π => zmodDef_164 (w.sys P h_step_hyp_8564) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
                  ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
                (fun i => primeZmodDef_20 (w.sys P h_step_hyp_8564) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ norm_sum_le_lem_4)) ≤
              (sc.T ^ c₁)⁻¹) ∧
          (∃ matrixLinearDef_166 : (w.core P).W'.M.F, ConvexMeasureNs956 matrixLinearDef_166 ∧
            dist (w.A.primeDef_126 P (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e Z) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e B')))
              ((w.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_1546 Finset.univ (Sum.elim
                (fun π => primeZmodDef_20 (w.sys P h_step_hyp_8564) sc.n (IsPrimeZmodLtPred4 sc.n fun _ => 1) (E (e.lo π)))
                (fun i => primeZmodDef_20 (w.sys P h_step_hyp_8564) sc.n (IsPrimeZmodLtPred4 sc.n fun _ => 1) (E (e (Sum.inr i))))) ⊞₂ matrixLinearDef_166)) ≤
              (sc.T ^ c₁)⁻¹) ∧
          (dist (w.A.primeDef_126 P ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o))))
              ((w.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_1546 Finset.univ (Sum.elim
                (fun π => zmodDef_164 (w.sys P h_step_hyp_8564) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
                  (((s : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
                (fun i => primeZmodDef_20 (w.sys P h_step_hyp_8564) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))))) ≤
              (sc.T ^ c₁)⁻¹) := by
  obtain ⟨coreArithmeticDef_2748, hA⟩ := ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs984.convex_measure_le_lem_1452 (c₁ + 2)
  obtain ⟨mvpoly_poly_eq_lem_1628, hP⟩ := ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1924.convex_measure_le_lem_2864 (c₁ + 2)
  obtain ⟨artinGaloisDef_324, hI⟩ := ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1890.convex_measure_le_lem_80 (c₁ + 2)
  refine ⟨max coreArithmeticDef_2748 (max mvpoly_poly_eq_lem_1628 artinGaloisDef_324), ?_⟩
  intro c hc w sc g hR hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H hCS J k ν hk hν s hs B' Z hU
  have h_step_hyp_61688 : coreArithmeticDef_2748 ≤ c := le_trans (le_max_left _ _) hc
  have h_step_hyp_54798 : mvpoly_poly_eq_lem_1628 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have h_mem_hyp_3966 : artinGaloisDef_324 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_step_hyp_6948 : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (B' o) (Z o) :=
    PolynomialRingsNs52.convex_measure_eq_lem_5558 (convex_measure_eq_lem_6780 (Q := Q) (N := N)) _ hU
  have h_log_hyp_276 : Loc B' := hU.1.comp Prod.fst
  have h1 := fun v (_ : v ∈ (Finset.univ : Finset (Fin k))) =>
    hP c h_step_hyp_54798 w sc g hR hG e st m l L q₀ N Q H hCS J (ν v) (hν v) B' Z hU
  have h2 := hI c h_mem_hyp_3966 w sc g hR hG e st m l L q₀ N Q H hCS B' Z hU
  have h3 := (hA c h_step_hyp_61688 w sc g hR hG e st m l L q₀ N Q H hCS J s hs _ h_step_hyp_6948).2
  have core_arithmetic_eq_lem_7230 := ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω
    (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (ConvexMeasureNs10.matrix_linear_mem_lem_1724 (ω := sc.ω) Finset.univ (fun _ => (sc.T ^ (c₁ + 2))⁻¹) _ h1) h2) h3
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : (sc.T ^ (c₁ + 2))⁻¹ ≤ (sc.T ^ c₁)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
  have h_mem_hyp_2636 : (k : ℝ) ≤ sc.T := by
    refine hk.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have core_arithmetic_eq_lem_1694 : ((k : ℝ) + 2) * (sc.T ^ 2)⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith
  have hy : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ := by positivity
  have hsplit : (sc.T ^ (c₁ + 2))⁻¹ = (sc.T ^ c₁)⁻¹ * (sc.T ^ 2)⁻¹ := by rw [pow_add, mul_inv]
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω core_arithmetic_eq_lem_7230 ?_ ?_
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsplit]
    have := mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_1694 hy
    nlinarith
  rintro P - ⟨⟨core_arithmetic_eq_lem_15176, hi⟩, hh⟩ h_step_hyp_8564 _ E hE
  have := (w.core P).dense
  have val_fld_5684 : ∀ (π : Pl) (t : ℤ),
      zmodDef_164 (w.sys P h_step_hyp_8564) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
        (((t : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) =
      primeZmodDef_20 (w.sys P h_step_hyp_8564) sc.n (st (e.up π)) (fun ω => E (e.up π) ω + ((t : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
          E (e.lo π) ω) ⊞₂ primeZmodDef_20 (w.sys P h_step_hyp_8564) sc.n (st (e.lo π)) (E (e.lo π)) := by
    intro π t
    have coeff_ne_zero_of_val_lem : e.up π ≠ e.lo π := fun h => by
      have := e.injective h
      simp at this
    have hst : ∀ α, ConvexMeasureNs1910 sc.n (st α) := fun α =>
      ⟨(hCS.convex_measure_eq_lem_2594 α).1, (hCS.convex_measure_eq_lem_2594 α).2.1, (hCS.convex_measure_eq_lem_2594 α).2.2.1,
        fun j hj => (hCS.convex_measure_eq_lem_2594 α).2.2.2 j (le_trans hCS.depth hj)⟩
    exact zmod_eq_of_prime_lem_64 (w.sys P h_step_hyp_8564) (hst _) (hst _) (fun j μ _ => (hCS.CombinatoricsGraphNs350 π j μ).2.1)
      (PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962.prime_integral_eq_lem (E := E) hE.1 coeff_ne_zero_of_val_lem) t
  refine ⟨fun v => ?_, ?_, ?_⟩
  · refine ⟨IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' B', ConvexMeasureConeNs2.convex_measure_eq_lem_7594 (convex_measure_eq_lem_6708 h_log_hyp_276) h_log_hyp_276, ?_⟩
    simp only [val_fld_5684]
    exact (core_arithmetic_eq_lem_15176 v (Finset.mem_univ v) h_step_hyp_8564 E hE).trans polynomial_rings_eq_of_mvpoly_poly_lem_560
  · obtain ⟨matrixLinearDef_166, coreArithmeticDef_1336, hd⟩ := hi h_step_hyp_8564 E hE
    exact ⟨matrixLinearDef_166, coreArithmeticDef_1336, hd.trans polynomial_rings_eq_of_mvpoly_poly_lem_560⟩
  · simp only [val_fld_5684]
    exact (hh h_step_hyp_8564 E hE).trans polynomial_rings_eq_of_mvpoly_poly_lem_560

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1506
