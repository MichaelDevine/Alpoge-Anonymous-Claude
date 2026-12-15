module

public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodLogZmod
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureNs1776
public import Proofs.ConvexMeasure.ConvexMeasureNs610ConvexMeasureCard
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart16
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1720

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

theorem convex_measure_eq_of_zmod_lem_28 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Pl h_step_hyp_49496 σ : Type} [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
    {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] (J : ∀ α, ConvexMeasureNs1988 w (ZMod (Q α))) (u : ℤ)
    (B' : towerBound → Box Q) (Z : towerBound → Box N) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z)) :
    (matrixLinearDef_1364 e J u N).Y Z = absDef_484 Z (core_arithmetic_prop_lem_1546 Finset.univ (fun α => (J α).Y fun o => e.wittSubspaceDef_454 u (IsZmodZmodEqPred20 (B' o) (Z o)) α) ⊞₂
      (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') := by
  unfold matrixLinearDef_1364
  rw [ConvexMeasureNs1988.convex_measure_eq_lem_4878 _ B' Z h]
  rfl

theorem convex_measure_le_lem_1966 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ Z : towerBound → Box N, MatrixLinearNs1134 Z →
        w.ConvexMeasureNs14 ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z) (sc.G ^ 5) (sc.G ^ 5) (sc.T ^ c₁)⁻¹ := by
  refine ⟨3 * c₁ + 30, ?_⟩
  intro c hc w sc g hR hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_closed_hyp_32 J u _ Z IsConvexMeasureExistsPred82
  have hT : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : 1 ≤ sc.T := by linarith
  have hβ : sc.T ^ c ≤ g.β := hR.2.2.2.1
  have h_le_hyp_2972 : 1 ≤ g.β := (one_le_pow₀ val_fld_5822).trans hβ
  have h_mem_hyp_1064 : sc.T ^ c ≤ sc.G :=
    (pow_le_pow_left₀ (by linarith) (by nlinarith) c).trans hG
  have hPG : (sc.T ^ c₁) ^ 3 * sc.T ^ 30 ≤ sc.G := by
    refine le_trans (le_of_eq ?_) ((pow_le_pow_right₀ val_fld_5822 hc).trans h_mem_hyp_1064)
    rw [← pow_mul, ← pow_add]
    ring_nf
  have he : sc.e ≤ (sc.T ^ c₁ * sc.T ^ 2)⁻¹ := by
    refine hR.1.1.trans (inv_anti₀ (by positivity) ?_)
    rw [← pow_add]
    exact pow_le_pow_right₀ val_fld_5822 (by omega)
  have hK : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine h_closed_hyp_32.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  obtain ⟨B', hB', hi⟩ := PlacedTensorLiouville.MatrixLinearNs370.sum_eq_zero_of_submodule_card_lem (Box Q) IsConvexMeasureExistsPred82.1
  have h_step_hyp_11636 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z) := convex_measure_iff_lem_102.2 ⟨hB', IsConvexMeasureExistsPred82, hi⟩
  have hV : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (B' o) (Z o) :=
    PolynomialRingsNs52.convex_measure_eq_lem_5558 (convex_measure_eq_lem_6780 (Q := Q) (N := N)) _ h_step_hyp_11636
  have hW : MatrixLinearNs1134 fun o => e.wittSubspaceDef_454 u (IsZmodZmodEqPred20 (B' o) (Z o)) :=
    PolynomialRingsNs52.convex_measure_eq_lem_5558 (e.core_arithmetic_prop_lem_1088 u) _ hV
  have hX : ∀ α, MatrixLinearNs1134 fun o => e.wittSubspaceDef_454 u (IsZmodZmodEqPred20 (B' o) (Z o)) α := fun α =>
    convex_measure_prop_of_zmod_lem_206 (X := fun α o => e.wittSubspaceDef_454 u (IsZmodZmodEqPred20 (B' o) (Z o)) α) hW α
  have hH : PlacedTensorLiouville.MatrixLinearNs370.H B' ≤ sc.T ^ 2 := by
    rw [log_card_eq_lem_12 hB', Fintype.card_pi]
    simp only [ZMod.card]
    rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => h_closed_hyp_32.log_fld_2 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
      _ ≤ sc.T ^ 2 := by nlinarith
  rw [convex_measure_eq_of_zmod_lem_28 e _ u B' Z h_step_hyp_11636]
  exact ConvexMeasureNs610.convex_measure_prop_of_card_lem_8 w _ B' Z hB'.1 IsConvexMeasureExistsPred82.1 hT (one_le_pow₀ val_fld_5822) hPG hK hH he
    (fun α => (J α).toArtinGaloisNs814.mean _ (hX α)) (fun α => (J α).toArtinGaloisNs814.approx _ (hX α))

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1720
