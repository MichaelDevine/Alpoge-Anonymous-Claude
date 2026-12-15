module
public import Proofs.ConvexMeasure.TensorLiouvilleNs168WittSubspace860
public import Proofs.ConvexMeasure.CoreArithmeticNs2200AuxConvexMeasureExists
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure710

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.TensorLiouvilleNs168.ConvexMeasureNs2142
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

theorem log_exists_lem_20 (x : ℕ) : Real.log ((2 ^ x : ℕ) : ℝ) = x * Real.log 2 := by
  push_cast
  exact Real.log_pow _ _

theorem convex_measure_prop_lem_386 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → AbelianHeightsNs136}
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {D R o ε : ℝ} (hq : q = q')
    (s : AbelianHeightsNs16 w sc h η P q D R o ε) (p : σ → ℕ → ℝ → ℝ≥0) :
    ∃ s' : AbelianHeightsNs16 w sc h η P q' D R o ε, ∀ lo U δ : ℝ, ConvexMeasureNs1482.ArtinGaloisMemNs2 sc p s.y lo U δ → ConvexMeasureNs1482.ArtinGaloisMemNs2 sc p s'.y lo U δ := by
  subst hq
  exact ⟨s, fun _ _ _ hA => hA⟩

theorem prime_spectrum_log_le_lem_2 (P : AbelianHeightsNs136) {η : ℝ} (hη : 0 < η) (m : ℕ) (k₀ k₁ : ℤ) : 0 ≤ P.wt η m k₀ k₁ := by
  unfold AbelianHeightsNs136.wt
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (NNReal.coe_nonneg _) ?_
  rw [sub_nonneg, Real.exp_le_exp]
  nlinarith

theorem convex_measure_prop_lem_58 {η : ℝ} (hη : 0 < η) {m : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ} {A : ℝ≥0} (hA : A ≤ 1)
    (h_le_hyp_860 : ConvexMeasureNs1968 η f) (hf : ∀ ℓ k, f ℓ k ≤ m) (α : Λ × Fin (m + 1)) :
    (convexMeasureDef_692 A (convexMeasureDef_310 m f) α).ConvexMeasureSitesNs2 m 0 (logDef_38 η) := by
  have hs : (α.2 : ℕ) ≤ m := Nat.lt_succ_iff.mp α.2.isLt
  unfold AbelianHeightsNs136.ConvexMeasureSitesNs2 convexMeasureDef_692 convexMeasureDef_310 convexMeasureDef_848 AbelianHeightsNs136.IsCoreArithmeticLtPred22
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' h_step_hyp_38906
    dsimp only
    by_cases h1 : j' < f α.1 k + (α.2 : ℕ) - m
    · have h2 : j < f α.1 k + (α.2 : ℕ) - m := lt_of_le_of_lt h_step_hyp_38906 h1
      simp [h1, h2]
    · simp [h1]
  · intro j k
    dsimp only
    split_ifs
    · simpa using hA
    · simp
  · intro j k hj
    dsimp only
    have h_inj_hyp_240 := hf α.1 k
    have hn : ¬ j < f α.1 k + (α.2 : ℕ) - m := by omega
    simp [hn]
  · intro j k coeff_ne_zero_of_val_lem
    dsimp only at coeff_ne_zero_of_val_lem
    have hj : j < f α.1 k + (α.2 : ℕ) - m := by
      by_contra hc
      simp [hc] at coeff_ne_zero_of_val_lem
    have core_arithmetic_eq_zero_lem_46 : f α.1 k ≠ 0 := by omega
    obtain ⟨core_arithmetic_exists_lem_758, matrix_linear_eq_lem_5150⟩ := h_le_hyp_860 α.1 k core_arithmetic_eq_zero_lem_46
    refine ⟨core_arithmetic_exists_lem_758, ?_⟩
    have hl := Real.log_le_log (Real.exp_pos _) matrix_linear_eq_lem_5150
    rw [Real.log_exp] at hl
    have hk : ((k : ℝ) + 1) ≤ Real.log 1.8 / η := by rw [le_div_iff₀ hη]; exact hl
    unfold logDef_38
    exact Int.lt_ceil.mpr (by linarith)

theorem convex_measure_prop_lem_1244 {m : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ} (hf : ∀ ℓ k, f ℓ k ≤ m) (A : ℝ≥0)
    (α : Λ × Fin (m + 1)) (h0 : (α.2 : ℕ) = 0) : MatrixLinearNs134 (convexMeasureDef_692 A (convexMeasureDef_310 m f)) α := by
  intro j k
  have h_inj_hyp_240 := hf α.1 k
  have hn : ¬ j < f α.1 k + (α.2 : ℕ) - m := by omega
  simp [convexMeasureDef_692, convexMeasureDef_310, convexMeasureDef_848, AbelianHeightsNs136.IsCoreArithmeticLtPred22, hn]

end ArtinDedekindLSeries.TensorLiouvilleNs168.ConvexMeasureNs2142
