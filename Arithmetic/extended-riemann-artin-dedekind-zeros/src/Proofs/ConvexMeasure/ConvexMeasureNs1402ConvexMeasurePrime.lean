module

public import Proofs.ConvexMeasure.ConvexMeasureNs1846ZmodEqPred18

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1402

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs32 ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1846

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem convex_measure_prop_of_prime_zmod_lem_22 (g : convexMeasureDef_312) (P : Nat.Primes) (ρ₀ : ℝ≥0) (A : towerBound → ∀ α, ZMod (Q α)) (hA : Loc A) :
    g • primeZmodDef_56 (w := w) P ρ₀ A = primeZmodDef_56 (w := w) P ρ₀ (convex_measure_eq_lem_1760 g A) := by
  unfold primeZmodDef_56
  rw [convex_measure_eq_lem_3814, abs_eq_lem_178, smul_comm, convex_measure_eq_lem_5350 g hA]
  congr 2
  funext i
  rw [convex_measure_eq_lem_5350 g (Z := fun o => IsZmodZmodLePred6 i (A o)) (hA.comp (IsZmodZmodLePred6 i))]
  rfl

theorem convex_measure_eq_lem_2346 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [MulAction convexMeasureDef_312 X] [IsIsometricSMul convexMeasureDef_312 X] (g : convexMeasureDef_312)
    (x : X) (h0 : g • (0 : X) = 0) : norm_integral_eq_of_measurable_lem (g • x) = norm_integral_eq_of_measurable_lem x := by
  have h := dist_smul g x 0
  rw [h0] at h
  simpa [norm_integral_eq_of_measurable_lem] using h

theorem convex_measure_prop_of_prime_disjoint_lem (P : Nat.Primes) (ρ₀ : ℝ≥0) (X : towerBound → ∀ α, ZMod (Q' α)) (A₁ A₂ : towerBound → ∀ α, ZMod (Q α))
    (h₁ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X A₁)) (h₂ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X A₂)) {I I₁ : Finset CombinatoricsGraphNs16} (hd : Disjoint I I₁)
    (hI : DependsOn (mvpoly_poly_eq_lem_28 X A₁) (I : Set CombinatoricsGraphNs16)) (hI₁ : DependsOn A₂ (I₁ : Set CombinatoricsGraphNs16)) :
    dist (primeZmodDef_56 (w := w) P ρ₀ A₁) (primeZmodDef_56 (w := w) P ρ₀ A₂) ≤
      Real.sqrt 2 * norm_integral_eq_of_measurable_lem (primeZmodDef_56 (w := w) P ρ₀ A₁) := by
  have hA₁ : MatrixLinearNs1134 A₁ := MatrixLinearNs1134.snd h₁
  have hA₂ : MatrixLinearNs1134 A₂ := MatrixLinearNs1134.snd h₂
  have hL₁ : Loc A₁ := hA₁.1
  obtain ⟨g, hg⟩ := MatrixLinearNs1134.conj hA₁ hA₂
  set y₁ := primeZmodDef_56 (w := w) P ρ₀ A₁ with hy₁
  set y₂ := primeZmodDef_56 (w := w) P ρ₀ A₂ with hy₂
  have hgy : g • y₁ = y₂ := by rw [hy₁, convex_measure_prop_of_prime_zmod_lem_22 g P ρ₀ A₁ hL₁, hg]
  have hn : norm_integral_eq_of_measurable_lem y₂ = norm_integral_eq_of_measurable_lem y₁ := by rw [← hgy]; exact convex_measure_eq_lem_2346 g y₁ (convex_measure_eq_zero_lem_972 g)
  have hfix : ConvexMeasureConeNs2 A₁ y₁ := fun g' hg' => by rw [hy₁, convex_measure_prop_of_prime_zmod_lem_22 g' P ρ₀ A₁ hL₁, hg']
  have hind : Indep (mvpoly_poly_eq_lem_28 X A₁) A₂ := convex_measure_prop_of_disjoint_lem_2 hI hI₁ hd
  have hsnd : IsConvexMeasureEqPred184 A₁ (mvpoly_poly_eq_lem_28 X A₁) := fun _ _ h => congrArg Prod.snd h
  have artin_galois_le_lem_3434 : ∀ i, tensorLiouvilleDef_126 y₁ (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' fun o => IsZmodZmodLePred6 i (A₂ o)) = 0 := fun i =>
    (convex_measure_eq_zero_lem_106 (hind.mono hsnd (fun _ _ h => congrArg (IsZmodZmodLePred6 i) h)) hfix).2
  have hlast : tensorLiouvilleDef_126 y₁ (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' A₂) = 0 := (convex_measure_eq_zero_lem_106 (hind.mono hsnd (fun _ _ h => h)) hfix).2
  have hip : 0 ≤ tensorLiouvilleDef_126 y₁ y₂ := by
    have e1 := convex_measure_le_lem_3684 y₁ (core_arithmetic_prop_lem_1546 (Finset.range r) fun i => IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' fun o => IsZmodZmodLePred6 i (A₂ o))
      (ρ₀ • IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' A₂)
    have e2 := PlacedTensorLiouville.MatrixLinearNs370.abs_sum_le_lem_160 y₁ (Finset.range r) fun i => IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' fun o => IsZmodZmodLePred6 i (A₂ o)
    have matrix_linear_eq_lem_9940 : tensorLiouvilleDef_126 y₁ (ρ₀ • IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' A₂) = 0 := by
      have := convex_measure_le_lem_1476 1 ρ₀ y₁ (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' A₂)
      rw [one_smul, hlast] at this
      simpa using this
    have matrix_linear_eq_lem_662 : ∑ i ∈ Finset.range r, tensorLiouvilleDef_126 y₁ (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' fun o => IsZmodZmodLePred6 i (A₂ o)) = 0 :=
      Finset.sum_eq_zero fun i _ => artin_galois_le_lem_3434 i
    have matrix_linear_eq_lem_8308 : y₂ = (core_arithmetic_prop_lem_1546 (Finset.range r) fun i => IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' fun o => IsZmodZmodLePred6 i (A₂ o)) ⊞₂
      ρ₀ • IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' A₂ := rfl
    rw [matrix_linear_eq_lem_8308]
    linarith
  have has_deriv_eq_lem_62 := abs_le_lem_16 y₁ y₂
  have hsq : dist y₁ y₂ ^ 2 ≤ (Real.sqrt 2 * norm_integral_eq_of_measurable_lem y₁) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), has_deriv_eq_lem_62, hn]
    linarith
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) (convex_measure_eq_zero_lem_728 _))).2

end ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1402
