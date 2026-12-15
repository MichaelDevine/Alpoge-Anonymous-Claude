module

public import Proofs.CoreArithmetic.CoreArithmeticNs1622ConvexMeasureNs544Part2
public import Proofs.ConvexMeasure.HeightsConvexMeasureEqPart5

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.CoreArithmeticNs1622
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → convexMeasureDef_416}
  (E : ∀ p : ℕ × Nat.Primes, σ → towerBound → ZMod ((p.2 : ℕ) ^ R.n)) (α γ : σ) (w : σ × Fin R.n → ℝ≥0)

abbrev zmodDef_218 (u : ℤ) : S.WittSubspaceNs26 := fun p =>
  S.ζ p (Function.update (E p) α fun ω => E p α ω + (u : ZMod _) * E p γ ω) w
abbrev zmodDef_14 (s₁ s₂ : convexMeasureDef_58) : S.WittSubspaceNs26 := fun p =>
  S.ζ p (Function.update (E p) α fun ω =>
    (s₂ p.1 : ZMod _) * E p α ω + (s₁ p.1 : ZMod _) * E p γ ω) w

variable {E α γ} {k : ℕ} {N : Fin k → ℤ} {s₁ s₂ : convexMeasureDef_58}

theorem zmod_eq_lem_370 (hE : R.ConvexMeasureNs1482 Z E) (coeff_ne_zero_of_val_lem : α ≠ γ) (u : ℤ) :
    R.ConvexMeasureNs1482 (Function.update Z α (Z α + (fun _ => u : convexMeasureDef_58) • Z γ)) fun p =>
      Function.update (E p) α fun ω => E p α ω + (u : ZMod _) * E p γ ω := by
  simpa using hE.wittSubspaceDef_454 coeff_ne_zero_of_val_lem (β := 1) (ConvexMeasureNs2052.abs_eq_lem_138 1) (.of_forall fun _ => one_ne_zero)
    (χ := fun _ => u)

theorem sum_eventually_of_inj_lem (hN : Function.Injective N) (u u' : Fin k → S.WittSubspaceNs26) (s₁ s₂ : convexMeasureDef_58) :
    ∀ᶠ p in R.primeDef_32, dist (coreArithmeticDef_2430 N u s₁ s₂ p) (coreArithmeticDef_2430 N u' s₁ s₂ p) ≤ ∑ v, dist (u v p) (u' v p) ∧
      CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (coreArithmeticDef_2430 N u s₁ s₂ p) ≤ ∑ v, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (u v p) := by
  filter_upwards [zmod_eq_of_inj_lem_24 R hN] with p inj
  exact sum_le_of_inj_lem_14 (S.A.res p.2).mass p.2 (inj_zmod_eq_lem.comp inj) _ _ _

theorem combinatorics_graph_eventually_of_inj_lem_2 (hE : R.ConvexMeasureNs1482 Z E) (coeff_ne_zero_of_val_lem : α ≠ γ) (hN : Function.Injective N) (h₂ : R.ConvexMeasureNs88 s₂)
    (unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0) : ∀ᶠ p in R.primeDef_32,
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (coreArithmeticDef_2430 N (fun v => zmodDef_218 S E α γ w (N v)) s₁ s₂ p) ≤
      k * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (zmodDef_14 S E α γ w s₁ s₂ p) := by
  filter_upwards [sum_eventually_of_inj_lem S hN (fun v => zmodDef_218 S E α γ w (N v)) 0 s₁ s₂, S.convex_measure_prop_lem_1608,
    (hE.wittSubspaceDef_454 coeff_ne_zero_of_val_lem h₂ unit (χ := s₁)).1, eventually_all.2 fun v => (zmod_eq_lem_370 hE coeff_ne_zero_of_val_lem (N v)).1]
    with p IsSumZmodLePred8 hζ matrix_linear_exists_lem_288 core_arithmetic_eq_lem_15176
  simpa [fun v => core_arithmetic_eq_of_zmod_lem_60 hζ (core_arithmetic_eq_lem_15176 v) matrix_linear_exists_lem_288 w] using IsSumZmodLePred8.2

theorem combinatorics_graph_eventually_of_inj_lem (hn : 0 < R.n) (hE : R.ConvexMeasureNs1482 Z E) (coeff_ne_zero_of_val_lem : α ≠ γ) (hN : Function.Injective N)
    (hw : IsConvexMeasureLePred8 (fun j => w (α, j)) fun j => w (γ, j)) (h₂ : R.ConvexMeasureNs88 s₂)
    (unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ p in R.primeDef_32,
    k * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (zmodDef_14 S E α γ w s₁ s₂ p) ^ 2 - (mass_2 R.n (S.abs_ne_zero_lem_140 p.1) (fun j => w (α, j)) -
        mass_2 R.n (S.abs_ne_zero_lem_140 p.1) fun j => w (γ, j)) - ε * (S.lam p.1 : ℝ) ^ 2 ≤ CoreArithmeticNs3666.tensorLiouvilleDef_126
      (coreArithmeticDef_2430 N (fun v => zmodDef_218 S E α γ w (N v)) s₁ s₂ p) (zmodDef_14 S E α γ w s₁ s₂ p) := by
  filter_upwards [S.polynomialRingsDef_430 α γ w k ε coeff_ne_zero_of_val_lem hw hε, S.convex_measure_prop_lem_1608, hE.1, zmod_eq_of_inj_lem_24 R hN,
    (hE.wittSubspaceDef_454 coeff_ne_zero_of_val_lem h₂ unit (χ := s₁)).1, prime_ne_zero_of_coprime_lem h₂ unit, ConvexMeasureIndexNs.zmod_eventually_lem_2 h₂ unit]
    with p bound hζ hu inj matrix_linear_exists_lem_288 ne h_step_hyp_12290
  simpa [inj_zmod_eq_lem_12 hn, core_arithmetic_eq_of_zmod_lem_60 hζ matrix_linear_exists_lem_288 hu w] using bound (E p) (N ·) (s₂ p.1) (s₁ p.1)
    (MatrixLinearNs108 s₁ s₂ p) hu (by simpa [inj_zmod_eq_lem_12 hn] using inj) h_step_hyp_12290
    (by rw [inj_zmod_eq_lem_12 hn, inj_zmod_eq_lem_12 hn, MatrixLinearNs108, div_mul_cancel₀ _ ne])

end PlacedTensorLiouville.Heights.CoreArithmeticNs1622
