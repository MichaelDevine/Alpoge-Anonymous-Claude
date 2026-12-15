module

public import Proofs.CoreArithmetic.CoreArithmeticNs1622ConvexMeasureNs544
public import Proofs.ConvexMeasure.HeightsConvexMeasureEqPart2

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
  S.ζ p (Function.update (E p) α fun ω => (s₂ p.1 : ZMod _) * E p α ω + (s₁ p.1 : ZMod _) * E p γ ω) w

variable {E α γ} {k : ℕ} {N : Fin k → ℤ} {s₁ s₂ : convexMeasureDef_58}

theorem zmod_eq_lem_370 (hE : R.ConvexMeasureNs1482 Z E) (coeff_ne_zero_of_val_lem : α ≠ γ) (u : ℤ) :
    R.ConvexMeasureNs1482 (Function.update Z α (Z α + (fun _ => u : convexMeasureDef_58) • Z γ)) fun p =>
      Function.update (E p) α fun ω => E p α ω + (u : ZMod _) * E p γ ω := by
  simpa only [one_smul, Pi.one_apply, Int.cast_one, one_mul] using
    hE.wittSubspaceDef_454 coeff_ne_zero_of_val_lem (β := 1) (χ := fun _ => u) (ConvexMeasureNs2052.abs_eq_lem_138 1) (.of_forall fun _ => one_ne_zero)

theorem sum_eventually_of_inj_lem (hN : Function.Injective N) (u u' : Fin k → S.WittSubspaceNs26) (s₁ s₂ : convexMeasureDef_58) : ∀ᶠ p in R.primeDef_32,
    dist (coreArithmeticDef_2430 N u s₁ s₂ p) (coreArithmeticDef_2430 N u' s₁ s₂ p) ≤ ∑ v, dist (u v p) (u' v p) ∧
      CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (coreArithmeticDef_2430 N u s₁ s₂ p) ≤ ∑ v, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (u v p) :=
  (zmod_eq_of_inj_lem_24 R hN).mono fun p hp =>
    sum_le_of_inj_lem_14 (S.A.res p.2).mass p.2 (inj_zmod_eq_lem.comp hp) (fun v => u v p) (fun v => u' v p) (zmodZmodDef_250 (MatrixLinearNs108 s₁ s₂ p))

theorem combinatorics_graph_eventually_of_inj_lem_2 (hE : R.ConvexMeasureNs1482 Z E) (coeff_ne_zero_of_val_lem : α ≠ γ) (hN : Function.Injective N) (h₂ : R.ConvexMeasureNs88 s₂)
    (unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0) : ∀ᶠ p in R.primeDef_32,
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (coreArithmeticDef_2430 N (fun v => zmodDef_218 S E α γ w (N v)) s₁ s₂ p) ≤ k * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (zmodDef_14 S E α γ w s₁ s₂ p) := by
  filter_upwards [sum_eventually_of_inj_lem S hN (fun v => zmodDef_218 S E α γ w (N v)) 0 s₁ s₂, S.convex_measure_prop_lem_1608,
    eventually_all.2 fun v => (zmod_eq_lem_370 hE coeff_ne_zero_of_val_lem (N v)).1, (hE.wittSubspaceDef_454 coeff_ne_zero_of_val_lem (χ := s₁) h₂ unit).1] with p IsSumZmodLePred8 zeta node point
  refine IsSumZmodLePred8.2.trans_eq ?_
  rw [Finset.sum_congr rfl fun v _ => core_arithmetic_eq_of_zmod_lem_60 zeta (node v) point w, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]

theorem combinatorics_graph_eventually_of_inj_lem (hn : 0 < R.n) (hE : R.ConvexMeasureNs1482 Z E) (coeff_ne_zero_of_val_lem : α ≠ γ) (hN : Function.Injective N)
    (hw : IsConvexMeasureLePred8 (fun j => w (α, j)) fun j => w (γ, j)) (h₂ : R.ConvexMeasureNs88 s₂)
    (unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ p in R.primeDef_32,
    k * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (zmodDef_14 S E α γ w s₁ s₂ p) ^ 2 -
        (mass_2 R.n (S.abs_ne_zero_lem_140 p.1) (fun j => w (α, j)) - mass_2 R.n (S.abs_ne_zero_lem_140 p.1) fun j => w (γ, j)) - ε * (S.lam p.1 : ℝ) ^ 2 ≤
      CoreArithmeticNs3666.tensorLiouvilleDef_126 (coreArithmeticDef_2430 N (fun v => zmodDef_218 S E α γ w (N v)) s₁ s₂ p) (zmodDef_14 S E α γ w s₁ s₂ p) := by
  filter_upwards [S.polynomialRingsDef_430 α γ w k ε coeff_ne_zero_of_val_lem hw hε, S.convex_measure_prop_lem_1608, hE.1, (hE.wittSubspaceDef_454 coeff_ne_zero_of_val_lem (χ := s₁) h₂ unit).1,
    zmod_eq_of_inj_lem_24 R hN, prime_ne_zero_of_coprime_lem h₂ unit, R.convex_measure_eventually_lem_16 s₂ h₂ unit] with p c2 zeta deriv_norm_eventually_lem point inj ne ideal_dvd_lem_2
  have isUnit : IsUnit (s₂ p.1 : ZMod ((p.2 : ℕ) ^ R.n)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 p.2.2).coprime_iff_not_dvd.2 ideal_dvd_lem_2).pow_left
  have bound := c2 (E p) (fun v => N v) (s₂ p.1) (s₁ p.1) (MatrixLinearNs108 s₁ s₂ p) deriv_norm_eventually_lem
    (by simpa only [inj_zmod_eq_lem_12 hn] using inj) isUnit
    (by rw [inj_zmod_eq_lem_12 hn, inj_zmod_eq_lem_12 hn, div_mul_cancel₀ _ ne])
  simp only [inj_zmod_eq_lem_12 hn] at bound
  rwa [core_arithmetic_eq_of_zmod_lem_60 zeta point deriv_norm_eventually_lem w]

end PlacedTensorLiouville.Heights.CoreArithmeticNs1622
