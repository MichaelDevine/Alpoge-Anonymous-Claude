module
public import Proofs.CoreArithmetic.MatrixLinearNs1650PrimeSum208Part3
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1540
public import Proofs.ConvexMeasure.HeightsSumMem720Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart11
public import Proofs.ConvexMeasure.HeightsConvexMeasureEqPart5
import Proofs.TensorLiouville.CombinatoricsGraphNs786LiftMvpolyPolyDeriv
import Proofs.CoreArithmetic.CoreArithmeticWindowsNsPrimeSumMem2074
import Proofs.CoreArithmetic.CoreArithmeticWindowsNsWindowsCoreArithmeticLePart2

@[expose] public section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open Heights Heights.CombinatoricsGraphNs786

theorem core_arithmetic_prop_of_prime_lem_90 {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R) (abs_ne_zero_lem_140 val_fld_6636 : ℕ → ℝ)
    (ζ : ∀ p : ℕ × Nat.Primes, SchemesCurvesNs758 (p := p.2) (S.A.res p.2) R.n)
    (lim : Tendsto (fun i => abs_ne_zero_lem_140 i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (h_tendsto_hyp_82 : Tendsto (fun i => val_fld_6636 i / S.lam i) (R.U : Filter ℕ) (𝓝 S.κ₁))
    (zeta : ∀ᶠ p in R.primeDef_32, ZmodZmodStruct (ζ p) (abs_ne_zero_lem_140 p.1) (val_fld_6636 p.1) (S.lam p.1))
    (sum_ne_zero_of_abs_lem : ∀ ε > 0, ∀ᶠ p in R.primeDef_32, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
      (E : σ → towerBound → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), MatrixLinearNs1134 (fun ω α => E α ω) →
      dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1) :
    ∃ S' : ConvexMeasureNs30 R, S'.κ = S.κ ∧ S'.κ₁ = S.κ₁ ∧ S'.abs_ne_zero_lem_140 = abs_ne_zero_lem_140 ∧
      ∀ q : ∀ p : ℕ × Nat.Primes, ∀ W : MatrixLinearNs370.primeZmodDef_40 p.2, SchemesCurvesNs758 (p := p.2) W R.n → Prop,
        (∀ᶠ p in R.primeDef_32, q p _ (ζ p)) → ∀ᶠ p in R.primeDef_32, q p _ (S'.ζ p) := by
  refine ⟨{ S with
      abs_ne_zero_lem_140 := abs_ne_zero_lem_140, val_fld_6636 := val_fld_6636, tendsto_eq_fld_2 := lim, tendsto_eq_fld := h_tendsto_hyp_82, ζ := ζ, convex_measure_prop_lem_1608 := zeta,
      polynomialRingsDef_430 := fun α γ a k ε coeff_ne_zero_of_val_lem ha hε => CoreArithmeticWindowsNs.combinatorics_graph_eventually_of_tendsto_lem lim sum_ne_zero_of_abs_lem k coeff_ne_zero_of_val_lem ha hε,
      lift := fun z hz j => ?_ }, rfl, rfl, rfl, fun q h => h⟩
  obtain ⟨L, y, E, hL, hy, hD, hE, red⟩ := S.lift z hz j
  exact ⟨L, y, E, hL, hy, hD, hE, CoreArithmeticWindowsNs.combinatorics_graph_eq_of_prime_zmod_lem sum_ne_zero_of_abs_lem hE.1 red⟩

theorem core_arithmetic_eventually_lem_80 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {C} (hA : d.IsLogLePred30 C) {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1)
    (R : ConvexMeasureNs2052) : ∃ S : ConvexMeasureNs30 R, S.κ = (1 - θ ^ 2) / 2 ∧ S.κ₁ = 1 - θ ∧
      ∀ᶠ p in R.primeDef_32, PolynomialRingsNs34 (S.ζ p) (S.abs_ne_zero_lem_140 p.1) := by
  obtain ⟨b, C', Λ, ζ, ζ', hb, hT, hκ, hκ₁⟩ := CoreArithmeticWindowsNs.prime_exists_lem_32 (core_arithmetic_eq_lem_12510 d hA) R.n h0 h1
  have h_ideal_le_hyp_2 : Tendsto R.J (R.U : Filter ℕ) atTop := R.matrix_eq_zero_lem_168.mono_left R.hU
  have abs_le_lem_2164 : ∀ᶠ i in atTop, 3 ≤ Real.log (R.J i) := R.matrix_eq_zero_lem_168.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 3)
  have hT₁ := hT.mono fun _ h => h.1
  let S : ConvexMeasureNs30 R :=
    { A := A, d := d, c₀ := C, hA := hA, lam := fun i => IsConvexMeasureLePred94 b (R.J i)
      tendsto_eventually_lem_44 := tendsto_nat_ceil_atTop.comp ((tendsto_log_prime_eq_lem_2 (by omega)).comp R.matrix_eq_zero_lem_168)
      convex_measure_le_lem_2478 := abs_le_lem_2164.mono fun i h => (le_self_pow₀ (by linarith) (by omega)).trans convex_measure_le_lem_3932
      exp_le_lem_62 := by
        filter_upwards [abs_le_lem_2164, R.matrix_eq_zero_lem_168.eventually (tendsto_log_le_lem_18 (b + 1) (s := 1 / 20) (by norm_num))]
          with i h h'
        exact (log_le_lem_240 h).trans h'
      κ := (1 - θ ^ 2) / 2, κ₁ := 1 - θ, val_fld_4552 := by nlinarith
      abs_ne_zero_lem_140 := fun i => ackermannBound (R.J i) (Λ (R.J i)), val_fld_6636 := fun i => IsPrimeSumMemPred (R.J i) (Λ (R.J i))
      tendsto_eq_fld_2 := hκ.comp h_ideal_le_hyp_2, tendsto_eq_fld := hκ₁.comp h_ideal_le_hyp_2
      ζ := fun p => ζ (R.J p.1) p.2
      convex_measure_prop_lem_1608 := core_arithmetic_eventually_lem_56 hT₁
      polynomialRingsDef_430 := fun α γ a k ε coeff_ne_zero_of_val_lem ha hε => core_arithmetic_eventually_of_tendsto_lem hT₁ hκ k coeff_ne_zero_of_val_lem ha hε
      lift := fun z hz j => convex_measure_prop_lem_20 hA hb hT₁ hκ hz j }
  have coreArithmeticDef_1396 : ∀ᶠ p in R.primeDef_32, CoreArithmeticWindowsNs.ConvexMeasureNs1612 (CombinatoricsGraphNs786.IsConvexMeasureLePred (R.J p.1)) (Λ (R.J p.1)) (IsConvexMeasureLePred94 b (R.J p.1))
      (ζ' (R.J p.1) p.2) (ζ (R.J p.1) p.2) := by
    filter_upwards [R.tendsto_eventually_lem_6.eventually (mvpolyPolyDerivDef_50 (R := R) hT), core_arithmetic_eventually_lem_88 (R := R)] with p h hw
    exact h.2 p.2 hw.1 hw.2
  have polynomial_rings_prop_of_finrank_lem : ∀ᶠ J in atTop, 0 < CombinatoricsGraphNs786.IsConvexMeasureLePred J ∧ CombinatoricsGraphNs786.IsConvexMeasureLePred J < 1 / 4 ∧ ∀ l ∈ Λ J, 0 < l :=
    hT₁.mono fun J h => ⟨(log_le_lem_1144 h.abs_le_lem_2164).1, (log_le_lem_1144 h.abs_le_lem_2164).2, fun l hl => (h.mem l hl).1⟩
  have lim : Tendsto (fun i => sumDef_208 (CombinatoricsGraphNs786.IsConvexMeasureLePred (R.J i)) (Λ (R.J i)) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 S.κ) := by
    refine (CoreArithmeticWindowsNs.tendsto_eq_lem_266 (f := fun J => ackermannBound J (Λ J)) (l := fun J => (IsConvexMeasureLePred94 b J : ℝ) ^ 2)
      (g := fun J => sumDef_208 (CombinatoricsGraphNs786.IsConvexMeasureLePred J) (Λ J)) 2 (fun _ => by positivity) hκ ?_).comp h_ideal_le_hyp_2
    exact polynomial_rings_prop_of_finrank_lem.mono fun J h => CoreArithmeticWindowsNs.sum_le_lem_578 h.1 h.2.1 h.2.2
  have h_tendsto_hyp_82 : Tendsto (fun i => primeSumDef (CombinatoricsGraphNs786.IsConvexMeasureLePred (R.J i)) (Λ (R.J i)) / (S.lam i : ℝ)) (R.U : Filter ℕ)
      (𝓝 S.κ₁) := by
    refine (CoreArithmeticWindowsNs.tendsto_eq_lem_266 (f := fun J => IsPrimeSumMemPred J (Λ J)) (l := fun J => (IsConvexMeasureLePred94 b J : ℝ))
      (g := fun J => primeSumDef (CombinatoricsGraphNs786.IsConvexMeasureLePred J) (Λ J)) 1 (fun _ => by positivity) hκ₁ ?_).comp h_ideal_le_hyp_2
    refine polynomial_rings_prop_of_finrank_lem.mono fun J h => ?_
    obtain ⟨lo, hi⟩ := CoreArithmeticWindowsNs.sum_le_lem_696 h.1 h.2.1 h.2.2
    exact ⟨lo, by rwa [pow_one]⟩
  have sum_ne_zero_of_abs_lem : ∀ ε > 0, ∀ᶠ p in R.primeDef_32, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
      (E : σ → towerBound → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), MatrixLinearNs1134 (fun ω α => E α ω) →
      dist (ζ' (R.J p.1) p.2 E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1 := by
    intro ε hε
    have small : ∀ᶠ J in atTop, √(2 * R.n) * CombinatoricsGraphNs786.IsConvexMeasureLePred J ≤ ε :=
      ((tendsto_eq_lem_274.const_mul _).eventually (gt_mem_nhds (by rwa [mul_zero]))).mono fun _ h => h.le
    filter_upwards [coreArithmeticDef_1396, R.tendsto_eventually_lem_6.eventually (mvpolyPolyDerivDef_50 (R := R) small)] with p h hs σ _ _ E a hE
    refine (h.sum_ne_zero_of_abs_lem E a hE).trans ?_
    rw [NNReal.coe_natCast]
    gcongr
  obtain ⟨S', e, e₁, hkp, hq⟩ := core_arithmetic_prop_of_prime_lem_90 S _ _ (fun p => ζ' (R.J p.1) p.2) lim h_tendsto_hyp_82
    (coreArithmeticDef_1396.mono fun _ h => h.convex_measure_prop_lem_1608) sum_ne_zero_of_abs_lem
  refine ⟨S', e, e₁, ?_⟩
  rw [hkp]
  exact hq (fun p _ c => PolynomialRingsNs34 c (sumDef_208 (CombinatoricsGraphNs786.IsConvexMeasureLePred (R.J p.1)) (Λ (R.J p.1)))) (coreArithmeticDef_1396.mono fun _ h => h.exact)

end PlacedTensorLiouville.MatrixLinearNs1650
