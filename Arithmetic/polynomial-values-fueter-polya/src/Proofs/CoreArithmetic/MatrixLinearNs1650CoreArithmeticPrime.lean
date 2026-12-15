module
public import Proofs.CoreArithmetic.MatrixLinearNs1650PrimeSum208
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1540
public import Proofs.ConvexMeasure.HeightsSumMem720
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart11
public import Proofs.ConvexMeasure.HeightsConvexMeasureEqPart2
import Proofs.CoreArithmetic.CombinatoricsGraphNs786LiftMvpolyPolyDeriv
import Proofs.CombinatoricsGraph.CoreArithmeticWindowsNsPrimeSumMem2074
import Proofs.CoreArithmetic.CoreArithmeticWindowsNsWindowsCoreArithmeticLe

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
        (∀ᶠ p in R.primeDef_32, q p _ (ζ p)) → ∀ᶠ p in R.primeDef_32, q p _ (S'.ζ p) :=
  ⟨{ S with
      abs_ne_zero_lem_140 := abs_ne_zero_lem_140
      val_fld_6636 := val_fld_6636
      tendsto_eq_fld_2 := lim
      tendsto_eq_fld := h_tendsto_hyp_82
      ζ := ζ
      convex_measure_prop_lem_1608 := zeta
      polynomialRingsDef_430 := fun _ _ _ k _ coeff_ne_zero_of_val_lem ha hε => CoreArithmeticWindowsNs.combinatorics_graph_eventually_of_tendsto_lem lim sum_ne_zero_of_abs_lem k coeff_ne_zero_of_val_lem ha hε
      lift := fun z hz j => by
        obtain ⟨L, y, E, size, adm, height, hat, red⟩ := S.lift z hz j
        exact ⟨L, y, E, size, adm, height, hat, CoreArithmeticWindowsNs.combinatorics_graph_eq_of_prime_zmod_lem sum_ne_zero_of_abs_lem hat.1 red⟩ },
    rfl, rfl, rfl, fun _ h => h⟩

theorem core_arithmetic_eventually_lem_80 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {C} (hA : d.IsLogLePred30 C) {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1)
    (R : ConvexMeasureNs2052) : ∃ S : ConvexMeasureNs30 R, S.κ = (1 - θ ^ 2) / 2 ∧ S.κ₁ = 1 - θ ∧
      ∀ᶠ p in R.primeDef_32, PolynomialRingsNs34 (S.ζ p) (S.abs_ne_zero_lem_140 p.1) := by
  obtain ⟨b, C', Λ, ζ, ζ', hb, both, hκ, hκ₁⟩ := CoreArithmeticWindowsNs.prime_exists_lem_32 (core_arithmetic_eq_lem_12510 d hA) R.n h0 h1
  have hT := both.mono fun _ h => h.1
  have abs_le_lem_2164 := R.matrix_eq_zero_lem_168.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 3)
  let S : ConvexMeasureNs30 R := {
    A := A
    d := d
    c₀ := C
    hA := hA
    lam := fun i => IsConvexMeasureLePred94 b (R.J i)
    tendsto_eventually_lem_44 := tendsto_nat_ceil_atTop.comp ((tendsto_log_prime_eq_lem_2 (by omega)).comp R.matrix_eq_zero_lem_168)
    convex_measure_le_lem_2478 := abs_le_lem_2164.mono fun i ht => (le_self_pow₀ (by linarith) (by omega)).trans convex_measure_le_lem_3932
    exp_le_lem_62 := by
      filter_upwards [abs_le_lem_2164, R.matrix_eq_zero_lem_168.eventually (tendsto_log_le_lem_18 (b + 1) (by norm_num : (0 : ℝ) < 1 / 20))]
        with i ht le using (log_le_lem_240 ht).trans le
    κ := (1 - θ ^ 2) / 2
    κ₁ := 1 - θ
    val_fld_4552 := by nlinarith
    abs_ne_zero_lem_140 := fun i => ackermannBound (R.J i) (Λ (R.J i))
    val_fld_6636 := fun i => IsPrimeSumMemPred (R.J i) (Λ (R.J i))
    tendsto_eq_fld_2 := hκ.comp R.tendsto_abs_eventually_lem_2
    tendsto_eq_fld := hκ₁.comp R.tendsto_abs_eventually_lem_2
    ζ := fun p => ζ (R.J p.1) p.2
    convex_measure_prop_lem_1608 := core_arithmetic_eventually_lem_56 hT
    polynomialRingsDef_430 := fun _ _ _ k _ coeff_ne_zero_of_val_lem ha hε => core_arithmetic_eventually_of_tendsto_lem hT hκ k coeff_ne_zero_of_val_lem ha hε
    lift := fun _ hz j => convex_measure_prop_lem_20 hA hb hT hκ hz j }
  have lim := CoreArithmeticWindowsNs.tendsto_eq_lem_266 (g := fun J => sumDef_208 (IsConvexMeasureLePred J) (Λ J)) 2 (fun _ => sq_nonneg _) hκ
    (hT.mono fun _ h => CoreArithmeticWindowsNs.sum_le_lem_578 (log_le_lem_1144 h.abs_le_lem_2164).1 (log_le_lem_1144 h.abs_le_lem_2164).2 fun l hl => (h.mem l hl).1)
  have h_tendsto_hyp_82 := CoreArithmeticWindowsNs.tendsto_eq_lem_266 (g := fun J => primeSumDef (IsConvexMeasureLePred J) (Λ J)) 1 (fun _ => Nat.cast_nonneg _) hκ₁
    (hT.mono fun _ h => by
      simpa only [pow_one] using
        CoreArithmeticWindowsNs.sum_le_lem_696 (log_le_lem_1144 h.abs_le_lem_2164).1 (log_le_lem_1144 h.abs_le_lem_2164).2 fun l hl => (h.mem l hl).1)
  have coreArithmeticDef_1396 : ∀ᶠ p in R.primeDef_32, CoreArithmeticWindowsNs.ConvexMeasureNs1612 (IsConvexMeasureLePred (R.J p.1)) (Λ (R.J p.1)) (IsConvexMeasureLePred94 b (R.J p.1))
      (ζ' (R.J p.1) p.2) (ζ (R.J p.1) p.2) := by
    filter_upwards [core_arithmetic_eventually_lem_88, R.tendsto_eventually_lem_6.eventually (mvpolyPolyDerivDef_50 both)] with p coreArithmeticDef_804 h using h.2 p.2 coreArithmeticDef_804.1 coreArithmeticDef_804.2
  have small := (tendsto_eq_lem_274.const_mul √(2 * R.n)).comp (R.tendsto_abs_eventually_lem_2.comp R.tendsto_eventually_lem_6)
  rw [mul_zero] at small
  obtain ⟨S', e, e₁, abs_ne_zero_lem_140, keep⟩ := core_arithmetic_prop_of_prime_lem_90 S (fun i => sumDef_208 (IsConvexMeasureLePred (R.J i)) (Λ (R.J i)))
    (fun i => primeSumDef (IsConvexMeasureLePred (R.J i)) (Λ (R.J i))) (fun p => ζ' (R.J p.1) p.2) (lim.comp R.tendsto_abs_eventually_lem_2)
    (h_tendsto_hyp_82.comp R.tendsto_abs_eventually_lem_2) (coreArithmeticDef_1396.mono fun _ h => h.convex_measure_prop_lem_1608) fun ε hε => by
      filter_upwards [coreArithmeticDef_1396, small.eventually_le_const hε] with p h le σ _ _ E a hE
      exact (h.sum_ne_zero_of_abs_lem E a hE).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right le (by positivity)) (Nat.cast_nonneg _))
  refine ⟨S', e, e₁, ?_⟩
  rw [abs_ne_zero_lem_140]
  exact keep (fun p _ ξ => PolynomialRingsNs34 ξ (sumDef_208 (IsConvexMeasureLePred (R.J p.1)) (Λ (R.J p.1)))) (coreArithmeticDef_1396.mono fun _ h => h.exact)

end PlacedTensorLiouville.MatrixLinearNs1650
