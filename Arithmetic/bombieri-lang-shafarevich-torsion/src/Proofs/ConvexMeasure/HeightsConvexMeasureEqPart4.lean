module

public import Proofs.ConvexMeasure.HeightsConvexMeasureLePart4
public import Proofs.ConvexMeasure.HeightsMatrixLinear1552
public import Proofs.ConvexMeasure.HeightsConvexMeasureEqPart3
import Proofs.ConvexMeasure.HeightsLogLe1184

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights

open CoreArithmeticNs3666
namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R)
theorem convex_measure_eq_lem_3906 {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.ConvexMeasureNs1540 (y v)) :
    S.MatrixLinearExpansionNs (fun p => S.A.primeDef_126 p.2 (S.det_eq_lem_342 (y 0 p.1) (y 1 p.1) (y 2 p.1))) fun p =>
      primeDef_4 (K := AlgebraicClosure (ZMod p.2)) p.2 (MatrixLinearNs1366 _) (fun v => S.A.primeDef_126 p.2 (y v p.1))
        (0 : AlgebraicClosure (ZMod p.2)) := by
  refine convex_measure_eq_lem_6094 ((convex_measure_eventually_lem_36 one_le_two fun v => convex_measure_eq_lem_4348 (h v)).2.mono fun p hp => ?_)
  rwa [← core_arithmetic_eq_lem_4860] at hp
theorem convex_measure_eventually_of_log_lem {Z : Fin 2 → convexMeasureDef_416} {z} (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) :
    ∃ (q l₁ l₂ : ℕ → ℕ) (E : _), R.ConvexMeasureNs1482 Z E ∧
      (∀ᶠ i in (R.U : Filter ℕ), l₁ i ≠ l₂ i ∧ R.J i * (2 * R.P₀ i) ^ R.n ≤ q i ∧
        (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3) ∧
      (∀ᶠ p in R.primeDef_32, Indep (fun ω α => E p α ω) (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (IsMvpolyPolyLtPred22 (q p.1) (l₁ p.1)) (IsMvpolyPolyLtPred22 (q p.1) (l₂ p.1)))) ∧
      S.MatrixLinearExpansionNs (fun p => primeDef_4 (K := AlgebraicClosure (ZMod p.2)) p.2 (MatrixLinearNs1366 _)
          (fun v => matrixLinearDef_1552 (S.ζ p) (E p) v ⊞₂ IsMatrixLinearLePred (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) v)
          (0 : AlgebraicClosure (ZMod p.2)))
        (fun p => primeDef_4 (K := AlgebraicClosure (ZMod p.2)) p.2 (MatrixLinearNs1366 _) (matrixLinearDef_1552 (S.ζ p) (E p))
          (0 : AlgebraicClosure (ZMod p.2)) ⊞₂ convexMeasureDef_374 (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1)) := by
  obtain ⟨E, hE⟩ := ConvexMeasureNs2052.prime_exists_lem_16 IsConvexMeasureExistsPred82.1 IsConvexMeasureExistsPred82.convex_measure_eq_lem_3992
  obtain ⟨I, hI⟩ := hE.disjoint_exists_lem_48
  have adm : ∀ v, S.ConvexMeasureNs1540 (S.rep (S.IsAbsPropPred2 Z v)) := fun v => (S.prime_eq_lem_232 _).1
  choose I' hI' using fun v i => ((adm v).fin i).convex_measure_exists_lem_58
  choose q odd hq using fun i => convex_measure_le_lem_2184 (R.J i * (2 * R.P₀ i) ^ R.n)
  choose l₁ l₂ hl hd using fun i => disjoint_exists_lem_48 (q i) (I i ∪ Finset.univ.biUnion fun v => I' v i)
  replace hq : ∀ᶠ i in (R.U : Filter ℕ), 3 ≤ q i ∧ R.J i * (2 * R.P₀ i) ^ R.n ≤ q i ∧
      (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3 := by
    filter_upwards [ConvexMeasureNs2052.tendsto_abs_eventually_lem_2.eventually_gt_atTop 0] with i h
    have : 0 < R.P₀ i := Nat.ceil_pos.2 (by positivity)
    exact hq i (by positivity)
  have finrankDef_12 : S.TensorLiouvilleNs16 q l₁ l₂ (11 * R.n + 2) := by
    refine ⟨by positivity, ?_⟩
    filter_upwards [hq, ConvexMeasureNs2052.log_eventually_lem_2 (hq.mono fun i h => h.2.2), S.tendsto_log_eventually_lem_10] with i h lq ⟨matrix_eq_zero_lem_168, _⟩
    exact ⟨h.1, odd i, hl i, lq.trans (by gcongr)⟩
  refine ⟨q, l₁, l₂, E, hE, hq.mono fun i h => ⟨hl i, h.2⟩, hI.mono fun p hp => ?_,
    finrankDef_12.primeCardDef adm hd (fun i v => hI' v i _ ?_) (S.convex_measure_eq_of_log_lem_14 IsConvexMeasureExistsPred82 hz hE)⟩
  · exact MatrixLinearNs370.convex_measure_prop_of_disjoint_lem_2 hp convex_measure_prop_lem_56 ((hd p.1).mono_left Finset.subset_union_left)
  · exact (Finset.subset_biUnion_of_mem (fun v => I' v i) (Finset.mem_univ v)).trans Finset.subset_union_right

theorem tendsto_prime_eq_of_log_lem {Z : Fin 2 → convexMeasureDef_416} {z} (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) {E} (hE : R.ConvexMeasureNs1482 Z E) :
    Tendsto (fun p : ℕ × Nat.Primes => CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (primeDef_4 (K := AlgebraicClosure (ZMod p.2)) p.2 (MatrixLinearNs1366 _)
        (matrixLinearDef_1552 (S.ζ p) (E p)) (0 : AlgebraicClosure (ZMod p.2))) / S.lam p.1) R.primeDef_32
      (𝓝 (S.CoreArithmeticNs3092 (S.matrixLinearDef_14.ζ 1 (Z 0)) (S.matrixLinearDef_14.ζ 1 (Z 0 + Z 1)) (S.matrixLinearDef_14.ζ 1 (Z 1)))) := by
  have rep := fun v => S.prime_eq_lem_232 (S.IsAbsPropPred2 Z v)
  have lim := (S.tendsto_eq_lem_454 (rep 0) (rep 1) (rep 2)).comp R.tendsto_eventually_lem_6
  have IsSumZmodLePred8 : S.MatrixLinearExpansionNs (fun p => primeDef_274 S.A p.2 fun v => S.A.primeDef_126 p.2 (S.rep (S.IsAbsPropPred2 Z v) p.1))
      fun p => primeDef_274 S.A p.2 (matrixLinearDef_1552 (S.ζ p) (E p)) :=
    IsBigO.trans_isLittleO (IsBigO.of_bound 1 (.of_forall fun p => by
      rw [one_mul, Real.norm_of_nonneg dist_nonneg]
      exact (sum_le_of_inj_lem_14 (S.A.res p.2).mass p.2 inj_lt_lem_28 _ _ _).1.trans (le_abs_self _)))
      (IsLittleO.fun_sum (s := Finset.univ) fun v _ => S.convex_measure_eq_of_log_lem_14 IsConvexMeasureExistsPred82 hz hE v)
  refine ((S.convex_measure_eq_lem_3906 fun v => (rep v).1).trans IsSumZmodLePred8).tendsto_eq_lem_524 ?_
  simp only [MatrixLinearNs110.convex_measure_eq_lem_3584]
  exact lim

theorem log_eventually_lem_18 (hn : 0 < R.n) : ∀ (Z : Fin 2 → convexMeasureDef_416) z, R.ConvexMeasureNs52 Z z → (∀ α, 0 < R.matrix_linear_le_lem_4 (z α)) →
    (∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) →
    (2 * S.κ - 3 / 2 * S.κ₁) * R.n ≤ √(R.n * S.κ) * (2 * √(Real.log 2) + 2 * √(5 * (R.n * S.κ) -
      S.CoreArithmeticNs3092 (S.matrixLinearDef_14.ζ 1 (Z 0)) (S.matrixLinearDef_14.ζ 1 (Z 0 + Z 1)) (S.matrixLinearDef_14.ζ 1 (Z 1)) ^ 2)) := by
  intro Z z IsConvexMeasureExistsPred82 _ hz
  obtain ⟨q, l₁, l₂, E, hE, hq, hi, sum_ne_zero_of_abs_lem⟩ := S.convex_measure_eventually_of_log_lem IsConvexMeasureExistsPred82 hz
  have e := IsLittleO.tendsto_div_nhds_zero sum_ne_zero_of_abs_lem
  have N := S.tendsto_prime_eq_of_log_lem IsConvexMeasureExistsPred82 hz hE
  have k := S.tendsto_eq_fld_2.comp R.tendsto_eventually_lem_6
  have k₁ := S.tendsto_eq_fld.comp R.tendsto_eventually_lem_6
  have g := R.tendsto_eq_lem_272.comp R.tendsto_eventually_lem_6
  have a := (k.const_mul (R.n : ℝ)).sqrt
  have left := ((k.const_mul 2).sub (k₁.const_mul (3 / 2))).mul_const (R.n : ℝ)
  have right := (a.mul ((((e.add (((k.const_mul (R.n : ℝ)).const_mul 5).sub (N.pow 2)).sqrt)).const_mul 2).const_add
    (2 * √(Real.log 2)))).add (((g.mul a).add g).const_mul 30)
  simp only [zero_add, zero_mul, mul_zero, add_zero] at right
  refine le_of_tendsto_of_tendsto left right ?_
  have coreArithmeticDef_620 := S.log_eventually_lem_36 (by positivity) (ConvexMeasureNs2052.log_eventually_lem_2 (hq.mono fun i h => h.2.2))
  filter_upwards [S.convex_measure_prop_lem_1608, hE.1, hi, tendsto_comap.eventually R.prime_eventually_lem_12, R.tendsto_eventually_lem_6.eventually
    (hq.and (coreArithmeticDef_620.and ((ConvexMeasureNs2052.tendsto_abs_eventually_lem_2.eventually_ge_atTop 2).and (S.tendsto_eq_lem_42.eventually_gt_atTop 0))))] with
    p hζ hu hi hw ⟨⟨hl, q₁, _⟩, ⟨f₁, f₂⟩, CoreArithmeticNs820, convexMeasureDef_642⟩
  have ConvexMeasureNs1902 : 0 < R.J p.1 := by linarith
  have P : ((p.2 : ℕ) : ℝ) ^ R.n ≤ (2 * R.P₀ p.1) ^ R.n := by
    gcongr
    exact_mod_cast (R.matrix_linear_mem_lem_464 hw (by linarith)).2.2.2
  have PolynomialRingsNs244 : (1 : ℝ) ≤ ((p.2 : ℕ) : ℝ) ^ R.n := one_le_pow₀ (by exact_mod_cast p.2.2.one_le)
  have core_arithmetic_exists_lem_182 : 2 ≤ q p.1 := by
    have : (2 : ℝ) ≤ q p.1 := le_trans (by nlinarith) q₁
    exact_mod_cast this
  have hε : ((p.2 : ℕ) : ℝ) ^ R.n ≤ 1 / R.J p.1 * q p.1 := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀' ConvexMeasureNs1902]
    exact le_trans (by gcongr) q₁
  have one := Real.le_sqrt_of_sq_le (convex_measure_prop_of_zmod_lem_264 hζ hu)
  refine log_le_lem_1244 convexMeasureDef_642 f₁ f₂ (convex_measure_le_of_zmod_lem_162 hζ hu core_arithmetic_exists_lem_182 hl hi hε (one_div_le_one_div_of_le two_pos CoreArithmeticNs820) ?_)
  refine (dist_triangle _ _ _).trans (add_le_add le_rfl ((convex_measure_eq_lem_7224 _ _ _ _).trans ?_))
  rwa [dist_self, add_zero]
end ConvexMeasureNs30

end PlacedTensorLiouville.Heights
