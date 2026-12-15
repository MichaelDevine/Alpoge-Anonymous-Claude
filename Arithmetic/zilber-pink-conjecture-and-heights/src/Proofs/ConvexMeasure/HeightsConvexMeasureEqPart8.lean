module
public import Proofs.ConvexMeasure.HeightsConvexMeasureLePart14
public import Proofs.ConvexMeasure.HeightsMatrixLinear1552Part2
public import Proofs.ConvexMeasure.HeightsConvexMeasureEqPart6
import Proofs.ConvexMeasure.HeightsLogLe1184Part2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights

open CoreArithmeticNs3666
namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R)
private theorem convex_measure_eq_lem_154 {w w' : Fin 3 → S.WittSubspaceNs26} (h : ∀ v, S.MatrixLinearExpansionNs (w v) (w' v)) :
    S.MatrixLinearExpansionNs (fun p => primeDef_274 S.A p.2 (w · p)) fun p => primeDef_274 S.A p.2 (w' · p) := by
  refine IsBigO.trans_isLittleO (g := fun p => ∑ v, dist (w v p) (w' v p)) (.of_bound' (.of_forall fun p => ?_))
    (IsLittleO.sum (s := Finset.univ) fun v _ => h v)
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg)]
  exact (sum_le_of_inj_lem_14 (S.A.res p.2).mass p.2 inj_lt_lem_28 (w · p) (w' · p) _).1

theorem convex_measure_eq_lem_3906 {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.ConvexMeasureNs1540 (y v)) :
    S.MatrixLinearExpansionNs (fun p => S.A.primeDef_126 p.2 (S.det_eq_lem_342 (y 0 p.1) (y 1 p.1) (y 2 p.1))) fun p =>
      primeDef_4 (K := AlgebraicClosure (ZMod p.2)) p.2 (MatrixLinearNs1366 _) (fun v => S.A.primeDef_126 p.2 (y v p.1))
        (0 : AlgebraicClosure (ZMod p.2)) := by
  refine convex_measure_eq_lem_6094 (((convex_measure_eventually_lem_36 (k := 1) (by norm_num) fun v => convex_measure_eq_lem_4348 (h v)).2).mono fun p hp => ?_)
  convert hp using 3
  exact core_arithmetic_eq_lem_4860 fun v => y v p.1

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
  obtain ⟨MatrixLinearNs1640, hIE⟩ := hE.disjoint_exists_lem_48
  choose q odd hq using fun i => convex_measure_le_lem_2184 (R.J i * (2 * R.P₀ i) ^ R.n)
  choose Iy h_step_hyp_15764 using fun v i => ((S.prime_eq_lem_232 (S.IsAbsPropPred2 Z v)).1.fin i).convex_measure_exists_lem_58
  let I i := MatrixLinearNs1640 i ∪ Finset.univ.biUnion fun v => Iy v i
  choose l₁ l₂ coeff_ne_zero_of_val_lem hd using fun i => disjoint_exists_lem_48 (q i) (I i)
  have pos : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.J i * (2 * R.P₀ i) ^ R.n :=
    (R.tendsto_abs_eventually_lem_2.eventually_gt_atTop 0).mono fun i h =>
      mul_pos h (pow_pos (mul_pos two_pos (Nat.cast_pos.2 (Nat.ceil_pos.2 (pow_pos h 10)))) _)
  have hq' := pos.mono fun i h => hq i h
  have mod : S.TensorLiouvilleNs16 q l₁ l₂ (11 * R.n + 2) := ⟨by positivity, by
    filter_upwards [hq', ConvexMeasureNs2052.log_eventually_lem_2 (hq'.mono fun i h => h.2.2), S.tendsto_log_eventually_lem_10] with i h hl val_fld_4140
    exact ⟨h.1, odd i, coeff_ne_zero_of_val_lem i, hl.trans (mul_le_mul_of_nonneg_left val_fld_4140.1 (by positivity))⟩⟩
  refine ⟨q, l₁, l₂, E, hE, hq'.mono fun i h => ⟨coeff_ne_zero_of_val_lem i, h.2⟩, ?_, ?_⟩
  · filter_upwards [hIE] with p hp
    exact MatrixLinearNs370.convex_measure_prop_of_disjoint_lem_2 hp convex_measure_prop_lem_56
      ((hd p.1).mono_left Finset.subset_union_left)
  · exact mod.primeCardDef (y := fun v => S.rep (S.IsAbsPropPred2 Z v)) (fun v => (S.prime_eq_lem_232 _).1) hd
      (fun i v => h_step_hyp_15764 v i (I i) ((Finset.subset_biUnion_of_mem (fun v => Iy v i) (Finset.mem_univ v)).trans
        Finset.subset_union_right))
      fun v => S.convex_measure_eq_of_log_lem_14 IsConvexMeasureExistsPred82 hz hE v

theorem tendsto_prime_eq_of_log_lem {Z : Fin 2 → convexMeasureDef_416} {z} (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) {E} (hE : R.ConvexMeasureNs1482 Z E) :
    Tendsto (fun p : ℕ × Nat.Primes => CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (primeDef_4 (K := AlgebraicClosure (ZMod p.2)) p.2 (MatrixLinearNs1366 _)
        (matrixLinearDef_1552 (S.ζ p) (E p)) (0 : AlgebraicClosure (ZMod p.2))) / S.lam p.1) R.primeDef_32
      (𝓝 (S.CoreArithmeticNs3092 (S.matrixLinearDef_14.ζ 1 (Z 0)) (S.matrixLinearDef_14.ζ 1 (Z 0 + Z 1)) (S.matrixLinearDef_14.ζ 1 (Z 1)))) := by
  have rep := fun v => S.prime_eq_lem_232 (S.IsAbsPropPred2 Z v)
  have lim : Tendsto (fun p : ℕ × Nat.Primes => CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (S.A.primeDef_126 p.2 (S.det_eq_lem_342 (S.rep (S.IsAbsPropPred2 Z 0) p.1)
      (S.rep (S.IsAbsPropPred2 Z 1) p.1) (S.rep (S.IsAbsPropPred2 Z 2) p.1))) / S.lam p.1) R.primeDef_32
      (𝓝 (S.CoreArithmeticNs3092 (S.IsAbsPropPred2 Z 0) (S.IsAbsPropPred2 Z 1) (S.IsAbsPropPred2 Z 2))) :=
    ((S.tendsto_eq_lem_454 (rep 0) (rep 1) (rep 2)).comp R.tendsto_eventually_lem_6).congr fun p => by
      simp only [Function.comp_apply, MatrixLinearNs110.convex_measure_eq_lem_3584]
  exact ((S.convex_measure_eq_lem_3906 (y := fun v => S.rep (S.IsAbsPropPred2 Z v)) fun v => (rep v).1).trans
    (S.convex_measure_eq_lem_154 fun v => S.convex_measure_eq_of_log_lem_14 IsConvexMeasureExistsPred82 hz hE v)).tendsto_eq_lem_524 lim

theorem log_eventually_lem_18 (hn : 0 < R.n) : ∀ (Z : Fin 2 → convexMeasureDef_416) z, R.ConvexMeasureNs52 Z z → (∀ α, 0 < R.matrix_linear_le_lem_4 (z α)) →
    (∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) →
    (2 * S.κ - 3 / 2 * S.κ₁) * R.n ≤ √(R.n * S.κ) * (2 * √(Real.log 2) + 2 * √(5 * (R.n * S.κ) -
      S.CoreArithmeticNs3092 (S.matrixLinearDef_14.ζ 1 (Z 0)) (S.matrixLinearDef_14.ζ 1 (Z 0 + Z 1)) (S.matrixLinearDef_14.ζ 1 (Z 1)) ^ 2)) := by
  intro Z z IsConvexMeasureExistsPred82 _ hz
  obtain ⟨q, l₁, l₂, E, hE, hq, hi, sum_ne_zero_of_abs_lem⟩ := S.convex_measure_eventually_of_log_lem IsConvexMeasureExistsPred82 hz
  set h0 : S.WittSubspaceNs26 := fun p => primeDef_4 (K := AlgebraicClosure (ZMod p.2)) p.2 (MatrixLinearNs1366 _) (matrixLinearDef_1552 (S.ζ p) (E p))
    (0 : AlgebraicClosure (ZMod p.2))
  set fs : S.WittSubspaceNs26 := fun p => convexMeasureDef_374 (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1)
  set e : ℕ × Nat.Primes → ℝ := fun p => dist (primeDef_4 (K := AlgebraicClosure (ZMod p.2)) p.2 (MatrixLinearNs1366 _)
    (fun v => matrixLinearDef_1552 (S.ζ p) (E p) v ⊞₂ IsMatrixLinearLePred (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) v)
    (0 : AlgebraicClosure (ZMod p.2))) (h0 p ⊞₂ fs p)
  set N : ℕ × Nat.Primes → ℝ := fun p => CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (h0 p)
  set g : ℕ × Nat.Primes → ℝ := fun p => √(1 / R.coeff_abs_eq_zero_lem p.1)
  set k : ℕ × Nat.Primes → ℝ := fun p => S.abs_ne_zero_lem_140 p.1 / (S.lam p.1 : ℝ) ^ 2
  have matrix_linear_mem_of_mvpoly_poly_lem_134 := R.tendsto_eventually_lem_6.eventually ((hq.and (R.tendsto_abs_eventually_lem_2.eventually_ge_atTop 2)).and
    ((S.log_eventually_lem_36 (by positivity) (ConvexMeasureNs2052.log_eventually_lem_2 (hq.mono fun i h => h.2.2))).and
      (S.tendsto_eq_lem_42.eventually_gt_atTop 0)))
  have ev : ∀ᶠ p in R.primeDef_32, (2 * k p - 3 / 2 * (S.val_fld_6636 p.1 / S.lam p.1)) * R.n ≤ √(R.n * k p) *
      (2 * √(Real.log 2) + 2 * (e p / S.lam p.1 + √(5 * (R.n * k p) - (N p / S.lam p.1) ^ 2))) +
      30 * (g p * √(R.n * k p) + g p) := by
    filter_upwards [S.convex_measure_prop_lem_1608, hE.1, hi, matrix_linear_mem_of_mvpoly_poly_lem_134, tendsto_comap.eventually R.prime_eventually_lem_12]
      with p hζ hu hind ⟨⟨⟨coeff_ne_zero_of_val_lem, h_step_hyp_27834, _⟩, core_arithmetic_eq_lem_9840⟩, ⟨matrixLinearDef_580, fL⟩, lp⟩ coreArithmeticDef_804
    have tensorPower := (R.matrix_linear_mem_lem_464 coreArithmeticDef_804 (by linarith)).2.2.2
    have pow : ((p.2 : ℕ) : ℝ) ^ R.n ≤ (2 * R.P₀ p.1) ^ R.n := by gcongr; exact_mod_cast tensorPower
    have one : (1 : ℝ) ≤ (2 * R.P₀ p.1) ^ R.n :=
      one_le_pow₀ (by exact_mod_cast (p.2.2.two_le.trans tensorPower).trans' (by norm_num))
    have norm_le_lem_540 : 2 ≤ q p.1 := by exact_mod_cast core_arithmetic_eq_lem_9840.trans ((le_mul_of_one_le_right (by linarith) one).trans h_step_hyp_27834)
    have hε : ((p.2 : ℕ) : ℝ) ^ R.n ≤ 1 / R.J p.1 * q p.1 := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith)]
      nlinarith
    have key := convex_measure_le_of_zmod_lem_162 hζ hu norm_le_lem_540 coeff_ne_zero_of_val_lem hind hε (one_div_le_one_div_of_le (by norm_num) core_arithmetic_eq_lem_9840) le_rfl
    have hP := convex_measure_prop_of_zmod_lem_264 hζ hu
    dsimp only at hP
    have core_arithmetic_eq_lem_20108 := log_le_lem_1244 (l := ((S.lam p.1 : ℝ≥0) : ℝ)) (e := e p) (N := N p) (by exact_mod_cast lp) matrixLinearDef_580 fL
      (key.trans (by
        gcongr
        calc _ ≤ e p + dist (h0 p ⊞₂ fs p) (tensorLiouvilleDef_20 (S.ζ p) (E p) ⊞₂ fs p) := dist_triangle _ _ _
          _ ≤ e p + dist (h0 p) (tensorLiouvilleDef_20 (S.ζ p) (E p)) := by
            gcongr
            exact (convex_measure_eq_lem_7224 _ _ _ _).trans_eq (by rw [dist_self, add_zero])
          _ ≤ _ := by gcongr; exact (le_abs_self _).trans (Real.abs_le_sqrt hP)))
    simpa only [NNReal.coe_natCast] using core_arithmetic_eq_lem_20108
  have kl : Tendsto k R.primeDef_32 (𝓝 S.κ) := S.tendsto_eq_fld_2.comp R.tendsto_eventually_lem_6
  have convexMeasureDef_662 : Tendsto g R.primeDef_32 (𝓝 0) := R.tendsto_eq_lem_272.comp R.tendsto_eventually_lem_6
  have sq := (kl.const_mul (R.n : ℝ)).sqrt
  have lhs := ((kl.const_mul 2).sub ((S.tendsto_eq_fld.comp R.tendsto_eventually_lem_6).const_mul (3 / 2))).mul_const (R.n : ℝ)
  have rhs := (sq.mul ((tendsto_const_nhds (x := 2 * √(Real.log 2))).add ((sum_ne_zero_of_abs_lem.tendsto_div_nhds_zero.add
    ((((kl.const_mul (R.n : ℝ)).const_mul 5).sub ((S.tendsto_prime_eq_of_log_lem IsConvexMeasureExistsPred82 hz hE).pow 2)).sqrt)).const_mul 2))).add
    (((convexMeasureDef_662.mul sq).add convexMeasureDef_662).const_mul 30)
  simpa only [zero_add, zero_mul, add_zero, mul_zero] using le_of_tendsto_of_tendsto lhs rhs ev
end ConvexMeasureNs30

end PlacedTensorLiouville.Heights
