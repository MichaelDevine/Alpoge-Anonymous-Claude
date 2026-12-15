module
public import Proofs.MatrixLinear.ConvexMeasureNs534ConvexMeasureNe

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs534
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {k : ℕ}

section ConvexMeasureNs544
variable (Λ : ConvexMeasureNs412 K)

theorem convex_measure_ne_zero_lem_76 (f : ℕ) : Λ.Q f ≠ 0 := (Λ.core_arithmetic_le_lem_6550 f).ne'
theorem convex_measure_eq_lem_4864 (f e : ℕ) : Λ.Q (f + e) = Λ.Q e * Λ.Q f := by
  simp only [ConvexMeasureNs412.Q, pow_add, Nat.cast_mul, mul_comm]
theorem convex_measure_eq_lem_6910 (f : ℕ) (x : CoreArithmeticNs2402 M) : Λ.Q f • (Λ.Q f)⁻¹ • x = x := smul_inv_smul₀ (convex_measure_ne_zero_lem_76 Λ f) x
theorem convex_measure_eq_lem_7272 (f : ℕ) (x : CoreArithmeticNs2402 M) : (Λ.Q f)⁻¹ • Λ.Q f • x = x := inv_smul_smul₀ (convex_measure_ne_zero_lem_76 Λ f) x

theorem abs_eq_lem_640 (f e : ℕ) (s : OnePoint K) : Λ.matrix_linear_exists_of_poly_lem (f + e) s = Λ.matrix_linear_exists_of_poly_lem f (Λ.matrix_linear_exists_of_poly_lem e s) := by
  simp [ConvexMeasureNs412.matrix_linear_exists_of_poly_lem, Function.iterate_add, OnePoint.map_comp]

theorem convex_measure_eq_lem_4830 (f e : ℕ) (s : OnePoint K) : Λ.up e (Λ.matrix_linear_exists_of_poly_lem (f + e) s) = Λ.matrix_linear_exists_of_poly_lem f s := by
  rw [add_comm, abs_eq_lem_640, ConvexMeasureNs412.abs_eq_lem_736]

def convexMeasureDef_408 (f : ℕ) : OnePoint K ↪ OnePoint K := ⟨Λ.matrix_linear_exists_of_poly_lem f, Function.LeftInverse.injective (Λ.abs_eq_lem_736
    f)⟩

def convexMeasureDef_462 (f : ℕ) (x : CoreArithmeticNs2402 M) : CoreArithmeticNs2402 M := (Λ.Q f)⁻¹ • convex_measure_eq_lem_3002 (f * Λ.q ^ f) (Λ.Q f • x)

def CoreArithmeticNs2422 (f : ℕ) (w : Fin k → CoreArithmeticNs2402 M) (R : ℕ) : Prop := ∀ v, ConvexMeasureNs836 (Λ.Q f • w v) R

theorem convex_measure_eq_lem_5720 (f : ℕ) (y : Fin k → CoreArithmeticNs2402 M) : CoreArithmeticNs2422 Λ f (fun v => convexMeasureDef_462 Λ f (y v)) (f * Λ.q ^ f) := by
  intro v
  simpa only [convexMeasureDef_462, convex_measure_eq_lem_6910] using convex_measure_eq_lem_1544 (f * Λ.q ^ f) (Λ.Q f • y v)

variable {Λ} in
theorem CoreArithmeticNs2422.lift {f R : ℕ} {w : Fin k → CoreArithmeticNs2402 M} (h : CoreArithmeticNs2422 Λ f w R) (e : ℕ) : CoreArithmeticNs2422 Λ (f + e) w (Λ.q ^
    e * R) := by
  intro v
  rw [convex_measure_eq_lem_4864, mul_smul]
  exact (h v).smul (Λ.q ^ e)

theorem convex_measure_le_lem_1422 (f : ℕ) (x : CoreArithmeticNs2402 M) : dist x (convexMeasureDef_462 Λ f x) ≤ √M.mass_2 / Λ.Q f + dist x (x.convex_measure_le_lem_8 f) := by
  have hQ := convex_measure_ne_zero_lem_76 Λ f
  have hc : ((f * Λ.q ^ f : ℕ) : ℝ≥0) = Λ.Q f * f := by rw [ConvexMeasureNs412.Q]; push_cast; ring
  rw [add_comm]
  refine (dist_triangle x (x.convex_measure_le_lem_8 f) _).trans (add_le_add le_rfl ?_)
  rw [convexMeasureDef_462, convex_measure_eq_lem_3002, hc, FilteredRingGrading.convex_measure_lt_lem_384 hQ]
  nth_rw 1 [← inv_smul_smul₀ hQ (x.convex_measure_le_lem_8 f)]
  rw [CoreArithmeticNs3666.tensor_liouville_eq_lem_858, NNReal.coe_inv, div_eq_inv_mul]
  gcongr
  exact (FilteredRingGrading.convex_measure_le_lem_3330 one_pos _).trans_eq (one_mul _)

variable [Infinite K]

def sum_exists_of_lin_indep_lem (f : ℕ) (nd : Fin k ↪ OnePoint K) (w : Fin k → CoreArithmeticNs2402 M) (R : ℕ) (s : OnePoint K) : CoreArithmeticNs2402 M :=
  (Λ.Q f)⁻¹ • IsArtinGaloisEqZeroPred12 (nd.trans (convexMeasureDef_408 Λ f)) (fun v => Λ.Q f • w v) R (Λ.matrix_linear_exists_of_poly_lem f s)

def convexMeasureDef_512 (nd : Fin k ↪ OnePoint K) (y : Fin k → CoreArithmeticNs2402 M) (s : OnePoint K) (f : ℕ) : CoreArithmeticNs2402 M :=
  sum_exists_of_lin_indep_lem Λ f nd y (f * Λ.q ^ f) s

theorem convex_measure_eq_lem_1770 (nd : Fin k ↪ OnePoint K) (y : Fin k → CoreArithmeticNs2402 M) (s : OnePoint K) (f : ℕ) :
    convexMeasureDef_512 Λ nd y s f = sum_exists_of_lin_indep_lem Λ f nd (fun v => convexMeasureDef_462 Λ f (y v)) (f * Λ.q ^ f) s := by
  simp only [convexMeasureDef_512, sum_exists_of_lin_indep_lem]
  rw [← artin_galois_eq_lem_7720 _ _ _ _ (matrix_linear_eq_lem_14106 _ (fun v => Λ.Q f • convexMeasureDef_462 Λ f (y v)) _) (artin_galois_eq_zero_lem_36 _ _ _)]
  · rfl
  intro v
  simpa only [matrix_linear_eq_lem_14106, convexMeasureDef_462, convex_measure_eq_lem_6910] using (convex_measure_eq_lem_1544 _ (Λ.Q f • y v)).convex_measure_eq_lem_3002

variable {Λ} in
theorem sum_le_lem_940 {f R R' : ℕ} {w w' : Fin k → CoreArithmeticNs2402 M} (h : CoreArithmeticNs2422 Λ f w R) (h' : CoreArithmeticNs2422 Λ f w' R')
    (nd : Fin k ↪ OnePoint K) (s : OnePoint K) :
    dist (sum_exists_of_lin_indep_lem Λ f nd w R s) (sum_exists_of_lin_indep_lem Λ f nd w' R' s) ≤ ∑ v, dist (w v) (w' v) := by
  simp only [sum_exists_of_lin_indep_lem]
  rw [CoreArithmeticNs3666.tensor_liouville_eq_lem_858, NNReal.coe_inv]
  grw [sum_le_lem_440]
  apply le_of_eq
  simp only [Finset.mul_sum, (h _).convex_measure_eq_lem_3002, (h' _).convex_measure_eq_lem_3002, CoreArithmeticNs3666.tensor_liouville_eq_lem_858, ← mul_assoc,
    inv_mul_cancel₀ (NNReal.coe_ne_zero.2 (convex_measure_ne_zero_lem_76 Λ f)), one_mul]
end ConvexMeasureNs544

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

local notation "Λ" => ConvexMeasureNs412.convexMeasureDef_12 K p

omit [Infinite K] in
theorem tendsto_eq_lem_176 (f : ℕ) : (Λ).Q f = (p : ℝ≥0) ^ f := by
  simp [ConvexMeasureNs412.Q, ConvexMeasureNs412.convexMeasureDef_12]

omit [Infinite K] in
theorem tendsto_prime_eq_lem_10 : Tendsto (fun f => ((Λ).Q f : ℝ)) atTop atTop := by
  simp only [tendsto_eq_lem_176, NNReal.coe_pow, NNReal.coe_natCast]
  exact tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt)

omit [Infinite K] in
theorem tendsto_eq_lem_188 (x : CoreArithmeticNs2402 M) : Tendsto (fun f => convexMeasureDef_462 Λ f x) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun f => (dist_comm _ _).trans_le (convex_measure_le_lem_1422 _ f x)) ?_
  simpa using (tendsto_const_nhds (x := √M.mass_2)).div_atTop (tendsto_prime_eq_lem_10 (K := K) p)
    |>.add (FilteredRingGrading.tendsto_abs_integral_eq_lem_2 x)

variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → CoreArithmeticNs2402 M) (s : OnePoint K)
variable {p}

theorem convex_measure_eq_lem_3662 {f R : ℕ} {w : Fin k → CoreArithmeticNs2402 M} (h : CoreArithmeticNs2422 Λ f w R) (e : ℕ) :
    sum_exists_of_lin_indep_lem Λ (f + e) nd w (p ^ e * R) s = sum_exists_of_lin_indep_lem Λ f nd w R s := by
  have hQ : (Λ).Q e = (p : ℝ≥0) ^ e := tendsto_eq_lem_176 p e
  simp only [sum_exists_of_lin_indep_lem]
  rw [artin_galois_eq_lem_3466 (p := p) (e := e) (nd := nd.trans (convexMeasureDef_408 Λ f)) (y := fun v => (Λ).Q f • w v) (R := R)
      (matrix_linear_eq_zero_lem_434 := nd.trans (convexMeasureDef_408 Λ (f + e))) (h := fun v => (convex_measure_eq_lem_4830 _ f e (nd v)).symm),
    convex_measure_eq_lem_4830, convex_measure_eq_lem_4864, ← hQ, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (convex_measure_ne_zero_lem_76 _ e),
    mul_one]
  intro v
  rw [(h v).convex_measure_eq_lem_3002, convex_measure_eq_lem_4864, mul_smul, hQ]
  exact_mod_cast ((h v).smul (p ^ e)).convex_measure_eq_lem_3002

theorem sum_le_lem_570 {f f' R R' : ℕ} {w w' : Fin k → CoreArithmeticNs2402 M} (h : CoreArithmeticNs2422 Λ f w R) (h' : CoreArithmeticNs2422 Λ f' w' R') :
    dist (sum_exists_of_lin_indep_lem Λ f nd w R s) (sum_exists_of_lin_indep_lem Λ f' nd w' R' s) ≤ ∑ v, dist (w v) (w' v) := by
  rw [← convex_measure_eq_lem_3662 nd s h f', ← convex_measure_eq_lem_3662 nd s h' f, add_comm f' f]
  exact sum_le_lem_940 (h.lift f') (add_comm f' f ▸ h'.lift f) nd s

theorem sum_le_lem_198 (f f' : ℕ) :
    dist (convexMeasureDef_512 Λ nd y s f) (convexMeasureDef_512 Λ nd y' s f') ≤ ∑ v, dist (convexMeasureDef_462 Λ f (y v)) (convexMeasureDef_462 Λ f' (y' v)) := by
  rw [convex_measure_eq_lem_1770, convex_measure_eq_lem_1770]
  exact sum_le_lem_570 nd s (convex_measure_eq_lem_5720 _ f y) (convex_measure_eq_lem_5720 _ f' y')

theorem convex_measure_eq_lem_5744 : CauchySeq (convexMeasureDef_512 Λ nd y s) := by
  have hu := tendsto_finsetSum Finset.univ fun v _ =>
    tendsto_iff_dist_tendsto_zero.1 (tendsto_eq_lem_188 p (y v))
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (gt_mem_nhds (a := ε / 2) (by simpa)))
  refine ⟨N, fun n hn => (sum_le_lem_198 nd y y s n N).trans_lt ?_⟩
  refine (Finset.sum_le_sum fun v _ => dist_triangle_right _ _ (y v)).trans_lt ?_
  rw [Finset.sum_add_distrib]
  linarith [hN n hn, hN N le_rfl]

variable (p) in
def convexMeasureDef_170 : CoreArithmeticNs2402 M :=
  haveI : Nonempty (CoreArithmeticNs2402 M) := ⟨0⟩
  limUnder atTop (convexMeasureDef_512 Λ nd y s)

variable (p) in
theorem tendsto_eq_lem_410 : Tendsto (convexMeasureDef_512 Λ nd y s) atTop (𝓝 (convexMeasureDef_170 p nd y s)) :=
  (convex_measure_eq_lem_5744 nd y s).tendsto_limUnder

theorem sum_le_lem_1124 {f R : ℕ} {w : Fin k → CoreArithmeticNs2402 M} (h : CoreArithmeticNs2422 Λ f w R) :
    dist (convexMeasureDef_170 p nd y s) (sum_exists_of_lin_indep_lem Λ f nd w R s) ≤ ∑ v, dist (y v) (w v) := by
  refine le_of_tendsto_of_tendsto' ((tendsto_eq_lem_410 p nd y s).dist tendsto_const_nhds)
    (tendsto_finsetSum _ fun v _ => (tendsto_eq_lem_188 p (y v)).dist tendsto_const_nhds) fun g => ?_
  rw [convex_measure_eq_lem_1770]
  exact sum_le_lem_570 nd s (convex_measure_eq_lem_5720 _ g y) h

theorem sum_le_lem_1184 {f R : ℕ} {w : Fin k → CoreArithmeticNs2402 M} (h : CoreArithmeticNs2422 Λ f w
    R) : convexMeasureDef_170 p nd w s = sum_exists_of_lin_indep_lem Λ f nd w R s :=
  dist_le_zero.1 ((sum_le_lem_1124 nd w s h).trans_eq (by simp))

variable (p)

theorem tendsto_sum_le_lem : dist (convexMeasureDef_170 p nd y s) (convexMeasureDef_170 p nd y' s) ≤ ∑ v, dist (y v) (y' v) :=
  le_of_tendsto_of_tendsto' ((tendsto_eq_lem_410 p nd y s).dist (tendsto_eq_lem_410 p nd y' s))
    (tendsto_finsetSum _ fun v _ => (tendsto_eq_lem_188 p (y v)).dist (tendsto_eq_lem_188 p (y' v)))
    fun f => sum_le_lem_198 nd y y' s f f

theorem tendsto_eq_lem_488 {α : Type*} {l : Filter α} {w : α → Fin k → CoreArithmeticNs2402 M} {y : Fin k → CoreArithmeticNs2402 M}
    (h : ∀ v, Tendsto (w · v) l (𝓝 (y v))) : Tendsto (fun n => convexMeasureDef_170 p nd (w n) s) l (𝓝 (convexMeasureDef_170 p nd y
        s)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => tendsto_sum_le_lem p nd (w n) y s) ?_
  simpa using tendsto_finsetSum Finset.univ fun v _ => tendsto_iff_dist_tendsto_zero.1 (h v)

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs534
