module
public import Proofs.ConvexMeasure.HeightsWittSubspaceNs26Part2
public import Proofs.TensorLiouville.TensorLiouvilleNs26PrimeLtFinPart2
public import Proofs.CoreArithmetic.TensorLiouvilleNs26OnlyPart2
import Proofs.CoreArithmetic.CoreArithmeticNs1618TendstoEventually44Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMapConvexMeasureEq

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.TensorLiouvilleNs26
open CoreArithmeticNs3666
variable {R : ConvexMeasureNs2052} {S : ConvexMeasureNs30 R} {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem convex_measure_prop_of_prime_lem_50 {w w' : S.WittSubspaceNs26} {e : ℕ × Nat.Primes →
    ℝ} (he : e =o[R.primeDef_32] fun p => (S.lam p.1 : ℝ))
    (h : ∀ᶠ p in R.primeDef_32, dist (w p) (w' p) ≤ e p) : S.MatrixLinearExpansionNs w w' := by
  refine isLittleO_iff.2 fun c hc => ?_
  filter_upwards [h, isLittleO_iff.1 he hc] with p hp hp'
  rw [Real.norm_of_nonneg dist_nonneg]
  exact hp.trans ((Real.le_norm_self _).trans hp')

theorem convex_measure_prop_lem_824 {w₁ w₂ v₁ v₂ : S.WittSubspaceNs26} (h : S.MatrixLinearExpansionNs w₁ w₂) (h' : S.MatrixLinearExpansionNs v₁ v₂) :
    S.MatrixLinearExpansionNs (fun p => w₁ p ⊞₂ v₁ p) fun p => w₂ p ⊞₂ v₂ p :=
  convex_measure_prop_of_prime_lem_50 (IsLittleO.add h h') (.of_forall fun _ => convex_measure_eq_lem_7224 _ _ _ _)

theorem convex_measure_eq_lem_1880 {Z : Unit → convexMeasureDef_416} {E E'} (h : R.ConvexMeasureNs1482 Z E) (h' : R.ConvexMeasureNs1482 Z E') (a) :
    S.MatrixLinearExpansionNs (fun p => S.ζ p (E p) a) fun p => S.ζ p (E' p) a := by
  have lim := ((tendsto_eq_lem_440 h h').sqrt.const_mul (4 * ∑ j, (a ((), j) : ℝ)))
  rw [Real.sqrt_zero, mul_zero] at lim
  refine convex_measure_prop_of_prime_lem_50 (((isLittleO_one_iff ℝ).2 lim).mul_isBigO (isBigO_refl (fun p => (S.lam p.1 :
      ℝ)) _)
    |>.congr_right fun _ => one_mul _) ?_
  filter_upwards [S.convex_measure_prop_lem_1608, h.1, h'.1] with p hz u u'
  refine (hz.mod (E p ()) (E' p ()) a (witt_subspace_eq_of_zmod_lem_30 u) (witt_subspace_eq_of_zmod_lem_30 u')).trans_eq ?_
  push_cast
  ring

variable {E : ∀ p : ℕ × Nat.Primes, σ → towerBound → ZMod ((p.2 : ℕ) ^ R.n)}

theorem tendsto_sum_eq_lem_10 (hE : ∀ᶠ p in R.primeDef_32, MatrixLinearNs1134 fun ω α => E p α ω) (a b) :
    Tendsto (fun p => CoreArithmeticNs3666.tensorLiouvilleDef_126 (S.ζ p (E p) a) (S.ζ p (E p) b) / (S.lam p.1 : ℝ) ^ 2) R.primeDef_32
      (𝓝 (∑ x, ∑ y, (a x : ℝ) * matrixMatrixDef_4 σ R.n S.κ x y * b y)) := by
  have sum (κ : ℝ) : ∑ x, ∑ y, (a x : ℝ) * matrixMatrixDef_4 σ R.n κ x y * b y =
      (∑ x, ∑ y, (a x : ℝ) * matrixMatrixDef_4 σ R.n 1 x y * b y) * κ := by
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [core_arithmetic_eq_lem_4392 σ R.n κ x y]
    ring
  rw [sum S.κ]
  refine ((S.tendsto_eq_fld_2.comp R.tendsto_eventually_lem_6).const_mul _).congr' ?_
  filter_upwards [S.convex_measure_prop_lem_1608, hE] with p hz u
  rw [Function.comp_apply, hz.gram _ a b u, sum (S.abs_ne_zero_lem_140 p.1), mul_div_assoc]

theorem tendsto_eventually_lem_46 : ∀ᶠ p in R.primeDef_32, (0 : ℝ) < S.lam p.1 :=
  ((CoreArithmeticNs1618.tendsto_eventually_lem_44 S).comp R.tendsto_eventually_lem_6).eventually_gt_atTop 0

theorem convex_measure_eventually_lem_40 (hE : ∀ᶠ p in R.primeDef_32, MatrixLinearNs1134 fun ω α => E p α ω) (a) :
    ∃ c : ℝ, ∀ᶠ p in R.primeDef_32, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (S.ζ p (E p) a) ≤ c * S.lam p.1 := by
  set L := ∑ x, ∑ y, (a x : ℝ) * matrixMatrixDef_4 σ R.n S.κ x y * a y
  refine ⟨√(L + 1), ?_⟩
  filter_upwards [(tendsto_sum_eq_lem_10 hE a a).eventually (gt_mem_nhds (lt_add_one L)), tendsto_eventually_lem_46 (S :=
      S)]
    with p hp pos
  rw [div_lt_iff₀ (pow_pos pos 2), CoreArithmeticNs3666.tensorLiouvilleDef_126, dist_self] at hp
  have one : 0 ≤ L + 1 := by nlinarith [sq_nonneg (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (S.ζ p (E p) a)), pow_pos pos 2]
  refine (pow_le_pow_iff_left₀ (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt one]
  linarith

theorem matrix_linear_eq_lem_11928 {y : ℕ → S.A.M.F} (adm : S.ConvexMeasureNs1540 y) (hE : ∀ᶠ p in R.primeDef_32,
    MatrixLinearNs1134 fun ω α => E p α ω) {a}
    (sum_ne_zero_of_abs_lem : S.MatrixLinearExpansionNs (fun p => S.A.primeDef_126 p.2 (y p.1)) fun p => S.ζ p (E p) a) : ∃ x : S.X,
        S.CoreArithmeticNs42 y x.1 := by
  obtain ⟨c, hc⟩ := convex_measure_eventually_lem_40 (S := S) hE a
  have close (ε : ℝ) (hε : 0 < ε) := prime_lt_of_fin_place_lem (hc.and ((isLittleO_iff.1 sum_ne_zero_of_abs_lem hε).and
    ((tendsto_eventually_lem_46 (S := S)).and (S.convex_measure_prop_lem_1608.and hE))))
  obtain ⟨x, rep⟩ := adm.core_arithmetic_exists_of_abs_lem ⟨c + 1, (close 1 one_pos).mono fun i ⟨P, hn, hd, _⟩ => by
    rw [← MatrixLinearNs110.convex_measure_eq_lem_3584 P, add_mul, one_mul]
    rw [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul] at hd
    exact (dist_triangle _ (S.ζ (i, P) (E (i, P)) a) 0).trans (by unfold CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem at hn; linarith)⟩
  refine ⟨⟨x, rep.core_arithmetic_prop_of_prime_lem_8 fun ε hε => ?_⟩, rep⟩
  set A : ℝ≥0 := (4 * c ^ 2 / ε).toNNReal + 1
  have hA : (0 : ℝ) < A := by positivity
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : 2 * c ^ 2 / A ≤ ε / 2 := by
    have : 4 * c ^ 2 / ε ≤ A := by
      simp only [A, NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal']
      linarith [le_max_left (4 * c ^ 2 / ε) 0]
    rw [div_le_iff₀ hε] at this
    rw [div_le_iff₀ hA]
    linarith
  refine ⟨A, (close (ε / 4) (by positivity)).mono fun i ⟨P, hn, hd, pos, hz, u⟩ => ?_⟩
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg pos.le] at hd
  rw [FilteredRingGrading.convex_measure_eq_lem_3606 (MatrixLinearNs110.convex_measure_eq_lem_7070 P (y i)).symm]
  have tail := core_arithmetic_le_lem_6538 hz u a (A := A) (t :=
      S.lam i) (by exact_mod_cast hA) (by exact_mod_cast pos)
    (by rw [NNReal.coe_natCast]; exact hn)
  rw [NNReal.coe_natCast] at tail
  have := mul_le_mul_of_nonneg_right matrix_linear_mem_of_mvpoly_poly_lem_134 pos.le
  linarith [core_arithmetic_le_lem_982 (S.A.primeDef_126 P (y i)) (S.ζ (i, P) (E (i, P)) a) (A * S.lam i)]

end PlacedTensorLiouville.Heights.TensorLiouvilleNs26
