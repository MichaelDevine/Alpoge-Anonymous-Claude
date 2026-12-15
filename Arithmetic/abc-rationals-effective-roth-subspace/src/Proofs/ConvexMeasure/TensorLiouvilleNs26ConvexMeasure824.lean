module

public import Proofs.ConvexMeasure.HeightsWittSubspaceNs26
public import Proofs.TensorLiouville.TensorLiouvilleNs26PrimeLtFin
public import Proofs.CoreArithmetic.TensorLiouvilleNs26Only
import Proofs.CoreArithmetic.CoreArithmeticNs1618TendstoEventually44
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMapConvexMeasure1792

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.TensorLiouvilleNs26
open CoreArithmeticNs3666
variable {R : ConvexMeasureNs2052} {S : ConvexMeasureNs30 R} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem convex_measure_prop_lem_824 {w₁ w₂ v₁ v₂ : S.WittSubspaceNs26} (h : S.MatrixLinearExpansionNs w₁ w₂) (h' : S.MatrixLinearExpansionNs v₁ v₂) :
    S.MatrixLinearExpansionNs (fun p => w₁ p ⊞₂ v₁ p) fun p => w₂ p ⊞₂ v₂ p :=
  IsBigO.trans_isLittleO (.of_bound' (.of_forall fun _ =>
    (Real.norm_of_nonneg dist_nonneg).trans_le ((CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans (le_abs_self _)))) (h.add h')

theorem convex_measure_eq_lem_1880 {Z : Unit → convexMeasureDef_416} {E E'} (h : R.ConvexMeasureNs1482 Z E) (h' : R.ConvexMeasureNs1482 Z E') (a) :
    S.MatrixLinearExpansionNs (fun p => S.ζ p (E p) a) fun p => S.ζ p (E' p) a := by
  have root : (fun p => √(MatrixLinearNs370.H fun ω => E p () ω - E' p () ω)) =o[R.primeDef_32] fun _ => (1 : ℝ) :=
    (isLittleO_one_iff ℝ).2 (by simpa using (tendsto_eq_lem_440 h h').sqrt)
  have bound := ((isBigO_refl (fun p : ℕ × Nat.Primes => (S.lam p.1 : ℝ)) R.primeDef_32).const_mul_left
    (4 * ∑ j, a ((), j) : ℝ≥0)).mul_isLittleO root
  refine IsBigO.trans_isLittleO (.of_bound' ?_) (by simpa only [mul_one] using bound)
  filter_upwards [S.convex_measure_prop_lem_1608, h.1, h'.1] with p hζ hE h_exp_le_hyp_114
  refine (Real.norm_of_nonneg dist_nonneg).trans_le (le_trans ?_ (le_abs_self _))
  refine (hζ.mod _ _ a (witt_subspace_eq_of_zmod_lem_30 hE) (witt_subspace_eq_of_zmod_lem_30 h_exp_le_hyp_114)).trans_eq ?_
  push_cast
  ring

variable {E : ∀ p : ℕ × Nat.Primes, σ → towerBound → ZMod ((p.2 : ℕ) ^ R.n)}

theorem tendsto_sum_eq_lem_10 (hE : ∀ᶠ p in R.primeDef_32, MatrixLinearNs1134 fun ω α => E p α ω) (a b) :
    Tendsto (fun p => CoreArithmeticNs3666.tensorLiouvilleDef_126 (S.ζ p (E p) a) (S.ζ p (E p) b) / (S.lam p.1 : ℝ) ^ 2) R.primeDef_32
      (𝓝 (∑ x, ∑ y, (a x : ℝ) * matrixMatrixDef_4 σ R.n S.κ x y * b y)) := by
  have factor : ∀ κ : ℝ, ∑ x, ∑ y, (a x : ℝ) * matrixMatrixDef_4 σ R.n κ x y * b y =
      (∑ x, ∑ y, (a x : ℝ) * matrixMatrixDef_4 σ R.n 1 x y * b y) * κ := fun κ => by
    simp only [Finset.sum_mul, core_arithmetic_eq_lem_4392 σ R.n κ]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [factor]
  refine ((S.tendsto_eq_fld_2.comp R.tendsto_eventually_lem_6).const_mul _).congr' ?_
  filter_upwards [S.convex_measure_prop_lem_1608, hE] with p hζ hp
  rw [hζ.gram _ a b hp, factor (S.abs_ne_zero_lem_140 p.1), mul_div_assoc, Function.comp_apply]

theorem tendsto_eventually_lem_46 : ∀ᶠ p in R.primeDef_32, (0 : ℝ) < S.lam p.1 :=
  (R.tendsto_eventually_lem_6.eventually (CoreArithmeticNs1618.convex_measure_eventually_lem_86 S)).mono fun _ h => one_pos.trans_le h

theorem convex_measure_eventually_lem_40 (hE : ∀ᶠ p in R.primeDef_32, MatrixLinearNs1134 fun ω α => E p α ω) (a) :
    ∃ c : ℝ, ∀ᶠ p in R.primeDef_32, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (S.ζ p (E p) a) ≤ c * S.lam p.1 := by
  refine ⟨√(∑ x, ∑ y, (a x : ℝ) * matrixMatrixDef_4 σ R.n S.κ x y * a y + 1), ?_⟩
  filter_upwards [(tendsto_sum_eq_lem_10 hE a a).eventually_le_const (lt_add_one _), tendsto_eventually_lem_46 (S := S)] with p hp pos
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, ← div_pow] at hp
  exact (div_le_iff₀ pos).1 (Real.le_sqrt_of_sq_le hp)

theorem matrix_linear_eq_lem_11928 {y : ℕ → S.A.M.F} (adm : S.ConvexMeasureNs1540 y) (hE : ∀ᶠ p in R.primeDef_32, MatrixLinearNs1134 fun ω α => E p α ω) {a}
    (sum_ne_zero_of_abs_lem : S.MatrixLinearExpansionNs (fun p => S.A.primeDef_126 p.2 (y p.1)) fun p => S.ζ p (E p) a) : ∃ x : S.X, S.CoreArithmeticNs42 y x.1 := by
  obtain ⟨c, hc⟩ := convex_measure_eventually_lem_40 (S := S) hE a
  obtain ⟨x, rep⟩ := adm.core_arithmetic_exists_of_abs_lem ⟨1 + c, by
    filter_upwards [prime_lt_of_fin_place_lem (hc.and (sum_ne_zero_of_abs_lem.def one_pos))] with i ⟨P, h₁, h₂⟩
    rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast] at h₂
    rw [← MatrixLinearNs110.convex_measure_eq_lem_3584 P, add_mul]
    exact (dist_triangle _ _ _).trans (add_le_add h₂ h₁)⟩
  refine ⟨⟨x, rep.core_arithmetic_prop_of_prime_lem_8 fun ε hε => ?_⟩, rep⟩
  obtain ⟨A, hA⟩ := exists_nat_gt (2 * c ^ 2 / (ε / 3))
  have pos : (0 : ℝ) < A := lt_of_le_of_lt (by positivity) hA
  have small : 2 * c ^ 2 / A ≤ ε / 3 := by
    rw [div_lt_iff₀ (by positivity)] at hA
    rw [div_le_iff₀ pos]
    linarith
  refine ⟨A, ?_⟩
  filter_upwards [prime_lt_of_fin_place_lem ((S.convex_measure_prop_lem_1608.and hE).and
    ((hc.and (sum_ne_zero_of_abs_lem.def (show 0 < ε / 3 by positivity))).and (tendsto_eventually_lem_46 (S := S))))] with i ⟨P, ⟨hζ, hu⟩, ⟨h₁, h₂⟩, h₃⟩
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast] at h₂
  have tail := core_arithmetic_le_lem_6538 hζ hu a (A := A) (t := S.lam i) (by exact_mod_cast pos) (by exact_mod_cast h₃) h₁
  have move := core_arithmetic_le_lem_982 (S.A.primeDef_126 P (y i)) (S.ζ (i, P) (E (i, P)) a) (A * S.lam i)
  rw [FilteredRingGrading.convex_measure_eq_lem_3606 (MatrixLinearNs110.convex_measure_eq_lem_7070 P (y i))] at move
  have := mul_le_mul_of_nonneg_right small h₃.le
  push_cast at tail
  linarith

end PlacedTensorLiouville.Heights.TensorLiouvilleNs26
