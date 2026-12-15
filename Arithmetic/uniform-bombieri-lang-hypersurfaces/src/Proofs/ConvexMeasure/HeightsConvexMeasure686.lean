module

public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1540
public import Proofs.ConvexMeasure.HeightsCardEventually6
import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLe
import Proofs.CoreArithmetic.CoreArithmeticNs1618TendstoEventually44

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights

open CoreArithmeticNs3666 CoreArithmeticNs1618
namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R)
abbrev convexMeasureDef_686 := PlacedTensorLiouville.Heights.convexMeasureDef_686 R S.lam S.A
abbrev ConvexMeasureNs1540 := PlacedTensorLiouville.Heights.ConvexMeasureNs1540 S.d R S.lam
abbrev CoreArithmeticNs42 := PlacedTensorLiouville.Heights.CoreArithmeticNs42 S.d R S.lam
abbrev ConvexMeasureCalculusNs := PlacedTensorLiouville.Heights.ConvexMeasureCalculusNs S.d R S.lam
abbrev ArtinGaloisNs2378 := PlacedTensorLiouville.Heights.ArtinGaloisNs2378 S.d R S.lam
abbrev IsPrimeAbsExistsPred2 := PlacedTensorLiouville.Heights.IsPrimeAbsExistsPred2 S.d R S.lam
def ht (y : ℕ → S.A.M.F) : ℝ := tendstoDef_26 R.U fun i => S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i)

theorem abs_eventually_lem_2 (g : ProjectiveVarieties) (i : ℕ) : LipschitzWith 1 fun y : S.A.M.F => g i • y :=
  (S.A.toConvexMeasureNs210.convex_measure_eq_lem_2734 (g i)).lipschitzWith
theorem convex_measure_eq_zero_lem_490 (g : ProjectiveVarieties) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (g i • (0 : S.A.M.F)) 0 ≤ C :=
  ⟨0, .of_forall fun i => by rw [ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_zero_lem_490, dist_self, mul_zero]⟩
def convexMeasureDef_390 (g : ProjectiveVarieties) : S.convexMeasureDef_686 → S.convexMeasureDef_686 := (TensorLiouvilleNs162.convex_measure_eq_lem_2872 (fun i y => g i • y) 1 (S.abs_eventually_lem_2 g) (S.convex_measure_eq_zero_lem_490 g)).choose
theorem abs_integral_eq_lem_10 (a : ℝ≥0) (i : ℕ) : LipschitzWith 1 fun y : S.A.M.F => (y.convex_measure_le_lem_8 (a * S.lam i)).matrix_linear_eq_lem_3254 :=
  .of_dist_le_mul fun y z => (FilteredRingGrading.abs_le_lem_1176 (convex_measure_eq_lem_1214 S.A) _ _).trans ((FilteredRingGrading.abs_integral_eq_lem_10 _).dist_le_mul y z)
theorem abs_eq_zero_lem_132 (a : ℝ≥0) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (((0 : S.A.M.F).convex_measure_le_lem_8 (a * S.lam i)).matrix_linear_eq_lem_3254) 0 ≤ C :=
  ⟨0, .of_forall fun i => by rw [CoreArithmeticNs1618.abs_eq_zero_lem_132, FilteredRingGrading.convex_measure_eq_zero_lem_720, dist_self, mul_zero]⟩
def convexMeasureDef_188 (a : ℝ≥0) : S.convexMeasureDef_686 → S.convexMeasureDef_686 :=
  (TensorLiouvilleNs162.convex_measure_eq_lem_2872 (fun i y => (y.convex_measure_le_lem_8 (a * S.lam i)).matrix_linear_eq_lem_3254) 1 (S.abs_integral_eq_lem_10 a) (S.abs_eq_zero_lem_132 a)).choose

private abbrev CoreArithmeticNs228 := TensorLiouvilleNs184 R.U (fun _ => S.A.M.F) (fun _ => 0) fun i => 1 / (S.lam i : ℝ)

private theorem convex_measure_eq_zero_lem_28 (g : ProjectiveVarieties) : LipschitzWith 1 (S.convexMeasureDef_390 g) :=
  (TensorLiouvilleNs162.convex_measure_eq_lem_2872 _ 1 (S.abs_eventually_lem_2 g) (S.convex_measure_eq_zero_lem_490 g)).choose_spec.1

private def CoreArithmeticNs228.map {S : ConvexMeasureNs30 R} (f : ℕ → S.A.M.F → S.A.M.F) (IsSumZmodLePred8 : ∀ i, LipschitzWith 1 (f i))
    (zero : ∀ i, f i 0 = 0) (p : S.CoreArithmeticNs228) : S.CoreArithmeticNs228 :=
  ⟨fun i => f i (p.val i), p.bdd.imp fun _ h => h.mono fun i hi => le_trans
    (mul_le_mul_of_nonneg_left (by simpa [zero] using (IsSumZmodLePred8 i).dist_le_mul (p.val i) 0) (abs_nonneg _)) hi⟩
private def CoreArithmeticNs228.matrix_linear_eq_lem_120 {S : ConvexMeasureNs30 R} (g : ProjectiveVarieties) : S.CoreArithmeticNs228 → S.CoreArithmeticNs228 :=
  CoreArithmeticNs228.map (fun i y => g i • y) (S.abs_eventually_lem_2 g) fun i => S.A.toConvexMeasureNs210.convex_measure_eq_zero_lem_490 (g i)
private def CoreArithmeticNs228.convex_measure_le_lem_8 {S : ConvexMeasureNs30 R} (a : ℝ≥0) : S.CoreArithmeticNs228 → S.CoreArithmeticNs228 :=
  CoreArithmeticNs228.map (fun i y => (y.convex_measure_le_lem_8 (a * S.lam i)).matrix_linear_eq_lem_3254) (S.abs_integral_eq_lem_10 a) fun i => by rw [CoreArithmeticNs1618.abs_eq_zero_lem_132, FilteredRingGrading.convex_measure_eq_zero_lem_720]

private theorem convex_measure_eq_lem_3228 (g : ProjectiveVarieties) (p : S.CoreArithmeticNs228) : S.convexMeasureDef_390 g (TensorLiouvilleNs162.mk p) = TensorLiouvilleNs162.mk (p.matrix_linear_eq_lem_120 g) :=
  (TensorLiouvilleNs162.convex_measure_eq_lem_2872 _ 1 (S.abs_eventually_lem_2 g) (S.convex_measure_eq_zero_lem_490 g)).choose_spec.2 p _ fun _ => rfl
private theorem tendsto_eq_lem_58 (a : ℝ≥0) (p : S.CoreArithmeticNs228) : S.convexMeasureDef_188 a (TensorLiouvilleNs162.mk p) = TensorLiouvilleNs162.mk (p.convex_measure_le_lem_8 a) :=
  (TensorLiouvilleNs162.convex_measure_eq_lem_2872 _ 1 (S.abs_integral_eq_lem_10 a) (S.abs_eq_zero_lem_132 a)).choose_spec.2 p _ fun _ => rfl

variable {S} {x z : S.convexMeasureDef_686} {y y' : ℕ → S.A.M.F}
private theorem CoreArithmeticNs228.tendsto_eq_lem_554 (p q : S.CoreArithmeticNs228) : Tendsto (fun i => dist (p.val i) (q.val i) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (dist (TensorLiouvilleNs162.mk p) (TensorLiouvilleNs162.mk q))) :=
  (TensorLiouvilleNs162.tendsto_eq_lem_554 p q).congr fun i => abs_eq_lem_392 S i _

private theorem CoreArithmeticNs228.rep (p : S.CoreArithmeticNs228) (h : S.ConvexMeasureNs1540 y)
    (e : Tendsto (fun i => dist (p.val i) (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) : S.CoreArithmeticNs42 y (TensorLiouvilleNs162.mk p) := by
  obtain ⟨C, hC⟩ := p.bdd
  refine ⟨h, ⟨1 + C, ?_⟩, TensorLiouvilleNs162.tendsto_abs_iff_lem.2 (e.congr fun i => (abs_eq_lem_392 S i _).symm)⟩
  filter_upwards [hC, e.eventually_le_const one_pos] with i h₁ h₂
  rw [abs_eq_lem_392] at h₁ ⊢
  refine (div_le_div_of_nonneg_right (dist_triangle_left (y i) 0 (p.val i)) (Nat.cast_nonneg _)).trans ?_
  rw [add_div]
  exact add_le_add h₂ h₁

private theorem convex_measure_eq_of_tendsto_lem_18 (h : (fun i => (y i).integrable_integral_eq_of_tendsto_lem) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) :
    (fun i => (y' i).integrable_integral_eq_of_tendsto_lem) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  have diff : (fun i => (y i).integrable_integral_eq_of_tendsto_lem - (y' i).integrable_integral_eq_of_tendsto_lem) =O[(R.U : Filter ℕ)] fun i => dist (y i) (y' i) :=
    .of_bound' (.of_forall fun i => (FilteredRingGrading.abs_le_lem_2170 (convex_measure_eq_lem_1214 S.A) _ _).trans (le_abs_self _))
  simpa using h.sub (diff.trans_isLittleO (core_arithmetic_eq_of_tendsto_lem_4 S e))

private theorem convex_measure_prop_of_prime_lem_50 {c : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (y' i) ≤ c) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_eq_of_abs_lem_12 S (h.mono fun _ hi => (abs_of_nonneg dist_nonneg).trans_le hi)

private theorem ConvexMeasureNs1540.convex_measure_eq_lem_968 (h : S.ConvexMeasureNs1540 y) (fin : ∀ i, S.A.ConvexMeasureReductionNs2 (y' i)) {t : ℝ}
    (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i :=
  IsBigO.trans (.of_bound' (.of_forall fun i =>
    (Real.norm_of_nonneg (S.d.convex_measure_eq_zero_lem_348 (fin i))).trans_le ((le i).trans (le_abs_self _)))) (h.height.const_mul_left t)

theorem CoreArithmeticNs42.tendsto_eq_lem_554 (h : S.CoreArithmeticNs42 y x) (h' : S.CoreArithmeticNs42 y' z) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) := by
  obtain ⟨-, b, rfl⟩ := h
  obtain ⟨-, b', rfl⟩ := h'
  exact CoreArithmeticNs228.tendsto_eq_lem_554 ⟨y, b⟩ ⟨y', b'⟩
theorem CoreArithmeticNs42.tendsto_eq_lem_540 (h : S.CoreArithmeticNs42 y x) (h' : S.CoreArithmeticNs42 y' z) :
    Tendsto (fun i => CoreArithmeticNs3666.tensorLiouvilleDef_126 (y i) (y' i) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 (CoreArithmeticNs3666.tensorLiouvilleDef_126 x z)) := by
  obtain ⟨-, b, rfl⟩ := h
  obtain ⟨-, b', rfl⟩ := h'
  refine (TensorLiouvilleNs162.tendsto_eq_lem_540 ⟨y, b⟩ ⟨y', b'⟩).congr fun i => ?_
  rw [one_div, inv_pow, inv_mul_eq_div]
theorem CoreArithmeticNs42.tendsto_eq_lem_524 (h : S.CoreArithmeticNs42 y x) :
    Tendsto (fun i => CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem x)) ∧
    Tendsto (fun i => CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (y i).matrix_linear_eq_lem_3254 / S.lam i) (R.U : Filter ℕ) (𝓝 (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem x)) ∧
    Tendsto (fun i => dist (y i) (y i).matrix_linear_eq_lem_3254 / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  have centre : Tendsto (fun i => dist (y i) (y i).matrix_linear_eq_lem_3254 / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
    simpa only [abs_le_lem_2408 (convex_measure_eq_lem_1214 S.A)] using h.1.mean.abs_left.tendsto_div_nhds_zero
  have matrix_linear_mem_lem_64 : Tendsto (fun i => CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem x)) := by
    obtain ⟨-, b, rfl⟩ := h
    exact (TensorLiouvilleNs162.tendsto_eq_lem_524 ⟨y, b⟩).congr fun i => abs_eq_lem_392 S i _
  refine ⟨matrix_linear_mem_lem_64, matrix_linear_mem_lem_64.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) centre), centre⟩
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_dist_sub_le _ _ 0) (Nat.cast_nonneg _)
theorem ConvexMeasureNs1540.tendsto_le_lem_56 (h : S.ConvexMeasureNs1540 y) :
    Tendsto (fun i => S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (S.ht y)) ∧ 0 ≤ S.ht y := by
  obtain ⟨C, hC⟩ := abs_eventually_lem_40 S h.height
  have lim := tendsto_eq_lem_214 R.U hC
  exact ⟨lim, ge_of_tendsto lim ((convex_measure_eventually_lem_100 S).mono fun i hi => div_nonneg (S.d.convex_measure_eq_zero_lem_348 (h.fin i)) hi.le)⟩
theorem ConvexMeasureNs1540.core_arithmetic_exists_of_abs_lem (h : S.ConvexMeasureNs1540 y) (hb : ∃ C, ∀ᶠ i in (R.U : Filter ℕ), CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (y i) ≤ C * S.lam i) :
    ∃ x, S.CoreArithmeticNs42 y x := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨_, h, ⟨C, ?_⟩, rfl⟩
  filter_upwards [hC, convex_measure_eventually_lem_86 S] with i hi h₁
  rwa [abs_eq_lem_392, div_le_iff₀ (by linarith)]
theorem CoreArithmeticNs42.tensor_liouville_prop_lem_4 (h : S.CoreArithmeticNs42 y x) (h' : S.ConvexMeasureNs1540 y')
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) : S.CoreArithmeticNs42 y' x := by
  obtain ⟨-, b, rfl⟩ := h
  exact CoreArithmeticNs228.rep ⟨y, b⟩ h' e
theorem convex_measure_eventually_lem_124 (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ)
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.ConvexMeasureReductionNs2 (y i) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (ρ i))
    (hρ : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (hm : (fun i => (y i).integrable_integral_eq_of_tendsto_lem) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (hD : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i) :
    ∃ y', S.ConvexMeasureNs1540 y' ∧ (∀ i, ConvexMeasureNs2026.ConvexMeasureNs836 (y' i) (ρ i)) ∧ ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := by
  classical
  set y' : ℕ → S.A.M.F := fun i => if S.A.ConvexMeasureReductionNs2 (y i) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (ρ i) then y i else 0
  have good : ∀ i, S.A.ConvexMeasureReductionNs2 (y' i) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y' i) (ρ i) := fun i => by
    simp only [y']
    split_ifs with hi
    exacts [hi, ⟨.mvpoly_poly_eq_lem_20, ConvexMeasureNs2026.ConvexMeasureNs836.mvpoly_poly_eq_lem_20.core_arithmetic_le_lem_78 (Nat.zero_le _)⟩]
  have statement_type_bridge : ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := h.mono fun i hi => ite_eq_left hi
  exact ⟨y', ⟨fun i => (good i).1, ⟨ρ, fun i => (good i).2, hρ⟩,
    hm.congr' (statement_type_bridge.mono fun i hi => by simp only [hi]) .rfl,
    hD.congr' (statement_type_bridge.mono fun i hi => by simp only [hi]) .rfl⟩, fun i => (good i).2, statement_type_bridge⟩
private theorem ConvexMeasureNs1540.val_iff_lem_104 (h : S.ConvexMeasureNs1540 y) (h' : S.ConvexMeasureNs1540 y') {t : ℝ} (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    S.ht y' ≤ t * S.ht y :=
  le_of_tendsto_of_tendsto h'.tendsto_le_lem_56.1 (h.tendsto_le_lem_56.1.const_mul t) ((convex_measure_eventually_lem_100 S).mono fun i hi => by
    simp only [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le i) hi.le)

theorem combinatorics_graph_eventually_lem_28 : S.CoreArithmeticNs42 (fun _ => 0) 0 :=
  ⟨⟨fun _ => .mvpoly_poly_eq_lem_20, ⟨fun _ => 0, fun _ => .mvpoly_poly_eq_lem_20, core_arithmetic_eq_lem_24686 R _⟩,
    by simpa only [FilteredRingGrading.convex_measure_eq_zero_lem_854] using isLittleO_zero _ _,
    by simpa only [S.d.witt_subspace_eq_lem_1384] using isBigO_zero _ _⟩, _, TensorLiouvilleNs162.convex_measure_eq_lem_136⟩
private theorem ConvexMeasureNs1540.box (h : S.ConvexMeasureNs1540 y) (h' : S.ConvexMeasureNs1540 y') :
    S.ConvexMeasureNs1540 (fun i => y i ⊞₂ y' i) ∧ S.ht (fun i => y i ⊞₂ y' i) ≤ S.ht y + S.ht y' := by
  obtain ⟨ρ, convexMeasureDef_462, hρ⟩ := h.range
  obtain ⟨ρ', IsCombinatoricsGraphLtPred34, h_le_hyp_10960⟩ := h'.range
  have range : (fun i => ((ρ i + ρ' i + 1 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
    simpa only [Nat.cast_add] using (hρ.add h_le_hyp_10960).add (core_arithmetic_eq_lem_24686 R _)
  have matrix_linear_le_lem_536 := (core_arithmetic_eq_lem_23224 S range).const_mul_left (2 * S.c₀)
  have le : ∀ i, S.d.D (y i ⊞₂ y' i) ≤
      S.d.D (y i) + S.d.D (y' i) + 2 * S.c₀ * ((ρ i + ρ' i + 1 : ℕ) : ℝ) ^ 2 := fun i =>
    convex_measure_le_lem_4284 S.d S.hA.nonneg S.hA.box (by omega) (h.fin i) (h'.fin i) ((convexMeasureDef_462 i).core_arithmetic_le_lem_78 (by omega))
      ((IsCombinatoricsGraphLtPred34 i).core_arithmetic_le_lem_78 (by omega))
  have fin := fun i => (h.fin i).box (h'.fin i)
  have adm : S.ConvexMeasureNs1540 fun i => y i ⊞₂ y' i := by
    refine ⟨fin, ⟨fun i => ρ i + ρ' i, fun i => (convexMeasureDef_462 i).convex_measure_eq_lem_6082 (IsCombinatoricsGraphLtPred34 i), ?_⟩, ?_, ?_⟩
    · simpa only [Nat.cast_add] using hρ.add h_le_hyp_10960
    · simpa only [FilteredRingGrading.convex_measure_eq_lem_1062] using h.mean.add h'.mean
    · refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_)) ((h.height.add h'.height).add matrix_linear_le_lem_536.isBigO)
      exact (Real.norm_of_nonneg (S.d.convex_measure_eq_zero_lem_348 (fin i))).trans_le ((le i).trans (le_abs_self _))
  have lim := (h.tendsto_le_lem_56.1.add h'.tendsto_le_lem_56.1).add matrix_linear_le_lem_536.tendsto_div_nhds_zero
  rw [add_zero] at lim
  refine ⟨adm, le_of_tendsto_of_tendsto adm.tendsto_le_lem_56.1 lim ((convex_measure_eventually_lem_100 S).mono fun i hi => ?_)⟩
  simp only [← add_div]
  exact div_le_div_of_nonneg_right (le i) hi.le
theorem CoreArithmeticNs42.box (h : S.CoreArithmeticNs42 y x) (h' : S.CoreArithmeticNs42 y' z) :
    S.CoreArithmeticNs42 (fun i => y i ⊞₂ y' i) (x ⊞₂ z) ∧ S.ht (fun i => y i ⊞₂ y' i) ≤ S.ht y + S.ht y' := by
  obtain ⟨adm, b, rfl⟩ := h
  obtain ⟨h_step_hyp_332, b', rfl⟩ := h'
  obtain ⟨⟨w, hw⟩, e, sum⟩ := TensorLiouvilleNs162.tensor_liouville_eq_lem_900 (⟨y, b⟩ : S.CoreArithmeticNs228) ⟨y', b'⟩
  obtain rfl : w = fun i => y i ⊞₂ y' i := funext e
  exact ⟨⟨(ConvexMeasureNs1540.box adm h_step_hyp_332).1, hw, sum⟩, (ConvexMeasureNs1540.box adm h_step_hyp_332).2⟩
theorem CoreArithmeticNs42.smul (h : S.CoreArithmeticNs42 y x) (t : ℝ≥0) : ∃ y', S.CoreArithmeticNs42 y' (t • x) ∧ S.ht y' ≤ t * S.ht y ∧
    (∀ i, dist (y' i) (t • y i) ≤ 2) ∧
    ∀ i ρ, ConvexMeasureNs2026.ConvexMeasureNs836 (y i) ρ → ConvexMeasureNs2026.ConvexMeasureNs836 (y' i) (⌈(t : ℝ) * ρ⌉₊ + 1) := by
  obtain ⟨adm, b, rfl⟩ := h
  choose y' fin hD sum_ne_zero_of_abs_lem convexMeasureDef_462 using fun i => artin_galois_ne_zero_lem_280 S.d (adm.fin i) t
  obtain ⟨ρ, hy, hρ⟩ := adm.range
  have e : Tendsto (fun i => dist (t • y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    convex_measure_prop_of_prime_lem_50 (.of_forall fun i => (dist_comm _ _).trans_le (sum_ne_zero_of_abs_lem i))
  have h_step_hyp_332 : S.ConvexMeasureNs1540 y' :=
    ⟨fin, ⟨_, fun i => convexMeasureDef_462 i _ (hy i), core_arithmetic_eq_lem_6424 (fun i => by positivity) (hρ.const_mul_left t) 1⟩,
      convex_measure_eq_of_tendsto_lem_18 (by simpa only [FilteredRingGrading.integral_le_lem_12] using adm.mean.const_mul_left t) e, ConvexMeasureNs1540.convex_measure_eq_lem_968 adm fin hD⟩
  exact ⟨y', CoreArithmeticNs228.rep (TensorLiouvilleNs162.tensorLiouvilleDef_44 t ⟨y, b⟩) h_step_hyp_332 e, ConvexMeasureNs1540.val_iff_lem_104 adm h_step_hyp_332 hD, sum_ne_zero_of_abs_lem, convexMeasureDef_462⟩
theorem CoreArithmeticNs42.matrix_linear_eq_lem_120 (h : S.CoreArithmeticNs42 y x) (g : ProjectiveVarieties) :
    S.CoreArithmeticNs42 (fun i => g i • y i) (S.convexMeasureDef_390 g x) ∧ S.ht (fun i => g i • y i) = S.ht y := by
  obtain ⟨adm, b, rfl⟩ := h
  have hD : ∀ i, S.d.D (g i • y i) = S.d.D (y i) := fun i => S.d.convex_measure_eq_lem_2552 (g i) (adm.fin i)
  obtain ⟨ρ, hy, hρ⟩ := adm.range
  refine ⟨⟨⟨fun i => (adm.fin i).matrix_linear_eq_lem_120 _, ⟨ρ, fun i => convex_measure_le_lem_210 (hy i) _, hρ⟩, ?_, ?_⟩, _, S.convex_measure_eq_lem_3228 g ⟨y, b⟩⟩, ?_⟩
  · simpa only [ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_6816] using adm.mean
  · simpa only [hD] using adm.height
  · simp only [ht, hD]
theorem CoreArithmeticNs42.convex_measure_le_lem_8 (h : S.CoreArithmeticNs42 y x) (a : ℝ≥0) : ∃ y', S.CoreArithmeticNs42 y' (S.convexMeasureDef_188 a x) ∧ S.ht y' ≤ S.ht y ∧
    (∀ i, dist (y' i) (((y i).convex_measure_le_lem_8 (a * S.lam i)).matrix_linear_eq_lem_3254) ≤ 3) ∧
    ∀ i, ConvexMeasureNs2026.ConvexMeasureNs836 (y' i) ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ := by
  obtain ⟨adm, b, rfl⟩ := h
  obtain ⟨ρ, hy, -⟩ := adm.range
  choose y' fin hD sum_ne_zero_of_abs_lem convexMeasureDef_462 using fun i => convex_measure_exists_lem_492 S.d (adm.fin i) (hy i) (a * S.lam i)
  have IsCombinatoricsGraphLtPred34 : ∀ i, ConvexMeasureNs2026.ConvexMeasureNs836 (y' i) ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ := fun i => by
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, mul_assoc] using convexMeasureDef_462 i
  have hD' : ∀ i, S.d.D (y' i) ≤ 1 * S.d.D (y i) := fun i => (hD i).trans_eq (one_mul _).symm
  have e : Tendsto (fun i => dist ((y i).convex_measure_le_lem_8 (a * S.lam i)).matrix_linear_eq_lem_3254 (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    convex_measure_prop_of_prime_lem_50 (.of_forall fun i => (dist_comm _ _).trans_le (sum_ne_zero_of_abs_lem i))
  have h_step_hyp_332 : S.ConvexMeasureNs1540 y' :=
    ⟨fin, ⟨_, IsCombinatoricsGraphLtPred34, core_arithmetic_eq_lem_6424 (fun i => by positivity) ((core_arithmetic_le_lem_3606 S).const_mul_left _) 0⟩,
      convex_measure_eq_of_tendsto_lem_18 (by simpa only [FilteredRingGrading.convex_measure_eq_zero_lem_532 (convex_measure_eq_lem_1214 S.A)] using isLittleO_zero _ _) e,
      ConvexMeasureNs1540.convex_measure_eq_lem_968 adm fin hD'⟩
  refine ⟨y', ?_, one_mul (S.ht y) ▸ ConvexMeasureNs1540.val_iff_lem_104 adm h_step_hyp_332 hD', fun i => (sum_ne_zero_of_abs_lem i).trans (by norm_num), IsCombinatoricsGraphLtPred34⟩
  rw [S.tendsto_eq_lem_58 a ⟨y, b⟩]
  exact CoreArithmeticNs228.rep _ h_step_hyp_332 e

theorem ConvexMeasureCalculusNs.core_arithmetic_prop_of_prime_lem_8 {a} (h : x ∈ S.ConvexMeasureCalculusNs a) : x ∈ S.ArtinGaloisNs2378 :=
  ⟨h.imp fun _ hy => hy.1, subset_closure (Set.mem_iUnion.2 ⟨a, h⟩)⟩
theorem ConvexMeasureCalculusNs.mono {a a'} (h : x ∈ S.ConvexMeasureCalculusNs a) (ha : a ≤ a') : x ∈ S.ConvexMeasureCalculusNs a' :=
  h.imp fun _ hy => ⟨hy.1, hy.2.mono fun _ hi => hi.core_arithmetic_le_lem_78 (Nat.ceil_mono (by gcongr))⟩
theorem ConvexMeasureCalculusNs.smul {a} (h : x ∈ S.ConvexMeasureCalculusNs a) (t : ℝ≥0) : t • x ∈ S.ConvexMeasureCalculusNs (t * a) := by
  obtain ⟨y, rep, hy⟩ := h
  obtain ⟨y', coeff_deg_le_of_mvpoly_poly_lem, -, -, convexMeasureDef_462⟩ := CoreArithmeticNs42.smul rep t
  obtain ⟨ρ, hy', -⟩ := coeff_deg_le_of_mvpoly_poly_lem.1.range
  set n : ℕ → ℕ := fun i => ⌈((t * a : ℝ≥0) : ℝ) * S.lam i⌉₊
  have e : Tendsto (fun i => dist (y' i) ((y' i).convex_measure_le_lem_8 (n i)) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
    refine convex_measure_prop_of_prime_lem_50 (c := t + 2) (hy.mono fun i hi => ?_)
    have move := abs_le_lem_166 (convex_measure_eq_lem_1214 S.A) (y' i) (⌈(t : ℝ) * ⌈(a : ℝ) * S.lam i⌉₊⌉₊ + 1 : ℕ) (n i)
    rw [convex_measure_le_lem_2782 (convexMeasureDef_462 i _ hi)] at move
    refine move.trans (abs_le.2 ?_)
    have h₁ := mul_le_mul_of_nonneg_left (Nat.le_ceil ((a : ℝ) * S.lam i)) t.coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)).le
      t.coe_nonneg
    have h₃ := Nat.le_ceil ((t : ℝ) * ⌈(a : ℝ) * S.lam i⌉₊)
    have h₄ := Nat.ceil_lt_add_one (show 0 ≤ (t : ℝ) * ⌈(a : ℝ) * S.lam i⌉₊ by positivity)
    have h₅ := Nat.le_ceil ((t : ℝ) * a * S.lam i)
    have h₆ := Nat.ceil_lt_add_one (show 0 ≤ (t : ℝ) * a * S.lam i by positivity)
    simp only [n]
    push_cast
    constructor <;> linarith [t.coe_nonneg]
  have fin := fun i => (coeff_deg_le_of_mvpoly_poly_lem.1.fin i).convex_measure_le_lem_8 (n i)
  have IsCombinatoricsGraphLtPred34 := fun i => convex_measure_iff_lem_282 (hy' i) (n i)
  refine ⟨fun i => (y' i).convex_measure_le_lem_8 (n i), coeff_deg_le_of_mvpoly_poly_lem.tensor_liouville_prop_lem_4 ⟨fin, ⟨n, IsCombinatoricsGraphLtPred34, ?_⟩, convex_measure_eq_of_tendsto_lem_18 coeff_deg_le_of_mvpoly_poly_lem.1.mean e, ?_⟩ e,
    .of_forall IsCombinatoricsGraphLtPred34⟩
  · exact core_arithmetic_eq_lem_6424 (fun i => by positivity) ((core_arithmetic_le_lem_3606 S).const_mul_left _) 0
  · exact ConvexMeasureNs1540.convex_measure_eq_lem_968 coeff_deg_le_of_mvpoly_poly_lem.1 fin fun i => (S.d.convex_measure_eventually_lem_166 (coeff_deg_le_of_mvpoly_poly_lem.1.fin i) _).trans_eq (one_mul _).symm
private theorem ConvexMeasureCalculusNs.box {a a'} (h : x ∈ S.ConvexMeasureCalculusNs a) (h' : z ∈ S.ConvexMeasureCalculusNs a') : x ⊞₂ z ∈ S.ConvexMeasureCalculusNs (a + a' + 2) := by
  obtain ⟨y, rep, hy⟩ := h
  obtain ⟨y', coeff_deg_le_of_mvpoly_poly_lem, hy'⟩ := h'
  refine ⟨_, (CoreArithmeticNs42.box rep coeff_deg_le_of_mvpoly_poly_lem).1, ?_⟩
  filter_upwards [hy, hy', convex_measure_eventually_lem_86 S] with i hi hi' h₁
  refine (hi.convex_measure_eq_lem_6082 hi').core_arithmetic_le_lem_78 (Nat.cast_le (α := ℝ).1 (le_trans ?_ (Nat.le_ceil _)))
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  have h₃ := Nat.ceil_lt_add_one (show 0 ≤ (a' : ℝ) * S.lam i by positivity)
  push_cast
  linarith
private theorem ConvexMeasureCalculusNs.matrix_linear_eq_lem_120 {a} (h : x ∈ S.ConvexMeasureCalculusNs a) (g : ProjectiveVarieties) : S.convexMeasureDef_390 g x ∈ S.ConvexMeasureCalculusNs a := by
  obtain ⟨y, rep, hy⟩ := h
  exact ⟨_, (CoreArithmeticNs42.matrix_linear_eq_lem_120 rep g).1, hy.mono fun i hi => convex_measure_le_lem_210 hi (g i)⟩
private theorem CoreArithmeticNs42.convex_measure_mem_lem_234 (h : S.CoreArithmeticNs42 y x) (a : ℝ≥0) : S.convexMeasureDef_188 a x ∈ S.ConvexMeasureCalculusNs (2 * a) := by
  obtain ⟨y', rep, -, -, convexMeasureDef_462⟩ := h.convex_measure_le_lem_8 a
  exact ⟨y', rep, .of_forall convexMeasureDef_462⟩
theorem CoreArithmeticNs42.core_arithmetic_prop_of_prime_lem_8 (h : S.CoreArithmeticNs42 y x)
    (ht : ∀ ε > 0, ∃ a : ℝ≥0, ∀ᶠ i in (R.U : Filter ℕ), dist (y i) ((y i).convex_measure_le_lem_8 (a * S.lam i)) ≤ ε * S.lam i) :
    x ∈ S.ArtinGaloisNs2378 := by
  refine ⟨⟨y, h⟩, Metric.mem_closure_iff.2 fun ε hε => ?_⟩
  obtain ⟨a, ha⟩ := ht (ε / 2) (half_pos hε)
  refine ⟨S.convexMeasureDef_188 a x, Set.mem_iUnion.2 ⟨_, h.convex_measure_mem_lem_234 a⟩, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  have bound := h.tendsto_eq_lem_524.2.2.add_const (ε / 2)
  obtain ⟨-, b, rfl⟩ := h
  rw [S.tendsto_eq_lem_58 a ⟨y, b⟩, ← zero_add (ε / 2)]
  refine le_of_tendsto_of_tendsto (CoreArithmeticNs228.tendsto_eq_lem_554 _ _) bound ?_
  filter_upwards [ha, convex_measure_eventually_lem_86 S] with i hi h₁
  have det_eq_lem_342 := dist_triangle (y i) (y i).matrix_linear_eq_lem_3254 ((y i).convex_measure_le_lem_8 (a * S.lam i)).matrix_linear_eq_lem_3254
  have short := FilteredRingGrading.abs_le_lem_1176 (convex_measure_eq_lem_1214 S.A) (y i) ((y i).convex_measure_le_lem_8 (a * S.lam i))
  rw [div_add' _ _ _ (by positivity)]
  exact div_le_div_of_nonneg_right (det_eq_lem_342.trans (by linarith)) (Nat.cast_nonneg _)
private theorem artin_galois_prop_of_mvpoly_poly_lem_48 {f : S.convexMeasureDef_686 → S.convexMeasureDef_686} (hf : Continuous f) (rep : ∀ y x, S.CoreArithmeticNs42 y x → ∃ y', S.CoreArithmeticNs42 y' (f x))
    (bdd : ∀ a, ∀ x ∈ S.ConvexMeasureCalculusNs a, ∃ a', f x ∈ S.ConvexMeasureCalculusNs a') : ∀ x ∈ S.ArtinGaloisNs2378, f x ∈ S.ArtinGaloisNs2378 := by
  rintro x ⟨⟨y, hy⟩, hx⟩
  refine ⟨rep y x hy, map_mem_closure hf hx fun z hz => ?_⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hz
  exact Set.mem_iUnion.2 (bdd a z ha)
variable (S)
theorem convex_measure_mem_lem_268 : (0 : S.convexMeasureDef_686) ∈ S.ArtinGaloisNs2378 :=
  ConvexMeasureCalculusNs.core_arithmetic_prop_of_prime_lem_8 (a := 0) ⟨_, combinatorics_graph_eventually_lem_28, .of_forall fun _ => ConvexMeasureNs2026.ConvexMeasureNs836.mvpoly_poly_eq_lem_20.core_arithmetic_le_lem_78 (Nat.zero_le _)⟩
theorem convex_measure_mem_lem_140 (t : ℝ≥0) : ∀ x ∈ S.ArtinGaloisNs2378, t • x ∈ S.ArtinGaloisNs2378 :=
  artin_galois_prop_of_mvpoly_poly_lem_48 (LipschitzWith.of_dist_le_mul fun x z => (CoreArithmeticNs3666.convex_measure_eq_zero_lem t x z).le).continuous
    (fun _ _ h => (h.smul t).imp fun _ h' => h'.1) fun _ _ h => ⟨_, ConvexMeasureCalculusNs.smul h t⟩
theorem convex_measure_mem_lem_368 : ∀ x ∈ S.ArtinGaloisNs2378, ∀ z ∈ S.ArtinGaloisNs2378, x ⊞₂ z ∈ S.ArtinGaloisNs2378 := by
  rintro x ⟨⟨y, hy⟩, hx⟩ z ⟨⟨y', hy'⟩, hz⟩
  refine ⟨⟨_, (CoreArithmeticNs42.box hy hy').1⟩, map_mem_closure₂ convex_measure_le_of_cont_lem_2 hx hz fun x hx z hz => ?_⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx
  obtain ⟨a', ha'⟩ := Set.mem_iUnion.1 hz
  exact Set.mem_iUnion.2 ⟨_, ConvexMeasureCalculusNs.box ha ha'⟩
theorem convex_measure_mem_lem_78 (g : ProjectiveVarieties) : ∀ x ∈ S.ArtinGaloisNs2378, S.convexMeasureDef_390 g x ∈ S.ArtinGaloisNs2378 :=
  artin_galois_prop_of_mvpoly_poly_lem_48 (S.convex_measure_eq_zero_lem_28 g).continuous (fun _ _ h => ⟨_, (h.matrix_linear_eq_lem_120 g).1⟩) fun a _ h => ⟨a, ConvexMeasureCalculusNs.matrix_linear_eq_lem_120 h g⟩
theorem convex_measure_mem_lem_234 (a : ℝ≥0) : ∀ x ∈ S.ArtinGaloisNs2378, S.convexMeasureDef_188 a x ∈ S.ConvexMeasureCalculusNs (2 * a) :=
  fun _ ⟨⟨_, hy⟩, _⟩ => CoreArithmeticNs42.convex_measure_mem_lem_234 hy a
theorem convex_measure_eq_lem_5824 (x : S.convexMeasureDef_686) : S.convexMeasureDef_390 1 x = x := by
  obtain ⟨p, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem x
  exact (S.convex_measure_eq_lem_3228 1 p).trans (TensorLiouvilleNs162.abs_eventually_lem (.of_forall fun i => one_smul _ (p.val i)))
theorem convex_measure_eq_lem_6962 (g h : ProjectiveVarieties) (x : S.convexMeasureDef_686) : S.convexMeasureDef_390 (g * h) x = S.convexMeasureDef_390 g (S.convexMeasureDef_390 h x) := by
  obtain ⟨p, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem x
  rw [S.convex_measure_eq_lem_3228, S.convex_measure_eq_lem_3228, S.convex_measure_eq_lem_3228]
  exact TensorLiouvilleNs162.abs_eventually_lem (.of_forall fun i => mul_smul (g i) (h i) (p.val i))
theorem convex_measure_eq_lem_6466 (g : ProjectiveVarieties) (x z : S.convexMeasureDef_686) : S.convexMeasureDef_390 g (x ⊞₂ z) = S.convexMeasureDef_390 g x ⊞₂ S.convexMeasureDef_390 g z := by
  obtain ⟨p, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem x
  obtain ⟨q, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem z
  obtain ⟨w, hw, sum⟩ := TensorLiouvilleNs162.tensor_liouville_eq_lem_900 p q
  obtain ⟨w', hw', sum'⟩ := TensorLiouvilleNs162.tensor_liouville_eq_lem_900 (CoreArithmeticNs228.matrix_linear_eq_lem_120 g p) (CoreArithmeticNs228.matrix_linear_eq_lem_120 g q)
  rw [sum, S.convex_measure_eq_lem_3228, S.convex_measure_eq_lem_3228, S.convex_measure_eq_lem_3228, sum']
  refine TensorLiouvilleNs162.abs_eventually_lem (.of_forall fun i => ?_)
  rw [hw']
  exact (congrArg (g i • ·) (hw i)).trans (S.A.toConvexMeasureNs210.convex_measure_eq_lem_4974 (g i) _ _)
theorem convex_measure_eq_lem_7084 (g : ProjectiveVarieties) (t : ℝ≥0) (x : S.convexMeasureDef_686) : S.convexMeasureDef_390 g (t • x) = t • S.convexMeasureDef_390 g x := by
  obtain ⟨p, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem x
  rw [TensorLiouvilleNs162.core_arithmetic_eq_lem_208, S.convex_measure_eq_lem_3228, S.convex_measure_eq_lem_3228, TensorLiouvilleNs162.core_arithmetic_eq_lem_208]
  exact TensorLiouvilleNs162.abs_eventually_lem (.of_forall fun i => S.A.toConvexMeasureNs210.convex_measure_eq_lem_4068 (g i) t (p.val i))
theorem convex_measure_eq_lem_7086 (g : ProjectiveVarieties) (x z : S.convexMeasureDef_686) : CoreArithmeticNs3666.tensorLiouvilleDef_126 (S.convexMeasureDef_390 g x) (S.convexMeasureDef_390 g z) = CoreArithmeticNs3666.tensorLiouvilleDef_126 x z := by
  obtain ⟨p, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem x
  obtain ⟨q, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem z
  rw [S.convex_measure_eq_lem_3228, S.convex_measure_eq_lem_3228]
  refine tendsto_nhds_unique (TensorLiouvilleNs162.tendsto_eq_lem_540 _ _) ((TensorLiouvilleNs162.tendsto_eq_lem_540 p q).congr fun i => ?_)
  exact congrArg _ (S.A.toConvexMeasureNs210.convex_measure_eq_lem_6266 (g i) (p.val i) (q.val i)).symm
end ConvexMeasureNs30

end PlacedTensorLiouville.Heights
