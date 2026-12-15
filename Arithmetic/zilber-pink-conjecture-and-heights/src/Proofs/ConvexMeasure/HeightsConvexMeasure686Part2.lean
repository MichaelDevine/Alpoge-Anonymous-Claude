module

public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1540
public import Proofs.ConvexMeasure.HeightsCardEventually6Part2
import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLePart2
import Proofs.CoreArithmetic.CoreArithmeticNs1618TendstoEventually44Part2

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

theorem abs_eventually_lem_2 (g : ProjectiveVarieties) (i : ℕ) : LipschitzWith 1 fun y : S.A.M.F => g i • y := by
  exact (isometry_smul _ (g i)).lipschitzWith
theorem convex_measure_eq_zero_lem_490 (g : ProjectiveVarieties) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (g i • (0 : S.A.M.F)) 0 ≤ C := by
  exact ⟨0, .of_forall fun i => by simp [ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_zero_lem_490]⟩
def convexMeasureDef_390 (g : ProjectiveVarieties) : S.convexMeasureDef_686 → S.convexMeasureDef_686 :=
  (TensorLiouvilleNs162.convex_measure_eq_lem_2872 (fun i y => g i • y) 1 (S.abs_eventually_lem_2 g) (S.convex_measure_eq_zero_lem_490 g)).choose
theorem abs_integral_eq_lem_10 (a : ℝ≥0) (i : ℕ) :
    LipschitzWith 1 fun y : S.A.M.F => (y.convex_measure_le_lem_8 (a * S.lam i)).matrix_linear_eq_lem_3254 := by
  exact .of_dist_le_mul fun x y =>
    (FilteredRingGrading.abs_le_lem_1176 (convex_measure_eq_lem_1214 S.A) _ _).trans ((FilteredRingGrading.abs_integral_eq_lem_10 (a * S.lam i)).dist_le_mul x y)
theorem abs_eq_zero_lem_132 (a : ℝ≥0) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (((0 : S.A.M.F).convex_measure_le_lem_8 (a * S.lam i)).matrix_linear_eq_lem_3254) 0 ≤ C := by
  exact ⟨0, .of_forall fun i => by rw [CoreArithmeticNs1618.abs_eq_zero_lem_132, FilteredRingGrading.convex_measure_eq_zero_lem_720, dist_self, mul_zero]⟩
def convexMeasureDef_188 (a : ℝ≥0) : S.convexMeasureDef_686 → S.convexMeasureDef_686 :=
  (TensorLiouvilleNs162.convex_measure_eq_lem_2872 (fun i y => (y.convex_measure_le_lem_8 (a * S.lam i)).matrix_linear_eq_lem_3254) 1 (S.abs_integral_eq_lem_10 a) (S.abs_eq_zero_lem_132 a)).choose

private abbrev CoreArithmeticNs228 := TensorLiouvilleNs184 R.U (fun _ => S.A.M.F) (fun _ => 0) fun i => 1 / (S.lam i : ℝ)

private theorem convex_measure_eq_zero_lem_28 (g : ProjectiveVarieties) : LipschitzWith 1 (S.convexMeasureDef_390 g) := by
  exact (TensorLiouvilleNs162.convex_measure_eq_lem_2872 _ 1 (S.abs_eventually_lem_2 g) (S.convex_measure_eq_zero_lem_490 g)).choose_spec.1
private def CoreArithmeticNs228.map {S : ConvexMeasureNs30 R} (f : ℕ → S.A.M.F → S.A.M.F) (IsSumZmodLePred8 : ∀ i, LipschitzWith 1 (f i))
    (zero : ∀ i, f i 0 = 0) (p : S.CoreArithmeticNs228) : S.CoreArithmeticNs228 :=
  ⟨fun i => f i (p.val i), p.bdd.imp fun _ h => h.mono fun i hi => le_trans
    (mul_le_mul_of_nonneg_left (by simpa [zero] using (IsSumZmodLePred8 i).dist_le_mul (p.val i) 0)
      (abs_nonneg _)) hi⟩
private def CoreArithmeticNs228.matrix_linear_eq_lem_120 {S : ConvexMeasureNs30 R} (g : ProjectiveVarieties) : S.CoreArithmeticNs228 → S.CoreArithmeticNs228 :=
  CoreArithmeticNs228.map (fun i y => g i • y) (S.abs_eventually_lem_2 g) fun i => S.A.toConvexMeasureNs210.convex_measure_eq_zero_lem_490 (g i)
private def CoreArithmeticNs228.convex_measure_le_lem_8 {S : ConvexMeasureNs30 R} (a : ℝ≥0) : S.CoreArithmeticNs228 → S.CoreArithmeticNs228 :=
  CoreArithmeticNs228.map (fun i y => (y.convex_measure_le_lem_8 (a * S.lam i)).matrix_linear_eq_lem_3254) (S.abs_integral_eq_lem_10 a) fun i => by
    rw [CoreArithmeticNs1618.abs_eq_zero_lem_132, FilteredRingGrading.convex_measure_eq_zero_lem_720]

private theorem convex_measure_eq_lem_3228 (g : ProjectiveVarieties) (p : S.CoreArithmeticNs228) : S.convexMeasureDef_390 g (TensorLiouvilleNs162.mk p) = TensorLiouvilleNs162.mk (p.matrix_linear_eq_lem_120 g) := by
  exact (TensorLiouvilleNs162.convex_measure_eq_lem_2872 _ 1 (S.abs_eventually_lem_2 g) (S.convex_measure_eq_zero_lem_490 g)).choose_spec.2 p _ fun _ => rfl
private theorem tendsto_eq_lem_58 (a : ℝ≥0) (p : S.CoreArithmeticNs228) : S.convexMeasureDef_188 a (TensorLiouvilleNs162.mk p) = TensorLiouvilleNs162.mk (p.convex_measure_le_lem_8 a) := by
  exact (TensorLiouvilleNs162.convex_measure_eq_lem_2872 _ 1 (S.abs_integral_eq_lem_10 a) (S.abs_eq_zero_lem_132 a)).choose_spec.2 p _ fun _ => rfl
variable {S} {x z : S.convexMeasureDef_686} {y y' : ℕ → S.A.M.F}
private theorem CoreArithmeticNs228.tendsto_eq_lem_554 (p q : S.CoreArithmeticNs228) :
    Tendsto (fun i => dist (p.val i) (q.val i) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (dist (TensorLiouvilleNs162.mk p) (TensorLiouvilleNs162.mk q))) := by
  exact (TensorLiouvilleNs162.tendsto_eq_lem_554 p q).congr fun i => abs_eq_lem_392 S i _
private theorem CoreArithmeticNs228.rep (p : S.CoreArithmeticNs228) (h : S.ConvexMeasureNs1540 y)
    (e : Tendsto (fun i => dist (p.val i) (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) :
    S.CoreArithmeticNs42 y (TensorLiouvilleNs162.mk p) := by
  obtain ⟨C, hC⟩ := p.bdd
  refine ⟨h, ⟨1 + C, ?_⟩, TensorLiouvilleNs162.tendsto_abs_iff_lem.2 (e.congr fun i => (abs_eq_lem_392 S i _).symm)⟩
  filter_upwards [hC, e.eventually (Iic_mem_nhds one_pos)] with i h₁ h₂
  rw [abs_eq_lem_392] at h₁ ⊢
  have := div_le_div_of_nonneg_right (dist_triangle_left (y i) 0 (p.val i))
    (Nat.cast_nonneg (S.lam i))
  rw [add_div] at this
  linarith
private theorem convex_measure_eq_of_tendsto_lem_18 (h : (fun i => (y i).integrable_integral_eq_of_tendsto_lem) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) :
    (fun i => (y' i).integrable_integral_eq_of_tendsto_lem) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  refine (h.add (core_arithmetic_eq_of_tendsto_lem_4 S (squeeze_zero_norm (fun i => ?_) e))).congr_left
    fun i => add_sub_cancel _ _
  rw [norm_div, Real.norm_natCast, Real.norm_eq_abs, abs_sub_comm]
  exact div_le_div_of_nonneg_right (FilteredRingGrading.abs_le_lem_2170 (convex_measure_eq_lem_1214 S.A) _ _) (Nat.cast_nonneg _)
private theorem convex_measure_prop_of_prime_lem_50 {c : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (y' i) ≤ c) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  exact tendsto_eq_of_abs_lem_12 S (h.mono fun i hi => by rwa [abs_of_nonneg dist_nonneg])
private theorem convex_measure_eq_lem_1030 (c : ℝ≥0) :
    (fun i => ((⌈(c : ℝ) * S.lam i⌉₊ : ℕ) : ℝ)) =O[(R.U : Filter ℕ)]
      fun i => R.J i ^ (1 / 10 : ℝ) := by
  simpa using core_arithmetic_eq_lem_6424 (fun i => by positivity) ((core_arithmetic_le_lem_3606 S).const_mul_left _) 0
private theorem ConvexMeasureNs1540.convex_measure_eq_lem_968 (h : S.ConvexMeasureNs1540 y) (fin : ∀ i, S.A.ConvexMeasureReductionNs2 (y' i)) {t : ℝ}
    (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  exact (IsBigO.of_norm_le fun i => by
    rw [Real.norm_of_nonneg (S.d.convex_measure_eq_zero_lem_348 (fin i))]; exact le i).trans (h.height.const_mul_left t)
theorem CoreArithmeticNs42.tendsto_eq_lem_554 (h : S.CoreArithmeticNs42 y x) (h' : S.CoreArithmeticNs42 y' z) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) := by
  obtain ⟨-, hy, rfl⟩ := h
  obtain ⟨-, hy', rfl⟩ := h'
  exact CoreArithmeticNs228.tendsto_eq_lem_554 ⟨y, hy⟩ ⟨y', hy'⟩
theorem CoreArithmeticNs42.tendsto_eq_lem_540 (h : S.CoreArithmeticNs42 y x) (h' : S.CoreArithmeticNs42 y' z) :
    Tendsto (fun i => CoreArithmeticNs3666.tensorLiouvilleDef_126 (y i) (y' i) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 (CoreArithmeticNs3666.tensorLiouvilleDef_126 x z)) := by
  obtain ⟨-, hy, rfl⟩ := h
  obtain ⟨-, hy', rfl⟩ := h'
  exact (TensorLiouvilleNs162.tendsto_eq_lem_540 (⟨y, hy⟩ : S.CoreArithmeticNs228) ⟨y', hy'⟩).congr fun i => by ring
theorem CoreArithmeticNs42.tendsto_eq_lem_524 (h : S.CoreArithmeticNs42 y x) :
    Tendsto (fun i => CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem x)) ∧
    Tendsto (fun i => CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (y i).matrix_linear_eq_lem_3254 / S.lam i) (R.U : Filter ℕ) (𝓝 (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem x)) ∧
    Tendsto (fun i => dist (y i) (y i).matrix_linear_eq_lem_3254 / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  obtain ⟨ha, hy, rfl⟩ := h
  have n₁ := (TensorLiouvilleNs162.tendsto_eq_lem_524 (⟨y, hy⟩ : S.CoreArithmeticNs228)).congr
    (f₂ := fun i => CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (y i) / S.lam i) fun i => abs_eq_lem_392 S i _
  have n₃ : Tendsto (fun i => dist (y i) (y i).matrix_linear_eq_lem_3254 / S.lam i) R.U (𝓝 0) := by
    simpa [CoreArithmeticNs1618.abs_le_lem_2408 (convex_measure_eq_lem_1214 S.A), abs_div] using
      ha.mean.tendsto_div_nhds_zero.abs
  refine ⟨n₁, n₁.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) n₃), n₃⟩
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_dist_sub_le _ _ _) (Nat.cast_nonneg _)
theorem ConvexMeasureNs1540.tendsto_le_lem_56 (h : S.ConvexMeasureNs1540 y) :
    Tendsto (fun i => S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (S.ht y)) ∧
      0 ≤ S.ht y := by
  obtain ⟨C, hC⟩ := abs_eventually_lem_40 S h.height
  have t := tendsto_eq_lem_214 R.U hC
  refine ⟨t, ge_of_tendsto t ?_⟩
  filter_upwards [convex_measure_eventually_lem_100 S] with i hi
  exact div_nonneg (S.d.convex_measure_eq_zero_lem_348 (h.fin i)) hi.le
theorem ConvexMeasureNs1540.core_arithmetic_exists_of_abs_lem (h : S.ConvexMeasureNs1540 y)
    (hb : ∃ C, ∀ᶠ i in (R.U : Filter ℕ), CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (y i) ≤ C * S.lam i) :
    ∃ x, S.CoreArithmeticNs42 y x := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨TensorLiouvilleNs162.mk ⟨y, C, ?_⟩, h, _, rfl⟩
  filter_upwards [hC, convex_measure_eventually_lem_86 S] with i hi hl
  rw [abs_eq_lem_392, div_le_iff₀ (by linarith)]
  exact hi
theorem CoreArithmeticNs42.tensor_liouville_prop_lem_4 (h : S.CoreArithmeticNs42 y x) (h' : S.ConvexMeasureNs1540 y')
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) : S.CoreArithmeticNs42 y' x := by
  obtain ⟨-, hy, rfl⟩ := h
  exact CoreArithmeticNs228.rep ⟨y, hy⟩ h' e
theorem convex_measure_eventually_lem_124 (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ)
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.ConvexMeasureReductionNs2 (y i) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (ρ i))
    (hρ : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (hm : (fun i => (y i).integrable_integral_eq_of_tendsto_lem) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (hD : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i) :
    ∃ y', S.ConvexMeasureNs1540 y' ∧ (∀ i, ConvexMeasureNs2026.ConvexMeasureNs836 (y' i) (ρ i)) ∧ ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := by
  classical
  obtain ⟨y', k, e⟩ : ∃ y' : ℕ → S.A.M.F, (∀ i, S.A.ConvexMeasureReductionNs2 (y' i) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y' i) (ρ i)) ∧
      y' =ᶠ[(R.U : Filter ℕ)] y :=
    ⟨fun i => if S.A.ConvexMeasureReductionNs2 (y i) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (ρ i) then y i else 0, fun i => by
      dsimp only
      split_ifs with hi
      exacts [hi, ⟨.mvpoly_poly_eq_lem_20, ConvexMeasureNs2026.ConvexMeasureNs836.mvpoly_poly_eq_lem_20.core_arithmetic_le_lem_78 (Nat.zero_le _)⟩], h.mono fun i hi => ite_eq_left hi⟩
  exact ⟨y', ⟨fun i => (k i).1, ⟨ρ, fun i => (k i).2, hρ⟩,
    hm.congr' (e.fun_comp FilteredRingGrading.integrable_integral_eq_of_tendsto_lem).symm .rfl,
    hD.congr' (e.fun_comp S.d.D).symm .rfl⟩, fun i => (k i).2, e⟩
private theorem ConvexMeasureNs1540.val_iff_lem_104 (h : S.ConvexMeasureNs1540 y) (h' : S.ConvexMeasureNs1540 y') {t : ℝ}
    (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    S.ht y' ≤ t * S.ht y := by
  refine le_of_tendsto_of_tendsto (ConvexMeasureNs1540.tendsto_le_lem_56 h').1 ((ConvexMeasureNs1540.tendsto_le_lem_56 h).1.const_mul t) ?_
  filter_upwards [convex_measure_eventually_lem_100 S] with i hi
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (le i) hi.le
theorem combinatorics_graph_eventually_lem_28 : S.CoreArithmeticNs42 (fun _ => 0) 0 := by
  refine ⟨⟨fun _ => .mvpoly_poly_eq_lem_20, ⟨fun _ => 0, fun _ => ConvexMeasureNs2026.ConvexMeasureNs836.mvpoly_poly_eq_lem_20, ?_⟩, ?_, ?_⟩, _, TensorLiouvilleNs162.convex_measure_eq_lem_136⟩
  · simp only [Nat.cast_zero]; exact isBigO_zero _ _
  · simp only [FilteredRingGrading.convex_measure_eq_zero_lem_854]; exact isLittleO_zero _ _
  · simp only [ConvexMeasureNs62.witt_subspace_eq_lem_1384]; exact isBigO_zero _ _
private theorem ConvexMeasureNs1540.box (h : S.ConvexMeasureNs1540 y) (h' : S.ConvexMeasureNs1540 y') :
    S.ConvexMeasureNs1540 (fun i => y i ⊞₂ y' i) ∧ S.ht (fun i => y i ⊞₂ y' i) ≤ S.ht y + S.ht y' := by
  obtain ⟨ρ, hρ, h_step_hyp_55614⟩ := h.range
  obtain ⟨ρ', h_le_hyp_10960, h_mem_hyp_1004⟩ := h'.range
  have box (i : ℕ) := convex_measure_le_lem_4284 S.d S.hA.nonneg S.hA.box (r := ρ i + ρ' i + 1) (by omega)
    (h.fin i) (h'.fin i) ((hρ i).core_arithmetic_le_lem_78 (by omega)) ((h_le_hyp_10960 i).core_arithmetic_le_lem_78 (by omega))
  have m := (core_arithmetic_eq_lem_23224 S (f := fun i => ((ρ i + ρ' i + 1 : ℕ) : ℝ))
    (by simpa using (h_step_hyp_55614.add h_mem_hyp_1004).add (core_arithmetic_eq_lem_24686 R 1))).const_mul_left (2 * S.c₀)
  have adm : S.ConvexMeasureNs1540 (fun i => y i ⊞₂ y' i) := ⟨fun i => (h.fin i).box (h'.fin i),
    ⟨_, fun i => (hρ i).box (h_le_hyp_10960 i), by push_cast; exact h_step_hyp_55614.add h_mem_hyp_1004⟩,
    by simpa only [FilteredRingGrading.convex_measure_eq_lem_1062] using h.mean.add h'.mean,
    (IsBigO.of_norm_le fun i => by
      rw [Real.norm_of_nonneg (S.d.convex_measure_eq_zero_lem_348 ((h.fin i).box (h'.fin i)))]
      exact box i).trans ((h.height.add h'.height).add m.isBigO)⟩
  refine ⟨adm, (le_of_tendsto_of_tendsto (ConvexMeasureNs1540.tendsto_le_lem_56 adm).1 (((ConvexMeasureNs1540.tendsto_le_lem_56 h).1.add
    (ConvexMeasureNs1540.tendsto_le_lem_56 h').1).add m.tendsto_div_nhds_zero) ?_).trans_eq (add_zero _)⟩
  filter_upwards [convex_measure_eventually_lem_100 S] with i hi
  exact (div_le_div_of_nonneg_right (box i) hi.le).trans_eq (by ring)
theorem CoreArithmeticNs42.box (h : S.CoreArithmeticNs42 y x) (h' : S.CoreArithmeticNs42 y' z) :
    S.CoreArithmeticNs42 (fun i => y i ⊞₂ y' i) (x ⊞₂ z) ∧ S.ht (fun i => y i ⊞₂ y' i) ≤ S.ht y + S.ht y' := by
  obtain ⟨ha, hy, rfl⟩ := h
  obtain ⟨ha', hy', rfl⟩ := h'
  have hb := ConvexMeasureNs1540.box ha ha'
  obtain ⟨⟨w, IsFinrankHasSumSumExistsPred⟩, hw, e⟩ := TensorLiouvilleNs162.tensor_liouville_eq_lem_900 (⟨y, hy⟩ : S.CoreArithmeticNs228) ⟨y', hy'⟩
  obtain rfl : w = fun i => y i ⊞₂ y' i := funext hw
  exact ⟨⟨hb.1, IsFinrankHasSumSumExistsPred, e⟩, hb.2⟩
theorem CoreArithmeticNs42.smul (h : S.CoreArithmeticNs42 y x) (t : ℝ≥0) : ∃ y', S.CoreArithmeticNs42 y' (t • x) ∧ S.ht y' ≤ t * S.ht y ∧
    (∀ i, dist (y' i) (t • y i) ≤ 2) ∧
    ∀ i ρ, ConvexMeasureNs2026.ConvexMeasureNs836 (y i) ρ → ConvexMeasureNs2026.ConvexMeasureNs836 (y' i) (⌈(t : ℝ) * ρ⌉₊ + 1) := by
  obtain ⟨ha, hy, rfl⟩ := h
  choose y' fin le sum_ne_zero_of_abs_lem convexMeasureDef_462 using fun i => artin_galois_ne_zero_lem_280 S.d (ha.fin i) t
  obtain ⟨ρ, hρ, h_step_hyp_55614⟩ := ha.range
  have e := convex_measure_prop_of_prime_lem_50 (y := fun i => t • y i) (c := 2)
    (.of_forall fun i => (dist_comm _ _).trans_le (sum_ne_zero_of_abs_lem i))
  have adm : S.ConvexMeasureNs1540 y' := ⟨fin, ⟨_, fun i => convexMeasureDef_462 i _ (hρ i),
      core_arithmetic_eq_lem_6424 (fun i => by positivity) (h_step_hyp_55614.const_mul_left _) 1⟩,
    convex_measure_eq_of_tendsto_lem_18 (by simpa only [FilteredRingGrading.integral_le_lem_12] using ha.mean.const_mul_left (t : ℝ)) e,
    ConvexMeasureNs1540.convex_measure_eq_lem_968 ha fin le⟩
  refine ⟨y', ?_, ConvexMeasureNs1540.val_iff_lem_104 ha adm le, sum_ne_zero_of_abs_lem, convexMeasureDef_462⟩
  exact CoreArithmeticNs228.rep (TensorLiouvilleNs162.tensorLiouvilleDef_44 t ⟨y, hy⟩) adm e
theorem CoreArithmeticNs42.matrix_linear_eq_lem_120 (h : S.CoreArithmeticNs42 y x) (g : ProjectiveVarieties) :
    S.CoreArithmeticNs42 (fun i => g i • y i) (S.convexMeasureDef_390 g x) ∧ S.ht (fun i => g i • y i) = S.ht y := by
  obtain ⟨ha, hy, rfl⟩ := h
  obtain ⟨ρ, hρ, h_step_hyp_55614⟩ := ha.range
  have hD i : S.d.D (g i • y i) = S.d.D (y i) := S.d.convex_measure_eq_lem_2552 (g i) (ha.fin i)
  have adm : S.ConvexMeasureNs1540 (fun i => g i • y i) :=
    ⟨fun i => (ha.fin i).matrix_linear_eq_lem_120 (g i), ⟨ρ, fun i => convex_measure_le_lem_210 (hρ i) (g i), h_step_hyp_55614⟩,
      ha.mean.congr_left fun i => (S.A.toConvexMeasureNs210.convex_measure_eq_lem_6816 (g i) (y i)).symm,
      ha.height.congr_left fun i => (hD i).symm⟩
  exact ⟨⟨adm, _, S.convex_measure_eq_lem_3228 g ⟨y, hy⟩⟩, by simp only [ConvexMeasureNs30.ht, hD]⟩
theorem CoreArithmeticNs42.convex_measure_le_lem_8 (h : S.CoreArithmeticNs42 y x) (a : ℝ≥0) : ∃ y', S.CoreArithmeticNs42 y' (S.convexMeasureDef_188 a x) ∧ S.ht y' ≤ S.ht y ∧
    (∀ i, dist (y' i) (((y i).convex_measure_le_lem_8 (a * S.lam i)).matrix_linear_eq_lem_3254) ≤ 3) ∧
    ∀ i, ConvexMeasureNs2026.ConvexMeasureNs836 (y' i) ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ := by
  obtain ⟨ha, hy, rfl⟩ := h
  obtain ⟨ρ, hρ, -⟩ := ha.range
  choose y' fin le sum_ne_zero_of_abs_lem convexMeasureDef_462 using fun i => convex_measure_exists_lem_492 S.d (ha.fin i) (hρ i) (a * S.lam i)
  have IsCombinatoricsGraphLtPred34 i : ConvexMeasureNs2026.ConvexMeasureNs836 (y' i) ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ := by
    convert convexMeasureDef_462 i using 2; push_cast; ring
  have e := convex_measure_prop_of_prime_lem_50 (y := fun i => ((y i).convex_measure_le_lem_8 (a * S.lam i)).matrix_linear_eq_lem_3254) (c := 2)
    (.of_forall fun i => (dist_comm _ _).trans_le (sum_ne_zero_of_abs_lem i))
  have witt_subspace_le_of_fin_place_ideal_lem_2 i : S.d.D (y' i) ≤ 1 * S.d.D (y i) := by rw [one_mul]; exact le i
  have adm : S.ConvexMeasureNs1540 y' := ⟨fin, ⟨_, IsCombinatoricsGraphLtPred34, convex_measure_eq_lem_1030 (2 * a)⟩, convex_measure_eq_of_tendsto_lem_18 (by
    simp only [FilteredRingGrading.convex_measure_eq_zero_lem_532 (convex_measure_eq_lem_1214 S.A)]; exact isLittleO_zero _ _) e,
    ConvexMeasureNs1540.convex_measure_eq_lem_968 ha fin witt_subspace_le_of_fin_place_ideal_lem_2⟩
  refine ⟨y', ?_, by simpa using ConvexMeasureNs1540.val_iff_lem_104 ha adm witt_subspace_le_of_fin_place_ideal_lem_2, fun i => (sum_ne_zero_of_abs_lem i).trans (by norm_num), IsCombinatoricsGraphLtPred34⟩
  rw [S.tendsto_eq_lem_58]
  exact CoreArithmeticNs228.rep (CoreArithmeticNs228.convex_measure_le_lem_8 a ⟨y, hy⟩) adm e
theorem ConvexMeasureCalculusNs.core_arithmetic_prop_of_prime_lem_8 {a} (h : x ∈ S.ConvexMeasureCalculusNs a) : x ∈ S.ArtinGaloisNs2378 := by
  exact ⟨h.imp fun _ hy => hy.1, subset_closure (Set.mem_iUnion.2 ⟨a, h⟩)⟩
theorem ConvexMeasureCalculusNs.mono {a a'} (h : x ∈ S.ConvexMeasureCalculusNs a) (ha : a ≤ a') : x ∈ S.ConvexMeasureCalculusNs a' := by
  obtain ⟨y, hy, hl⟩ := h
  exact ⟨y, hy, hl.mono fun i hi => hi.core_arithmetic_le_lem_78 (Nat.ceil_mono
    (mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (Nat.cast_nonneg _)))⟩
theorem ConvexMeasureCalculusNs.smul {a} (h : x ∈ S.ConvexMeasureCalculusNs a) (t : ℝ≥0) : t • x ∈ S.ConvexMeasureCalculusNs (t * a) := by
  obtain ⟨y, hy, hl⟩ := h
  obtain ⟨y₁, h₁, -, -, h_step_hyp_20912⟩ := CoreArithmeticNs42.smul hy t
  obtain ⟨ρ₁, h_le_hyp_12318, -⟩ := h₁.1.range
  set n : ℕ → ℕ := fun i => ⌈((t * a : ℝ≥0) : ℝ) * S.lam i⌉₊
  have e := convex_measure_prop_of_prime_lem_50 (y' := fun i => (y₁ i).convex_measure_le_lem_8 (n i)) (c := t + 2) (by
    filter_upwards [hl] with i hi
    set c := ⌈(a : ℝ) * S.lam i⌉₊
    have := abs_le_lem_166 (convex_measure_eq_lem_1214 S.A) (y₁ i) (⌈(t : ℝ) * c⌉₊ + 1 : ℕ) (n i)
    rw [CoreArithmeticNs1618.convex_measure_le_lem_2782 (h_step_hyp_20912 i _ hi)] at this
    have c₁ : (c : ℝ) < a * S.lam i + 1 := Nat.ceil_lt_add_one (by positivity)
    have c₂ : (a : ℝ) * S.lam i ≤ c := Nat.le_ceil _
    have c₃ : ((t * a : ℝ≥0) : ℝ) * S.lam i ≤ n i := Nat.le_ceil _
    have c₄ : (n i : ℝ) < (t * a : ℝ≥0) * S.lam i + 1 := Nat.ceil_lt_add_one (by positivity)
    push_cast at this c₃ c₄
    refine this.trans (abs_le.2 ⟨?_, ?_⟩) <;> nlinarith [Nat.le_ceil ((t : ℝ) * c), t.coe_nonneg,
      Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ t * c)])
  have integrable_eq_fld_2 i : S.A.ConvexMeasureReductionNs2 ((y₁ i).convex_measure_le_lem_8 (n i)) := (h₁.1.fin i).convex_measure_le_lem_8 _
  exact ⟨_, CoreArithmeticNs42.tensor_liouville_prop_lem_4 h₁ ⟨integrable_eq_fld_2, ⟨n, fun i => convex_measure_iff_lem_282 (h_le_hyp_12318 i) _, convex_measure_eq_lem_1030 (t * a)⟩,
    convex_measure_eq_of_tendsto_lem_18 h₁.1.mean e, ConvexMeasureNs1540.convex_measure_eq_lem_968 h₁.1 integrable_eq_fld_2 (t := 1) fun i => by
      rw [one_mul]; exact S.d.convex_measure_eventually_lem_166 (h₁.1.fin i) _⟩ e, .of_forall fun i => convex_measure_iff_lem_282 (h_le_hyp_12318 i) _⟩
private theorem ConvexMeasureCalculusNs.box {a a'} (h : x ∈ S.ConvexMeasureCalculusNs a) (h' : z ∈ S.ConvexMeasureCalculusNs a') :
    x ⊞₂ z ∈ S.ConvexMeasureCalculusNs (a + a' + 2) := by
  obtain ⟨y, hy, hl⟩ := h
  obtain ⟨y', hy', hl'⟩ := h'
  refine ⟨_, (CoreArithmeticNs42.box hy hy').1, ?_⟩
  filter_upwards [hl, hl', convex_measure_eventually_lem_86 S] with i h₁ h₂ h₃
  refine (h₁.box h₂).core_arithmetic_le_lem_78 ((Nat.cast_le (α := ℝ)).1 ?_)
  have := Nat.le_ceil (((a + a' + 2 : ℝ≥0) : ℝ) * S.lam i)
  push_cast at this ⊢
  linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ a * S.lam i),
    Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ a' * S.lam i)]
private theorem ConvexMeasureCalculusNs.matrix_linear_eq_lem_120 {a} (h : x ∈ S.ConvexMeasureCalculusNs a) (g : ProjectiveVarieties) : S.convexMeasureDef_390 g x ∈ S.ConvexMeasureCalculusNs a := by
  obtain ⟨y, hy, hl⟩ := h
  exact ⟨_, (CoreArithmeticNs42.matrix_linear_eq_lem_120 hy g).1, hl.mono fun i hi => convex_measure_le_lem_210 hi (g i)⟩
private theorem CoreArithmeticNs42.convex_measure_mem_lem_234 (h : S.CoreArithmeticNs42 y x) (a : ℝ≥0) : S.convexMeasureDef_188 a x ∈ S.ConvexMeasureCalculusNs (2 * a) := by
  obtain ⟨y', hy', -, -, convexMeasureDef_462⟩ := CoreArithmeticNs42.convex_measure_le_lem_8 h a
  exact ⟨y', hy', .of_forall convexMeasureDef_462⟩
theorem CoreArithmeticNs42.core_arithmetic_prop_of_prime_lem_8 (h : S.CoreArithmeticNs42 y x)
    (ht : ∀ ε > 0, ∃ a : ℝ≥0, ∀ᶠ i in (R.U : Filter ℕ),
      dist (y i) ((y i).convex_measure_le_lem_8 (a * S.lam i)) ≤ ε * S.lam i) :
    x ∈ S.ArtinGaloisNs2378 := by
  have hn := (CoreArithmeticNs42.tendsto_eq_lem_524 h).2.2
  refine ⟨⟨y, h⟩, Metric.mem_closure_iff.2 fun ε hε => ?_⟩
  obtain ⟨a, ha⟩ := ht (ε / 4) (by positivity)
  refine ⟨S.convexMeasureDef_188 a x, Set.mem_iUnion.2 ⟨2 * a, CoreArithmeticNs42.convex_measure_mem_lem_234 h a⟩, ?_⟩
  obtain ⟨-, hy, rfl⟩ := h
  rw [S.tendsto_eq_lem_58]
  refine (le_of_tendsto_of_tendsto (CoreArithmeticNs228.tendsto_eq_lem_554 _ _) (hn.add_const (ε / 4)) ?_).trans_lt
    (by linarith)
  filter_upwards [ha, (CoreArithmeticNs1618.tendsto_eventually_lem_44 S).eventually_gt_atTop 0] with i hi hl
  show dist (y i) ((y i).convex_measure_le_lem_8 (a * S.lam i)).matrix_linear_eq_lem_3254 / S.lam i ≤ _
  rw [div_add' _ _ _ hl.ne', div_le_div_iff_of_pos_right hl]
  linarith [dist_triangle (y i) (y i).matrix_linear_eq_lem_3254 ((y i).convex_measure_le_lem_8 (a * S.lam i)).matrix_linear_eq_lem_3254,
    FilteredRingGrading.abs_le_lem_1176 (convex_measure_eq_lem_1214 S.A) (y i) ((y i).convex_measure_le_lem_8 (a * S.lam i))]
private theorem artin_galois_prop_of_mvpoly_poly_lem_48 {f : S.convexMeasureDef_686 → S.convexMeasureDef_686} (hf : Continuous f)
    (rep : ∀ y x, S.CoreArithmeticNs42 y x → ∃ y', S.CoreArithmeticNs42 y' (f x))
    (bdd : ∀ a, ∀ x ∈ S.ConvexMeasureCalculusNs a, ∃ a', f x ∈ S.ConvexMeasureCalculusNs a') : ∀ x ∈ S.ArtinGaloisNs2378, f x ∈ S.ArtinGaloisNs2378 := by
  rintro x ⟨⟨y, hy⟩, hx⟩
  refine ⟨rep y x hy, closure_mono ?_ (image_closure_subset_closure_image hf ⟨x, hx, rfl⟩)⟩
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hw
  obtain ⟨a', h'⟩ := bdd a w ha
  exact Set.mem_iUnion.2 ⟨a', h'⟩
variable (S)
theorem convex_measure_mem_lem_268 : (0 : S.convexMeasureDef_686) ∈ S.ArtinGaloisNs2378 := by
  exact ConvexMeasureCalculusNs.core_arithmetic_prop_of_prime_lem_8 (a := 0) ⟨fun _ => 0, combinatorics_graph_eventually_lem_28, .of_forall fun i => by
    simpa using ConvexMeasureNs2026.ConvexMeasureNs836.mvpoly_poly_eq_lem_20⟩
theorem convex_measure_mem_lem_140 (t : ℝ≥0) : ∀ x ∈ S.ArtinGaloisNs2378, t • x ∈ S.ArtinGaloisNs2378 := by
  exact artin_galois_prop_of_mvpoly_poly_lem_48 (LipschitzWith.of_dist_le_mul fun x y => (CoreArithmeticNs3666.convex_measure_eq_zero_lem t x y).le).continuous
    (fun _ _ h => (CoreArithmeticNs42.smul h t).imp fun _ h => h.1) fun a _ h => ⟨t * a, ConvexMeasureCalculusNs.smul h t⟩
theorem convex_measure_mem_lem_368 : ∀ x ∈ S.ArtinGaloisNs2378, ∀ z ∈ S.ArtinGaloisNs2378, x ⊞₂ z ∈ S.ArtinGaloisNs2378 := by
  rintro x ⟨⟨y, hy⟩, hx⟩ z ⟨⟨y', hy'⟩, hz⟩
  refine ⟨⟨_, (CoreArithmeticNs42.box hy hy').1⟩,
    map_mem_closure₂ (f := fun a b => a ⊞₂ b) CoreArithmeticNs3666.convex_measure_le_of_cont_lem_2 hx hz ?_⟩
  intro a ha b hb
  obtain ⟨c, hc⟩ := Set.mem_iUnion.1 ha
  obtain ⟨c', hc'⟩ := Set.mem_iUnion.1 hb
  exact Set.mem_iUnion.2 ⟨_, ConvexMeasureCalculusNs.box hc hc'⟩
theorem convex_measure_mem_lem_78 (g : ProjectiveVarieties) : ∀ x ∈ S.ArtinGaloisNs2378, S.convexMeasureDef_390 g x ∈ S.ArtinGaloisNs2378 := by
  exact artin_galois_prop_of_mvpoly_poly_lem_48 (S.convex_measure_eq_zero_lem_28 g).continuous (fun _ _ h => ⟨_, (CoreArithmeticNs42.matrix_linear_eq_lem_120 h g).1⟩)
    fun a _ h => ⟨a, ConvexMeasureCalculusNs.matrix_linear_eq_lem_120 h g⟩
theorem convex_measure_mem_lem_234 (a : ℝ≥0) : ∀ x ∈ S.ArtinGaloisNs2378, S.convexMeasureDef_188 a x ∈ S.ConvexMeasureCalculusNs (2 * a) := by
  rintro x ⟨⟨y, hy⟩, -⟩
  exact CoreArithmeticNs42.convex_measure_mem_lem_234 hy a
theorem convex_measure_eq_lem_5824 (x : S.convexMeasureDef_686) : S.convexMeasureDef_390 1 x = x := by
  obtain ⟨p, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem x
  rw [S.convex_measure_eq_lem_3228]
  exact TensorLiouvilleNs162.abs_eventually_lem (.of_forall fun i => one_smul _ (p.val i))
theorem convex_measure_eq_lem_6962 (g h : ProjectiveVarieties) (x : S.convexMeasureDef_686) : S.convexMeasureDef_390 (g * h) x = S.convexMeasureDef_390 g (S.convexMeasureDef_390 h x) := by
  obtain ⟨p, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem x
  rw [S.convex_measure_eq_lem_3228, S.convex_measure_eq_lem_3228, S.convex_measure_eq_lem_3228]
  exact TensorLiouvilleNs162.abs_eventually_lem (.of_forall fun i => mul_smul (g i) (h i) (p.val i))
theorem convex_measure_eq_lem_6466 (g : ProjectiveVarieties) (x z : S.convexMeasureDef_686) : S.convexMeasureDef_390 g (x ⊞₂ z) = S.convexMeasureDef_390 g x ⊞₂ S.convexMeasureDef_390 g z := by
  obtain ⟨p, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem x
  obtain ⟨q, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem z
  obtain ⟨w, hw, e⟩ := TensorLiouvilleNs162.tensor_liouville_eq_lem_900 p q
  obtain ⟨w', hw', e'⟩ := TensorLiouvilleNs162.tensor_liouville_eq_lem_900 (CoreArithmeticNs228.matrix_linear_eq_lem_120 g p) (CoreArithmeticNs228.matrix_linear_eq_lem_120 g q)
  rw [e, S.convex_measure_eq_lem_3228, S.convex_measure_eq_lem_3228, S.convex_measure_eq_lem_3228, e']
  exact TensorLiouvilleNs162.abs_eventually_lem (.of_forall fun i => (congrArg _ (hw i)).trans
    ((S.A.toConvexMeasureNs210.convex_measure_eq_lem_4974 _ _ _).trans (hw' i).symm))
theorem convex_measure_eq_lem_7084 (g : ProjectiveVarieties) (t : ℝ≥0) (x : S.convexMeasureDef_686) : S.convexMeasureDef_390 g (t • x) = t • S.convexMeasureDef_390 g x := by
  obtain ⟨p, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem x
  rw [TensorLiouvilleNs162.core_arithmetic_eq_lem_208, S.convex_measure_eq_lem_3228, S.convex_measure_eq_lem_3228, TensorLiouvilleNs162.core_arithmetic_eq_lem_208]
  exact TensorLiouvilleNs162.abs_eventually_lem (.of_forall fun i => S.A.toConvexMeasureNs210.convex_measure_eq_lem_4068 (g i) t (p.val i))
theorem convex_measure_eq_lem_7086 (g : ProjectiveVarieties) (x z : S.convexMeasureDef_686) : CoreArithmeticNs3666.tensorLiouvilleDef_126 (S.convexMeasureDef_390 g x) (S.convexMeasureDef_390 g z) = CoreArithmeticNs3666.tensorLiouvilleDef_126 x z := by
  obtain ⟨p, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem x
  obtain ⟨q, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem z
  rw [S.convex_measure_eq_lem_3228, S.convex_measure_eq_lem_3228]
  exact tendsto_nhds_unique (TensorLiouvilleNs162.tendsto_eq_lem_540 (CoreArithmeticNs228.matrix_linear_eq_lem_120 g p) (CoreArithmeticNs228.matrix_linear_eq_lem_120 g q)) ((TensorLiouvilleNs162.tendsto_eq_lem_540 p q).congr
    fun i => congrArg _ (ConvexMeasureNs210.convex_measure_eq_lem_6266 _ (g i) (p.val i) (q.val i)).symm)
end ConvexMeasureNs30

end PlacedTensorLiouville.Heights
