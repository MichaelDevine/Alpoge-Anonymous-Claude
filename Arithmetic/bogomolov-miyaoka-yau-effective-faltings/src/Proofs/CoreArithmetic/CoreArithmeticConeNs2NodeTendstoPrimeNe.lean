module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMapConvexMeasure1792
import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticConeNs2
open CoreArithmeticNs3666 ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

section MatrixLinearNs1560
variable (p : ℕ) [Fact p.Prime]

theorem tendsto_prime_ne_zero_lem (f : ℕ) : (p : ℝ≥0) ^ f ≠ 0 := pow_ne_zero f (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

theorem tendsto_prime_eq_lem_2 : Tendsto (fun f : ℕ => (p : ℝ) ^ f) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)

def convexMeasureDef_462 (f : ℕ) (z : M.F) : M.F := ((p : ℝ≥0) ^ f)⁻¹ • convex_measure_eq_lem_3002 (p ^ f * f) ((p : ℝ≥0) ^ f • z)

theorem convex_measure_le_lem_3772 (f : ℕ) (z : M.F) : (p : ℝ≥0) ^ f • convexMeasureDef_462 p f z = convex_measure_eq_lem_3002 (p ^ f * f) ((p : ℝ≥0) ^ f • z) :=
  smul_inv_smul₀ (tendsto_prime_ne_zero_lem p f) _

theorem core_arithmetic_le_lem_2986 (f : ℕ) (z : M.F) : ConvexMeasureNs836 ((p : ℝ≥0) ^ f • convexMeasureDef_462 p f z) (p ^ f * f) :=
  convex_measure_le_lem_3772 p f z ▸ convex_measure_eq_lem_1544 _ _

theorem convex_measure_le_lem_1422 (f : ℕ) (z : M.F) : dist (convexMeasureDef_462 p f z) z ≤ √M.mass_2 / p ^ f + dist z (z.convex_measure_le_lem_8 f) := by
  have round : dist (convexMeasureDef_462 p f z) (z.convex_measure_le_lem_8 f) ≤ √M.mass_2 / p ^ f := by
    have sum_ne_zero_of_abs_lem := FilteredRingGrading.convex_measure_le_lem_3330 (θ := 0) one_pos ((p : ℝ≥0) ^ f • z.convex_measure_le_lem_8 f)
    conv_lhs => rw [← inv_smul_smul₀ (tendsto_prime_ne_zero_lem p f) (z.convex_measure_le_lem_8 f)]
    rw [convexMeasureDef_462, CoreArithmeticNs3666.convex_measure_eq_zero_lem, convex_measure_eq_lem_3002, Nat.cast_mul, Nat.cast_pow, FilteredRingGrading.convex_measure_lt_lem_384 (tendsto_prime_ne_zero_lem p f), dist_comm,
      div_eq_inv_mul]
    push_cast
    gcongr
    exact sum_ne_zero_of_abs_lem.trans_eq (one_mul _)
  linarith [dist_triangle_right (convexMeasureDef_462 p f z) z (z.convex_measure_le_lem_8 f)]

theorem tendsto_eq_lem_188 (z : M.F) : Tendsto (fun f => convexMeasureDef_462 p f z) atTop (𝓝 z) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun f => convex_measure_le_lem_1422 p f z) ?_)
  simpa using ((tendsto_prime_eq_lem_2 p).const_div_atTop √M.mass_2).add (FilteredRingGrading.tendsto_abs_integral_eq_lem_2 z)

theorem core_arithmetic_mem_lem_1242 {𝒟 : Set (AbelianHeightsNs22 M)} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) {z : M.F} (hz : ∀ a, z.step a ∈ 𝒟) (f : ℕ)
    (a : ℝ) : (convexMeasureDef_462 p f z).step a ∈ 𝒟 := by
  rw [convexMeasureDef_462, FilteredRingGrading.convex_measure_eq_lem_7182 (inv_ne_zero (tendsto_prime_ne_zero_lem p f)), convex_measure_eq_lem_3002, FilteredRingGrading.convex_measure_eq_lem_5548, FilteredRingGrading.convex_measure_le_lem_2954,
    FilteredRingGrading.convex_measure_eq_lem_7182 (tendsto_prime_ne_zero_lem p f)]
  split_ifs
  exacts [top, hz _, bot]
end MatrixLinearNs1560

section Node
omit [Field K]
def coreArithmeticDef_22 (N : Finset (OnePoint K)) (v : Fin N.card) : OnePoint K := N.equivFin.symm v

theorem core_arithmetic_exists_of_card_lem_6 (N : Finset (OnePoint K)) (v : Fin N.card) : coreArithmeticDef_22 N v ∈ N := (N.equivFin.symm v).2

theorem matrix_linear_eq_of_zmod_lem_102 {N : Finset (OnePoint K)} {w : OnePoint K} (hw : w ∈ N) : ∃ v, coreArithmeticDef_22 N v = w :=
  ⟨N.equivFin ⟨w, hw⟩, by simp [coreArithmeticDef_22]⟩

theorem sum_mem_lem_1292 {A : Type*} [AddCommMonoid A] (N : Finset (OnePoint K)) (F : OnePoint K → A) :
    ∑ v, F (coreArithmeticDef_22 N v) = ∑ w ∈ N, F w :=
  (N.equivFin.symm.sum_comp fun w => F w).trans (Finset.sum_coe_sort N F)
end Node

theorem core_arithmetic_ne_lem_110 {a b : OnePoint K} (h : a ≠ b) :
    matrixDef_26 a 0 0 * matrixDef_26 b 0 1 ≠ matrixDef_26 a 0 1 * matrixDef_26 b 0 0 := by
  cases a <;> cases b <;> simp_all [matrixDef_26, eq_comm]

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Finset (OnePoint K))

structure CombinatoricsGraphNs372 (f : ℕ) (y : OnePoint K → CoreArithmeticNs2402 M) (D : Data2 M N.card) : Prop where
  g : D.g = fun v => matrixDef_26 (matrix_linear_exists_of_poly_lem p f (coreArithmeticDef_22 N v))
  z : ∀ v, D.z v = (p : ℝ≥0) ^ f • y (coreArithmeticDef_22 N v)
  fib : ∀ s, D.matrixLinearDef_38.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 (matrix_linear_exists_of_poly_lem p f s)) = (p : ℝ≥0) ^ f • convexMeasureDef_844 p N y s

theorem core_arithmetic_exists_lem_1176 (f : ℕ) {y : OnePoint K → CoreArithmeticNs2402 M} (hy : ∀ v ∈ N, ∃ R, ConvexMeasureNs836 ((p : ℝ≥0) ^ f • y v) R) :
    ∃ D, CombinatoricsGraphNs372 p N f y D := by
  classical
  choose R hR using fun v => hy _ (core_arithmetic_exists_of_card_lem_6 N v)
  have inj : Function.Injective fun v => matrix_linear_exists_of_poly_lem p f (coreArithmeticDef_22 N v) := fun v w h =>
    N.equivFin.symm.injective (Subtype.ext (Function.LeftInverse.injective ((ConvexMeasureNs412.convexMeasureDef_12 K p).abs_eq_lem_736 f) h))
  let D : Data2 M N.card :=
    { g v := matrixDef_26 (matrix_linear_exists_of_poly_lem p f (coreArithmeticDef_22 N v))
      det v := by rw [det_ne_zero_lem_108]; exact one_ne_zero
      IsMatrixLePred24 _ _ h := core_arithmetic_ne_lem_110 (inj.ne h)
      z v := (p : ℝ≥0) ^ f • y (coreArithmeticDef_22 N v)
      R := R
      int := hR }
  refine ⟨D, rfl, fun _ => rfl, fun s => ?_⟩
  rw [← convex_measure_eq_lem_3034 p N y s f]
  refine (convex_measure_eq_lem_7620 p _ _ _ D (fun v => matrix_linear_exists_of_poly_lem p f (coreArithmeticDef_22 N v)) (fun w => ⟨fun hw => ?_, ?_⟩)
    (fun v => (matrix_linear_iff_lem_114 _ _).2 rfl) fun v => by rw [ConvexMeasureNs412.abs_eq_lem_736]).symm
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨v, rfl⟩ := matrix_linear_eq_of_zmod_lem_102 hu
    exact ⟨v, rfl⟩
  · rintro ⟨v, rfl⟩
    exact Finset.mem_image_of_mem _ (core_arithmetic_exists_of_card_lem_6 N v)

theorem tendsto_exists_lem_16 (f : ℕ) (z : OnePoint K → CoreArithmeticNs2402 M) : ∃ D, CombinatoricsGraphNs372 p N f (fun v => convexMeasureDef_462 p f (z v)) D :=
  core_arithmetic_exists_lem_1176 p N f fun v _ => ⟨_, core_arithmetic_le_lem_2986 p f (z v)⟩

theorem tendsto_eq_lem_78 {y : ℕ → OnePoint K → CoreArithmeticNs2402 M} {z : OnePoint K → CoreArithmeticNs2402 M}
    (h : ∀ v ∈ N, Tendsto (fun f => y f v) atTop (𝓝 (z v))) (s : OnePoint K) :
    Tendsto (fun f => convexMeasureDef_844 p N (y f) s) atTop (𝓝 (convexMeasureDef_844 p N z s)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun f => sum_eq_zero_lem_60 p N _ z s) ?_)
  simpa using tendsto_finsetSum N fun v core_arithmetic_eq_lem_15176 => tendsto_iff_dist_tendsto_zero.1 (h v core_arithmetic_eq_lem_15176)

theorem tendsto_eq_lem_438 (z : OnePoint K → CoreArithmeticNs2402 M) (s : OnePoint K) :
    Tendsto (fun f => convexMeasureDef_844 p N (fun v => convexMeasureDef_462 p f (z v)) s) atTop (𝓝 (convexMeasureDef_844 p N z s)) :=
  tendsto_eq_lem_78 p N (fun v _ => tendsto_eq_lem_188 p (z v)) s

theorem core_arithmetic_mem_of_card_lem {𝒟 : Set (AbelianHeightsNs22 M)} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) (closed : ConvexMeasureNs2062.core_arithmetic_eq_lem_154 𝒟 ⊆ 𝒟)
    (fib : ∀ D : Data2 M N.card, (∀ v a, (D.z v).step a ∈ 𝒟) → ∀ q ≠ 0, ∀ a, (D.matrixLinearDef_38.convex_measure_eq_lem_120 q).step a ∈ 𝒟)
    {z : OnePoint K → CoreArithmeticNs2402 M} (hz : ∀ v ∈ N, ∀ a, (z v).step a ∈ 𝒟) (s : OnePoint K) (a : ℝ) :
    (convexMeasureDef_844 p N z s).step a ∈ 𝒟 := by
  refine (FilteredRingGrading.closed_abs_mem_lem_2 closed).mem_of_tendsto (tendsto_eq_lem_438 p N z s) (.of_forall fun f b => ?_) a
  obtain ⟨D, hD⟩ := tendsto_exists_lem_16 p N f z
  have steps : ∀ v c, (D.z v).step c ∈ 𝒟 := fun v c => by
    rw [hD.z, FilteredRingGrading.convex_measure_eq_lem_7182 (tendsto_prime_ne_zero_lem p f)]
    exact core_arithmetic_mem_lem_1242 p top bot (hz _ (core_arithmetic_exists_of_card_lem_6 N v)) f _
  rw [← inv_smul_smul₀ (tendsto_prime_ne_zero_lem p f) (convexMeasureDef_844 p N _ s), ← hD.fib, FilteredRingGrading.convex_measure_eq_lem_7182 (inv_ne_zero (tendsto_prime_ne_zero_lem p f))]
  exact fib D steps _ (convex_measure_ne_zero_lem_80 _) _
end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticConeNs2
