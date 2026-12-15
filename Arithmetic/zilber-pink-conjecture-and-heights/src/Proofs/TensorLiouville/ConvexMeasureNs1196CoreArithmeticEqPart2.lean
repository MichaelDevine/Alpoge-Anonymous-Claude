module
public import Proofs.TensorLiouville.ConvexMeasureNs2026TensorLiouvilleIffPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1196ConvexMeasureLePart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1196
open CoreArithmeticNs3666 ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K]
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Finset (OnePoint K)) (s : OnePoint K)

theorem core_arithmetic_eq_lem_15010 [DecidableEq (OnePoint K)] {M : ConvexMeasureNs826.{0} K} (w : OnePoint K → CoreArithmeticNs2402 M) (e : ℕ) :
    convexMeasureDef_844 p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v) s =
      ((p : ℝ≥0) ^ e)⁻¹ • convexMeasureDef_844 p (N.image (matrix_linear_exists_of_poly_lem p e)) (fun v => w ((ConvexMeasureNs412.convexMeasureDef_12 K p).up e v)) (matrix_linear_exists_of_poly_lem p e s) := by
  have hq : ((p : ℝ≥0) ^ e) ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  have h := convex_measure_eq_lem_3034 p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v) s e
  simp only [smul_smul, mul_inv_cancel₀ hq, one_smul] at h
  rw [h, smul_smul, inv_mul_cancel₀ hq, one_smul]

omit [Infinite K] in
theorem tensor_liouville_le_lem_122 {M : ConvexMeasureNs826.{0} K} (x : M.F) {A Q : ℝ≥0} (hQ : Q ≠ 0) {R : ℕ} (hR : Q * A ≤ R) :
    dist x (Q⁻¹ • convex_measure_eq_lem_3002 R (Q • x.convex_measure_le_lem_8 A)) ≤ dist x (x.convex_measure_le_lem_8 A) + (Q⁻¹ : ℝ≥0) * √M.mass_2 := by
  have hz : (Q • x.convex_measure_le_lem_8 A).ConvexMeasureNs78 ((R : ℝ≥0) : ℝ) :=
    ((FilteredRingGrading.convex_measure_prop_lem_1338 x A).smul Q).mono (by exact_mod_cast hR)
  have hr : dist (Q • x.convex_measure_le_lem_8 A) (convex_measure_eq_lem_3002 R (Q • x.convex_measure_le_lem_8 A)) ≤ √M.mass_2 := by
    simpa [convex_measure_eq_lem_3002, hz.convex_measure_le_lem_2782, ConvexMeasureNs826.sum_mem_lem_2074] using FilteredRingGrading.convex_measure_le_lem_3330 (θ := 0) one_pos (Q • x.convex_measure_le_lem_8 A)
  have hd : dist (x.convex_measure_le_lem_8 A) (Q⁻¹ • convex_measure_eq_lem_3002 R (Q • x.convex_measure_le_lem_8 A)) =
      ((Q⁻¹ : ℝ≥0) : ℝ) * dist (Q • x.convex_measure_le_lem_8 A) (convex_measure_eq_lem_3002 R (Q • x.convex_measure_le_lem_8 A)) := by
    rw [← CoreArithmeticNs3666.convex_measure_eq_zero_lem, smul_smul, inv_mul_cancel₀ hQ, one_smul]
  calc _ ≤ dist x (x.convex_measure_le_lem_8 A) + dist (x.convex_measure_le_lem_8 A) (Q⁻¹ • convex_measure_eq_lem_3002 R (Q • x.convex_measure_le_lem_8 A)) := dist_triangle _ _ _
    _ ≤ _ := by rw [hd]; gcongr

omit [Infinite K] in
theorem convex_measure_prop_lem_190 {M : ConvexMeasureNs826.{0} K} {x : M.F} {R : ℕ} (h : ConvexMeasureNs836 x R) : x.ConvexMeasureNs78 (R : ℝ≥0) := by
  obtain ⟨hc, hlo, hhi⟩ := h
  refine ⟨fun a ha => top_unique ?_, fun a ha => le_bot_iff.1 ?_⟩
  · rw [← hlo]
    exact x.anti (by simpa using ha)
  · have h1 : (R : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using ha)
    rw [hc a, ← hhi]
    exact x.anti (by exact_mod_cast (show (R : ℤ) + 1 ≤ ⌈a⌉ by omega))

variable {I : Type} {𝒰 : Ultrafilter I} {M : I → ConvexMeasureNs826.{0} K} {M' : ConvexMeasureNs826.{0} K} {U : ConvexMeasureNs826.TensorLiouvilleNs12 𝒰 M M'}
  {w : OnePoint K → ∀ i, (M i).F} {y : OnePoint K → CoreArithmeticNs2402 M'} {R : ℕ}

theorem tensor_liouville_eq_lem_694 (hw : ∀ v ∈ N, ∀ i, ConvexMeasureNs836 (w v i) R) (hy : ∀ v ∈ N, TensorLiouvilleNs88 U (w v) (y v)) :
    TensorLiouvilleNs88 U (fun i => convexMeasureDef_844 p N (fun v => w v i) s) (convexMeasureDef_844 p N y s) := by
  have hyR : ∀ v ∈ N, ConvexMeasureNs836 (y v) R := fun v core_arithmetic_eq_lem_15176 => (hy v core_arithmetic_eq_lem_15176).abs_lt_lem_104 (hw v core_arithmetic_eq_lem_15176)
  have e1 : ∀ i, convexMeasureDef_844 p N (fun v => w v i) s = cardDef_78 N (fun v => w v i) R s :=
    fun i => convex_measure_iff_lem_100 p N _ s fun v core_arithmetic_eq_lem_15176 => hw v core_arithmetic_eq_lem_15176 i
  refine tensor_liouville_prop_lem_24 fun a => ?_
  simp only [e1, convex_measure_iff_lem_100 p N y s hyR]
  refine tensor_liouville_eq_lem_480 (D := fun i => cardDef_34 N (fun v => w v i) R) (D' := cardDef_34 N y R) (fun _ => rfl) (fun _ => rfl)
    (fun v b => ?_) (convex_measure_ne_zero_lem_80 s) a
  have core_arithmetic_eq_lem_15176 := (N.equivFin.symm v).2
  have e2 : ∀ i, convex_measure_eq_lem_3002 R (w (N.equivFin.symm v).1 i) = w _ i := fun i => (hw _ core_arithmetic_eq_lem_15176 i).convex_measure_eq_lem_3002
  show (U.IsSubmoduleIffPred fun i => (convex_measure_eq_lem_3002 R (w (N.equivFin.symm v).1 i)).step b) = (convex_measure_eq_lem_3002 R (y (N.equivFin.symm v).1)).step b
  simp only [e2, (hyR _ core_arithmetic_eq_lem_15176).convex_measure_eq_lem_3002]
  exact (hy _ core_arithmetic_eq_lem_15176).convex_measure_mem_lem_424 (hw _ core_arithmetic_eq_lem_15176) b

theorem tensor_liouville_eq_lem_808 (hw : ∀ v ∈ N, ∀ i, ConvexMeasureNs836 (w v i) R) (hy : ∀ v ∈ N, TensorLiouvilleNs88 U (w v) (y v)) (e : ℕ) :
    TensorLiouvilleNs88 U (fun i => convexMeasureDef_844 p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v i) s)
      (convexMeasureDef_844 p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • y v) s) := by
  classical
  simp only [core_arithmetic_eq_lem_15010]
  refine TensorLiouvilleNs88.smul ?_ (inv_ne_zero (pow_ne_zero _ (NeZero.ne _)))
  refine tensor_liouville_eq_lem_694 p _ _ (w := fun v => w ((ConvexMeasureNs412.convexMeasureDef_12 K p).up e v)) (R := R)
    (Finset.forall_mem_image.2 fun u hu => by simpa [ConvexMeasureNs412.abs_eq_lem_736] using hw u hu)
    (Finset.forall_mem_image.2 fun u hu => by simpa [ConvexMeasureNs412.abs_eq_lem_736] using hy u hu)

omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem witt_subspace_le_of_matrix_zmod_lem {C : ℝ} (hC : ∀ i, (M i).mass_2 ≤ C) {x : OnePoint K → ∀ i, (M i).F} (hx : ∀ v ∈ N, TensorLiouvilleNs82 𝒰 (x v))
    {ε : ℝ} (hε : 0 < ε) : ∃ (e R : ℕ) (w : OnePoint K → ∀ i, (M i).F), (∀ v i, ConvexMeasureNs836 (w v i) R) ∧
      ∀ᶠ i in (𝒰 : Filter I), ∀ v ∈ N, dist (x v i) (((p : ℝ≥0) ^ e)⁻¹ • w v i) ≤ ε := by
  obtain ⟨A, hA⟩ := tensor_liouville_eventually_lem_76 N hx (half_pos hε)
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (√C / (ε / 2)) (by exact_mod_cast (Fact.out : p.Prime).one_lt : (1 : ℝ) < p)
  have hQ : ((p : ℝ≥0) ^ e) ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  have key : (((((p : ℝ≥0) ^ e)⁻¹ : ℝ≥0)) : ℝ) * √C ≤ ε / 2 := by
    rw [div_lt_iff₀ (half_pos hε)] at he
    rw [NNReal.coe_inv, inv_mul_le_iff₀ (by positivity)]
    push_cast
    linarith
  refine ⟨e, ⌈(p : ℝ≥0) ^ e * A⌉₊, fun v i => convex_measure_eq_lem_3002 _ (((p : ℝ≥0) ^ e) • (x v i).convex_measure_le_lem_8 A),
    fun v i => convex_measure_eq_lem_1544 _ _, ?_⟩
  filter_upwards [hA] with i hi v core_arithmetic_eq_lem_15176
  refine (tensor_liouville_le_lem_122 _ hQ (Nat.le_ceil _)).trans ?_
  linarith [hi v core_arithmetic_eq_lem_15176, (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hC i)) (NNReal.coe_nonneg _)).trans key]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1196
