module

public import Proofs.TensorLiouville.ConvexMeasureNs2026TensorLiouvilleIff
public import Proofs.ConvexMeasure.ConvexMeasureNs1196ConvexMeasureLe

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
  have hQ : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have := convex_measure_eq_lem_3034 p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v) s e
  simp only [smul_smul, mul_inv_cancel₀ hQ, one_smul] at this
  rw [this, smul_smul, inv_mul_cancel₀ hQ, one_smul]

omit [Infinite K] in
theorem tensor_liouville_le_lem_122 {M : ConvexMeasureNs826.{0} K} (x : M.F) {A Q : ℝ≥0} (hQ : Q ≠ 0) {R : ℕ} (hR : Q * A ≤ R) :
    dist x (Q⁻¹ • convex_measure_eq_lem_3002 R (Q • x.convex_measure_le_lem_8 A)) ≤ dist x (x.convex_measure_le_lem_8 A) + (Q⁻¹ : ℝ≥0) * √M.mass_2 := by
  refine (dist_triangle _ (x.convex_measure_le_lem_8 A) _).trans (add_le_add le_rfl ?_)
  have computable_exists_lem_38 : (Q • x.convex_measure_le_lem_8 A).ConvexMeasureNs78 (R : ℝ≥0) := ((FilteredRingGrading.convex_measure_prop_lem_1338 x A).smul Q).mono (by exact_mod_cast hR)
  have e : x.convex_measure_le_lem_8 A = Q⁻¹ • Q • x.convex_measure_le_lem_8 A := by rw [smul_smul, inv_mul_cancel₀ hQ, one_smul]
  rw [convex_measure_eq_lem_3002, computable_exists_lem_38.convex_measure_le_lem_2782]
  nth_rw 1 [e]
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  exact mul_le_mul_of_nonneg_left ((FilteredRingGrading.convex_measure_le_lem_3330 one_pos _).trans_eq (one_mul _)) (NNReal.coe_nonneg _)

omit [Infinite K] in
theorem convex_measure_prop_lem_190 {M : ConvexMeasureNs826.{0} K} {x : M.F} {R : ℕ} (h : ConvexMeasureNs836 x R) : x.ConvexMeasureNs78 (R : ℝ≥0) := by
  refine ⟨fun a ha => top_unique (h.2.1.ge.trans (x.anti ha)), fun a ha => bot_unique ?_⟩
  rw [h.1 a]
  refine (x.anti ?_).trans h.2.2.le
  exact_mod_cast Int.lt_ceil.2 (show ((R : ℤ) : ℝ) < a from by exact_mod_cast ha)

variable {I : Type} {𝒰 : Ultrafilter I} {M : I → ConvexMeasureNs826.{0} K} {M' : ConvexMeasureNs826.{0} K} {U : ConvexMeasureNs826.TensorLiouvilleNs12 𝒰 M M'}
  {w : OnePoint K → ∀ i, (M i).F} {y : OnePoint K → CoreArithmeticNs2402 M'} {R : ℕ}

theorem tensor_liouville_eq_lem_694 (hw : ∀ v ∈ N, ∀ i, ConvexMeasureNs836 (w v i) R) (hy : ∀ v ∈ N, TensorLiouvilleNs88 U (w v) (y v)) :
    TensorLiouvilleNs88 U (fun i => convexMeasureDef_844 p N (fun v => w v i) s) (convexMeasureDef_844 p N y s) := by
  have int : ∀ v ∈ N, ConvexMeasureNs836 (y v) R := fun v core_arithmetic_eq_lem_15176 => (hy v core_arithmetic_eq_lem_15176).abs_lt_lem_104 (hw v core_arithmetic_eq_lem_15176)
  rw [convex_measure_iff_lem_100 p N y s int, funext fun i => convex_measure_iff_lem_100 p N (fun v => w v i) s fun v core_arithmetic_eq_lem_15176 => hw v core_arithmetic_eq_lem_15176 i]
  refine tensor_liouville_prop_lem_24 (tensor_liouville_eq_lem_480 (D := fun i => cardDef_34 N (fun v => w v i) R) (fun _ => rfl) (fun _ => rfl)
    (fun v a => ?_) (convex_measure_ne_zero_lem_80 s))
  have core_arithmetic_eq_lem_15176 := (N.equivFin.symm v).2
  simp only [cardDef_34, fun i => (hw _ core_arithmetic_eq_lem_15176 i).convex_measure_eq_lem_3002, (int _ core_arithmetic_eq_lem_15176).convex_measure_eq_lem_3002]
  exact (hy _ core_arithmetic_eq_lem_15176).convex_measure_mem_lem_424 (hw _ core_arithmetic_eq_lem_15176) a

theorem tensor_liouville_eq_lem_808 (hw : ∀ v ∈ N, ∀ i, ConvexMeasureNs836 (w v i) R) (hy : ∀ v ∈ N, TensorLiouvilleNs88 U (w v) (y v)) (e : ℕ) :
    TensorLiouvilleNs88 U (fun i => convexMeasureDef_844 p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v i) s)
      (convexMeasureDef_844 p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • y v) s) := by
  classical
  have hQ : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have mem : ∀ v ∈ N.image (matrix_linear_exists_of_poly_lem p e), (ConvexMeasureNs412.convexMeasureDef_12 K p).up e v ∈ N := fun v core_arithmetic_eq_lem_15176 => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 core_arithmetic_eq_lem_15176
    rwa [ConvexMeasureNs412.abs_eq_lem_736]
  simp only [core_arithmetic_eq_lem_15010]
  exact (tensor_liouville_eq_lem_694 p _ _ (fun v core_arithmetic_eq_lem_15176 => hw _ (mem v core_arithmetic_eq_lem_15176)) fun v core_arithmetic_eq_lem_15176 => hy _ (mem v core_arithmetic_eq_lem_15176)).smul (inv_ne_zero hQ)

omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem witt_subspace_le_of_matrix_zmod_lem {C : ℝ} (hC : ∀ i, (M i).mass_2 ≤ C) {x : OnePoint K → ∀ i, (M i).F} (hx : ∀ v ∈ N, TensorLiouvilleNs82 𝒰 (x v))
    {ε : ℝ} (hε : 0 < ε) : ∃ (e R : ℕ) (w : OnePoint K → ∀ i, (M i).F), (∀ v i, ConvexMeasureNs836 (w v i) R) ∧
      ∀ᶠ i in (𝒰 : Filter I), ∀ v ∈ N, dist (x v i) (((p : ℝ≥0) ^ e)⁻¹ • w v i) ≤ ε := by
  obtain ⟨A, hA⟩ := tensor_liouville_eventually_lem_76 N hx (half_pos hε)
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (√C / (ε / 2)) hp
  have hQ : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  refine ⟨e, ⌈(p : ℝ≥0) ^ e * A⌉₊, fun v i => convex_measure_eq_lem_3002 _ ((p : ℝ≥0) ^ e • (x v i).convex_measure_le_lem_8 A),
    fun v i => convex_measure_eq_lem_1544 _ _, hA.mono fun i hi v core_arithmetic_eq_lem_15176 => (tensor_liouville_le_lem_122 _ hQ (Nat.le_ceil _)).trans ?_⟩
  have small : ((((p : ℝ≥0) ^ e)⁻¹ : ℝ≥0) : ℝ) * √(M i).mass_2 ≤ ε / 2 := by
    push_cast
    rw [inv_mul_le_iff₀ (by positivity)]
    exact (Real.sqrt_le_sqrt (hC i)).trans ((div_lt_iff₀ (half_pos hε)).1 he).le
  linarith [hi v core_arithmetic_eq_lem_15176]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1196
