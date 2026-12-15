module

public import Proofs.ConvexMeasure.ConvexMeasureNs266CubeConvexMeasureEq
public import Proofs.MatrixLinear.ConvexMeasureNs266PPMatrixLe164

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs266

variable (Z : Full) {ℓ : ℕ} (hℓ : ℓ.Prime) (R : ConvexMeasureNs1674 ConvexMeasureNs406.CombinatoricsGraphNs34 (Z.Δ ℓ)) (hp : IsConvexMeasureEqPred138 ConvexMeasureNs406.CombinatoricsGraphNs34 (Z.Δ ℓ))
  {ρ κ : Type} [Fintype ρ] [Fintype κ]
include hℓ hp

theorem convex_measure_eq_lem_5324 {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) (β : ℝ) : R.T.ConvexMeasureNs26 (R.convex_measure_eq_lem_4730 x β) :=
  (R.convex_measure_eq_lem_5324 convex_measure_eq_lem_7592 (Z.model.convex_measure_prop_of_prime_lem.witt_subspace_eq_of_mvpoly_poly_lem_350 ℓ hℓ) hp hx β).1

theorem convex_measure_le_of_matrix_lem_26 (v : Matrix ρ κ ℤ) {x : κ → ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : ∀ i, (x i).CombinatoricsGraphNs34) (b : κ → ℝ) :
    CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v (fun i => R.convex_measure_eq_lem_4730 (x i) (b i)) ∈ R.T.C ρ ∧
      CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v (fun i => R.convex_measure_eq_lem_4730 (x i) (b i)) ≤ R.T.o.pow ρ :=
  ⟨Closed2.convex_measure_mem_of_matrix_lem_4 v fun i => (convex_measure_eq_lem_5324 Z hℓ R hp (hx i) _).1,
    core_arithmetic_le_of_matrix_lem_36 v fun i => (convex_measure_eq_lem_5324 Z hℓ R hp (hx i) _).2.1.trans (CoreArithmeticNs170.Sub.matrix_mem_lem_262 _).le⟩

theorem card_integral_lt_lem_2 [DecidableEq ρ] {s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ} (hs : s.CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34) :
    ∫ b, (R.T.artinGaloisDef_56 (R.T.IsAbsExistsPred10 (R.primePrimeDef_28 s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) = Z.J s := by
  obtain ⟨int, polynomial_rings_prop_of_finrank_lem⟩ := R.integrable_card_integral_le_lem_2 convex_measure_eq_lem_7592 (Z.model.convex_measure_prop_of_prime_lem.witt_subspace_eq_of_mvpoly_poly_lem_350 ℓ hℓ) hp s hs
  have valid : ∀ {ξ : ℝ}, 0 < ξ → (s.tensorLiouvilleDef_6 ξ).CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34 :=
    fun hξ => ⟨fun i => convex_measure_eq_lem_7592.scale (hs.1 i) hξ, hs.2⟩
  refine le_antisymm ?_ ?_
  ·
    have pos : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => n.cast_add_one_pos
    have mem := fun b => convex_measure_le_of_matrix_lem_26 Z hℓ R hp s.v hs.1 fun i => b - s.β i
    refine le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone (fun n : ℕ => (polynomial_rings_prop_of_finrank_lem _ 1 (pos n) one_pos).1) int
      (.of_forall fun b n n' h => ?_) (.of_forall fun b => ?_)) fun n => convex_measure_le_lem_3022 fun ξ hξ =>
        (polynomial_rings_prop_of_finrank_lem _ ξ (pos n) hξ).2.1.trans ((Z.model.convex_measure_prop_of_prime_lem.le ℓ hℓ _ (valid hξ)).trans (Z.model.scale s ξ hξ hs).le)
    · exact sub_le_sub_right (mono_eq_lem_106 (mem b).1 (mem b).2 (pos n) (pos n') (by simpa using h)) _
    · exact ((Closed2.tendsto_le_lem_8 (mem b).1 (mem b).2).2.2.comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).sub_const _
  ·
    obtain ⟨C, hC⟩ := convex_measure_le_of_matrix_lem_30 s.v
    refine convex_measure_le_lem_3022 (C := C / Real.log ℓ) fun ξ hξ => le_trans ?_ (polynomial_rings_prop_of_finrank_lem 1 ξ one_pos hξ).2.2
    rw [← Z.model.scale s ξ hξ hs, sub_le_comm, le_div_iff₀' (Real.log_pos (by exact_mod_cast hℓ.one_lt))]
    exact log_le_lem_1524 Z hℓ (valid hξ) hC

variable (v : Matrix ρ κ ℤ) {x : κ → ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : ∀ i, (x i).CombinatoricsGraphNs34) (b : κ → ℝ)

omit hℓ hp in
variable (x) in
def convexMeasureDef_820 (t : ℝ) : ℝ := R.T.artinGaloisDef_56 (R.T.IsAbsExistsPred10 (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => R.convex_measure_eq_lem_4730 (x i) (t + b i)))

omit hℓ hp in
variable (x) in
def matrixMatrixDef_286 (t : ℝ) : ℝ := ConvexMeasureNs826.matrixLinearDef_900 (M := Z.M) (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem (matrixMatrixDef_262 ℚ v) fun i => (Z.F (x i)).step (t + b i))

include hx
theorem convex_measure_eq_lem_1140 : Antitone (convexMeasureDef_820 Z R v x b) := fun _ _ h =>
  matrix_linear_le_lem_2200 (convex_measure_le_of_matrix_lem_26 Z hℓ R hp v hx _).1 (convex_measure_le_of_matrix_lem_26 Z hℓ R hp v hx _).1 (convex_measure_le_of_matrix_lem_26 Z hℓ R hp v hx _).2
    (matrix_linear_le_lem_10 v fun i => R.exp_lt_lem_10 convex_measure_eq_lem_7592 (Z.model.convex_measure_prop_of_prime_lem.witt_subspace_eq_of_mvpoly_poly_lem_350 ℓ hℓ) hp (hx i) (add_le_add h le_rfl))

omit hℓ hp hx in
theorem cont_matrix_eq_lem_6 : Antitone (matrixMatrixDef_286 Z v x b) := fun _ _ h =>
  ConvexMeasureNs826.core_arithmetic_le_lem_1328 (matrix_linear_le_lem_10 _ fun i => (Z.F (x i)).anti (add_le_add h le_rfl))

theorem sum_le_lem_1338 {ε : ℝ} (hε : 0 < ε) : convexMeasureDef_820 Z R v x b (-ε) - convexMeasureDef_820 Z R v x b 0 ≤
    ∑ i, (IsAbsLePred54 (x i).norm (b i - ε) - IsAbsLePred54 (x i).norm (b i)) := by
  have hf := Z.model.convex_measure_prop_of_prime_lem.witt_subspace_eq_of_mvpoly_poly_lem_350 ℓ hℓ
  refine (sum_le_of_matrix_lem_10 v (fun i => convex_measure_eq_lem_5324 Z hℓ R hp (hx i) _) (fun i => convex_measure_eq_lem_5324 Z hℓ R hp (hx i) _)
    fun i => R.exp_lt_lem_10 convex_measure_eq_lem_7592 hf hp (hx i) (by linarith)).trans_eq ?_
  simp only [(R.convex_measure_eq_lem_5324 convex_measure_eq_lem_7592 hf hp (hx _) _).2, zero_add, neg_add_eq_sub]

omit hℓ hp in
theorem sum_le_lem_190 {ε : ℝ} (hε : 0 < ε) : matrixMatrixDef_286 Z v x b (-ε) - matrixMatrixDef_286 Z v x b 0 ≤
    ∑ i, (IsAbsLePred54 (x i).norm (b i - ε) - IsAbsLePred54 (x i).norm (b i)) := by
  refine (matrix_linear_prop_of_matrix_lem_88 _ fun i => (Z.F (x i)).anti (by linarith)).trans_eq ?_
  simp only [Z.rep.convex_measure_eq_lem_6322 convex_measure_eq_lem_7592 Z.model (hx _), zero_add, neg_add_eq_sub]

section Cut
variable [DecidableEq ρ]

omit hℓ hp hx in
variable (x) in
def core_arithmetic_prop_lem_2 (δ : ℝ) : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ (κ ⊕ ρ) :=
  ⟨Matrix.fromCols v 1, Sum.elim x fun _ => ConvexMeasureNs406.mvpoly_poly_eq_lem_20, Sum.elim (fun i => -b i) fun _ => δ⟩

omit hℓ hp [Fintype ρ] [Fintype κ] in
theorem matrix_card_abs_le_lem_2 (δ : ℝ) : (core_arithmetic_prop_lem_2 v x b δ).CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34 :=
  ⟨by rintro (i | j); exacts [hx i, convex_measure_eq_lem_7592.zero], fun j => ⟨.inr j, fun _ => Matrix.one_apply⟩⟩

theorem card_le_lem_522 (δ t : ℝ) : R.T.artinGaloisDef_56 (R.T.IsAbsExistsPred10 (R.primePrimeDef_28 (core_arithmetic_prop_lem_2 v x b δ) t)) =
    if t ≤ δ then (Fintype.card ρ : ℝ) else convexMeasureDef_820 Z R v x b t := by
  rw [ConvexMeasureNs1674.primePrimeDef_28, core_arithmetic_prop_lem_2, matrix_eq_lem_2164 v fun _ => R.convex_measure_le_lem_3222 convex_measure_eq_lem_7592 (Z.model.convex_measure_prop_of_prime_lem.witt_subspace_eq_of_mvpoly_poly_lem_350 ℓ hℓ) hp (t - δ)]
  simp only [Sum.elim_inl, sub_neg_eq_add, sub_nonpos]
  split_ifs
  · rw [sup_eq_right.2 (convex_measure_le_of_matrix_lem_26 Z hℓ R hp v hx _).2, mono_card_le_lem_4]
  · rw [CoreArithmeticNs170.Sub.matrix_linear_eq_zero_lem_454, sup_bot_eq, convexMeasureDef_820]

omit hℓ hp hx in
theorem card_le_lem_1218 (δ t : ℝ) : IsMatrixCardMatrixLtPred (core_arithmetic_prop_lem_2 v x b δ).v (fun i => Z.F ((core_arithmetic_prop_lem_2 v x b δ).x i)) (core_arithmetic_prop_lem_2 v x b δ).β t =
    (if t ≤ δ then (Fintype.card ρ : ℝ) else matrixMatrixDef_286 Z v x b t) - if t < 0 then (Fintype.card ρ : ℝ) else 0 := by
  have e : matrixMatrixDef_262 ℚ (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) = Matrix.fromCols (matrixMatrixDef_262 ℚ v) 1 := by
    rw [matrixMatrixDef_262, Matrix.fromCols_map, Matrix.map_one _ Int.cast_zero Int.cast_one]
  rw [IsMatrixCardMatrixLtPred, convex_measure_eq_of_matrix_lem_132, core_arithmetic_prop_lem_2, e, matrix_eq_lem_2164 (V := (Z.F ConvexMeasureNs406.mvpoly_poly_eq_lem_20).step (t - δ)) _ fun _ => rfl,
    Z.rep.zero, FilteredRingGrading.convex_measure_ne_zero_lem_168]
  simp only [Sum.elim_inl, sub_neg_eq_add, sub_nonpos]
  congr 1
  split_ifs
  · rw [CoreArithmeticNs170.Sub.matrix_linear_le_lem_1510, sup_top_eq, ConvexMeasureNs826.card_eq_lem_38, Z.rep.mass, mul_one]
  · rw [CoreArithmeticNs170.Sub.matrix_linear_eq_zero_lem_454, sup_bot_eq, matrixMatrixDef_286]

theorem integral_eq_lem_324 {s t : ℝ} (h : s ≤ t) :
    ∫ r in s..t, convexMeasureDef_820 Z R v x b r = ∫ r in s..t, matrixMatrixDef_286 Z v x b r := by
  refine integral_eq_of_integrable_lem_6 (e := fun t => if t < 0 then (Fintype.card ρ : ℝ) else 0) (m := Fintype.card ρ)
    (convex_measure_eq_lem_1140 Z hℓ R hp v hx b) (cont_matrix_eq_lem_6 Z v b) (fun δ => ?_) (fun δ => ?_) (fun δ => ?_) h
  · simpa only [card_le_lem_522 Z hℓ R hp v hx] using
      (R.integrable_card_integral_le_lem_2 convex_measure_eq_lem_7592 (Z.model.convex_measure_prop_of_prime_lem.witt_subspace_eq_of_mvpoly_poly_lem_350 ℓ hℓ) hp _ (matrix_card_abs_le_lem_2 v hx b δ)).1
  · simp only [← card_le_lem_1218]
    exact integrable_eq_lem_80 Z.rep.mass (matrix_card_abs_le_lem_2 v hx b δ).2 _ _
  · simp only [← card_le_lem_1218, ← card_le_lem_522 Z hℓ R hp v hx]
    rw [card_integral_lt_lem_2 Z hℓ R hp (matrix_card_abs_le_lem_2 v hx b δ), ← Z.rep.deg _ (matrix_card_abs_le_lem_2 v hx b δ), convex_measure_eq_lem_5310, diff_matrix_det_eq_lem]
end Cut

theorem convex_measure_eq_lem_4836 : convexMeasureDef_820 Z R v x b 0 = matrixMatrixDef_286 Z v x b 0 := by
  classical
  have tail := tendsto_finsetSum Finset.univ fun i _ =>
    (tendsto_eq_lem_528 (x i).norm (b i)).sub_const (IsAbsLePred54 (x i).norm (b i))
  simp only [sub_self, Finset.sum_const_zero] at tail
  exact le_antisymm
    (convex_measure_le_of_tendsto_integral_lem_2 (convex_measure_eq_lem_1140 Z hℓ R hp v hx b) (cont_matrix_eq_lem_6 Z v b)
      (integral_eq_lem_324 Z hℓ R hp v hx b) tail fun _ => sum_le_lem_190 Z v hx b)
    (convex_measure_le_of_tendsto_integral_lem_2 (cont_matrix_eq_lem_6 Z v b) (convex_measure_eq_lem_1140 Z hℓ R hp v hx b)
      (fun h => (integral_eq_lem_324 Z hℓ R hp v hx b h).symm) tail fun _ => sum_le_lem_1338 Z hℓ R hp v hx b)

end PlacedTensorLiouville.ConvexMeasureNs266
