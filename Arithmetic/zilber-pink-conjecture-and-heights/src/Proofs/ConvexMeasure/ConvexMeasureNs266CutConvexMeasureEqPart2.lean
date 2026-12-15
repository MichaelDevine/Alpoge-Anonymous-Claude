module
public import Proofs.ConvexMeasure.ConvexMeasureNs266CubeConvexMeasureEqPart2
public import Proofs.MatrixLinear.ConvexMeasureNs266PPMatrixLe164Part2

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs266

variable (Z : Full) {ℓ : ℕ} (hℓ : ℓ.Prime) (R : ConvexMeasureNs1674 ConvexMeasureNs406.CombinatoricsGraphNs34 (Z.Δ ℓ)) (hp : IsConvexMeasureEqPred138 ConvexMeasureNs406.CombinatoricsGraphNs34 (Z.Δ ℓ))
  {ρ κ : Type} [Fintype ρ] [Fintype κ]
include hℓ hp

theorem convex_measure_eq_lem_5324 {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) (β : ℝ) : R.T.ConvexMeasureNs26 (R.convex_measure_eq_lem_4730 x β) :=
  (R.convex_measure_eq_lem_5324 convex_measure_eq_lem_7592 (Z.model.convex_measure_eq_of_prime_lem_4 hℓ).witt_subspace_eq_of_mvpoly_poly_lem_350 hp hx β).1

theorem convex_measure_le_of_matrix_lem_26 (v : Matrix ρ κ ℤ) {x : κ → ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : ∀ i, (x i).CombinatoricsGraphNs34) (b : κ → ℝ) :
    CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v (fun i => R.convex_measure_eq_lem_4730 (x i) (b i)) ∈ R.T.C ρ ∧
      CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v (fun i => R.convex_measure_eq_lem_4730 (x i) (b i)) ≤ R.T.o.pow ρ := by
  have hr := fun i => convex_measure_eq_lem_5324 Z hℓ R hp (hx i) (b i)
  refine ⟨?_, core_arithmetic_le_of_matrix_lem_36 v fun i => by simpa only [CoreArithmeticNs170.Sub.matrix_mem_lem_262] using (hr i).2.1⟩
  exact Finset.sup_induction (R.T.bot_mem' ρ) (fun _ h _ h' => (R.T.C ρ).supClosed h h')
    fun i _ => R.T.matrix_mem_fld_2 _ _ (hr i).1

theorem card_integral_lt_lem_2 [DecidableEq ρ] {s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ} (hs : s.CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34) :
    ∫ b, (R.T.artinGaloisDef_56 (R.T.IsAbsExistsPred10 (R.primePrimeDef_28 s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) = Z.J s := by
  have hΔ := Z.model.convex_measure_eq_of_prime_lem_4 hℓ
  have hB := R.integrable_card_integral_le_lem_2 convex_measure_eq_lem_7592 hΔ.witt_subspace_eq_of_mvpoly_poly_lem_350 hp s hs
  have mvpoly_poly_supp_mem_lem_114 : ∀ ξ, 0 < ξ → (s.tensorLiouvilleDef_6 ξ).CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34 := fun ξ hξ =>
    ⟨fun i => convex_measure_eq_lem_7592.scale (hs.1 i) hξ, hs.2⟩
  have hm := fun r : ℝ => convex_measure_le_of_matrix_lem_26 Z hℓ R hp s.v hs.1 fun i => r - s.β i
  apply le_antisymm
  ·
    refine le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone
      (fun n : ℕ => (hB.2 (n + 1) 1 (by positivity) one_pos).1) hB.1
      (.of_forall fun r n m hnm => sub_le_sub_right (mono_eq_lem_106 (hm r).1 (hm r).2
        (Nat.cast_add_one_pos n) (Nat.cast_add_one_pos m) (by simpa)) _)
      (.of_forall fun r => ((Closed2.tendsto_le_lem_8 (hm r).1 (hm r).2).2.2.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).sub_const _)) fun n =>
      convex_measure_le_lem_3022 fun ξ hξ => (hB.2 _ ξ (by positivity) hξ).2.1.trans
        ((hΔ.le _ (mvpoly_poly_supp_mem_lem_114 ξ hξ)).trans_eq (Z.model.scale s ξ hξ hs))
  ·
    obtain ⟨C, hC⟩ := convex_measure_le_of_matrix_lem_30 s.v
    refine convex_measure_le_lem_3022 (C := C / Real.log ℓ) fun ξ hξ => ?_
    have h := log_le_lem_1524 Z hℓ (mvpoly_poly_supp_mem_lem_114 ξ hξ) hC
    rw [Z.model.scale s ξ hξ hs, ← le_div_iff₀' (Real.log_pos (by exact_mod_cast hℓ.one_lt))] at h
    linarith [(hB.2 1 ξ one_pos hξ).2.2]

variable (v : Matrix ρ κ ℤ) {x : κ → ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : ∀ i, (x i).CombinatoricsGraphNs34) (b : κ → ℝ)

omit hℓ hp in
variable (x) in
def convexMeasureDef_820 (t : ℝ) : ℝ := R.T.artinGaloisDef_56 (R.T.IsAbsExistsPred10 (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => R.convex_measure_eq_lem_4730 (x i) (t + b i)))

omit hℓ hp in
variable (x) in
def matrixMatrixDef_286 (t : ℝ) : ℝ := ConvexMeasureNs826.matrixLinearDef_900 (M := Z.M) (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem (matrixMatrixDef_262 ℚ v) fun i => (Z.F (x i)).step (t + b i))

include hx
theorem convex_measure_eq_lem_1140 : Antitone (convexMeasureDef_820 Z R v x b) := fun t t' h => by
  have m := fun t : ℝ => convex_measure_le_of_matrix_lem_26 Z hℓ R hp v hx fun i => t + b i
  exact matrix_linear_le_lem_2200 (m t').1 (m t).1 (m t).2 (matrix_linear_le_lem_10 v fun i =>
    R.exp_lt_lem_10 convex_measure_eq_lem_7592 (Z.model.convex_measure_eq_of_prime_lem_4 hℓ).witt_subspace_eq_of_mvpoly_poly_lem_350 hp (hx i) (by linarith))

omit hℓ hp hx in
theorem cont_matrix_eq_lem_6 : Antitone (matrixMatrixDef_286 Z v x b) := fun t t' h =>
  ConvexMeasureNs826.core_arithmetic_le_lem_1328 (matrix_linear_le_lem_10 _ fun i => (Z.F (x i)).anti (by linarith))

theorem sum_le_lem_1338 {ε : ℝ} (hε : 0 < ε) : convexMeasureDef_820 Z R v x b (-ε) - convexMeasureDef_820 Z R v x b 0 ≤
    ∑ i, (IsAbsLePred54 (x i).norm (b i - ε) - IsAbsLePred54 (x i).norm (b i)) := by
  have hr := fun i t => R.convex_measure_eq_lem_5324 convex_measure_eq_lem_7592 (Z.model.convex_measure_eq_of_prime_lem_4 hℓ).witt_subspace_eq_of_mvpoly_poly_lem_350 hp (hx i) t
  refine (sum_le_of_matrix_lem_10 v (fun i => (hr i _).1) (fun i => (hr i _).1) fun i =>
    R.exp_lt_lem_10 convex_measure_eq_lem_7592 (Z.model.convex_measure_eq_of_prime_lem_4 hℓ).witt_subspace_eq_of_mvpoly_poly_lem_350 hp (hx i) (by linarith)).trans_eq
      (Finset.sum_congr rfl fun i _ => ?_)
  rw [(hr i _).2, (hr i _).2, neg_add_eq_sub, zero_add]

omit hℓ hp in
theorem sum_le_lem_190 {ε : ℝ} (hε : 0 < ε) : matrixMatrixDef_286 Z v x b (-ε) - matrixMatrixDef_286 Z v x b 0 ≤
    ∑ i, (IsAbsLePred54 (x i).norm (b i - ε) - IsAbsLePred54 (x i).norm (b i)) := by
  refine (matrix_linear_prop_of_matrix_lem_88 (M := Z.M) (matrixMatrixDef_262 ℚ v) fun i => (Z.F (x i)).anti (by linarith)).trans_eq
    (Finset.sum_congr rfl fun i _ => ?_)
  simp only [Z.rep.convex_measure_eq_lem_6322 convex_measure_eq_lem_7592 Z.model (hx i), neg_add_eq_sub, zero_add]

section Cut
variable [DecidableEq ρ]

omit hℓ hp hx in
variable (x) in
def core_arithmetic_prop_lem_2 (δ : ℝ) : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ (κ ⊕ ρ) :=
  ⟨Matrix.fromCols v 1, Sum.elim x fun _ => ConvexMeasureNs406.mvpoly_poly_eq_lem_20, Sum.elim (fun i => -b i) fun _ => δ⟩

omit hℓ hp [Fintype ρ] [Fintype κ] in
theorem matrix_card_abs_le_lem_2 (δ : ℝ) : (core_arithmetic_prop_lem_2 v x b δ).CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34 :=
  ⟨fun | .inl i => hx i | .inr _ => convex_measure_eq_lem_7592.zero,
    fun j => ⟨.inr j, fun j' => by simp [core_arithmetic_prop_lem_2, Matrix.one_apply]⟩⟩

theorem card_le_lem_522 (δ t : ℝ) : R.T.artinGaloisDef_56 (R.T.IsAbsExistsPred10 (R.primePrimeDef_28 (core_arithmetic_prop_lem_2 v x b δ) t)) =
    if t ≤ δ then (Fintype.card ρ : ℝ) else convexMeasureDef_820 Z R v x b t := by
  simp only [ConvexMeasureNs1674.primePrimeDef_28, core_arithmetic_prop_lem_2]
  rw [matrix_eq_lem_2164 (V := R.convex_measure_eq_lem_4730 ConvexMeasureNs406.mvpoly_poly_eq_lem_20 (t - δ)) v fun _ => rfl,
    R.convex_measure_le_lem_3222 convex_measure_eq_lem_7592 (Z.model.convex_measure_eq_of_prime_lem_4 hℓ).witt_subspace_eq_of_mvpoly_poly_lem_350 hp]
  by_cases h : t ≤ δ
  · simp [h, sup_eq_right.2 (convex_measure_le_of_matrix_lem_26 Z hℓ R hp v hx _).2, mono_card_le_lem_4]
  · simp [h, show ¬t - δ ≤ 0 by linarith]
    rfl

omit hℓ hp hx in
theorem card_le_lem_1218 (δ t : ℝ) : IsMatrixCardMatrixLtPred (core_arithmetic_prop_lem_2 v x b δ).v (fun i => Z.F ((core_arithmetic_prop_lem_2 v x b δ).x i)) (core_arithmetic_prop_lem_2 v x b δ).β t =
    (if t ≤ δ then (Fintype.card ρ : ℝ) else matrixMatrixDef_286 Z v x b t) - if t < 0 then (Fintype.card ρ : ℝ) else 0 := by
  simp only [IsMatrixCardMatrixLtPred, convex_measure_eq_of_matrix_lem_132, core_arithmetic_prop_lem_2, matrixMatrixDef_262, Matrix.fromCols_map,
    Matrix.map_one _ Int.cast_zero Int.cast_one]
  rw [matrix_eq_lem_2164 (V := (Z.F ConvexMeasureNs406.mvpoly_poly_eq_lem_20).step (t - δ)) _ fun _ => rfl, Z.rep.zero,
    FilteredRingGrading.convex_measure_ne_zero_lem_168]
  by_cases h : t ≤ δ
  · simp [h, ConvexMeasureNs826.card_eq_lem_38, Z.rep.mass]
  · simp [h, show ¬t - δ ≤ 0 by linarith]
    rfl

theorem integral_eq_lem_324 {s t : ℝ} (h : s ≤ t) :
    ∫ r in s..t, convexMeasureDef_820 Z R v x b r = ∫ r in s..t, matrixMatrixDef_286 Z v x b r := by
  have core_arithmetic_eq_lem_15176 := matrix_card_abs_le_lem_2 v hx b
  refine integral_eq_of_integrable_lem_6 (m := Fintype.card ρ)
    (e := fun r => if r < 0 then (Fintype.card ρ : ℝ) else 0)
    (convex_measure_eq_lem_1140 Z hℓ R hp v hx b) (cont_matrix_eq_lem_6 Z v b)
    (fun δ => ?_) (fun δ => ?_) (fun δ => ?_) h <;>
    simp only [← card_le_lem_522 Z hℓ R hp v hx b, ← card_le_lem_1218 Z v b]
  · exact (R.integrable_card_integral_le_lem_2 convex_measure_eq_lem_7592 (Z.model.convex_measure_eq_of_prime_lem_4 hℓ).witt_subspace_eq_of_mvpoly_poly_lem_350 hp _ (core_arithmetic_eq_lem_15176 δ)).1
  · exact integrable_eq_lem_80 Z.rep.mass (core_arithmetic_eq_lem_15176 δ).2 _ _
  · rw [card_integral_lt_lem_2 Z hℓ R hp (core_arithmetic_eq_lem_15176 δ), ← Z.rep.deg _ (core_arithmetic_eq_lem_15176 δ), convexMeasureDef_412]
    simp only [Finite.of_fintype, ↓reduceDIte, IsMatrixCardMatrixLtPred]
    convert rfl
end Cut

theorem convex_measure_eq_lem_4836 : convexMeasureDef_820 Z R v x b 0 = matrixMatrixDef_286 Z v x b 0 := by
  classical
  have hu : Tendsto (fun ε => ∑ i, (IsAbsLePred54 (x i).norm (b i - ε) - IsAbsLePred54 (x i).norm (b i)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ =>
      (tendsto_eq_lem_528 (x i).norm (b i)).sub_const (IsAbsLePred54 (x i).norm (b i))
  have hf := convex_measure_eq_lem_1140 Z hℓ R hp v hx b
  have hg := cont_matrix_eq_lem_6 Z v (x := x) b
  exact le_antisymm (convex_measure_le_of_tendsto_integral_lem_2 hf hg (integral_eq_lem_324 Z hℓ R hp v hx b) hu
      fun _ => sum_le_lem_190 Z v hx b)
    (convex_measure_le_of_tendsto_integral_lem_2 hg hf (fun h => (integral_eq_lem_324 Z hℓ R hp v hx b h).symm) hu
      fun _ => sum_le_lem_1338 Z hℓ R hp v hx b)

end PlacedTensorLiouville.ConvexMeasureNs266
