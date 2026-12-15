module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleInjEq522
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmetic2Part2

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace ConvexMeasureNs2026
namespace CoreArithmeticLevelNs2
open ConvexMeasureNs2062 ConvexMeasureNs1758 CoreArithmeticNs3666
variable {K : Type} [Field K] {Λ : ConvexMeasureNs412 K} {M : ConvexMeasureNs826.{0} K}

theorem core_arithmetic_le_lem_1976 {X I : Type*} [Nonempty I] {ρ : X → X → ℝ} (self : ∀ x, ρ x x = 0)
    (det_eq_lem_342 : ∀ x y w, ρ x w ≤ ρ x y + ρ y w) {g : I → X} {v : I → ℝ} (core_arithmetic_eq_lem_15176 : ∀ i j, v i - v j ≤ ρ (g i) (g j)) :
    ∃ c : X → ℝ, (∀ i, c (g i) = v i) ∧ ∀ x y, c x - c y ≤ ρ x y := by
  have bdd : ∀ x, BddBelow (Set.range fun i => v i + ρ x (g i)) := fun x => by
    obtain ⟨j⟩ := ‹Nonempty I›
    exact ⟨v j - ρ (g j) x, Set.forall_mem_range.2 fun i => by linarith [core_arithmetic_eq_lem_15176 j i, det_eq_lem_342 (g j) x (g i)]⟩
  refine ⟨fun x => ⨅ i, v i + ρ x (g i), fun j => le_antisymm ?_ (le_ciInf fun i => by linarith [core_arithmetic_eq_lem_15176 j i]),
    fun x y => sub_le_comm.1 (le_ciInf fun i => ?_)⟩
  · exact (ciInf_le (bdd _) j).trans_eq (by rw [self, add_zero])
  · linarith [ciInf_le (bdd x) i, det_eq_lem_342 x y (g i)]

theorem sqrt_le_lem_142 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] (x y w : L) : √(convexMeasureDef_34 x w) ≤ √(convexMeasureDef_34 x y) + √(convexMeasureDef_34 y w) := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, (convex_measure_eq_zero_lem_780 x y w).trans ?_⟩
  rw [add_sq, Real.sq_sqrt (convex_measure_le_lem_3026 x y), Real.sq_sqrt (convex_measure_le_lem_3026 y w)]
  linarith [mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg (convexMeasureDef_34 x y))) (Real.sqrt_nonneg (convexMeasureDef_34 y w))]

variable [Infinite K]

theorem core_arithmetic_le_lem_2434 {f g : ℕ} {𝔞 𝔟 : MatrixLinearNs1896 M} (ha : 𝔞.ConvexMeasureNs128) (hb : 𝔟.ConvexMeasureNs128) (s : OnePoint K) (z : M.F) :
    𝔞.convexMeasureDef_384 Λ f s z - 𝔟.convexMeasureDef_384 Λ g s z ≤ norm_integral_eq_of_measurable_lem z * √(convexMeasureDef_34 (gen Λ f 𝔞 ha) (gen Λ g 𝔟 hb)) := by
  obtain ⟨h_step_hyp_23402, ha', matrix_linear_eq_lem_13958, -, matrix_deriv_coeff_eq_lem⟩ := convex_measure_prop_lem_20 (Λ := Λ) ha (le_max_left f g)
  obtain ⟨h_step_hyp_22880, hb', artin_galois_le_lem_2990, -, IsCoreArithmeticLtPred24⟩ := convex_measure_prop_lem_20 (Λ := Λ) hb (le_max_right f g)
  rw [← matrix_linear_eq_lem_13958, ← artin_galois_le_lem_2990, ← matrix_deriv_coeff_eq_lem, ← IsCoreArithmeticLtPred24, core_arithmetic_eq_lem_2424, ← convex_measure_eq_lem_492, convex_measure_eq_lem_2384, convex_measure_eq_lem_2384, convex_measure_eq_lem_2384, MatrixLinearNs1896.convexMeasureDef_384, MatrixLinearNs1896.convexMeasureDef_384, ← sub_div,
    div_le_iff₀' (det_ne_zero_lem_76 Λ _), ← mul_assoc, ← convex_measure_eq_lem_6884]
  exact MatrixLinearNs1896.matrix_linear_le_lem_660 (det_ne_zero_of_fin_place_matrix_lem _) _ _ ha' hb' _

def CoreArithmeticLevelNs (s : OnePoint K) (z : M.F) (c : ConvexMeasureNs1758 Λ M → ℝ) : Prop :=
  (∀ f 𝔟 h, c (gen Λ f 𝔟 h) = 𝔟.convexMeasureDef_384 Λ f s z) ∧ ∀ x y, c x - c y ≤ norm_integral_eq_of_measurable_lem z * √(convexMeasureDef_34 x y)

theorem core_arithmetic_eq_lem_7488 (s : OnePoint K) (z : M.F) : ∃ c : ConvexMeasureNs1758 Λ M → ℝ, CoreArithmeticLevelNs s z c := by
  have : Nonempty (ℕ × {𝔟 : MatrixLinearNs1896 M // 𝔟.ConvexMeasureNs128}) := ⟨0, _, (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 ⊥).1⟩
  obtain ⟨c, ext, IsSumZmodLePred8⟩ := core_arithmetic_le_lem_1976 (ρ := fun x y : ConvexMeasureNs1758 Λ M => norm_integral_eq_of_measurable_lem z * √(convexMeasureDef_34 x y))
    (fun x => by rw [convex_measure_eq_zero_lem_548, Real.sqrt_zero, mul_zero])
    (fun x y w => (mul_le_mul_of_nonneg_left (sqrt_le_lem_142 x y w) (convex_measure_eq_zero_lem_728 z)).trans_eq (mul_add ..))
    (g := fun i : ℕ × {𝔟 : MatrixLinearNs1896 M // 𝔟.ConvexMeasureNs128} => gen Λ i.1 i.2.1 i.2.2) (v := fun i => i.2.1.convexMeasureDef_384 Λ i.1 s z)
    fun i j => core_arithmetic_le_lem_2434 i.2.2 j.2.2 s z
  exact ⟨c, fun f 𝔟 h => ext (f, ⟨𝔟, h⟩), IsSumZmodLePred8⟩

theorem tendsto_eq_lem_430 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] {c : L → ℝ} {C : ℝ}
    (IsSumZmodLePred8 : ∀ x y, c x - c y ≤ C * √(convexMeasureDef_34 x y)) {u : ℕ → L} {x : L} (h : Tendsto (fun n => convexMeasureDef_34 x (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => c (u n)) atTop (𝓝 (c x)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (by simpa using h.sqrt.const_mul C))
  exact abs_sub_le_iff.2 ⟨convex_measure_le_lem_2826 x (u n) ▸ IsSumZmodLePred8 _ _, IsSumZmodLePred8 _ _⟩

theorem tendsto_eq_lem_292 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] {u : ℕ → L} {x : L}
    (h : Tendsto (fun n => convexMeasureDef_34 x (u n)) atTop (𝓝 0)) : Tendsto (fun n => val (u n)) atTop (𝓝 (val x)) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun _ => (abs_le_lem_772 _ _).trans_eq (convex_measure_le_lem_2826 _ x)) h)

theorem tendsto_exists_lem_52 {x y : ConvexMeasureNs1758 Λ M} (h : y ≤ x) : ∃ (f : ℕ → ℕ) (𝔞 𝔟 : ℕ → MatrixLinearNs1896 M) (ha : ∀ n, (𝔞 n).ConvexMeasureNs128)
    (hb : ∀ n, (𝔟 n).ConvexMeasureNs128), (∀ n, 𝔟 n ≤ 𝔞 n) ∧ Tendsto (fun n => convexMeasureDef_34 x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0) ∧
      Tendsto (fun n => convexMeasureDef_34 y (gen Λ (f n) (𝔟 n) (hb n))) atTop (𝓝 0) := by
  choose f 𝔞 𝔟 ha hb IsCombinatoricsGraphLePred60 ny using fun n : ℕ => convex_measure_exists_lem_326 x y (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨f, 𝔞, fun n => (𝔞 n).convex_measure_prop_lem_8 (𝔟 n), ha, fun n => (ha n).convex_measure_prop_lem_8 (hb n), fun n => MatrixLinearNs1896.convex_measure_iff_lem.2 fun _ => inf_le_left,
    squeeze_zero (fun _ => convex_measure_le_lem_3026 _ _) IsCombinatoricsGraphLePred60 lim,
    squeeze_zero (fun _ => convex_measure_le_lem_3026 _ _) (fun n => ?_) (by simpa using lim.const_mul 2)⟩
  simpa only [inf_eq_right.2 h, one_div] using (core_arithmetic_le_lem_6370 (IsCombinatoricsGraphLePred60 n) (ny n)).2

theorem tendsto_exists_lem_36 (x : ConvexMeasureNs1758 Λ M) : ∃ (f : ℕ → ℕ) (𝔞 : ℕ → MatrixLinearNs1896 M) (ha : ∀ n, (𝔞 n).ConvexMeasureNs128),
    Tendsto (fun n => convexMeasureDef_34 x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0) := by
  obtain ⟨f, 𝔞, -, ha, -, -, lim, -⟩ := tendsto_exists_lem_52 (le_refl x)
  exact ⟨f, 𝔞, ha, lim⟩

section Level
omit [Infinite K]
variable (𝔟 : MatrixLinearNs1896 M) (f : ℕ) (s : OnePoint K)

theorem core_arithmetic_eq_lem_21504 (z : M.F) : 𝔟.convexMeasureDef_384 Λ 0 s z = 𝔟.convex_measure_le_lem_46 (matrixDef_26 s) z := by
  simp [MatrixLinearNs1896.convexMeasureDef_384, ConvexMeasureNs412.Q]

theorem core_arithmetic_eq_zero_lem_346 (z : M.F) : 𝔟.convexMeasureDef_384 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) f s z = 𝔟.convex_measure_le_lem_46 (matrixDef_26 s) z := by
  simp [MatrixLinearNs1896.convexMeasureDef_384]

theorem core_arithmetic_eq_zero_lem_404 : 𝔟.convexMeasureDef_384 Λ f s 0 = 0 := by
  rw [MatrixLinearNs1896.convexMeasureDef_384, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2, MatrixLinearNs1896.matrix_linear_eq_zero_lem_292 (det_ne_zero_of_fin_place_matrix_lem _), zero_div]

theorem core_arithmetic_eq_lem_25664 (z : M.F) (a : ℝ) : 𝔟.convexMeasureDef_384 Λ f s (z.convex_measure_eq_lem_126 a) = 𝔟.convexMeasureDef_384 Λ f s z + a * 𝔟.artinGaloisDef_56 := by
  have hQ := (det_ne_zero_lem_76 Λ f).ne'
  have e : Λ.Q f • z.convex_measure_eq_lem_126 a = (Λ.Q f • z).convex_measure_eq_lem_126 (Λ.Q f * a) := FilteredRingGrading.ext (funext fun b => by
    rw [FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_eq_lem_7182 (Λ.core_arithmetic_le_lem_6550 f).ne', FilteredRingGrading.convex_measure_eq_lem_7182 (Λ.core_arithmetic_le_lem_6550 f).ne', FilteredRingGrading.convex_measure_eq_zero_lem_412, sub_div,
      mul_div_cancel_left₀ _ hQ])
  rw [MatrixLinearNs1896.convexMeasureDef_384, MatrixLinearNs1896.convexMeasureDef_384, e, MatrixLinearNs1896.matrix_linear_eq_lem_2216 (det_ne_zero_of_fin_place_matrix_lem _), add_div, mul_assoc, mul_div_cancel_left₀ _ hQ]

theorem core_arithmetic_le_lem_3026 {h_step_hyp_22880 : MatrixLinearNs1896 M} (h : h_step_hyp_22880 ≤ 𝔟) {z z' : M.F} (hz : ∀ a, z.step a ≤ z'.step a) :
    𝔟.convexMeasureDef_384 Λ f s z - h_step_hyp_22880.convexMeasureDef_384 Λ f s z ≤ 𝔟.convexMeasureDef_384 Λ f s z' - h_step_hyp_22880.convexMeasureDef_384 Λ f s z' := by
  simp only [MatrixLinearNs1896.convexMeasureDef_384, ← sub_div]
  refine div_le_div_of_nonneg_right (MatrixLinearNs1896.matrix_linear_le_lem_1258 (det_ne_zero_of_fin_place_matrix_lem _) _ _ h fun a => ?_) (det_ne_zero_lem_76 Λ f).le
  rw [FilteredRingGrading.convex_measure_eq_lem_7182 (Λ.core_arithmetic_le_lem_6550 f).ne', FilteredRingGrading.convex_measure_eq_lem_7182 (Λ.core_arithmetic_le_lem_6550 f).ne']
  exact hz _

theorem abs_eq_lem_240 : 𝔟.convex_measure_eq_lem_120 (matrixMatrixDef_62 (matrixDef_26 s)) = 𝔟.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s) := by
  rcases matrix_linear_iff_lem_802 s with e | e
  · rw [e]
  · rw [e, ← neg_one_smul K, MatrixLinearNs1896.convex_measure_le_lem_1786 _ _ (neg_ne_zero.2 one_ne_zero)]

theorem core_arithmetic_eq_lem_384 {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥) :
    𝔟.convexMeasureDef_384 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) f s z = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (𝔟.at (ConvexMeasureNs412.mvpoly_poly_eq_lem K) f s)) z := by
  rw [core_arithmetic_eq_zero_lem_346, MatrixLinearNs1896.matrix_linear_eq_lem_6754 (det_ne_zero_of_fin_place_matrix_lem _) _ h₀ h₁, abs_eq_lem_240, MatrixLinearNs1896.at, ConvexMeasureNs412.abs_eq_lem_814]
end Level

namespace CoreArithmeticLevelNs
variable {s : OnePoint K} {z z' : M.F} {c c' : ConvexMeasureNs1758 Λ M → ℝ}

theorem tendsto_prop_of_matrix_lem (h : CoreArithmeticLevelNs s z c) {x : ConvexMeasureNs1758 Λ M} {f : ℕ → ℕ} {𝔞 : ℕ → MatrixLinearNs1896 M} {ha : ∀ n, (𝔞 n).ConvexMeasureNs128}
    (lim : Tendsto (fun n => convexMeasureDef_34 x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0)) :
    Tendsto (fun n => (𝔞 n).convexMeasureDef_384 Λ (f n) s z) atTop (𝓝 (c x)) := by
  simpa only [h.1] using tendsto_eq_lem_430 h.2 lim

theorem IsAbelianHeightsLePred24 (h : CoreArithmeticLevelNs s z c) (S : M.Sub Unit) : c (IsAbelianHeightsLePred24 Λ S) = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) z := by
  rw [core_arithmetic_eq_lem_2462, h.1, core_arithmetic_eq_lem_21504, MatrixLinearNs1896.matrix_linear_eq_lem_1028 (det_ne_zero_of_fin_place_matrix_lem _)]

theorem mvpoly_poly_eq_lem_20 (h : CoreArithmeticLevelNs s 0 c) (x : ConvexMeasureNs1758 Λ M) : c x = 0 := by
  obtain ⟨f, 𝔞, ha, lim⟩ := tendsto_exists_lem_36 x
  exact tendsto_nhds_unique (by simpa only [core_arithmetic_eq_zero_lem_404] using h.tendsto_prop_of_matrix_lem lim) tendsto_const_nhds

theorem convex_measure_eq_lem_126 {a : ℝ} (h : CoreArithmeticLevelNs s z c) (h' : CoreArithmeticLevelNs s (z.convex_measure_eq_lem_126 a) c') (x : ConvexMeasureNs1758 Λ M) :
    c' x = c x + a * val x := by
  obtain ⟨f, 𝔞, ha, lim⟩ := tendsto_exists_lem_36 x
  refine tendsto_nhds_unique (h'.tendsto_prop_of_matrix_lem lim) ?_
  simpa only [core_arithmetic_eq_lem_25664, convex_measure_eq_lem_2384] using (h.tendsto_prop_of_matrix_lem lim).add ((tendsto_eq_lem_292 lim).const_mul a)

theorem core_arithmetic_le_lem_6132 (h : CoreArithmeticLevelNs s z c) (h' : CoreArithmeticLevelNs s z' c') {x y : ConvexMeasureNs1758 Λ M} (hxy : y ≤ x)
    (hz : ∀ a, z.step a ≤ z'.step a) : c x - c y ≤ c' x - c' y := by
  obtain ⟨f, 𝔞, 𝔟, ha, hb, le, lx, ly⟩ := tendsto_exists_lem_52 hxy
  exact le_of_tendsto_of_tendsto' ((h.tendsto_prop_of_matrix_lem lx).sub (h.tendsto_prop_of_matrix_lem ly)) ((h'.tendsto_prop_of_matrix_lem lx).sub (h'.tendsto_prop_of_matrix_lem ly))
    fun n => core_arithmetic_le_lem_3026 _ _ _ (le n) hz

theorem core_arithmetic_eq_lem_70 {c : ConvexMeasureNs1758 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) M → ℝ} (h : CoreArithmeticLevelNs s z c) {a : ℝ} (h₀ : z.step a = ⊤)
    (h₁ : ∀ b > a + 1, z.step b = ⊥) (x : ConvexMeasureNs1758 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) M) : c x = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (x.1 s)) z := by
  obtain ⟨f, 𝔞, ha, lim⟩ := tendsto_exists_lem_36 x
  have IsSumZmodLePred8 : ∀ S T : M.Sub Unit, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) z - tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T) z ≤ norm_integral_eq_of_measurable_lem z * √(convexMeasureDef_34 S T) := fun S T => by
    rw [convex_measure_eq_lem_500 _ z, convex_measure_eq_lem_500 _ z, ← FilteredRingGrading.tendsto_lt_lem_4, Real.sqrt_sq dist_nonneg]
    exact convex_measure_le_lem_66 ..
  have fib : Tendsto (fun n => convexMeasureDef_34 (x.1 s) ((𝔞 n).at (ConvexMeasureNs412.mvpoly_poly_eq_lem K) (f n) s)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => convex_measure_le_lem_3026 _ _) (fun n => (convex_measure_iff_lem_326 x (gen _ (f n) (𝔞 n) (ha n)) _).1 le_rfl s) lim
  refine tendsto_nhds_unique (h.tendsto_prop_of_matrix_lem lim) ?_
  simpa only [core_arithmetic_eq_lem_384 _ _ _ h₀ h₁] using tendsto_eq_lem_430 (c := fun S => tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) z) IsSumZmodLePred8 fib
end CoreArithmeticLevelNs

end CoreArithmeticLevelNs2
end ConvexMeasureNs2026
end PlacedTensorLiouville
