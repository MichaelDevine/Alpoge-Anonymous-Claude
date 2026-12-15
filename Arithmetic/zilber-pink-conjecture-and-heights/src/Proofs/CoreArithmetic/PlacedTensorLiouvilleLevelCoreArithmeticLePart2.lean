module
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleInjEq522Part2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart14
import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmetic2Part4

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
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have bdd : ∀ x, BddBelow (Set.range fun i => v i + ρ x (g i)) := fun x =>
    ⟨v i₀ - ρ (g i₀) x, Set.forall_mem_range.2 fun i => by linarith [core_arithmetic_eq_lem_15176 i₀ i, det_eq_lem_342 (g i₀) x (g i)]⟩
  refine ⟨fun x => ⨅ i, v i + ρ x (g i), fun j => le_antisymm ?_ ?_, fun x y => ?_⟩
  · simpa [self] using ciInf_le (bdd (g j)) j
  · exact le_ciInf fun i => by linarith [core_arithmetic_eq_lem_15176 j i]
  · exact sub_le_comm.1 (le_ciInf fun i => by linarith [ciInf_le (bdd x) i, det_eq_lem_342 x y (g i)])

theorem sqrt_le_lem_142 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] (x y w : L) : √(convexMeasureDef_34 x w) ≤ √(convexMeasureDef_34 x y) + √(convexMeasureDef_34 y w) := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [convex_measure_eq_zero_lem_780 x y w, Real.sq_sqrt (convex_measure_le_lem_3026 x y), Real.sq_sqrt (convex_measure_le_lem_3026 y w),
    Real.sqrt_nonneg (convexMeasureDef_34 x y), Real.sqrt_nonneg (convexMeasureDef_34 y w)]

variable [Infinite K]

theorem core_arithmetic_le_lem_2434 {f g : ℕ} {𝔞 𝔟 : MatrixLinearNs1896 M} (ha : 𝔞.ConvexMeasureNs128) (hb : 𝔟.ConvexMeasureNs128) (s : OnePoint K) (z : M.F) :
    𝔞.convexMeasureDef_384 Λ f s z - 𝔟.convexMeasureDef_384 Λ g s z ≤ norm_integral_eq_of_measurable_lem z * √(convexMeasureDef_34 (gen Λ f 𝔞 ha) (gen Λ g 𝔟 hb)) := by
  obtain ⟨h_step_hyp_23402, ha', e₁, -, c₁⟩ := convex_measure_prop_lem_20 (Λ := Λ) ha (le_max_left f g)
  obtain ⟨h_step_hyp_22880, hb', e₂, -, c₂⟩ := convex_measure_prop_lem_20 (Λ := Λ) hb (le_max_right f g)
  have key := MatrixLinearNs1896.matrix_linear_le_lem_660 (det_ne_zero_of_fin_place_matrix_lem (Λ.matrix_linear_exists_of_poly_lem (max f g) s)) h_step_hyp_23402 h_step_hyp_22880 ha' hb' (Λ.Q (max f g) • z)
  rw [convex_measure_eq_lem_6884] at key
  rw [← c₁, ← c₂, ← e₁, ← e₂, core_arithmetic_eq_lem_2424, convex_measure_eq_lem_2384, convex_measure_eq_lem_2384, ← convex_measure_eq_lem_492, convex_measure_eq_lem_2384, MatrixLinearNs1896.convexMeasureDef_384, MatrixLinearNs1896.convexMeasureDef_384,
    ← sub_div, div_le_iff₀ (det_ne_zero_lem_76 Λ _)]
  linarith

def CoreArithmeticLevelNs (s : OnePoint K) (z : M.F) (c : ConvexMeasureNs1758 Λ M → ℝ) : Prop :=
  (∀ f 𝔟 h, c (gen Λ f 𝔟 h) = 𝔟.convexMeasureDef_384 Λ f s z) ∧ ∀ x y, c x - c y ≤ norm_integral_eq_of_measurable_lem z * √(convexMeasureDef_34 x y)

theorem core_arithmetic_eq_lem_7488 (s : OnePoint K) (z : M.F) : ∃ c : ConvexMeasureNs1758 Λ M → ℝ, CoreArithmeticLevelNs s z c := by
  obtain ⟨c, hc, IsSumZmodLePred8⟩ := @core_arithmetic_le_lem_1976 _ (Σ _ : ℕ, {𝔟 : MatrixLinearNs1896 M // 𝔟.ConvexMeasureNs128}) ⟨⟨0, _, (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 ⊤).1⟩⟩
    (fun x y : ConvexMeasureNs1758 Λ M => norm_integral_eq_of_measurable_lem z * √(convexMeasureDef_34 x y)) (fun x => by simp [convex_measure_eq_zero_lem_548])
    (fun x y w => by simpa only [← mul_add] using mul_le_mul_of_nonneg_left (sqrt_le_lem_142 x y w) (convex_measure_eq_zero_lem_728 z))
    (fun i => gen Λ i.1 i.2.1 i.2.2) (fun i => i.2.1.convexMeasureDef_384 Λ i.1 s z) fun i j => core_arithmetic_le_lem_2434 i.2.2 j.2.2 s z
  exact ⟨c, fun f 𝔟 h => hc ⟨f, 𝔟, h⟩, IsSumZmodLePred8⟩

theorem tendsto_eq_lem_430 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] {c : L → ℝ} {C : ℝ}
    (IsSumZmodLePred8 : ∀ x y, c x - c y ≤ C * √(convexMeasureDef_34 x y)) {u : ℕ → L} {x : L} (h : Tendsto (fun n => convexMeasureDef_34 x (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => c (u n)) atTop (𝓝 (c x)) := by
  have h0 : Tendsto (fun n => |C| * √(convexMeasureDef_34 x (u n))) atTop (𝓝 0) := by simpa using h.sqrt.const_mul |C|
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n => dist_nonneg) (fun n => ?_) h0)
  have hC := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg (convexMeasureDef_34 x (u n)))
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨(IsSumZmodLePred8 _ _).trans (by rwa [convex_measure_le_lem_2826]), (IsSumZmodLePred8 _ _).trans hC⟩

theorem tendsto_eq_lem_292 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] {u : ℕ → L} {x : L}
    (h : Tendsto (fun n => convexMeasureDef_34 x (u n)) atTop (𝓝 0)) : Tendsto (fun n => val (u n)) atTop (𝓝 (val x)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n => dist_nonneg) (fun n => ?_) h)
  rw [Real.dist_eq, convex_measure_le_lem_2826]
  exact abs_le_lem_772 _ _

theorem tendsto_exists_lem_52 {x y : ConvexMeasureNs1758 Λ M} (h : y ≤ x) : ∃ (f : ℕ → ℕ) (𝔞 𝔟 : ℕ → MatrixLinearNs1896 M) (ha : ∀ n, (𝔞 n).ConvexMeasureNs128)
    (hb : ∀ n, (𝔟 n).ConvexMeasureNs128), (∀ n, 𝔟 n ≤ 𝔞 n) ∧ Tendsto (fun n => convexMeasureDef_34 x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0) ∧
      Tendsto (fun n => convexMeasureDef_34 y (gen Λ (f n) (𝔟 n) (hb n))) atTop (𝓝 0) := by
  choose f 𝔞 𝔟 ha hb hx hy using fun n : ℕ => convex_measure_exists_lem_326 (Λ := Λ) x y (Nat.one_div_pos_of_nat (n := n))
  have lim : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  refine ⟨f, fun n => (𝔞 n).core_arithmetic_eq_lem_224 (𝔟 n), fun n => (𝔟 n).convex_measure_prop_lem_8 (𝔞 n), fun n => (ha n).core_arithmetic_eq_lem_224 (hb n),
    fun n => (hb n).convex_measure_prop_lem_8 (ha n), fun n => (MatrixLinearNs1896.convex_measure_iff_lem.2 fun _ => inf_le_right).trans MatrixLinearNs1896.convex_measure_le_lem_1144,
    squeeze_zero (fun n => convex_measure_le_lem_3026 _ _) (fun n => ?_) lim, squeeze_zero (fun n => convex_measure_le_lem_3026 _ _) (fun n => ?_) lim⟩
  · rw [convex_measure_eq_lem_4150 _ (ha n) (hb n), ← sup_eq_left.2 h]
    exact (le_of_add_le_of_nonneg_left (core_arithmetic_le_lem_3204 ..) (convex_measure_le_lem_3026 ..)).trans (by linarith [hx n, hy n])
  · rw [convex_measure_eq_lem_492 _ (hb n) (ha n), ← inf_eq_left.2 h]
    exact (le_of_add_le_of_nonneg_right (core_arithmetic_le_lem_3204 ..) (convex_measure_le_lem_3026 ..)).trans (by linarith [hx n, hy n])

theorem tendsto_exists_lem_36 (x : ConvexMeasureNs1758 Λ M) : ∃ (f : ℕ → ℕ) (𝔞 : ℕ → MatrixLinearNs1896 M) (ha : ∀ n, (𝔞 n).ConvexMeasureNs128),
    Tendsto (fun n => convexMeasureDef_34 x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0) := by
  obtain ⟨f, 𝔞, -, ha, -, -, lim, -⟩ := tendsto_exists_lem_52 (le_refl x)
  exact ⟨f, 𝔞, ha, lim⟩

section Level
omit [Infinite K]
variable (𝔟 : MatrixLinearNs1896 M) (f : ℕ) (s : OnePoint K)

theorem core_arithmetic_eq_lem_21504 (z : M.F) : 𝔟.convexMeasureDef_384 Λ 0 s z = 𝔟.convex_measure_le_lem_46 (matrixDef_26 s) z := by simp [MatrixLinearNs1896.convexMeasureDef_384, ConvexMeasureNs412.Q]

theorem core_arithmetic_eq_zero_lem_346 (z : M.F) : 𝔟.convexMeasureDef_384 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) f s z = 𝔟.convex_measure_le_lem_46 (matrixDef_26 s) z := by simp [MatrixLinearNs1896.convexMeasureDef_384]

theorem core_arithmetic_eq_zero_lem_404 : 𝔟.convexMeasureDef_384 Λ f s 0 = 0 := by
  rw [MatrixLinearNs1896.convexMeasureDef_384, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2, MatrixLinearNs1896.matrix_linear_eq_zero_lem_292 (det_ne_zero_of_fin_place_matrix_lem _), zero_div]

theorem core_arithmetic_eq_lem_25664 (z : M.F) (a : ℝ) : 𝔟.convexMeasureDef_384 Λ f s (z.convex_measure_eq_lem_126 a) = 𝔟.convexMeasureDef_384 Λ f s z + a * 𝔟.artinGaloisDef_56 := by
  have hQ : (Λ.Q f : ℝ) ≠ 0 := (det_ne_zero_lem_76 Λ f).ne'
  have e : Λ.Q f • z.convex_measure_eq_lem_126 a = (Λ.Q f • z).convex_measure_eq_lem_126 ((Λ.Q f : ℝ) * a) := by
    ext b
    rw [FilteredRingGrading.convex_measure_eq_lem_7182 (Λ.core_arithmetic_le_lem_6550 f).ne', FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_eq_lem_7182 (Λ.core_arithmetic_le_lem_6550 f).ne']
    field_simp
  rw [MatrixLinearNs1896.convexMeasureDef_384, MatrixLinearNs1896.convexMeasureDef_384, e, MatrixLinearNs1896.matrix_linear_eq_lem_2216 (det_ne_zero_of_fin_place_matrix_lem _), add_div, mul_assoc, mul_div_cancel_left₀ _ hQ]

theorem core_arithmetic_le_lem_3026 {h_step_hyp_22880 : MatrixLinearNs1896 M} (h : h_step_hyp_22880 ≤ 𝔟) {z z' : M.F} (hz : ∀ a, z.step a ≤ z'.step a) :
    𝔟.convexMeasureDef_384 Λ f s z - h_step_hyp_22880.convexMeasureDef_384 Λ f s z ≤ 𝔟.convexMeasureDef_384 Λ f s z' - h_step_hyp_22880.convexMeasureDef_384 Λ f s z' := by
  simp only [MatrixLinearNs1896.convexMeasureDef_384, div_sub_div_same]
  refine div_le_div_of_nonneg_right (MatrixLinearNs1896.matrix_linear_le_lem_1258 (det_ne_zero_of_fin_place_matrix_lem _) 𝔟 h_step_hyp_22880 h fun a => ?_) (det_ne_zero_lem_76 Λ f).le
  simpa only [FilteredRingGrading.convex_measure_eq_lem_7182 (Λ.core_arithmetic_le_lem_6550 f).ne'] using hz _

theorem abs_eq_lem_240 : 𝔟.convex_measure_eq_lem_120 (matrixMatrixDef_62 (matrixDef_26 s)) = 𝔟.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s) := by
  induction s using OnePoint.rec with
  | infty => simpa [matrixMatrixDef_62, matrixDef_26, IsConvexMeasureExistsPred2] using MatrixLinearNs1896.convex_measure_le_lem_1786 (𝔟 := 𝔟) (c := -1) (IsConvexMeasureExistsPred2 OnePoint.infty) (by simp)
  | coe a => simp [matrixMatrixDef_62, matrixDef_26, IsConvexMeasureExistsPred2]

theorem core_arithmetic_eq_lem_384 {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥) :
    𝔟.convexMeasureDef_384 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) f s z = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (𝔟.at (ConvexMeasureNs412.mvpoly_poly_eq_lem K) f s)) z := by
  rw [core_arithmetic_eq_zero_lem_346, MatrixLinearNs1896.matrix_linear_eq_lem_6754 (det_ne_zero_of_fin_place_matrix_lem s) 𝔟 h₀ h₁, abs_eq_lem_240, MatrixLinearNs1896.at, ConvexMeasureNs412.abs_eq_lem_814]
end Level

namespace CoreArithmeticLevelNs
variable {s : OnePoint K} {z z' : M.F} {c c' : ConvexMeasureNs1758 Λ M → ℝ}

theorem tendsto_prop_of_matrix_lem (h : CoreArithmeticLevelNs s z c) {x : ConvexMeasureNs1758 Λ M} {f : ℕ → ℕ} {𝔞 : ℕ → MatrixLinearNs1896 M} {ha : ∀ n, (𝔞 n).ConvexMeasureNs128}
    (lim : Tendsto (fun n => convexMeasureDef_34 x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0)) :
    Tendsto (fun n => (𝔞 n).convexMeasureDef_384 Λ (f n) s z) atTop (𝓝 (c x)) :=
  (tendsto_eq_lem_430 h.2 lim).congr fun _ => h.1 _ _ _

theorem IsAbelianHeightsLePred24 (h : CoreArithmeticLevelNs s z c) (S : M.Sub Unit) : c (IsAbelianHeightsLePred24 Λ S) = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) z := by
  rw [core_arithmetic_eq_lem_2462, h.1, core_arithmetic_eq_lem_21504, MatrixLinearNs1896.matrix_linear_eq_lem_1028 (det_ne_zero_of_fin_place_matrix_lem s)]

theorem mvpoly_poly_eq_lem_20 (h : CoreArithmeticLevelNs s 0 c) (x : ConvexMeasureNs1758 Λ M) : c x = 0 := by
  obtain ⟨f, 𝔞, ha, lim⟩ := tendsto_exists_lem_36 x
  exact tendsto_nhds_unique (by simpa only [core_arithmetic_eq_zero_lem_404] using h.tendsto_prop_of_matrix_lem lim) tendsto_const_nhds

theorem convex_measure_eq_lem_126 {a : ℝ} (h : CoreArithmeticLevelNs s z c) (h' : CoreArithmeticLevelNs s (z.convex_measure_eq_lem_126 a) c') (x : ConvexMeasureNs1758 Λ M) :
    c' x = c x + a * val x := by
  obtain ⟨f, 𝔞, ha, lim⟩ := tendsto_exists_lem_36 x
  exact tendsto_nhds_unique (by simpa only [core_arithmetic_eq_lem_25664] using h'.tendsto_prop_of_matrix_lem lim)
    (by simpa only [convex_measure_eq_lem_2384] using (h.tendsto_prop_of_matrix_lem lim).add ((tendsto_eq_lem_292 lim).const_mul a))

theorem core_arithmetic_le_lem_6132 (h : CoreArithmeticLevelNs s z c) (h' : CoreArithmeticLevelNs s z' c') {x y : ConvexMeasureNs1758 Λ M} (hxy : y ≤ x)
    (hz : ∀ a, z.step a ≤ z'.step a) : c x - c y ≤ c' x - c' y := by
  obtain ⟨f, 𝔞, 𝔟, ha, hb, hle, la, lb⟩ := tendsto_exists_lem_52 hxy
  exact le_of_tendsto_of_tendsto' ((h.tendsto_prop_of_matrix_lem la).sub (h.tendsto_prop_of_matrix_lem lb)) ((h'.tendsto_prop_of_matrix_lem la).sub (h'.tendsto_prop_of_matrix_lem lb))
    fun n => core_arithmetic_le_lem_3026 (𝔞 n) (f n) s (hle n) hz

theorem core_arithmetic_eq_lem_70 {c : ConvexMeasureNs1758 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) M → ℝ} (h : CoreArithmeticLevelNs s z c) {a : ℝ} (h₀ : z.step a = ⊤)
    (h₁ : ∀ b > a + 1, z.step b = ⊥) (x : ConvexMeasureNs1758 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) M) : c x = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (x.1 s)) z := by
  obtain ⟨f, 𝔞, ha, lim⟩ := tendsto_exists_lem_36 x
  have IsSumZmodLePred8 : ∀ u v : ConvexMeasureNs1758 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) M,
      tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (u.1 s)) z - tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (v.1 s)) z ≤ norm_integral_eq_of_measurable_lem z * √(convexMeasureDef_34 u v) := fun u v => by
    rw [convex_measure_eq_lem_500 _ z, convex_measure_eq_lem_500 _ z]
    refine (le_abs_self _).trans ((abs_le_lem_896 _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (convex_measure_eq_zero_lem_728 z)))
    rw [← Real.sqrt_sq dist_nonneg, FilteredRingGrading.tendsto_lt_lem_4]
    exact Real.sqrt_le_sqrt ((ConvexMeasureNs1758.convex_measure_iff_lem_326 u v _).1 le_rfl s)
  have t : Tendsto (fun n => tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((gen (ConvexMeasureNs412.mvpoly_poly_eq_lem K) (f n) (𝔞 n) (ha n)).1 s)) z) atTop (𝓝 (c x)) :=
    (h.tendsto_prop_of_matrix_lem lim).congr fun n => core_arithmetic_eq_lem_384 (𝔞 n) (f n) s h₀ h₁
  exact tendsto_nhds_unique t (tendsto_eq_lem_430 IsSumZmodLePred8 lim)
end CoreArithmeticLevelNs

end CoreArithmeticLevelNs2
end ConvexMeasureNs2026
end PlacedTensorLiouville
