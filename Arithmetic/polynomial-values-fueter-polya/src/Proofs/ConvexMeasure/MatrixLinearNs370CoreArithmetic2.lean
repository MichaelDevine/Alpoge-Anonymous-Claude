module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250
import Proofs.CoreArithmetic.CoreArithmeticNs3634CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticConeNsConeCoreArithmeticEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {K : Type} [Field K] (W : ConvexMeasureNs210 K) {Γ Δ Θ : Type}

open Classical in
def core_arithmetic_prop_lem_2 (θ : ℝ≥0) (u : W.M.F) : W.M.F :=
  if h : ConvexMeasureNs956 u then absDef_484 (IsPrimeLePred116 h.choose) (u ⊞₂ θ • convexMeasureDef_424 W h.choose) else u
open Classical in
def exp_le_of_measurable_lem [Fintype Γ] [AddCommGroup Γ] (l : ℝ≥0) (y : (towerBound → Γ) → W.M.F) (E : towerBound → Γ) : W.M.F :=
  if h : ∃ E' : towerBound → Γ, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E') then absDef_484 E (y h.choose ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W fun ω => E ω + h.choose ω) else 0

variable {W} [W.IsDense]
private theorem convex_measure_eq_lem_428 {I : Finset CombinatoricsGraphNs16} {u : W.M.F} (hu : ConvexMeasureNs956 u) (hI : ConvexMeasureConeNs26 I u) (θ : ℝ≥0) :
    core_arithmetic_prop_lem_2 W θ u = absDef_484 (IsPrimeLePred116 I) (u ⊞₂ θ • convexMeasureDef_424 W I) := by
  rw [core_arithmetic_prop_lem_2, dite_eq_left hu]
  exact CoreArithmeticConeNs.core_arithmetic_eq_lem_12272 (hu.choose_spec.convex_measure_prop_lem_1182 (CoreArithmeticConeNs.convex_measure_eq_lem_6710 _)) hI θ
omit [W.IsDense] in
private theorem ConvexMeasureNs956.g {u : W.M.F} (hu : ConvexMeasureNs956 u) (g : convexMeasureDef_312) : ConvexMeasureNs956 (g • u) :=
  let ⟨I, hI⟩ := hu
  (hI.smul g).convex_measure_eq_lem_7594 ((discr_measurable_eq_lem I).1.convex_measure_eq_lem_1760 g)
omit [W.IsDense] in
private theorem convex_measure_prop_lem_1722 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Setoid.ker Z = Setoid.ker Z') :
    IsConvexMeasureEqPred184 Z Z' ∧ IsConvexMeasureEqPred184 Z' Z := ⟨fun _ _ e => h.ge e, fun _ _ e => h.le e⟩

theorem convex_measure_eq_lem_7094 (g : convexMeasureDef_312) {u : W.M.F} (hu : ConvexMeasureNs956 u) (θ : ℝ≥0) : g • core_arithmetic_prop_lem_2 W θ u = core_arithmetic_prop_lem_2 W θ (g • u) := by
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := g.2
  obtain ⟨I, hI⟩ := id hu
  have hg := matrix_eq_zero_lem_168.mono (Finset.subset_union_right (s₁ := I))
  have on := (hI.convex_measure_prop_lem_1182 (CoreArithmeticConeNs.convex_measure_eq_lem_6710 I)).mono (Finset.subset_union_left (s₂ := J))
  have statement_type_bridge := convex_measure_prop_lem_1722 ((convex_measure_eq_lem_5010 g (IsPrimeLePred116 (I ∪ J))).trans (hg.convex_measure_eq_lem_6970.1.trans (convex_measure_iff_lem_304 _).symm))
  rw [convex_measure_eq_lem_428 hu on, convex_measure_eq_lem_428 (hu.g g) (on.renaming hg), convex_measure_eq_lem_4778, convex_measure_eq_lem_3814, smul_comm, CoreArithmeticConeNs.core_arithmetic_eq_lem_9108 hg,
    convex_measure_eq_lem_4194 statement_type_bridge.1 statement_type_bridge.2]
theorem abs_le_lem_1736 {B : WittSubspaceNs122} {T : towerBound → Γ} (hB : B.Is T) {u : W.M.F} (hu : ConvexMeasureConeNs2 T u) (θ : ℝ≥0) :
    core_arithmetic_prop_lem_2 W θ u = absDef_484 T (u ⊞₂ θ • B.mvpoly_poly_eq_lem_14 W) := by
  have plus := (hu.convex_measure_eq_lem_7594 hB.core_arithmetic_eq_lem_236).g B.g⁻¹
  have statement_type_bridge := convex_measure_prop_lem_1722 ((convex_measure_eq_lem_5010 B.g (IsPrimeLePred116 B.I)).trans hB.symm)
  rw [← smul_inv_smul B.g (core_arithmetic_prop_lem_2 W θ u), convex_measure_eq_lem_7094 _ (hu.convex_measure_eq_lem_7594 hB.core_arithmetic_eq_lem_236), convex_measure_eq_lem_428 plus (hu.on hB.ge), convex_measure_eq_lem_4778, convex_measure_eq_lem_3814,
    smul_inv_smul, smul_comm, convex_measure_eq_lem_4194 statement_type_bridge.1 statement_type_bridge.2, WittSubspaceNs122.mvpoly_poly_eq_lem_14]
theorem convex_measure_le_lem_2350 {u u' : W.M.F} (hu : ConvexMeasureNs956 u) (hu' : ConvexMeasureNs956 u') (θ : ℝ≥0) :
    dist (core_arithmetic_prop_lem_2 W θ u) (core_arithmetic_prop_lem_2 W θ u') ≤ dist u u' := by
  obtain ⟨I, hI⟩ := id hu
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := id hu'
  rw [convex_measure_eq_lem_428 hu ((hI.convex_measure_prop_lem_1182 (CoreArithmeticConeNs.convex_measure_eq_lem_6710 I)).mono (Finset.subset_union_left (s₂ := J))),
    convex_measure_eq_lem_428 hu' ((matrix_eq_zero_lem_168.convex_measure_prop_lem_1182 (CoreArithmeticConeNs.convex_measure_eq_lem_6710 J)).mono (Finset.subset_union_right (s₁ := I)))]
  refine ((convex_measure_exists_lem_332 ((closed_abs_eq_lem_2 _).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 _).2)).dist_le_mul _ _).trans ?_
  simpa using convex_measure_eq_lem_7224 u (θ • convexMeasureDef_424 W (I ∪ J)) u' (θ • convexMeasureDef_424 W (I ∪ J))
theorem convex_measure_le_lem_1146 {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) {u : W.M.F} (hu : ConvexMeasureConeNs2 Z u) (θ : ℝ≥0) : ConvexMeasureConeNs2 Z (core_arithmetic_prop_lem_2 W θ u) :=
  fun g hg => by rw [convex_measure_eq_lem_7094 g (hu.convex_measure_eq_lem_7594 IsConvexMeasureExistsPred82), hu g hg]

private theorem convex_measure_le_lem_3994 {B : WittSubspaceNs122} {T₁ : towerBound → Γ} {Z : towerBound → Δ} (hB : B.Is T₁) (IsConvexMeasureExistsPred82 : B.IsConvexMeasureLePred66 Z) {u₁ tensorLiouvilleDef_56 : W.M.F}
    (h₁ : ConvexMeasureConeNs2 T₁ u₁) (h₂ : ConvexMeasureConeNs2 Z tensorLiouvilleDef_56) (θ : ℝ≥0) (n₁ : ConvexMeasureConeNs14 u₁) (n₁' : ConvexMeasureConeNs14 (core_arithmetic_prop_lem_2 W θ u₁)) :
    dist (core_arithmetic_prop_lem_2 W θ (u₁ ⊞₂ tensorLiouvilleDef_56)) (core_arithmetic_prop_lem_2 W θ u₁ ⊞₂ core_arithmetic_prop_lem_2 W θ tensorLiouvilleDef_56) ^ 2 ≤
      2 * dist (u₁ ⊞₂ θ • B.mvpoly_poly_eq_lem_14 W) (core_arithmetic_prop_lem_2 W θ u₁) * norm_integral_eq_of_measurable_lem (absDef_564 (core_arithmetic_prop_lem_2 W θ tensorLiouvilleDef_56)) := by
  obtain ⟨A, hA⟩ := (IsConvexMeasureExistsPred82.1.convex_measure_eq_lem_1760 B.g⁻¹).convex_measure_exists_lem_58
  have polynomial_rings_iff_lem_290 : IsTensorLiouvilleLtPred B.I ≤ Setoid.ker (convex_measure_eq_lem_1760 B.g⁻¹ Z) := by
    rw [← ConvexMeasureNs106.convex_measure_iff_lem_210 B.g.1, convex_measure_eq_lem_5010, ← ConvexMeasureNs106.move_mul, ← Subgroup.coe_mul, mul_inv_cancel]
    exact IsConvexMeasureExistsPred82.2
  have h_le_hyp_1852 : ConvexMeasureConeNs26 B.I (B.g⁻¹ • u₁) := h₁.on hB.ge
  have h_eq_hyp_4378 : ConvexMeasureConeNs26 (A \ B.I) (B.g⁻¹ • tensorLiouvilleDef_56) :=
    (h₂.smul B.g⁻¹).convex_measure_prop_lem_1182 (convex_measure_iff_lem_274.2 ((convex_measure_eq_lem_1586 A B.I).le.trans (sup_le hA polynomial_rings_iff_lem_290)))
  have p₁ := h₁.convex_measure_eq_lem_7594 hB.core_arithmetic_eq_lem_236
  have p₂ := h₂.convex_measure_eq_lem_7594 IsConvexMeasureExistsPred82.1
  have p : ConvexMeasureNs956 (u₁ ⊞₂ tensorLiouvilleDef_56) := ConvexMeasureConeNs2.convex_measure_eq_lem_7594 ((closed_abs_eq_lem_2 _).1.box _ (h₁.mono (CoreArithmeticNs3634.convex_measure_eq_lem_7102 T₁ Z)) _
    (h₂.mono (CoreArithmeticNs3634.inj_eq_lem_156 T₁ Z))) (hB.core_arithmetic_eq_lem_236.mvpoly_poly_eq_lem_28 IsConvexMeasureExistsPred82.1)
  have on : ConvexMeasureConeNs26 (B.I ∪ A \ B.I) (B.g⁻¹ • u₁ ⊞₂ B.g⁻¹ • tensorLiouvilleDef_56) := (closed_disjoint_abs_exists_lem _).1.box
    _ (h_le_hyp_1852.mono Finset.subset_union_left) _ (h_eq_hyp_4378.mono Finset.subset_union_right)
  have key := CoreArithmeticConeNs.core_arithmetic_le_of_disjoint_lem_2 Finset.disjoint_sdiff h_le_hyp_1852 h_eq_hyp_4378 θ (n₁.g _)
    (by rw [← convex_measure_eq_lem_428 (p₁.g _) h_le_hyp_1852, ← convex_measure_eq_lem_7094 _ p₁]; exact n₁'.g _)
  have neg : θ • convexMeasureDef_424 W B.I = B.g⁻¹ • θ • B.mvpoly_poly_eq_lem_14 W := by rw [smul_comm, WittSubspaceNs122.mvpoly_poly_eq_lem_14, inv_smul_smul]
  rwa [← convex_measure_eq_lem_428 (convex_measure_eq_lem_3814 B.g⁻¹ u₁ tensorLiouvilleDef_56 ▸ p.g B.g⁻¹) on, ← convex_measure_eq_lem_428 (p₁.g _) h_le_hyp_1852, ← convex_measure_eq_lem_428 (p₂.g _) h_eq_hyp_4378, ← convex_measure_eq_lem_3814,
    ← convex_measure_eq_lem_7094 _ p, ← convex_measure_eq_lem_7094 _ p₁, ← convex_measure_eq_lem_7094 _ p₂, neg, ← convex_measure_eq_lem_3814, ← convex_measure_eq_lem_3814, _root_.dist_smul, _root_.dist_smul,
    (convex_measure_eq_lem_3160 _ _).1] at key
theorem convex_measure_le_lem_2700 [Fintype Γ] {T₁ : towerBound → Γ} {Z : towerBound → Δ} (hT : MatrixLinearNs1134 T₁) (h : Indep T₁ Z) {u₁ tensorLiouvilleDef_56 : W.M.F}
    (h₁ : ConvexMeasureConeNs2 T₁ u₁) (h₂ : ConvexMeasureConeNs2 Z tensorLiouvilleDef_56) (θ : ℝ≥0) (n₁ : ConvexMeasureConeNs14 u₁) (n₁' : ConvexMeasureConeNs14 (core_arithmetic_prop_lem_2 W θ u₁)) :
    dist (core_arithmetic_prop_lem_2 W θ (u₁ ⊞₂ tensorLiouvilleDef_56)) (core_arithmetic_prop_lem_2 W θ u₁ ⊞₂ core_arithmetic_prop_lem_2 W θ tensorLiouvilleDef_56) ^ 2 ≤
      2 * (norm_integral_eq_of_measurable_lem u₁ + θ * √(H T₁)) * norm_integral_eq_of_measurable_lem (absDef_564 (core_arithmetic_prop_lem_2 W θ tensorLiouvilleDef_56)) := by
  obtain ⟨B, hB, IsConvexMeasureExistsPred82⟩ := hT.core_arithmetic_ne_zero_lem_424 h
  refine (convex_measure_le_lem_3994 hB IsConvexMeasureExistsPred82 h₁ h₂ θ n₁ n₁').trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) (convex_measure_eq_zero_lem_728 _))
  have neg : norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 W) = √(H T₁) := by
    rw [(convex_measure_eq_lem_916 B.matrix_linear_eq_lem_3368).1, hB.top, ← convex_measure_eq_lem_5852 (W := W) hT.1, Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)]
  have det_eq_lem_342 := dist_triangle_left (u₁ ⊞₂ θ • B.mvpoly_poly_eq_lem_14 W) 0 u₁
  rw [convex_measure_le_lem_3588, convex_measure_eq_lem_6884, neg, add_comm] at det_eq_lem_342
  rw [abs_le_lem_1736 hB h₁]
  exact (convex_measure_le_lem_2912 ((closed_abs_eq_lem_2 T₁).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 T₁).2) _ (closed_abs_eq_lem_2 T₁).1.zero).trans det_eq_lem_342
theorem convex_measure_eq_lem_570 [Fintype Γ] {T₁ : towerBound → Γ} {Z : towerBound → Δ} (hT : MatrixLinearNs1134 T₁) (h : Indep T₁ Z) {tensorLiouvilleDef_56 : W.M.F} (h₂ : ConvexMeasureConeNs2 Z tensorLiouvilleDef_56)
    {θ ϱ : ℝ≥0} (hθ : θ ≤ ϱ) : core_arithmetic_prop_lem_2 W θ (ϱ • IsMvpolyPolyIdealEqZeroPred12 W T₁ ⊞₂ tensorLiouvilleDef_56) = (ϱ - θ) • IsMvpolyPolyIdealEqZeroPred12 W T₁ ⊞₂ core_arithmetic_prop_lem_2 W θ tensorLiouvilleDef_56 := by
  obtain ⟨B, hB, IsConvexMeasureExistsPred82⟩ := hT.core_arithmetic_ne_zero_lem_424 h
  have fix : ∀ c : ℝ≥0, ConvexMeasureConeNs2 T₁ (c • IsMvpolyPolyIdealEqZeroPred12 W T₁) := fun c => (closed_abs_eq_lem_2 T₁).1.smul c _ (convex_measure_eq_lem_6708 hT.1)
  have level : ϱ • IsMvpolyPolyIdealEqZeroPred12 W T₁ ⊞₂ θ • B.mvpoly_poly_eq_lem_14 W = (ϱ - θ) • IsMvpolyPolyIdealEqZeroPred12 W T₁ := by
    have := ((convex_measure_eq_zero_lem_1000 _ _).convex_measure_eq_lem_7110 (B.matrix_linear_eq_lem_3368 (W := W)) (ϱ - θ) θ).2
    rwa [tsub_add_cancel_of_le hθ, convex_measure_eq_lem_2438, convex_measure_eq_lem_2438, hB.top] at this
  have card_prop_lem_8 : core_arithmetic_prop_lem_2 W θ (ϱ • IsMvpolyPolyIdealEqZeroPred12 W T₁) = (ϱ - θ) • IsMvpolyPolyIdealEqZeroPred12 W T₁ := by
    rw [abs_le_lem_1736 hB (fix ϱ), level]
    exact convex_measure_mem_lem_500 ((closed_abs_eq_lem_2 T₁).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 T₁).2) (fix _)
  have key := convex_measure_le_lem_3994 hB IsConvexMeasureExistsPred82 (fix ϱ) h₂ θ ((convex_measure_eq_lem_3042 hT.1).smul ϱ) (card_prop_lem_8 ▸ (convex_measure_eq_lem_3042 hT.1).smul _)
  rw [level, card_prop_lem_8, dist_self, mul_zero, zero_mul] at key
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm key (sq_nonneg _)))

variable [Fintype Γ] [AddCommGroup Γ]
omit [W.IsDense] in
private theorem convex_measure_eq_lem_5660 {y : (towerBound → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {E E' : towerBound → Γ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E'))
    (g : convexMeasureDef_312) : g • absDef_484 E (y E' ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W fun ω => E ω + E' ω) =
      absDef_484 (convex_measure_eq_lem_1760 g E) (y (convex_measure_eq_lem_1760 g E') ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W fun ω => convex_measure_eq_lem_1760 g E ω + convex_measure_eq_lem_1760 g E' ω) := by
  rw [convex_measure_eq_lem_4778, convex_measure_eq_lem_3814, hy g E' (convex_measure_iff_lem_102.1 h).2.1, smul_comm,
    convex_measure_eq_lem_5350 g (show Loc fun ω => E ω + E' ω from h.1.comp fun p => p.1 + p.2)]
  rfl
omit [W.IsDense] in
theorem convex_measure_eq_lem_2370 {y : (towerBound → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {E E' : towerBound → Γ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    exp_le_of_measurable_lem W l y E = absDef_484 E (y E' ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W fun ω => E ω + E' ω) := by
  have ex : ∃ E' : towerBound → Γ, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E') := ⟨E', h⟩
  obtain ⟨-, u₀, i₀⟩ := convex_measure_iff_lem_102.1 ex.choose_spec
  obtain ⟨-, u, i⟩ := convex_measure_iff_lem_102.1 h
  obtain ⟨g, move, keep⟩ := CoreArithmeticNs3634.convex_measure_eq_lem_6604 u₀ u i₀.symm i.symm
  have := convex_measure_eq_lem_5660 hy l ex.choose_spec g
  rw [move, keep] at this
  rw [exp_le_of_measurable_lem, dite_eq_left ex, ← this]
  exact ((convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 E).1 (closed_abs_eq_lem_2 E).2 _).1 g keep).symm
omit [W.IsDense] in
theorem convex_measure_eq_lem_2622 {y : (towerBound → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) : Eqv (exp_le_of_measurable_lem W l y) := fun g E hE => by
  obtain ⟨E', h_exp_le_hyp_114, ind⟩ := sum_eq_zero_of_submodule_card_lem Γ hE.1
  have h := convex_measure_iff_lem_102.2 ⟨hE, h_exp_le_hyp_114, ind.symm⟩
  rw [convex_measure_eq_lem_2370 hy l h, convex_measure_eq_lem_5660 hy l h, convex_measure_eq_lem_2370 hy l (E := convex_measure_eq_lem_1760 g E) (E' := convex_measure_eq_lem_1760 g E') (h.convex_measure_eq_lem_1760 g)]

private theorem convex_measure_eq_lem_2738 {y : (towerBound → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {A D E' : towerBound → Γ} (t : CoreArithmeticNs3634.WittSubspaceNs64 A D E')
    (h_exp_le_hyp_114 : MatrixLinearNs1134 E') : l • IsMvpolyPolyIdealEqZeroPred12 W D ⊞₂ exp_le_of_measurable_lem W l y A =
      absDef_484 (mvpoly_poly_eq_lem_28 D A) (y E' ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 D fun ω => A ω + E' ω)) := by
  have sum : IsConvexMeasureEqPred184 (fun ω => A ω + E' ω) (mvpoly_poly_eq_lem_28 A E') := CoreArithmeticNs3634.convex_measure_exists_lem_434 (fun p : Γ × Γ => p.1 + p.2) (mvpoly_poly_eq_lem_28 A E')
  have n := (convex_measure_eq_lem_3042 (W := W) t.val_fld_6418.1).smul l
  have mvpolyPolyDerivDef_68 : ConvexMeasureConeNs2 D (l • IsMvpolyPolyIdealEqZeroPred12 W D) := (closed_abs_eq_lem_2 D).1.smul l _ (convex_measure_eq_lem_6708 t.val_fld_6418.1)
  have polynomial_rings_eq_lem_7266 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 A E') (y E') := (hy.polynomial_rings_exists_lem h_exp_le_hyp_114).mono (CoreArithmeticNs3634.inj_eq_lem_156 A E')
  have IsArtinGaloisExistsPred252 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 A E') (l • IsMvpolyPolyIdealEqZeroPred12 W fun ω => A ω + E' ω) :=
    (closed_abs_eq_lem_2 _).1.smul l _ ((convex_measure_eq_lem_6708 (t.core_arithmetic_eq_lem_16774.2.1.convex_measure_eq_lem_7476 sum)).mono sum)
  rw [convex_measure_eq_lem_2370 hy l (convex_measure_iff_lem_102.2 ⟨t.val_fld_2576, h_exp_le_hyp_114, t.core_arithmetic_eq_lem_11516⟩),
    ← convex_measure_eq_lem_5218 t.core_arithmetic_eq_lem_16774 (CoreArithmeticNs3634.convex_measure_eq_lem_7102 A E') n mvpolyPolyDerivDef_68 ((closed_abs_eq_lem_2 _).1.box _ polynomial_rings_eq_lem_7266 _ IsArtinGaloisExistsPred252), convex_measure_eq_lem_5090 (y E'),
    (convex_measure_eq_lem_3186 t.core_arithmetic_eq_lem_16774 n mvpolyPolyDerivDef_68 IsArtinGaloisExistsPred252 polynomial_rings_eq_lem_7266).2, ← convex_measure_eq_lem_5054, ← (convex_measure_eq_zero_lem_1022 (t.core_arithmetic_eq_lem_16774.mono (CoreArithmeticNs3634.core_arithmetic_eq_lem_17244 D) sum)).1, convex_measure_eq_lem_5090]
theorem core_arithmetic_eq_lem_1588 {y : (towerBound → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) : Le (exp_le_of_measurable_lem W l y) fun E => l • IsMvpolyPolyIdealEqZeroPred12 W E := by
  intro E D h
  obtain ⟨hE, hD, ind⟩ := convex_measure_iff_lem_102.1 h
  obtain ⟨E', h_exp_le_hyp_114, matrix_linear_ne_zero_lem_490⟩ := sum_eq_zero_of_submodule_card_lem Γ h.1
  have t : CoreArithmeticNs3634.WittSubspaceNs64 E D E' := ⟨hE, hD, (matrix_linear_ne_zero_lem_490.convex_measure_eq_lem_18 ind).2.mono (CoreArithmeticNs3634.core_arithmetic_eq_lem_17244 E)
    (CoreArithmeticNs3634.convex_measure_exists_lem_434 Prod.swap (mvpoly_poly_eq_lem_28 E' D)), (CoreArithmeticNs3634.disjoint_exists_lem_4 matrix_linear_ne_zero_lem_490).symm⟩
  have wittSubspaceDef_454 : ∀ A : towerBound → Γ, IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 D fun ω => A ω + D ω) (mvpoly_poly_eq_lem_28 D A) ∧
      IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 D A) (mvpoly_poly_eq_lem_28 D fun ω => A ω + D ω) := fun A =>
    ⟨CoreArithmeticNs3634.convex_measure_exists_lem_434 (fun p : Γ × Γ => (p.1, p.2 + p.1)) (mvpoly_poly_eq_lem_28 D A), fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      exact Prod.ext e₁ (add_right_cancel (e₂.trans (congrArg _ e₁.symm)))⟩
  have sum : (fun ω => E ω + D ω + E' ω) = fun ω => E ω + E' ω + D ω := funext fun _ => add_right_comm _ _ _
  rw [convex_measure_eq_lem_5090, convex_measure_eq_lem_5090 (exp_le_of_measurable_lem W l y E), convex_measure_eq_lem_2738 hy l t h_exp_le_hyp_114, convex_measure_eq_lem_2738 hy l (t.left Prod.fst) h_exp_le_hyp_114, sum,
    convex_measure_eq_lem_4194 (wittSubspaceDef_454 E).1 (wittSubspaceDef_454 E).2, convex_measure_eq_lem_5488 (wittSubspaceDef_454 fun ω => E ω + E' ω).1 (wittSubspaceDef_454 _).2]

end PlacedTensorLiouville.MatrixLinearNs370
