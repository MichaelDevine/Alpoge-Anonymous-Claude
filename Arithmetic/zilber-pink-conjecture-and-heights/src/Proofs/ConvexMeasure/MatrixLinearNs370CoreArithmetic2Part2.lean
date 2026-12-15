module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
import Proofs.CoreArithmetic.CoreArithmeticNs3634CoreArithmeticEqPart2
import Proofs.CoreArithmetic.CoreArithmeticConeNsConeCoreArithmeticEqPart2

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
  if h : ∃ E' : towerBound → Γ, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E') then
    absDef_484 E (y h.choose ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W fun ω => E ω + h.choose ω) else 0

variable {W}

private theorem convex_measure_iff_lem_30 {Γ' Δ' : Type} {Z : towerBound → Γ'} {Z' : towerBound → Δ'}
    (h : Setoid.ker Z = Setoid.ker Z') {y : W.M.F} : ConvexMeasureConeNs2 Z y ↔ ConvexMeasureConeNs2 Z' y :=
  ⟨fun hy => ConvexMeasureConeNs2.mono hy fun _ _ e => Setoid.ker_def.1 (h.ge (Setoid.ker_def.2 e)),
    fun hy => ConvexMeasureConeNs2.mono hy fun _ _ e => Setoid.ker_def.1 (h.le (Setoid.ker_def.2 e))⟩

private theorem convex_measure_eq_lem_4410 {Γ' Δ' : Type} {Z : towerBound → Γ'} {Z' : towerBound → Δ'}
    (h : Setoid.ker Z = Setoid.ker Z') (v : W.M.F) : absDef_484 Z v = absDef_484 Z' v :=
  congrArg (CoreArithmeticNs176.proj · v) (Set.ext fun _ => convex_measure_iff_lem_30 h)

private theorem convex_measure_eq_lem_6012 (g : convexMeasureDef_312) (x : W.M.F) : norm_integral_eq_of_measurable_lem (g • x) = norm_integral_eq_of_measurable_lem x := by
  have h0 := convex_measure_eq_lem_360 W g 0 (0 : W.M.F)
  simp only [CoreArithmeticNs3666.zero_smul'] at h0
  simpa [norm_integral_eq_of_measurable_lem, h0] using _root_.dist_smul g x (0 : W.M.F)

private theorem convex_measure_prop_lem_1484 {I J : Finset CombinatoricsGraphNs16} {x y : W.M.F} (hx : ConvexMeasureConeNs2 (IsPrimeLePred116 I) x)
    (hy : ConvexMeasureConeNs2 (IsPrimeLePred116 J) y) : ConvexMeasureConeNs2 (IsPrimeLePred116 (I ∪ J)) (x ⊞₂ y) := fun g hg => by
  rw [convex_measure_eq_lem_3814, ConvexMeasureConeNs2.mono hx (CoreArithmeticConeNs.combinatorics_graph_eq_lem_6060 Finset.subset_union_left) g hg,
    ConvexMeasureConeNs2.mono hy (CoreArithmeticConeNs.combinatorics_graph_eq_lem_6060 Finset.subset_union_right) g hg]

private theorem abs_eq_lem_608 {I : Finset CombinatoricsGraphNs16} {x : W.M.F} (hx : ConvexMeasureConeNs2 (IsPrimeLePred116 I) x) : ConvexMeasureConeNs26 I x :=
  ConvexMeasureConeNs2.convex_measure_prop_lem_1182 hx (CoreArithmeticConeNs.convex_measure_eq_lem_6710 I)

private theorem convex_measure_prop_lem_1642 {Γ' : Type} (Z : towerBound → Γ') : ConvexMeasureNs650 {y : W.M.F | ConvexMeasureConeNs2 Z y} :=
  ConvexMeasureConeNs22.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 (X := W.M.F) Z).1 (closed_abs_eq_lem_2 (X := W.M.F) Z).2

private theorem disjoint_exists_lem_12 {Z : towerBound → Δ} {x : W.M.F} (hx : ConvexMeasureConeNs2 Z x) (c : ℝ≥0) : ConvexMeasureConeNs2 Z (c • x) :=
  fun g hg => by rw [smul_comm, hx g hg]

private theorem convex_measure_exists_lem_112 [Fintype Γ] {T₁ : towerBound → Γ} {Z : towerBound → Δ} (hT : MatrixLinearNs1134 T₁)
    (h : Indep T₁ Z) : ∃ (g : convexMeasureDef_312) (I J : Finset CombinatoricsGraphNs16), Disjoint I J ∧
      IsMvpolyPolyIdealEqZeroPred12 W T₁ = g • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I) ∧ (∀ u : W.M.F, ConvexMeasureConeNs2 T₁ u → ConvexMeasureConeNs2 (IsPrimeLePred116 I) (g⁻¹ • u)) ∧
      ∀ u : W.M.F, ConvexMeasureConeNs2 Z u → ConvexMeasureConeNs2 (IsPrimeLePred116 J) (g⁻¹ • u) := by
  obtain ⟨B, hB, IsConvexMeasureExistsPred82⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 hT h
  have hZ' : (WittSubspaceNs122.core_arithmetic_le_lem_6 B.I).IsConvexMeasureLePred66 (convex_measure_eq_lem_1760 B.g⁻¹ Z) := by
    rw [← CombinatoricsGraphNs104.disjoint_eq_lem_70 B]
    exact CombinatoricsGraphNs104.convex_measure_eq_lem_7504 IsConvexMeasureExistsPred82 _
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := hZ'.1
  refine ⟨B.g, B.I, J \ B.I, Finset.disjoint_sdiff, by rw [← WittSubspaceNs122.Is.top hB, WittSubspaceNs122.convex_measure_eq_zero_of_disjoint_lem],
    fun u hu => ConvexMeasureConeNs2.mono (ConvexMeasureConeNs2.smul hu _)
      (CoreArithmeticConeNs.core_arithmetic_eq_lem_3122 (CombinatoricsGraphNs104.card_eq_lem_652 ?_)),
    fun u hu => ConvexMeasureConeNs2.mono (ConvexMeasureConeNs2.smul hu _) (CoreArithmeticConeNs.core_arithmetic_eq_lem_3122 (convex_measure_iff_lem_274.2 ?_))⟩
  · rw [← CombinatoricsGraphNs104.disjoint_eq_lem_70 B]
    exact CombinatoricsGraphNs104.convex_measure_eq_lem_5722 hB _
  · show coreArithmeticDef_826 (J \ B.I) ≤ _
    rw [convex_measure_eq_lem_1586]
    exact sup_le (convex_measure_iff_lem_274.1 matrix_eq_zero_lem_168) hZ'.2

private theorem convex_measure_eq_lem_6698 [Fintype Γ] [AddCommGroup Γ] {y : (towerBound → Γ) → W.M.F} (hy : Eqv y)
    (l : ℝ≥0) {E E' : towerBound → Γ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) (g : convexMeasureDef_312) :
    g • absDef_484 E (y E' ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W fun ω => E ω + E' ω) =
      absDef_484 (convex_measure_eq_lem_1760 g E) (y (convex_measure_eq_lem_1760 g E') ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W fun ω => convex_measure_eq_lem_1760 g E ω + convex_measure_eq_lem_1760 g E' ω) := by
  have hloc : Loc (fun ω => E ω + E' ω) := Loc.comp h.1 fun p : Γ × Γ => p.1 + p.2
  rw [convex_measure_eq_lem_4778, convex_measure_eq_lem_3814, hy g E' (convex_measure_iff_lem_102.1 h).2.1, smul_comm g l, convex_measure_eq_lem_5350 g hloc]
  rfl

private theorem convex_measure_prop_lem_582 {Δ' Γ' Γ'' : Type} {D : towerBound → Δ'} {f : towerBound → Γ'} {f' : towerBound → Γ''}
    (h : ∀ ω ω', D ω = D ω' → (f ω = f ω' ↔ f' ω = f' ω')) :
    IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 D f) (mvpoly_poly_eq_lem_28 D f') ∧ IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 D f') (mvpoly_poly_eq_lem_28 D f) := by
  constructor <;> intro ω ω' he <;> simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at he ⊢ <;>
    exact ⟨he.1, by simpa [h ω ω' he.1] using he.2⟩

variable [W.IsDense]

private theorem convex_measure_eq_lem_1344 {I : Finset CombinatoricsGraphNs16} {u : W.M.F} (hu : ConvexMeasureConeNs2 (IsPrimeLePred116 I) u) (θ : ℝ≥0) :
    core_arithmetic_prop_lem_2 W θ u = absDef_484 (IsPrimeLePred116 I) (u ⊞₂ θ • convexMeasureDef_424 W I) := by
  have h : ConvexMeasureNs956 u := ⟨I, hu⟩
  simpa only [core_arithmetic_prop_lem_2, h, ↓reduceDIte] using
    CoreArithmeticConeNs.core_arithmetic_eq_lem_12272 (abs_eq_lem_608 h.choose_spec) (abs_eq_lem_608 hu) θ

theorem convex_measure_eq_lem_7094 (g : convexMeasureDef_312) {u : W.M.F} (hu : ConvexMeasureNs956 u) (θ : ℝ≥0) :
    g • core_arithmetic_prop_lem_2 W θ u = core_arithmetic_prop_lem_2 W θ (g • u) := by
  obtain ⟨I₀, h₀⟩ := hu
  obtain ⟨I₁, -, hg⟩ := CombinatoricsGraphNs104.CoreArithmeticStruct82 (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 I₀) g
  have h_step_hyp_36114 : Renaming (g : Equiv.Perm towerBound) (I₀ ∪ I₁) := hg.mono Finset.subset_union_right
  have h_mem_hyp_2420 : ConvexMeasureConeNs2 (IsPrimeLePred116 (I₀ ∪ I₁)) u := ConvexMeasureConeNs2.mono h₀ (CoreArithmeticConeNs.combinatorics_graph_eq_lem_6060 Finset.subset_union_left)
  have det_exists_lem_30 : Setoid.ker (convex_measure_eq_lem_1760 g (IsPrimeLePred116 (I₀ ∪ I₁))) = Setoid.ker (IsPrimeLePred116 (I₀ ∪ I₁)) :=
    (Renaming.convex_measure_eq_lem_6970 h_step_hyp_36114).1
  rw [convex_measure_eq_lem_1344 h_mem_hyp_2420, convex_measure_eq_lem_1344 ((convex_measure_iff_lem_30 det_exists_lem_30).1 (ConvexMeasureConeNs2.smul h_mem_hyp_2420 g)),
    convex_measure_eq_lem_4778, convex_measure_eq_lem_3814, smul_comm g θ, CoreArithmeticConeNs.core_arithmetic_eq_lem_9108 h_step_hyp_36114, convex_measure_eq_lem_4410 det_exists_lem_30]

theorem abs_le_lem_1736 {B : WittSubspaceNs122} {T : towerBound → Γ} (hB : B.Is T) {u : W.M.F} (hu : ConvexMeasureConeNs2 T u) (θ : ℝ≥0) :
    core_arithmetic_prop_lem_2 W θ u = absDef_484 T (u ⊞₂ θ • B.mvpoly_poly_eq_lem_14 W) := by
  have det_exists_lem_30 : Setoid.ker (convex_measure_eq_lem_1760 B.g (IsPrimeLePred116 B.I)) = Setoid.ker T := hB.symm
  have core_arithmetic_eq_lem_15176 : ConvexMeasureConeNs2 (IsPrimeLePred116 B.I) (B.g⁻¹ • u) := by
    simpa [convex_measure_eq_lem_1760, Equiv.Perm.inv_def, Function.comp_assoc] using
      ConvexMeasureConeNs2.smul ((convex_measure_iff_lem_30 det_exists_lem_30).2 hu) B.g⁻¹
  rw [← smul_inv_smul B.g u, ← convex_measure_eq_lem_7094 B.g ⟨B.I, core_arithmetic_eq_lem_15176⟩ θ, convex_measure_eq_lem_1344 core_arithmetic_eq_lem_15176, convex_measure_eq_lem_4778, convex_measure_eq_lem_3814,
    smul_comm B.g θ, convex_measure_eq_lem_4410 det_exists_lem_30]
  rfl

theorem convex_measure_le_lem_2350 {u u' : W.M.F} (hu : ConvexMeasureNs956 u) (hu' : ConvexMeasureNs956 u') (θ : ℝ≥0) :
    dist (core_arithmetic_prop_lem_2 W θ u) (core_arithmetic_prop_lem_2 W θ u') ≤ dist u u' := by
  obtain ⟨⟨I, hI⟩, ⟨I', hI'⟩⟩ := And.intro hu hu'
  rw [convex_measure_eq_lem_1344 (I := I ∪ I') (ConvexMeasureConeNs2.mono hI (CoreArithmeticConeNs.combinatorics_graph_eq_lem_6060 Finset.subset_union_left)),
    convex_measure_eq_lem_1344 (I := I ∪ I') (ConvexMeasureConeNs2.mono hI' (CoreArithmeticConeNs.combinatorics_graph_eq_lem_6060 Finset.subset_union_right))]
  refine ((convex_measure_exists_lem_332 (convex_measure_prop_lem_1642 (IsPrimeLePred116 (I ∪ I')))).dist_le_mul _ _).trans ?_
  simpa using convex_measure_eq_lem_7224 u (θ • convexMeasureDef_424 W (I ∪ I')) u' (θ • convexMeasureDef_424 W (I ∪ I'))

theorem convex_measure_le_lem_1146 {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) {u : W.M.F} (hu : ConvexMeasureConeNs2 Z u) (θ : ℝ≥0) :
    ConvexMeasureConeNs2 Z (core_arithmetic_prop_lem_2 W θ u) := by
  intro g hg
  rw [convex_measure_eq_lem_7094 g (ConvexMeasureConeNs2.convex_measure_eq_lem_7594 hu IsConvexMeasureExistsPred82) θ, hu g hg]

theorem convex_measure_le_lem_2700 [Fintype Γ] {T₁ : towerBound → Γ} {Z : towerBound → Δ} (hT : MatrixLinearNs1134 T₁) (h : Indep T₁ Z)
    {u₁ tensorLiouvilleDef_56 : W.M.F} (h₁ : ConvexMeasureConeNs2 T₁ u₁) (h₂ : ConvexMeasureConeNs2 Z tensorLiouvilleDef_56) (θ : ℝ≥0) (n₁ : ConvexMeasureConeNs14 u₁)
    (n₁' : ConvexMeasureConeNs14 (core_arithmetic_prop_lem_2 W θ u₁)) : dist (core_arithmetic_prop_lem_2 W θ (u₁ ⊞₂ tensorLiouvilleDef_56)) (core_arithmetic_prop_lem_2 W θ u₁ ⊞₂ core_arithmetic_prop_lem_2 W θ tensorLiouvilleDef_56) ^ 2 ≤
      2 * (norm_integral_eq_of_measurable_lem u₁ + θ * √(H T₁)) * norm_integral_eq_of_measurable_lem (absDef_564 (core_arithmetic_prop_lem_2 W θ tensorLiouvilleDef_56)) := by
  obtain ⟨g, I, J, hd, hF, hI, matrix_eq_zero_lem_168⟩ := convex_measure_exists_lem_112 (W := W) hT h
  obtain ⟨v₁, rfl⟩ := MulAction.surjective g u₁
  obtain ⟨v₂, rfl⟩ := MulAction.surjective g tensorLiouvilleDef_56
  have t₁ : ConvexMeasureConeNs2 (IsPrimeLePred116 I) v₁ := by simpa only [inv_smul_smul] using hI _ h₁
  have t₂ : ConvexMeasureConeNs2 (IsPrimeLePred116 J) v₂ := by simpa only [inv_smul_smul] using matrix_eq_zero_lem_168 _ h₂
  have hu' : ConvexMeasureConeNs14 v₁ := by simpa only [inv_smul_smul] using ConvexMeasureConeNs14.g n₁ g⁻¹
  have hc' : ConvexMeasureConeNs14 (core_arithmetic_prop_lem_2 W θ v₁) := by
    simpa only [← convex_measure_eq_lem_7094 g ⟨_, t₁⟩ θ, inv_smul_smul] using ConvexMeasureConeNs14.g n₁' g⁻¹
  rw [← convex_measure_eq_lem_3814, ← convex_measure_eq_lem_7094 g ⟨_, convex_measure_prop_lem_1484 t₁ t₂⟩ θ, ← convex_measure_eq_lem_7094 g ⟨_, t₁⟩ θ, ← convex_measure_eq_lem_7094 g ⟨_, t₂⟩ θ,
    ← convex_measure_eq_lem_3814, _root_.dist_smul, (convex_measure_eq_lem_3160 _ _).1, convex_measure_eq_lem_6012, convex_measure_eq_lem_1344 (convex_measure_prop_lem_1484 t₁ t₂),
    convex_measure_eq_lem_1344 t₁, convex_measure_eq_lem_1344 t₂]
  rw [convex_measure_eq_lem_1344 t₁] at hc'
  have hn : norm_integral_eq_of_measurable_lem (convexMeasureDef_424 W I) = √(H T₁) := by
    rw [(convex_measure_eq_lem_916 (disjoint_eq_lem_36 I)).1, ← convex_measure_eq_lem_6012 g, ← hF, ← convex_measure_eq_lem_5852 (W := W) hT.1,
      Real.sqrt_sq (show 0 ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W T₁) from dist_nonneg)]
  have hx : dist (v₁ ⊞₂ θ • convexMeasureDef_424 W I) (absDef_484 (IsPrimeLePred116 I) (v₁ ⊞₂ θ • convexMeasureDef_424 W I)) ≤
      norm_integral_eq_of_measurable_lem v₁ + θ * √(H T₁) := by
    refine (convex_measure_le_lem_2912 (convex_measure_prop_lem_1642 (IsPrimeLePred116 I)) _ t₁).trans ?_
    rw [dist_comm, convex_measure_le_lem_3588, convex_measure_eq_lem_6884, hn]
    linarith [show 0 ≤ norm_integral_eq_of_measurable_lem v₁ from dist_nonneg]
  refine (CoreArithmeticConeNs.core_arithmetic_le_of_disjoint_lem_2 hd (abs_eq_lem_608 t₁) (abs_eq_lem_608 t₂) θ hu' hc').trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx two_pos.le) dist_nonneg

theorem convex_measure_eq_lem_570 [Fintype Γ] {T₁ : towerBound → Γ} {Z : towerBound → Δ} (hT : MatrixLinearNs1134 T₁) (h : Indep T₁ Z)
    {tensorLiouvilleDef_56 : W.M.F} (h₂ : ConvexMeasureConeNs2 Z tensorLiouvilleDef_56) {θ ϱ : ℝ≥0} (hθ : θ ≤ ϱ) :
    core_arithmetic_prop_lem_2 W θ (ϱ • IsMvpolyPolyIdealEqZeroPred12 W T₁ ⊞₂ tensorLiouvilleDef_56) = (ϱ - θ) • IsMvpolyPolyIdealEqZeroPred12 W T₁ ⊞₂ core_arithmetic_prop_lem_2 W θ tensorLiouvilleDef_56 := by
  obtain ⟨g, I, J, hd, hF, -, matrix_eq_zero_lem_168⟩ := convex_measure_exists_lem_112 (W := W) hT h
  obtain ⟨v₂, rfl⟩ := MulAction.surjective g tensorLiouvilleDef_56
  obtain ⟨d, rfl⟩ : ∃ d, ϱ = d + θ := ⟨ϱ - θ, (tsub_add_cancel_of_le hθ).symm⟩
  have hloc := CombinatoricsGraphNs104.convex_measure_eq_lem_7544 I
  have hfix : ∀ c : ℝ≥0, ConvexMeasureConeNs2 (IsPrimeLePred116 I) (c • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I)) := fun c g hg => by
    rw [convex_measure_eq_lem_360, convex_measure_eq_lem_6708 hloc g hg]
  have core_arithmetic_prop_lem_2620 : ∀ c : ℝ≥0, ConvexMeasureConeNs14 (c • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I)) := ConvexMeasureConeNs14.smul (convex_measure_eq_lem_3042 hloc)
  have t₂ : ConvexMeasureConeNs2 (IsPrimeLePred116 J) v₂ := by simpa only [inv_smul_smul] using matrix_eq_zero_lem_168 _ h₂
  have t := convex_measure_prop_lem_1484 (hfix (d + θ)) t₂
  have hw : (d + θ) • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I) ⊞₂ θ • convexMeasureDef_424 W I = d • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I) := by
    have e := (ConvexMeasureNs1122.convex_measure_eq_lem_7110 (disjoint_eq_lem_36 I)
      (show ConvexMeasureNs1122 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I)) (convexMeasureDef_424 W I) 0 by simp [CoreArithmeticNs3666.ConvexMeasureNs1122]) d θ).2
    simpa only [convex_measure_eq_lem_5090 (0 : W.M.F), convex_measure_eq_lem_2852] using e
  have hw' : absDef_484 (IsPrimeLePred116 I) ((d + θ) • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I) ⊞₂ θ • convexMeasureDef_424 W I) = d • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I) := by
    rw [hw]; exact convex_measure_mem_lem_500 (convex_measure_prop_lem_1642 (IsPrimeLePred116 I)) (hfix d)
  have key := CoreArithmeticConeNs.core_arithmetic_le_of_disjoint_lem_2 hd (abs_eq_lem_608 (hfix (d + θ))) (abs_eq_lem_608 t₂) θ (core_arithmetic_prop_lem_2620 _)
    (by rw [hw']; exact core_arithmetic_prop_lem_2620 d)
  rw [hw', hw, dist_self, mul_zero, zero_mul] at key
  have e := eq_of_dist_eq_zero ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm key (sq_nonneg _)))
  have e₁ : ∀ c : ℝ≥0, c • IsMvpolyPolyIdealEqZeroPred12 W T₁ = g • (c • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I)) := fun c => by rw [hF, convex_measure_eq_lem_360]
  rw [add_tsub_cancel_right, e₁, e₁, ← convex_measure_eq_lem_3814, ← convex_measure_eq_lem_7094 g ⟨_, t⟩ θ, ← convex_measure_eq_lem_7094 g ⟨_, t₂⟩ θ, ← convex_measure_eq_lem_3814,
    convex_measure_eq_lem_1344 t, convex_measure_eq_lem_1344 t₂, e]

variable [Fintype Γ] [AddCommGroup Γ]

omit [W.IsDense] in
theorem convex_measure_eq_lem_2370 {y : (towerBound → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {E E' : towerBound → Γ}
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) : exp_le_of_measurable_lem W l y E = absDef_484 E (y E' ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W fun ω => E ω + E' ω) := by
  have hex : ∃ E', MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E') := ⟨E', h⟩
  rw [exp_le_of_measurable_lem, dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨-, h_exp_le_hyp_114, hI⟩ := convex_measure_iff_lem_102.1 h
  obtain ⟨-, h_step_hyp_40588, hI₀⟩ := convex_measure_iff_lem_102.1 hex.choose_spec
  obtain ⟨g, hg, h_le_hyp_1368⟩ := CoreArithmeticNs3634.convex_measure_eq_lem_6604 h_step_hyp_40588 h_exp_le_hyp_114 (Indep.symm hI₀) (Indep.symm hI)
  have key := convex_measure_eq_lem_6698 hy l hex.choose_spec g
  obtain ⟨hc, polynomial_rings_eq_lem_148⟩ := closed_abs_mem_lem_4 (X := W.M.F) {g | convex_measure_eq_lem_1760 g E = E}
  have hfix : ConvexMeasureConeNs2 E (absDef_484 E (y hex.choose ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W fun ω => E ω + hex.choose ω)) :=
    (convex_measure_le_of_closed_lem hc polynomial_rings_eq_lem_148 _).1
  rw [hg, h_le_hyp_1368] at key
  rw [← key, hfix g h_le_hyp_1368]

omit [W.IsDense] in
theorem convex_measure_eq_lem_2622 {y : (towerBound → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) : Eqv (exp_le_of_measurable_lem W l y) := by
  intro g E hE
  obtain ⟨E', h_exp_le_hyp_114, hI⟩ := sum_eq_zero_of_submodule_card_lem Γ hE.1
  have h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E') := convex_measure_iff_lem_102.2 ⟨hE, h_exp_le_hyp_114, Indep.symm hI⟩
  have hg : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g E) (convex_measure_eq_lem_1760 g E')) := MatrixLinearNs1134.convex_measure_eq_lem_1760 h g
  rw [convex_measure_eq_lem_2370 hy l h, convex_measure_eq_lem_2370 hy l hg, convex_measure_eq_lem_6698 hy l h g]

private theorem convex_measure_eq_lem_2738 {y : (towerBound → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {C D E'' : towerBound → Γ}
    (hC : MatrixLinearNs1134 C) (hD : MatrixLinearNs1134 D) (hE : MatrixLinearNs1134 E'') (h₁ : Indep E'' (mvpoly_poly_eq_lem_28 D C)) (h₂ : Indep D C) :
    (l • IsMvpolyPolyIdealEqZeroPred12 W D) ⊞₂ exp_le_of_measurable_lem W l y C =
      absDef_484 (mvpoly_poly_eq_lem_28 D C) (y E'' ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 D fun ω => C ω + E'' ω)) := by
  have h_step_hyp_47558 : Indep D (mvpoly_poly_eq_lem_28 C E'') := Indep.mono (Indep.convex_measure_eq_lem_18 h₁ h₂).2
    (fun _ _ h => h) (fun _ _ h => by simp_all [mvpoly_poly_eq_lem_28])
  have hp : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 C E'') := convex_measure_iff_lem_102.2 ⟨hC, hE, Indep.symm
    (Indep.mono h₁ (fun _ _ h => h) (fun _ _ h => by simp_all [mvpoly_poly_eq_lem_28]))⟩
  have hS : IsConvexMeasureEqPred184 (fun ω => C ω + E'' ω) (mvpoly_poly_eq_lem_28 C E'') := fun _ _ h => by simp_all [mvpoly_poly_eq_lem_28]
  have hxD : ConvexMeasureConeNs14 (l • IsMvpolyPolyIdealEqZeroPred12 W D) := fun p hp => by
    rw [convex_measure_eq_lem_1146]; exact mul_nonpos_of_nonneg_of_nonpos l.2 (convex_measure_eq_lem_3042 hD.1 p hp)
  have h_nat_deg_hyp_6 := disjoint_exists_lem_12 (convex_measure_eq_lem_6708 (W := W) hD.1) l
  have h_step_hyp_53186 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 C E'') (y E'') :=
    ConvexMeasureConeNs2.mono (fun g hg => by rw [hy g E'' hE, hg]) (fun _ _ h => by simp_all [mvpoly_poly_eq_lem_28])
  have h_mem_hyp_1680 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 C E'') (l • IsMvpolyPolyIdealEqZeroPred12 W fun ω => C ω + E'' ω) :=
    ConvexMeasureConeNs2.mono (disjoint_exists_lem_12 (convex_measure_eq_lem_6708 (Loc.comp hp.1 fun q : Γ × Γ => q.1 + q.2)) l) hS
  rw [convex_measure_eq_lem_2370 hy l hp, ← (convex_measure_eq_lem_5218 h_step_hyp_47558 (fun _ _ h => by simp_all [mvpoly_poly_eq_lem_28]) hxD
    h_nat_deg_hyp_6 fun g hg => by rw [convex_measure_eq_lem_3814, h_step_hyp_53186 g hg, h_mem_hyp_1680 g hg]), convex_measure_eq_lem_5090 (y E''),
    (convex_measure_eq_lem_3186 h_step_hyp_47558 hxD h_nat_deg_hyp_6 h_mem_hyp_1680 h_step_hyp_53186).2, convex_measure_eq_lem_5090,
    ← CoreArithmeticNs3666.convex_measure_eq_lem_5054, (convex_measure_eq_zero_lem_1022 (Indep.mono h_step_hyp_47558 (fun _ _ h => h) hS)).1]

theorem core_arithmetic_eq_lem_1588 {y : (towerBound → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) :
    Le (exp_le_of_measurable_lem W l y) fun E => l • IsMvpolyPolyIdealEqZeroPred12 W E := by
  intro A D h
  obtain ⟨hA, hD, hAD⟩ := convex_measure_iff_lem_102.1 h
  obtain ⟨E'', hE, hI⟩ := sum_eq_zero_of_submodule_card_lem Γ h.1
  obtain ⟨hB, hBD⟩ : MatrixLinearNs1134 (fun ω => A ω + D ω) ∧ Indep (fun ω => A ω + D ω) D :=
    Indep.wittSubspaceDef_454 hA hAD (fun d => Equiv.addRight d)
  show (exp_le_of_measurable_lem W l y fun ω => A ω + D ω) ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W D = exp_le_of_measurable_lem W l y A ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W D
  rw [convex_measure_eq_lem_5090 _ (l • IsMvpolyPolyIdealEqZeroPred12 W D), convex_measure_eq_lem_5090 (exp_le_of_measurable_lem W l y A), convex_measure_eq_lem_2738 hy l hA hD hE
      (Indep.mono hI (fun _ _ h => h) (fun _ _ h => by simp_all [mvpoly_poly_eq_lem_28])) (Indep.symm hAD),
    convex_measure_eq_lem_2738 hy l hB hD hE (Indep.mono hI (fun _ _ h => h) (fun _ _ h => by simp_all [mvpoly_poly_eq_lem_28]))
      (Indep.symm hBD),
    convex_measure_eq_lem_4194 (convex_measure_prop_lem_582 fun ω ω' hd => by rw [hd, add_left_inj]).1
      (convex_measure_prop_lem_582 fun ω ω' hd => by rw [hd, add_left_inj]).2,
    convex_measure_eq_lem_5488 (convex_measure_prop_lem_582 fun ω ω' hd => by
        rw [hd, add_right_comm (A ω), add_right_comm (A ω'), add_left_inj]).1
      (convex_measure_prop_lem_582 fun ω ω' hd => by
        rw [hd, add_right_comm (A ω), add_right_comm (A ω'), add_left_inj]).2]

end PlacedTensorLiouville.MatrixLinearNs370
