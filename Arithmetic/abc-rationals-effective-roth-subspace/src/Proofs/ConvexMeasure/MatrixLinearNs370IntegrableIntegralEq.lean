module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart24
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure746
import Proofs.ConvexMeasure.MatrixLinearNs370NormalConvexMeasureEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Γ Δ Θ : Type}

theorem ConvexMeasureConeNs14.integrable_integral_eq_of_tendsto_lem {x : W.M.F} (h : ConvexMeasureConeNs14 x) : x.integrable_integral_eq_of_tendsto_lem = 0 := convex_measure_eq_zero_lem_982 h
theorem convex_measure_eq_lem_858 {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.CombinatoricsGraphNs34) : ConvexMeasureConeNs14 (W.F x) := convex_measure_eq_lem_4078 h
theorem convex_measure_eq_lem_3042 {Z : towerBound → Γ} (h : Loc Z) : ConvexMeasureConeNs14 (IsMvpolyPolyIdealEqZeroPred12 W Z) := convex_measure_eq_lem_858 (convex_measure_eq_lem_3392 h)
theorem WittSubspaceNs122.coreArithmeticDef_824 (B : WittSubspaceNs122) : ConvexMeasureConeNs14 (B.top W) ∧ ConvexMeasureConeNs14 (B.mvpoly_poly_eq_lem_14 W) := by
  refine ⟨convex_measure_eq_lem_858 ?_, (convex_measure_eq_lem_858 ⟨B.I, ConvexMeasureNs406.convex_measure_eq_lem_4354 le_top⟩).g B.g⟩
  rw [WittSubspaceNs122.polynomialRingsDef_42, ← ConvexMeasureNs406.convex_measure_eq_lem_6484]
  exact ConvexMeasureNs406.CombinatoricsGraphNs34.move ⟨B.I, ConvexMeasureNs406.convex_measure_eq_lem_6660 le_rfl⟩ B.g.2
set_option linter.unusedVariables false in
theorem convex_measure_prop_lem_88 {x x' : W.M.F} (h : ConvexMeasureConeNs14 x) (h' : ConvexMeasureConeNs14 x') (h'' : ConvexMeasureConeNs14 (x ⊞₂ x'))
    (h0 : ∀ p : W.M.F, ConvexMeasureConeNs18 p → tensorLiouvilleDef_126 x p = 0 ∧ tensorLiouvilleDef_126 x' p = 0) (a b : ℝ≥0) : ConvexMeasureConeNs14 (a • x ⊞₂ b • x') := fun p hp => by
  have := h'' p hp
  rw [convex_measure_eq_lem_500] at this ⊢
  exact (convex_measure_eq_zero_lem_844 ((convex_measure_eq_lem_500 _ _).trans (h0 p hp).1) ((convex_measure_eq_lem_500 _ _).trans (h0 p hp).2) this a b).le

private theorem convex_measure_eq_lem_526 {a a' x : W.M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs a a') (hx : FilteredRingGrading.WittSubspacePointsNs4 a a' x) : ConvexMeasureNs1122 a a' x :=
  (h.polynomial_rings_iff_lem_330 x).1 hx
private theorem convex_measure_eq_lem_2944 {a a' x p : W.M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs a a') (hx : ConvexMeasureNs1122 a a' x) (hp : ConvexMeasureNs1122 a a' p) (c : ℝ≥0) :
    tensorLiouvilleDef_126 (x ⊞₂ c • a) p = tensorLiouvilleDef_126 x p + c * tensorLiouvilleDef_126 a p := by
  rw [convex_measure_eq_lem_500, ConvexMeasureNs1122.convex_measure_le_lem_3684 (convex_measure_eq_zero_lem_706 h c) (hx.abs_eq_lem_10 c) (hp.abs_eq_lem_10 c), convex_measure_eq_lem_5064, convex_measure_eq_lem_500 p, convex_measure_eq_lem_500 p]
theorem MatrixLinearExpansionNs.coreArithmeticDef_824 {Ξ h_step_hyp_16826 x y : W.M.F} (h_step_hyp_60028 : FilteredRingGrading.ConvexMeasureShiftNs Ξ h_step_hyp_16826) (hy : FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 y) (h : MatrixLinearExpansionNs Ξ x y) (hN : ConvexMeasureConeNs14 y)
    (hk : ∀ p : W.M.F, ConvexMeasureConeNs18 p → FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 p ∧ tensorLiouvilleDef_126 Ξ p = 0) (t : ℝ≥0) : ConvexMeasureConeNs14 (x ⊞₂ t • Ξ) := fun p hp => by
  have polynomial_rings_eq_of_mvpoly_poly_lem_1356 := convex_measure_eq_lem_526 h_step_hyp_60028 hy
  have abs_le_lem_984 : FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (y ⊞₂ t • Ξ) := (h_step_hyp_60028.polynomial_rings_iff_lem_330 _).2 (ConvexMeasureNs1122.box h_step_hyp_60028 polynomial_rings_eq_of_mvpoly_poly_lem_1356 ((convex_measure_eq_lem_1828 h_step_hyp_60028).smul t))
  have sum_ne_zero_of_abs_lem : convexMeasureDef_746 Ξ (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) = 0 := by
    have lim := (tendsto_eq_lem_194 Ξ x y).comp (tendsto_atTop_mono (fun s => le_add_self (a := s) (b := t)) tendsto_id)
    rw [h] at lim
    refine tendsto_nhds_unique (tendsto_eq_lem_194 Ξ _ _) ?_
    simpa only [convex_measure_eq_zero_lem_602, Function.comp_def] using lim
  have := convex_measure_le_lem_2950 (x := x ⊞₂ t • Ξ) h_step_hyp_60028 abs_le_lem_984 (hk p hp).1
  rw [sum_ne_zero_of_abs_lem, zero_mul, add_zero, convex_measure_eq_lem_2944 h_step_hyp_60028 polynomial_rings_eq_of_mvpoly_poly_lem_1356 (convex_measure_eq_lem_526 h_step_hyp_60028 (hk p hp).1), (hk p hp).2, mul_zero,
    add_zero] at this
  exact this.trans (hN p hp)

variable [W.IsDense]
theorem propIndicator {I : Finset CombinatoricsGraphNs16} {U : W.M.Sub Unit} (hU : U ∈ convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 W.F I) {ι : Type} [Fintype ι]
    {S : W.M.Sub ι} (hS : ConvexMeasureNs1804 W I S) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := W.M) (S ⊓ CoreArithmeticNs170.Sub.pow ι U) = ConvexMeasureNs826.matrixLinearDef_900 S * ConvexMeasureNs826.matrixLinearDef_900 U := convex_measure_prop_lem_1552 hU hS
theorem disjoint_eq_zero_lem_6 {B : WittSubspaceNs122} {x y : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : B.ArtinGaloisNs2186 x) (hy : B.MatrixLinearNs2764 W y) : tensorLiouvilleDef_126 x y = 0 := by
  rw [← convex_measure_eq_lem_3466 B.g⁻¹, convex_measure_eq_zero_lem_664 (hN.g _) hx hy]
theorem convex_measure_eq_zero_of_disjoint_lem_2 {I I' : Finset CombinatoricsGraphNs16} (hd : Disjoint I I') {x y : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs26 I x)
    (hy : ConvexMeasureConeNs26 I' y) : tensorLiouvilleDef_126 x y = 0 := convex_measure_eq_zero_lem_664 hN hx (hy.IsTensorLiouvilleLtPred hd)
theorem convex_measure_eq_zero_lem_192 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') {x y : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs2 Z x)
    (hy : ConvexMeasureConeNs2 Z' y) : tensorLiouvilleDef_126 x y = 0 :=
  let ⟨_, hB, hB'⟩ := h.core_arithmetic_ne_zero_lem_424
  disjoint_eq_zero_lem_6 hN (hx.on hB) (hy.IsTensorLiouvilleLtPred hB')
omit [W.IsDense] in
private theorem ConvexMeasureConeNs18.convex_measure_prop_lem_1182 {p : W.M.F} (hp : ConvexMeasureConeNs18 p) : ConvexMeasureConeNs26 ∅ p := fun g _ _ _ => hp g
private theorem ConvexMeasureConeNs18.IsTensorLiouvilleLtPred {p : W.M.F} (hp : ConvexMeasureConeNs18 p) (B : WittSubspaceNs122) : B.MatrixLinearNs2764 W p := by
  rw [WittSubspaceNs122.MatrixLinearNs2764, hp]
  exact hp.convex_measure_prop_lem_1182.IsTensorLiouvilleLtPred (Finset.disjoint_empty_right _)
theorem ConvexMeasureConeNs14.convex_measure_eq_zero_lem_634 {x p : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : IsConvexMeasureExistsPred128 x) (hp : ConvexMeasureConeNs18 p) : tensorLiouvilleDef_126 x p = 0 :=
  let ⟨I, hI⟩ := hx
  convex_measure_eq_zero_of_disjoint_lem_2 (Finset.disjoint_empty_right I) hN hI hp.convex_measure_prop_lem_1182
omit [W.IsDense] in
private theorem convex_measure_eq_lem_3406 (x : W.M.F) : ConvexMeasureConeNs22 (Set.range fun c : ℝ≥0 => c • x) where
  zero := ⟨0, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22 x⟩
  smul := by rintro c _ ⟨a, rfl⟩; exact ⟨c * a, mul_smul c a x⟩
  box := by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, (convex_measure_mem_lem_142 a b x).symm⟩
private theorem convex_measure_eq_lem_2958 {B : WittSubspaceNs122} {x y y' : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : B.ArtinGaloisNs2186 x) (hy : B.MatrixLinearNs2764 W y) (hy' : B.MatrixLinearNs2764 W y')
    (a b : ℝ≥0) : dist (a • x ⊞₂ y) (b • x ⊞₂ y') ^ 2 = dist (a • x) (b • x) ^ 2 + dist y y' ^ 2 ∧
    tensorLiouvilleDef_126 (a • x ⊞₂ y) (b • x ⊞₂ y') = tensorLiouvilleDef_126 (a • x) (b • x) + tensorLiouvilleDef_126 y y' ∧
    (a • x ⊞₂ y) ⊞₂ (b • x ⊞₂ y') = (a • x ⊞₂ b • x) ⊞₂ (y ⊞₂ y') :=
  convex_measure_eq_lem_2002 (convex_measure_eq_lem_3406 x) B.closed_abs_eq_lem_18.1
    (by rintro _ ⟨c, rfl⟩ z hz; rw [convex_measure_eq_lem_1146, disjoint_eq_zero_lem_6 hN hx hz, mul_zero]) ⟨a, rfl⟩ ⟨b, rfl⟩ hy hy'
private theorem convex_measure_eq_lem_5578 {B : WittSubspaceNs122} {x y u : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : B.ArtinGaloisNs2186 x) (hy : B.MatrixLinearNs2764 W y) (hu : B.MatrixLinearNs2764 W u) :
    tensorLiouvilleDef_126 (x ⊞₂ y) u = tensorLiouvilleDef_126 y u := by simpa using (convex_measure_eq_lem_2958 hN hx hy hu 1 0).2.1
theorem convex_measure_eq_lem_6892 {B : WittSubspaceNs122} {x y y' : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : B.ArtinGaloisNs2186 x) (hy : B.MatrixLinearNs2764 W y) (hy' : B.MatrixLinearNs2764 W y') :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' ∧ x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' :=
  ⟨(sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by simpa using (convex_measure_eq_lem_2958 hN hx hy hy' 1 1).1),
    by simpa using (convex_measure_eq_lem_2958 hN hx hy hy' 1 0).2.2.symm⟩
theorem convex_measure_eq_lem_3186 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') {x y y' : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs2 Z x)
    (hy : ConvexMeasureConeNs2 Z' y) (hy' : ConvexMeasureConeNs2 Z' y') :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' ∧ x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' :=
  let ⟨_, hB, hB'⟩ := h.core_arithmetic_ne_zero_lem_424
  convex_measure_eq_lem_6892 hN (hx.on hB) (hy.IsTensorLiouvilleLtPred hB') (hy'.IsTensorLiouvilleLtPred hB')
theorem convex_measure_prop_lem_594 {B : WittSubspaceNs122} {x y : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : B.ArtinGaloisNs2186 x) (hy : B.MatrixLinearNs2764 W y) (hN' : ConvexMeasureConeNs14 y) :
    ConvexMeasureConeNs14 (x ⊞₂ y) := fun p hp => (convex_measure_eq_lem_5578 hN hx hy (hp.IsTensorLiouvilleLtPred B)).trans_le (hN' p hp)
theorem convex_measure_eq_lem_350 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') {x y : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs2 Z x)
    (hy : ConvexMeasureConeNs2 Z' y) : absDef_564 (x ⊞₂ y) = absDef_564 y ∧ (ConvexMeasureConeNs14 y → ConvexMeasureConeNs14 (x ⊞₂ y)) :=
  let ⟨B, hB, hB'⟩ := h.core_arithmetic_ne_zero_lem_424
  ⟨convex_measure_eq_of_closed_lem_2 closed_abs_eq_lem.1 closed_abs_eq_lem.2 fun _ hp => convex_measure_eq_lem_5578 hN (hx.on hB) (hy.IsTensorLiouvilleLtPred hB') (ConvexMeasureConeNs18.IsTensorLiouvilleLtPred hp B),
    convex_measure_prop_lem_594 hN (hx.on hB) (hy.IsTensorLiouvilleLtPred hB')⟩
theorem convex_measure_eq_lem_2246 {B : WittSubspaceNs122} {𝒦 : Set W.M.F} (h_step_hyp_13302 : ConvexMeasureConeNs22 𝒦) (hN : ∀ x ∈ 𝒦, ConvexMeasureConeNs14 x ∧ B.ArtinGaloisNs2186 x) {x x' y y' : W.M.F}
    (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : B.MatrixLinearNs2764 W y) (hy' : B.MatrixLinearNs2764 W y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    tensorLiouvilleDef_126 (x ⊞₂ y) (x' ⊞₂ y') = tensorLiouvilleDef_126 x x' + tensorLiouvilleDef_126 y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  convex_measure_eq_lem_2002 h_step_hyp_13302 B.closed_abs_eq_lem_18.1 (fun x hx _ hy => disjoint_eq_zero_lem_6 (hN x hx).1 (hN x hx).2 hy) hx hx' hy hy'
theorem convex_measure_eq_lem_7626 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') {x x' y y' : W.M.F} (hN : ConvexMeasureConeNs14 x) (hN' : ConvexMeasureConeNs14 x')
    (h_ne_zero_hyp_1820 : ConvexMeasureConeNs14 (x ⊞₂ x')) (hx : ConvexMeasureConeNs2 Z x) (hx' : ConvexMeasureConeNs2 Z x') (hy : ConvexMeasureConeNs2 Z' y) (hy' : ConvexMeasureConeNs2 Z' y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    tensorLiouvilleDef_126 (x ⊞₂ y) (x' ⊞₂ y') = tensorLiouvilleDef_126 x x' + tensorLiouvilleDef_126 y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  obtain ⟨B, hB, hB'⟩ := h.core_arithmetic_ne_zero_lem_424
  have flat := abs_exists_lem_396 x x'
  refine convex_measure_eq_lem_2246 (B := B) ⟨flat.zero, flat.smul, flat.box⟩ ?_ ⟨1, 0, by simp⟩ ⟨0, 1, by simp⟩ (hy.IsTensorLiouvilleLtPred hB')
    (hy'.IsTensorLiouvilleLtPred hB')
  rintro _ ⟨a, b, rfl⟩
  exact ⟨convex_measure_prop_lem_88 hN hN' h_ne_zero_hyp_1820 (fun p hp => ⟨hN.convex_measure_eq_zero_lem_634 (hx.convex_measure_eq_lem_4508 h.1) hp, hN'.convex_measure_eq_zero_lem_634 (hx'.convex_measure_eq_lem_4508 h.1) hp⟩) a b,
    (closed_abs_eq_lem_8 B).1.box _ ((closed_abs_eq_lem_8 B).1.smul a _ (hx.on hB)) _ ((closed_abs_eq_lem_8 B).1.smul b _ (hx'.on hB))⟩

omit [W.IsDense] in
private theorem disjoint_exists_lem_50 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, towerBound → Γ α} (h : CombinatoricsGraphNs454 Z) :
    ∃ B : σ → WittSubspaceNs122, ∀ α, (∀ x : W.M.F, ConvexMeasureConeNs2 (Z α) x → (B α).ArtinGaloisNs2186 x) ∧
      ∀ β ≠ α, ∀ x : W.M.F, ConvexMeasureConeNs2 (Z β) x → ∃ J, Disjoint (B α).I J ∧ ConvexMeasureConeNs26 J ((B α).g⁻¹ • x) := by
  obtain ⟨g, I, hI, dep⟩ := h.disjoint_exists_lem_48
  have on : ∀ α (x : W.M.F), ConvexMeasureConeNs2 (Z α) x → ConvexMeasureConeNs26 (I α) (g⁻¹⁻¹ • x) := fun α x hx => by
    rw [inv_inv]; exact (hx.smul g).convex_measure_prop_lem_1182 (dep α)
  exact ⟨fun α => ⟨g⁻¹, I α⟩, fun α => ⟨on α, fun β hβ x hx => ⟨I β, hI hβ.symm, on β x hx⟩⟩⟩

private def convexMeasureDef_442 {σ : Type} (l : List σ) (u : σ → W.M.F) : W.M.F := (l.map u).foldr (· ⊞₂ ·) 0

omit [W.IsDense] in
private theorem convex_measure_eq_lem_2658 {σ : Type} (l : List σ) (u : σ → W.M.F) (c : ℝ≥0) :
    c • convexMeasureDef_442 l u = convexMeasureDef_442 l fun α => c • u α := by
  induction l with
  | nil => exact CoreArithmeticNs3666.convex_measure_eq_zero_lem_2 c
  | cons a l ih => exact (convex_measure_eq_lem_5054 c (u a) (convexMeasureDef_442 l u)).trans (congrArg _ ih)

omit [W.IsDense] in
private theorem convex_measure_mem_lem_148 {σ : Type} {𝒦 : Set W.M.F} (h : ConvexMeasureConeNs22 𝒦) {l : List σ} {u : σ → W.M.F}
    (hu : ∀ α ∈ l, u α ∈ 𝒦) : convexMeasureDef_442 l u ∈ 𝒦 := by
  induction l with
  | nil => exact h.zero
  | cons a l ih => exact h.box _ (hu a List.mem_cons_self) _ (ih fun α hα => hu α (List.mem_cons_of_mem a hα))

omit [W.IsDense] in
private theorem convex_measure_eq_zero_lem_198 {σ : Type} {l : List σ} (hl : l.Nodup) {u : σ → W.M.F} {a : σ}
    (hu : ∀ β ≠ a, u β = 0) : (a ∈ l → convexMeasureDef_442 l u = u a) ∧ (a ∉ l → convexMeasureDef_442 l u = 0) := by
  induction l with
  | nil => exact ⟨by simp, fun _ => rfl⟩
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
    have e : convexMeasureDef_442 (b :: l) u = u b ⊞₂ convexMeasureDef_442 l u := rfl
    rcases eq_or_ne b a with rfl | coeff_ne_zero_of_val_lem
    · exact ⟨fun _ => by rw [e, (ih hl).2 hb, convex_measure_eq_lem_2852], by simp⟩
    · simpa [e, hu b coeff_ne_zero_of_val_lem, coeff_ne_zero_of_val_lem.symm] using ih hl

private theorem convex_measure_eq_lem_1914 {σ : Type} {B : σ → WittSubspaceNs122} {𝒦 : σ → Set W.M.F} (h_step_hyp_13302 : ∀ α, ConvexMeasureConeNs22 (𝒦 α))
    (hN : ∀ α, ∀ x ∈ 𝒦 α, ConvexMeasureConeNs14 x ∧ (B α).ArtinGaloisNs2186 x) (off : ∀ α β, β ≠ α → ∀ x ∈ 𝒦 β, (B α).MatrixLinearNs2764 W x)
    {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) {l : List σ} (hl : l.Nodup) :
    ConvexMeasureConeNs14 (convexMeasureDef_442 l x) ∧ dist (convexMeasureDef_442 l x) (convexMeasureDef_442 l x') ^ 2 = (l.map fun α => dist (x α) (x' α) ^ 2).sum ∧
      tensorLiouvilleDef_126 (convexMeasureDef_442 l x) (convexMeasureDef_442 l x') = (l.map fun α => tensorLiouvilleDef_126 (x α) (x' α)).sum ∧
      convexMeasureDef_442 l x ⊞₂ convexMeasureDef_442 l x' = convexMeasureDef_442 l fun α => x α ⊞₂ x' α := by
  induction l with
  | nil => exact ⟨fun p _ => (convex_measure_eq_zero_lem_578 p).le, by simp [convexMeasureDef_442], convex_measure_eq_zero_lem_578 _, convex_measure_eq_lem_2852 _⟩
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨i₁, i₂, i₃, i₄⟩ := ih hl
    have IsCombinatoricsGraphLtPred14 : ∀ u : σ → W.M.F, (∀ α, u α ∈ 𝒦 α) → (B a).MatrixLinearNs2764 W (convexMeasureDef_442 l u) := fun u hu =>
      convex_measure_mem_lem_148 (B a).closed_abs_eq_lem_18.1 fun β hβ => off a β (fun e => ha (e ▸ hβ)) _ (hu β)
    obtain ⟨p₁, p₂, p₃⟩ := convex_measure_eq_lem_2246 (h_step_hyp_13302 a) (hN a) (hx a) (hx' a) (IsCombinatoricsGraphLtPred14 x hx) (IsCombinatoricsGraphLtPred14 x' hx')
    rw [i₂] at p₁
    rw [i₃] at p₂
    rw [i₄] at p₃
    exact ⟨convex_measure_prop_lem_594 (hN a _ (hx a)).1 (hN a _ (hx a)).2 (IsCombinatoricsGraphLtPred14 x hx) i₁, p₁, p₂, p₃⟩

private theorem sum_eq_lem_24 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, towerBound → Γ α} (h : CombinatoricsGraphNs454 Z)
    {𝒦 : σ → Set W.M.F} (h_step_hyp_13302 : ∀ α, ConvexMeasureConeNs22 (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, ConvexMeasureConeNs14 x ∧ ConvexMeasureConeNs2 (Z α) x)
    {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) :
    ConvexMeasureConeNs14 (core_arithmetic_prop_lem_1546 Finset.univ x) ∧ dist (core_arithmetic_prop_lem_1546 Finset.univ x) (core_arithmetic_prop_lem_1546 Finset.univ x') ^ 2 = ∑ α, dist (x α) (x' α) ^ 2 ∧
      tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ x) (core_arithmetic_prop_lem_1546 Finset.univ x') = ∑ α, tensorLiouvilleDef_126 (x α) (x' α) ∧
      core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ x' = core_arithmetic_prop_lem_1546 Finset.univ fun α => x α ⊞₂ x' α := by
  obtain ⟨B, hB⟩ := disjoint_exists_lem_50 (W := W) h
  simp only [← Finset.sum_map_toList]
  exact convex_measure_eq_lem_1914 h_step_hyp_13302 (fun α y hy => ⟨(hN α y hy).1, (hB α).1 y (hN α y hy).2⟩)
    (fun α β hβ y hy => let ⟨_, hd, matrix_eq_zero_lem_168⟩ := (hB α).2 β hβ y (hN β y hy).2; matrix_eq_zero_lem_168.IsTensorLiouvilleLtPred hd) hx hx'
    (Finset.nodup_toList _)

private theorem abs_exists_lem_254 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, towerBound → Γ α} (h : CombinatoricsGraphNs454 Z)
    {𝒦 : σ → Set W.M.F} (h_step_hyp_13302 : ∀ α, ConvexMeasureConeNs22 (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, ConvexMeasureConeNs14 x ∧ ConvexMeasureConeNs2 (Z α) x) :
    ConvexMeasureConeNs22 {y | ∃ x : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = core_arithmetic_prop_lem_1546 Finset.univ x} := by
  have smul : ∀ (c : ℝ≥0) (x : σ → W.M.F), c • core_arithmetic_prop_lem_1546 Finset.univ x = core_arithmetic_prop_lem_1546 Finset.univ fun α => c • x α :=
    fun c x => convex_measure_eq_lem_2658 _ x c
  refine ⟨⟨fun _ => 0, fun α => (h_step_hyp_13302 α).zero, by simpa using smul 0 fun _ => 0⟩, ?_, ?_⟩
  · rintro c _ ⟨x, hx, rfl⟩
    exact ⟨_, fun α => (h_step_hyp_13302 α).smul c _ (hx α), smul c x⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact ⟨_, fun α => (h_step_hyp_13302 α).box _ (hx α) _ (hx' α), (sum_eq_lem_24 h h_step_hyp_13302 hN hx hx').2.2.2⟩

theorem sum_eq_lem_2354 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, towerBound → Γ α} {Z' : towerBound → Δ} (h : CombinatoricsGraphNs454 Z)
    (h' : Indep (fun ω α => Z α ω) Z') {𝒦 : σ → Set W.M.F} (h_step_hyp_13302 : ∀ α, ConvexMeasureConeNs22 (𝒦 α))
    (hN : ∀ α, ∀ x ∈ 𝒦 α, ConvexMeasureConeNs14 x ∧ ConvexMeasureConeNs2 (Z α) x) {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α)
    {y y' : W.M.F} (hy : ConvexMeasureConeNs2 Z' y) (hy' : ConvexMeasureConeNs2 Z' y') :
    ConvexMeasureConeNs14 (core_arithmetic_prop_lem_1546 Finset.univ x) ∧
    dist (core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ y) (core_arithmetic_prop_lem_1546 Finset.univ x' ⊞₂ y') ^ 2 = ∑ α, dist (x α) (x' α) ^ 2 + dist y y' ^ 2 ∧
    tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ y) (core_arithmetic_prop_lem_1546 Finset.univ x' ⊞₂ y') = ∑ α, tensorLiouvilleDef_126 (x α) (x' α) + tensorLiouvilleDef_126 y y' ∧
    core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ x' = core_arithmetic_prop_lem_1546 Finset.univ fun α => x α ⊞₂ x' α := by
  obtain ⟨B, hB, hB'⟩ := h'.core_arithmetic_ne_zero_lem_424
  obtain ⟨i₁, i₂, i₃, i₄⟩ := sum_eq_lem_24 h h_step_hyp_13302 hN hx hx'
  have on : ∀ z ∈ {y | ∃ x : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = core_arithmetic_prop_lem_1546 Finset.univ x}, ConvexMeasureConeNs14 z ∧ B.ArtinGaloisNs2186 z := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨(sum_eq_lem_24 h h_step_hyp_13302 hN hu hu).1, (closed_abs_eq_lem_8 B).1.core_arithmetic_prop_lem_1546 fun α _ =>
      ((hN α _ (hu α)).2.mono (Z' := fun ω α => Z α ω) fun _ _ e => congrFun e α).on hB⟩
  obtain ⟨p₁, p₂, -⟩ := convex_measure_eq_lem_2246 (abs_exists_lem_254 h h_step_hyp_13302 hN) on ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩ (hy.IsTensorLiouvilleLtPred hB') (hy'.IsTensorLiouvilleLtPred hB')
  exact ⟨i₁, i₂ ▸ p₁, i₃ ▸ p₂, i₄⟩
theorem convex_measure_mem_lem_294 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, towerBound → Γ α} (h : CombinatoricsGraphNs454 Z) {x : σ → W.M.F}
    (hx : ∀ α, ConvexMeasureConeNs14 (x α) ∧ ConvexMeasureConeNs2 (Z α) (x α)) : ∃ 𝒦 : Set W.M.F, CoreArithmeticNs488 𝒦 ∧ (∀ α, x α ∈ 𝒦) ∧ ∀ y ∈ 𝒦, ConvexMeasureConeNs14 y := by
  classical
  have hN : ∀ α, ∀ y ∈ Set.range fun c : ℝ≥0 => c • x α, ConvexMeasureConeNs14 y ∧ ConvexMeasureConeNs2 (Z α) y := by
    rintro α _ ⟨c, rfl⟩
    exact ⟨(hx α).1.smul c, (closed_abs_eq_lem_2 (Z α)).1.smul c _ (hx α).2⟩
  have convex_measure_eq_lem_4730 := fun α => convex_measure_eq_lem_3406 (x α)
  have cone := abs_exists_lem_254 h convex_measure_eq_lem_4730 hN
  refine ⟨_, ⟨cone.zero, cone.smul, cone.box, ?_⟩, fun α => ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [(sum_eq_lem_24 h convex_measure_eq_lem_4730 hN hu core_arithmetic_eq_lem_15176).2.2.2, (sum_eq_lem_24 h convex_measure_eq_lem_4730 hN hw fun α => (convex_measure_eq_lem_4730 α).box _ (hu α) _ (core_arithmetic_eq_lem_15176 α)).2.2.1,
      (sum_eq_lem_24 h convex_measure_eq_lem_4730 hN hw hu).2.2.1, (sum_eq_lem_24 h convex_measure_eq_lem_4730 hN hw core_arithmetic_eq_lem_15176).2.2.1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    obtain ⟨a, ha⟩ := hu α
    obtain ⟨b, hb⟩ := core_arithmetic_eq_lem_15176 α
    rw [← ha, ← hb, convex_measure_mem_lem_142, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, NNReal.coe_add, add_mul]
  · refine ⟨fun β => if β = α then x β else 0, fun β => ?_, ?_⟩
    · beta_reduce
      split_ifs
      exacts [⟨1, one_smul _ _⟩, (convex_measure_eq_lem_4730 β).zero]
    · exact (((convex_measure_eq_zero_lem_198 (Finset.nodup_toList _) fun β hβ => ite_eq_right hβ).1 (by simp)).trans
        (ite_eq_left rfl)).symm
  · rintro _ ⟨u, hu, rfl⟩
    exact (sum_eq_lem_24 h convex_measure_eq_lem_4730 hN hu hu).1
theorem convex_measure_eq_zero_lem_976 {B : WittSubspaceNs122} {a a' y : W.M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs a a') (ha : ConvexMeasureConeNs14 a ∧ B.ArtinGaloisNs2186 a) (ha' : ConvexMeasureConeNs14 a' ∧ B.ArtinGaloisNs2186 a')
    (hy : B.MatrixLinearNs2764 W y) : FilteredRingGrading.WittSubspacePointsNs4 a a' y ∧ tensorLiouvilleDef_126 a y = 0 ∧ tensorLiouvilleDef_126 a' y = 0 := by
  have e := disjoint_eq_zero_lem_6 ha.1 ha.2 hy
  have e' := disjoint_eq_zero_lem_6 ha'.1 ha'.2 hy
  exact ⟨(h.polynomial_rings_iff_lem_330 y).2 (by rw [convex_measure_eq_lem_500 y, convex_measure_eq_lem_500 y, e, e', add_zero]), e, e'⟩
theorem convex_measure_eq_zero_lem_154 {a a' p : W.M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs a a') (ha : ConvexMeasureConeNs14 a ∧ IsConvexMeasureExistsPred128 a) (ha' : ConvexMeasureConeNs14 a' ∧ IsConvexMeasureExistsPred128 a')
    (hp : ConvexMeasureConeNs18 p) : FilteredRingGrading.WittSubspacePointsNs4 a a' p ∧ tensorLiouvilleDef_126 a p = 0 ∧ tensorLiouvilleDef_126 a' p = 0 := by
  have e := ha.1.convex_measure_eq_zero_lem_634 ha.2 hp
  have e' := ha'.1.convex_measure_eq_zero_lem_634 ha'.2 hp
  exact ⟨(h.polynomial_rings_iff_lem_330 p).2 (by rw [convex_measure_eq_lem_500 p, convex_measure_eq_lem_500 p, e, e', add_zero]), e, e'⟩
theorem convex_measure_prop_lem_938 {a a' x : W.M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs a a') (ha : ConvexMeasureConeNs14 a ∧ IsConvexMeasureExistsPred128 a) (ha' : ConvexMeasureConeNs14 a' ∧ IsConvexMeasureExistsPred128 a')
    (hx : ConvexMeasureConeNs14 x) (hk : FilteredRingGrading.WittSubspacePointsNs4 a a' x) (c : ℝ≥0) : ConvexMeasureConeNs14 (x ⊞₂ c • a) ∧ ConvexMeasureConeNs14 (x ⊞₂ c • a') := by
  have h' : FilteredRingGrading.ConvexMeasureShiftNs a' a := (convex_measure_eq_lem_5090 a' a).trans h
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩ <;> obtain ⟨k, e, e'⟩ := convex_measure_eq_zero_lem_154 h ha ha' hp
  · rw [convex_measure_eq_lem_2944 h (convex_measure_eq_lem_526 h hk) (convex_measure_eq_lem_526 h k), e, mul_zero, add_zero]
    exact hx p hp
  · rw [convex_measure_eq_lem_2944 h' (convex_measure_eq_lem_526 h hk).symm (convex_measure_eq_lem_526 h k).symm, e', mul_zero, add_zero]
    exact hx p hp
theorem val_mem_lem {B : WittSubspaceNs122} {x wittSubspaceDef_1026 : W.M.F} (hx : ConvexMeasureConeNs14 x ∧ B.ArtinGaloisNs2186 x) (hxc : ConvexMeasureConeNs14 wittSubspaceDef_1026 ∧ B.ArtinGaloisNs2186 wittSubspaceDef_1026) (h : x ⊞₂ wittSubspaceDef_1026 = B.top W) :
    FilteredRingGrading.ConvexMeasureShiftNs x (wittSubspaceDef_1026 ⊞₂ B.mvpoly_poly_eq_lem_14 W) ∧ ConvexMeasureConeNs14 (wittSubspaceDef_1026 ⊞₂ B.mvpoly_poly_eq_lem_14 W) ∧ B.ArtinGaloisNs2186 (wittSubspaceDef_1026 ⊞₂ B.mvpoly_poly_eq_lem_14 W) ∧
    ∀ u, B.ArtinGaloisNs2186 u → (FilteredRingGrading.WittSubspacePointsNs4 x (wittSubspaceDef_1026 ⊞₂ B.mvpoly_poly_eq_lem_14 W) u ↔ tensorLiouvilleDef_126 u (B.top W) ≤ tensorLiouvilleDef_126 u x + tensorLiouvilleDef_126 u wittSubspaceDef_1026) := by
  have matrix_linear_eq_lem_3368 : B.mvpoly_poly_eq_lem_14 W ⊞₂ B.top W = 0 := (convex_measure_eq_lem_5090 _ _).trans B.matrix_linear_eq_lem_3368
  have par : ∀ u : W.M.F, B.ArtinGaloisNs2186 u → ConvexMeasureNs1122 (B.mvpoly_poly_eq_lem_14 W) (B.top W) u := fun u hu =>
    (convex_measure_eq_lem_526 B.matrix_linear_eq_lem_3368 (WittSubspaceNs122.convex_measure_eq_lem_4804 hu)).symm
  have matrix_linear_eq_zero_lem_88 : FilteredRingGrading.ConvexMeasureShiftNs x (wittSubspaceDef_1026 ⊞₂ B.mvpoly_poly_eq_lem_14 W) := by
    rw [FilteredRingGrading.ConvexMeasureShiftNs, ← ConvexMeasureNs1122.convex_measure_eq_lem_18 matrix_linear_eq_lem_3368 (par x hx.2) (par wittSubspaceDef_1026 hxc.2), h]
    exact B.matrix_linear_eq_lem_3368
  refine ⟨matrix_linear_eq_zero_lem_88, ?_, (closed_abs_eq_lem_8 B).1.box _ hxc.2 _ B.matrix_linear_eq_lem_3086.2, fun u hu => ?_⟩
  · simpa using (convex_measure_prop_lem_938 B.matrix_linear_eq_lem_3368 ⟨B.coreArithmeticDef_824.1, B.matrix_linear_eq_lem_3086.1.convex_measure_eq_lem_4508⟩ ⟨B.coreArithmeticDef_824.2, B.matrix_linear_eq_lem_3086.2.convex_measure_eq_lem_4508⟩ hxc.1
      (WittSubspaceNs122.convex_measure_eq_lem_4804 hxc.2) 1).2
  · have h₁ := convex_measure_le_lem_3684 u x wittSubspaceDef_1026
    have h₂ : tensorLiouvilleDef_126 u (B.mvpoly_poly_eq_lem_14 W) + tensorLiouvilleDef_126 u (B.top W) = 0 := par u hu
    rw [h] at h₁
    rw [matrix_linear_eq_zero_lem_88.polynomial_rings_iff_lem_330, ConvexMeasureNs1122.convex_measure_le_lem_3684 matrix_linear_eq_lem_3368 (par wittSubspaceDef_1026 hxc.2) (par u hu)]
    constructor <;> intro <;> linarith

theorem convex_measure_mem_lem_406 (h : ConvexMeasureNs808 ConvexMeasureNs406.CombinatoricsGraphNs34 W.F) {x : W.M.F} (hx : x.integrable_integral_eq_of_tendsto_lem = 0) : ConvexMeasureConeNs14 x := fun p hp => by
  have dense : ∀ S : W.M.Sub Unit, S ∈ W.M.ConvexMeasureGenNs W.IsAbsExistsPred4 Unit := fun S =>
    ConvexMeasureNs210.IsDense.dense (W := W) Unit ▸ Set.mem_univ S
  have e : p = p.matrix_linear_eq_lem_3254.convex_measure_eq_lem_126 p.integrable_integral_eq_of_tendsto_lem := by rw [FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.convex_measure_eq_lem_364, neg_add_cancel, FilteredRingGrading.convex_measure_eq_lem_2798]
  rw [e, W.prime_eq_zero_lem_10 h dense p hp, FilteredRingGrading.convex_measure_eq_lem_5708, hx, convex_measure_eq_zero_lem_128, mul_zero, add_zero]

end PlacedTensorLiouville.MatrixLinearNs370
