module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart61
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart41
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart70
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart74
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart56

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree.CoreArithmeticNs2030
open PlacedTensorLiouville MeasureTheory

theorem convex_measure_eq_lem_970 {α ι : Type*} [Lattice α] {f g : ι → α} {A B : α} (hA : IsLUB (Set.range f) A)
    (hB : IsLUB (Set.range g) B) : IsLUB (Set.range fun i => f i ⊔ g i) (A ⊔ B) := by
  constructor
  · rintro _ ⟨i, rfl⟩
    exact sup_le_sup (hA.1 ⟨i, rfl⟩) (hB.1 ⟨i, rfl⟩)
  · intro U hU
    have hf : U ∈ upperBounds (Set.range f) := by
      rintro _ ⟨i, rfl⟩
      exact le_sup_left.trans (hU ⟨i, rfl⟩)
    have hg : U ∈ upperBounds (Set.range g) := by
      rintro _ ⟨i, rfl⟩
      exact le_sup_right.trans (hU ⟨i, rfl⟩)
    exact sup_le (hA.2 hf) (hB.2 hg)

variable {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏)

theorem convex_measure_finite_lem_2 {a b : FilteredRingGrading 𝔏} (ha : (Set.range a.step).Finite) (hb : (Set.range b.step).Finite) :
    (Set.range (a ⊔ b).step).Finite := by
  have hsub : Set.range (a ⊔ b).step ⊆
      (fun p : 𝔏 × 𝔏 => p.1 ⊔ p.2) '' (Set.range a.step ×ˢ Set.range b.step) := by
    rintro _ ⟨c, rfl⟩
    exact ⟨(a.step c, b.step c), ⟨⟨c, rfl⟩, ⟨c, rfl⟩⟩, rfl⟩
  exact ((ha.prod hb).image _).subset hsub

theorem convex_measure_eq_lem_798 {b : FilteredRingGrading 𝔏} (hb : (Set.range b.step).Finite) (r : ℝ) :
    (Set.range (b.convex_measure_eq_lem_126 r).step).Finite := by
  refine hb.subset ?_
  rintro _ ⟨c, rfl⟩
  exact ⟨c - r, rfl⟩

theorem convex_measure_eq_lem_4274 {a b : FilteredRingGrading 𝔏} (ha : (Set.range a.step).Finite) (hb : (Set.range b.step).Finite)
    (hex : ∀ c c', v.IsPolynomialRingsExistsPred102 (a.step c ⊔ b.step c') = v.IsPolynomialRingsExistsPred102 (a.step c) ⊔ v.IsPolynomialRingsExistsPred102 (b.step c')) :
    (v.val_fld_6074 (a ⊔ b)).pt.1 = (v.val_fld_6074 a).pt.1 ⊔ (v.val_fld_6074 b).pt.1 := by
  have key : (fun β : ℝ => v.T.tensorPower (-β) (v.IsPolynomialRingsExistsPred102 ((a ⊔ b).step β))) =
      fun β => v.T.tensorPower (-β) (v.IsPolynomialRingsExistsPred102 (a.step β)) ⊔ v.T.tensorPower (-β) (v.IsPolynomialRingsExistsPred102 (b.step β)) := by
    funext β
    show v.T.tensorPower (-β) (v.IsPolynomialRingsExistsPred102 (a.step β ⊔ b.step β)) = _
    rw [hex, Closed2.convex_measure_eq_lem_2176 (T := v.T) _ (v.pure _).1 (v.pure _).1]
  have h1 := v.prop_fld_572 (a ⊔ b) (convex_measure_finite_lem_2 ha hb)
  rw [key] at h1
  exact h1.unique (convex_measure_eq_lem_970 (v.prop_fld_572 a ha) (v.prop_fld_572 b hb))

theorem convex_measure_eq_lem_1090 (a b : FilteredRingGrading 𝔏) (r : ℝ) : FilteredRingGrading.coeffAbsSumDef a b r = (a ⊔ b.convex_measure_eq_lem_126 r).integrable_integral_eq_of_tendsto_lem - (b.convex_measure_eq_lem_126 r).integrable_integral_eq_of_tendsto_lem := by
  rw [FilteredRingGrading.integral_le_lem_112, FilteredRingGrading.integral_le_lem_112,
    ← integral_sub (FilteredRingGrading.integrable_integral_lt_lem _) (FilteredRingGrading.integrable_integral_lt_lem _)]
  unfold FilteredRingGrading.coeffAbsSumDef
  congr 1
  funext c
  have e1 : (a ⊔ b.convex_measure_eq_lem_126 r).step c = a.step c ⊔ b.step (c - r) := rfl
  have e2 : (b.convex_measure_eq_lem_126 r).step c = b.step (c - r) := rfl
  rw [ConvexMeasureNs2062.convex_measure_eq_zero_lem_872, e1, e2]
  ring

theorem convex_measure_eq_lem_938 {a b : FilteredRingGrading 𝔏} (ha : (Set.range a.step).Finite) (hb : (Set.range b.step).Finite)
    (hex : ∀ c c', v.IsPolynomialRingsExistsPred102 (a.step c ⊔ b.step c') = v.IsPolynomialRingsExistsPred102 (a.step c) ⊔ v.IsPolynomialRingsExistsPred102 (b.step c')) (r : ℝ) :
    Chain2.coeffAbsSumDef (v.val_fld_6074 a) (v.val_fld_6074 b) r = (a ⊔ b.convex_measure_eq_lem_126 r).integrable_integral_eq_of_tendsto_lem - (b.convex_measure_eq_lem_126 r).integrable_integral_eq_of_tendsto_lem := by
  have h_coeff_eq_hyp_48 : ConvexMeasureNs1242.shift r (v.val_fld_6074 b).pt = (v.val_fld_6074 (b.convex_measure_eq_lem_126 r)).pt := by
    apply Subtype.ext
    rw [v.convex_measure_eq_lem_3794]
    show ((v.T.toConvexMeasureNs1682.shift r Unit) (v.val_fld_6074 b).pt).1 = _
    rw [v.T.prop_fld_156 (-r) (v.val_fld_6074 b).pt, neg_neg]
  have hex' : ∀ c c', v.IsPolynomialRingsExistsPred102 (a.step c ⊔ (b.convex_measure_eq_lem_126 r).step c') =
      v.IsPolynomialRingsExistsPred102 (a.step c) ⊔ v.IsPolynomialRingsExistsPred102 ((b.convex_measure_eq_lem_126 r).step c') := fun c c' => hex c (c' - r)
  have hj : (v.val_fld_6074 a).pt ⊔ (v.val_fld_6074 (b.convex_measure_eq_lem_126 r)).pt = (v.val_fld_6074 (a ⊔ b.convex_measure_eq_lem_126 r)).pt := by
    apply Subtype.ext
    rw [convex_measure_eq_lem_4274 v ha (convex_measure_eq_lem_798 hb r) hex']
    rfl
  unfold Chain2.coeffAbsSumDef
  rw [h_coeff_eq_hyp_48, ConvexMeasureNs2062.convex_measure_eq_zero_lem_872, hj]
  show v.convex_measure_eq_lem_7024 (v.val_fld_6074 (a ⊔ b.convex_measure_eq_lem_126 r)) - v.convex_measure_eq_lem_7024 (v.val_fld_6074 (b.convex_measure_eq_lem_126 r)) = _
  rw [v.convex_measure_eq_lem_324, v.convex_measure_eq_lem_324]

theorem convex_measure_eq_lem_7638 {a b : FilteredRingGrading 𝔏} (ha : (Set.range a.step).Finite) (hb : (Set.range b.step).Finite)
    (hex : ∀ c c', v.IsPolynomialRingsExistsPred102 (a.step c ⊔ b.step c') = v.IsPolynomialRingsExistsPred102 (a.step c) ⊔ v.IsPolynomialRingsExistsPred102 (b.step c')) :
    dist (v.val_fld_6074 a) (v.val_fld_6074 b) = dist a b := by
  have hex' : ∀ c c', v.IsPolynomialRingsExistsPred102 (b.step c ⊔ a.step c') = v.IsPolynomialRingsExistsPred102 (b.step c) ⊔ v.IsPolynomialRingsExistsPred102 (a.step c') := fun c c' => by
    rw [sup_comm, hex, sup_comm]
  rw [Chain2.integral_eq_lem_128, FilteredRingGrading.integral_eq_lem_128]
  simp_rw [convex_measure_eq_lem_938 v ha hb hex, convex_measure_eq_lem_938 v hb ha hex', convex_measure_eq_lem_1090]

end AnalyticZeroFree.CoreArithmeticNs2030
