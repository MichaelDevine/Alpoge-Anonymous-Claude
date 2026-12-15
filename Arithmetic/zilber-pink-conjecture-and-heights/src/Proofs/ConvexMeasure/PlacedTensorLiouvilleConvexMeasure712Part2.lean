module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart57
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart14

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace FilteredRingGrading
variable {L : Type*} [CoreArithmeticExtendNs4 L]

def convexMeasureDef_712 (x : FilteredRingGrading L) (a : WithBot ℝ) : L := WithBot.recBotCoe ⊤ x.step a
@[simp] theorem convex_measure_eq_lem_5252 (x : FilteredRingGrading L) : x.convexMeasureDef_712 ⊥ = ⊤ := rfl
@[simp] theorem convex_measure_eq_lem_5790 (x : FilteredRingGrading L) (a : ℝ) : x.convexMeasureDef_712 a = x.step a := rfl
theorem abs_eq_lem_798 (x : FilteredRingGrading L) : Antitone x.convexMeasureDef_712 := by
  intro a b h
  induction a <;> induction b <;> simp at h ⊢
  exact x.anti h

def convex_measure_eq_lem_4730 (a : WithBot ℝ) : Set ℝ := {t | a ≤ t}
@[simp] theorem convex_measure_eq_lem_6688 : convex_measure_eq_lem_4730 ⊥ = univ := by ext; simp [convex_measure_eq_lem_4730]
@[simp] theorem convex_measure_eq_lem_6424 (a : ℝ) : convex_measure_eq_lem_4730 a = Ici a := by ext; simp [convex_measure_eq_lem_4730]
theorem convex_measure_eq_lem_4976 (a b : WithBot ℝ) : convex_measure_eq_lem_4730 (max a b) = convex_measure_eq_lem_4730 a ∩ convex_measure_eq_lem_4730 b := by ext; simp [convex_measure_eq_lem_4730]
theorem measurable_lt_lem_4 (a : WithBot ℝ) : MeasurableSet (convex_measure_eq_lem_4730 a) := by
  induction a <;> simp

abbrev IsCoreArithmeticExistsPred8 := WithBot ℝ × WithBot ℝ
def convexMeasureDef_116 (p : IsCoreArithmeticExistsPred8) : Set (ℝ × ℝ) := convex_measure_eq_lem_4730 p.1 ×ˢ convex_measure_eq_lem_4730 p.2
def IsMatrixCoeffMatrixEqZeroPred (x y : FilteredRingGrading L) (p : IsCoreArithmeticExistsPred8) : L := x.convexMeasureDef_712 p.1 ⊓ y.convexMeasureDef_712 p.2

theorem measurable_eq_lem_110 (p : IsCoreArithmeticExistsPred8) : MeasurableSet (convexMeasureDef_116 p) :=
  (measurable_lt_lem_4 _).prod (measurable_lt_lem_4 _)
theorem convex_measure_eq_lem_5862 (p q : IsCoreArithmeticExistsPred8) : convexMeasureDef_116 (p ⊔ q) = convexMeasureDef_116 p ∩ convexMeasureDef_116 q := by
  rw [convexMeasureDef_116, convexMeasureDef_116, convexMeasureDef_116, prod_inter_prod, ← convex_measure_eq_lem_4976, ← convex_measure_eq_lem_4976]
  rfl
theorem convex_measure_eq_lem_2428 (x y : FilteredRingGrading L) (p : IsCoreArithmeticExistsPred8) : (complex_analytic_eq_lem_698 x y).real (convexMeasureDef_116 p) = val (IsMatrixCoeffMatrixEqZeroPred x y p) := by
  obtain ⟨a, b⟩ := p
  induction a <;> induction b <;>
    simp [convexMeasureDef_116, IsMatrixCoeffMatrixEqZeroPred, measurable_eq_lem_174, mass_2, measurable_eq_lem_130, convex_measure_eq_lem_1912, tendsto_eq_lem_66, -Ici_prod_Ici]

theorem convex_measure_eq_lem_3728 (x y : FilteredRingGrading L) (s t : Finset IsCoreArithmeticExistsPred8) :
    s.sup (IsMatrixCoeffMatrixEqZeroPred x y) ⊓ t.sup (IsMatrixCoeffMatrixEqZeroPred x y) = (s ×ˢ t).sup fun q => IsMatrixCoeffMatrixEqZeroPred x y (q.1 ⊔ q.2) :=
  convex_measure_eq_lem_4058 x.abs_eq_lem_798 y.abs_eq_lem_798 s t

private theorem convex_measure_eq_lem_4740 (x y : FilteredRingGrading L) {J : Type*} (s : Finset J) (p : J → IsCoreArithmeticExistsPred8) (q : IsCoreArithmeticExistsPred8) :
    s.sup (fun j => IsMatrixCoeffMatrixEqZeroPred x y (p j)) ⊓ IsMatrixCoeffMatrixEqZeroPred x y q = s.sup fun j => IsMatrixCoeffMatrixEqZeroPred x y (p j ⊔ q) := by
  classical
  simpa [Finset.sup_image, Finset.product_singleton, Finset.sup_map, Function.comp_def] using
    convex_measure_eq_lem_3728 x y (s.image p) {q}

private theorem convex_measure_mem_lem_50 (s t : Finset IsCoreArithmeticExistsPred8) :
    (⋃ p ∈ s, convexMeasureDef_116 p) ∩ (⋃ q ∈ t, convexMeasureDef_116 q) = ⋃ r ∈ s ×ˢ t, convexMeasureDef_116 (r.1 ⊔ r.2) := by
  ext z
  simp only [mem_inter_iff, mem_iUnion, Finset.mem_product, convex_measure_eq_lem_5862, exists_prop, Prod.exists]
  aesop

theorem convex_measure_mem_lem_108 (x y : FilteredRingGrading L) {J : Type*} (s : Finset J) (p : J → IsCoreArithmeticExistsPred8) :
    val (s.sup fun j => IsMatrixCoeffMatrixEqZeroPred x y (p j)) = (complex_analytic_eq_lem_698 x y).real (⋃ j ∈ s, convexMeasureDef_116 (p j)) := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp [CoreArithmeticExtendNs4.val_bot]
  | insert k s hk ih =>
    have m := Finset.measurableSet_biUnion s fun j _ => measurable_eq_lem_110 (p j)
    have h₁ := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (IsMatrixCoeffMatrixEqZeroPred x y (p k)) (s.sup fun j => IsMatrixCoeffMatrixEqZeroPred x y (p j))
    have h₂ := measureReal_union_add_inter (μ := complex_analytic_eq_lem_698 x y) (s := convexMeasureDef_116 (p k)) m
      (measure_ne_top _ _) (measure_ne_top _ _)
    have h₃ := ih fun j => p j ⊔ p k
    have e : convexMeasureDef_116 (p k) ∩ ⋃ j ∈ s, convexMeasureDef_116 (p j) = ⋃ j ∈ s, convexMeasureDef_116 (p j ⊔ p k) := by
      simp only [inter_iUnion₂, convex_measure_eq_lem_5862, inter_comm]
    rw [inf_comm, convex_measure_eq_lem_4740] at h₁
    rw [e, ← h₃, convex_measure_eq_lem_2428, ← ih p] at h₂
    rw [Finset.sup_insert, Finset.set_biUnion_insert]
    linarith

def WittSubspaceNs8 (x y : FilteredRingGrading L) (U : L) (A : Set (ℝ × ℝ)) : Prop :=
  ∃ s : Finset IsCoreArithmeticExistsPred8, U = s.sup (IsMatrixCoeffMatrixEqZeroPred x y) ∧ A = ⋃ p ∈ s, convexMeasureDef_116 p

namespace WittSubspaceNs8
variable {x y : FilteredRingGrading L} {U V : L} {A B : Set (ℝ × ℝ)}
theorem IsWittSubspaceLePred2 : WittSubspaceNs8 x y ⊥ ∅ := ⟨∅, by simp, by simp⟩
theorem convex_measure_eq_lem_5710 (p : IsCoreArithmeticExistsPred8) : WittSubspaceNs8 x y (IsMatrixCoeffMatrixEqZeroPred x y p) (convexMeasureDef_116 p) := ⟨{p}, by simp, by simp⟩
theorem top : WittSubspaceNs8 x y ⊤ univ := ⟨{(⊥, ⊥)}, by simp [IsMatrixCoeffMatrixEqZeroPred], by simp [convexMeasureDef_116]⟩
theorem abs_eq_lem_14 (h : WittSubspaceNs8 x y U A) (h' : WittSubspaceNs8 x y V B) : WittSubspaceNs8 x y (U ⊔ V) (A ∪ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  exact ⟨s ∪ t, Finset.sup_union.symm, (Finset.set_biUnion_union s t _).symm⟩
theorem convex_measure_prop_lem_8 (h : WittSubspaceNs8 x y U A) (h' : WittSubspaceNs8 x y V B) : WittSubspaceNs8 x y (U ⊓ V) (A ∩ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  refine ⟨(s ×ˢ t).image fun r => r.1 ⊔ r.2, ?_, ?_⟩
  · rw [convex_measure_eq_lem_3728, Finset.sup_image]; rfl
  · rw [convex_measure_mem_lem_50, Finset.set_biUnion_finset_image]
theorem matrix_linear_eq_lem_226 (h : WittSubspaceNs8 x y U A) : val U = (complex_analytic_eq_lem_698 x y).real A := by
  obtain ⟨s, rfl, rfl⟩ := h
  simpa using convex_measure_mem_lem_108 x y s id
theorem measurable_eq_lem (h : WittSubspaceNs8 x y U A) : MeasurableSet A := by
  obtain ⟨s, -, rfl⟩ := h
  exact Finset.measurableSet_biUnion s fun p _ => measurable_eq_lem_110 p
theorem convex_measure_mem_lem_12 (h : WittSubspaceNs8 x y U A) {𝒜 : Sublattice L} (bot : ⊥ ∈ 𝒜) (top : ⊤ ∈ 𝒜) (hx : ∀ a, x.step a ∈ 𝒜)
    (hy : ∀ a, y.step a ∈ 𝒜) : U ∈ 𝒜 := by
  obtain ⟨s, rfl, -⟩ := h
  exact Finset.sup_induction (p := (· ∈ 𝒜)) bot (fun _ ha _ hb => 𝒜.sup_mem ha hb)
    fun ⟨a, b⟩ _ => 𝒜.inf_mem (by induction a <;> simp [top, hx]) (by induction b <;> simp [top, hy])
end WittSubspaceNs8

end FilteredRingGrading
end PlacedTensorLiouville
