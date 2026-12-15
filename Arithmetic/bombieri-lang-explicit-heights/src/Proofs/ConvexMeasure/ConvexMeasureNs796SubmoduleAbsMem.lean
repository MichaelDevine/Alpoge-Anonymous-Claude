module

public import Proofs.ConvexMeasure.MatrixLinearNs1650CellConvexMeasureCell

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs796
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

def IsSubmoduleAbsMemPred2 {X : Type} (S : Set (X → K)) : Set (Set X) := {E | E.indicator 1 ∈ Submodule.span K S}

theorem submodule_mem_lem_334 {X : Type} {S : Set (X → K)} (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S) {f g : X → K}
    (hf : f ∈ Submodule.span K S) (hg : g ∈ Submodule.span K S) : f * g ∈ Submodule.span K S := by
  have h := Submodule.mul_mem_mul hf hg
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact mul a ha b hb

theorem convex_measure_prop_lem_1692 {X : Type} {S : Set (X → K)} (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S) :
    IsSetRing (IsSubmoduleAbsMemPred2 S) where
  empty_mem := by
    show _ ∈ Submodule.span K S
    rw [Set.indicator_empty]
    exact Submodule.zero_mem _
  union_mem := by
    intro E F hE hF
    have e : (E ∪ F).indicator (1 : X → K) = E.indicator 1 + F.indicator 1 - E.indicator 1 * F.indicator 1 := by
      funext x
      by_cases h₁ : x ∈ E <;> by_cases h₂ : x ∈ F <;> simp [h₁, h₂]
    show _ ∈ Submodule.span K S
    rw [e]
    exact Submodule.sub_mem _ (Submodule.add_mem _ hE hF) (submodule_mem_lem_334 mul hE hF)
  sdiff_mem := by
    intro E F hE hF
    have e : (E \ F).indicator (1 : X → K) = E.indicator 1 - E.indicator 1 * F.indicator 1 := by
      funext x
      by_cases h₁ : x ∈ E <;> by_cases h₂ : x ∈ F <;> simp [h₁, h₂]
    show _ ∈ Submodule.span K S
    rw [e]
    exact Submodule.sub_mem _ hE (submodule_mem_lem_334 mul hE hF)

variable {C : ConvexMeasureNs992 X (M.Sub Unit)} {x y : M.F} {c : ℝ}

theorem convex_measure_prop_of_submodule_lem_4 {S : Set (X → K)} (simp : ∀ f ∈ S, ConvexMeasureCellNs f) (sh : ∀ f ∈ S, HasHasseSchmidtDerivationKernel (convexMeasureDef_516 C f) x y c)
    {f : X → K} (hf : f ∈ Submodule.span K S) : ConvexMeasureCellNs f ∧ HasHasseSchmidtDerivationKernel (convexMeasureDef_516 C f) x y c := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact ⟨simp f hf, sh f hf⟩
  | zero =>
    have h0 : ConvexMeasureCellNs (0 : X → K) := ConvexMeasureCellNs.const 0
    refine ⟨h0, ?_⟩
    have : convexMeasureDef_516 C (0 : X → K) = 0 := by simpa using abs_ne_zero_lem_56 (C := C) (0 : K) h0
    rw [this]
    exact HasHasseSchmidtDerivationKernel.mvpoly_poly_eq_lem_20
  | add f g _ _ hf hg =>
    refine ⟨hf.1.map₂ hg.1 (· + ·), ?_⟩
    rw [convex_measure_eq_lem_820 hf.1 hg.1]
    exact hf.2.add hg.2
  | smul a f _ hf =>
    refine ⟨hf.1.map (a • ·), ?_⟩
    rw [abs_ne_zero_lem_56 a hf.1]
    exact hf.2.smul a

theorem convex_measure_prop_of_measurable_lem_38 {S : Set (X → K)} (one : 1 ∈ S) (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S)
    (simp : ∀ f ∈ S, ConvexMeasureCellNs f) (sh : ∀ f ∈ S, HasHasseSchmidtDerivationKernel (convexMeasureDef_516 C f) x y c)
    {r : X → Y} (hr : Measurable[.generateFrom (IsSubmoduleAbsMemPred2 S)] r) {g : Y → K} (hg : ConvexMeasureCellNs g) :
    HasHasseSchmidtDerivationKernel (convexMeasureDef_516 C (g ∘ r)) x y c := by
  refine convex_measure_prop_of_measurable_lem_14 (convex_measure_prop_lem_1692 mul) ?_ ?_ ?_ ?_ fun k => hr (hg.measurable_exp_eq_of_cont_lem_2 k)
  · show _ ∈ Submodule.span K S
    rw [Set.indicator_univ]
    exact Submodule.subset_span one
  · intro E hE
    have h := (convex_measure_prop_of_submodule_lem_4 simp sh hE).1.measurable_exp_eq_of_cont_lem_2 1
    convert h using 1
    ext a
    by_cases ha : a ∈ E <;> simp [ha]
  · exact fun E hE => (convex_measure_prop_of_submodule_lem_4 simp sh hE).2
  · exact hg.card_le_of_mvpoly_poly_lem_20.mono (Set.range_comp_subset_range r g)

theorem measurable_prop_lem_2 {X : Type} {S : Set (X → K)} {r : X → Y}
    (h : ∀ T, MeasurableSet T → (r ⁻¹' T).indicator 1 ∈ S) : Measurable[.generateFrom (IsSubmoduleAbsMemPred2 S)] r :=
  fun T hT => MeasurableSpace.measurableSet_generateFrom (Submodule.subset_span (h T hT))

theorem convex_measure_eq_lem_4002 {f : X → Kˣ} (hf : ConvexMeasureCellNs f) {u : (TensorLiouvilleTellNs M)ˣ} (hu : u.1 = convexMeasureDef_516 C fun a => f a) :
    u⁻¹.1 = convexMeasureDef_516 C fun a => ((f a)⁻¹ : Kˣ) := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [hu, ← convex_measure_eq_lem_3192 (hf.map Units.val) (hf.map fun t => ((t⁻¹ : Kˣ) : K)), ← convex_measure_eq_lem_1424 (C := C)]
  congr 1
  funext a
  simp

theorem measurable_eq_lem_20 (p D : ℕ) : Measurable (convexMeasureDef_80 p D) := (measurable_id.mul_const _).floor

theorem convex_measure_ne_zero_lem_20 (p D : ℕ) : ConvexMeasureCellNs (convexMeasureDef_80 p D) := ConvexMeasureCellNs.measurable_eq_lem_4 (measurable_eq_lem_20 p D)

theorem convex_measure_eq_lem_1138 {p : ℕ} {D : ℕ} (hp : (p : ℝ) ^ D ≠ 0) (a : ℝ) :
    convexMeasureDef_80 p D (a + 1 / (p : ℝ) ^ D) = convexMeasureDef_80 p D a + 1 := by
  rw [convexMeasureDef_80, convexMeasureDef_80, add_mul, one_div_mul_cancel hp, Int.floor_add_one]

def zmodZmodDef (p D : ℕ) (a : ℝ) : ℝ := a - convexMeasureDef_80 p D a * (1 / (p : ℝ) ^ D)

theorem measurable_eq_lem_164 (p D : ℕ) : Measurable (zmodZmodDef p D) :=
  measurable_id.sub (((measurable_of_countable (fun n : ℤ => (n : ℝ))).comp (measurable_eq_lem_20 p D)).mul_const _)

theorem convex_measure_eq_zero_lem_370 (p D : ℕ) : Function.Periodic (zmodZmodDef p D) (1 / (p : ℝ) ^ D) := by
  intro a
  by_cases hp : (p : ℝ) ^ D = 0
  · simp [hp]
  · rw [zmodZmodDef, zmodZmodDef, convex_measure_eq_lem_1138 hp]
    push_cast
    ring

theorem convex_measure_eq_lem_524 {β : Type} {p D : ℕ} {f : ℝ → β} (hf : Function.Periodic f (1 / (p : ℝ) ^ D)) (a : ℝ) :
    f (zmodZmodDef p D a) = f a := hf.sub_int_mul_eq _

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs796
