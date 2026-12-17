module

public import Proofs.Measure.MeasurableMeasureAlgHomDefs2

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs2534
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

def submoduleIndicatorDef {X : Type} (S : Set (X → K)) : Set (Set X) := {E | E.indicator 1 ∈ Submodule.span K S}

theorem submodule_mem_lem_41 {X : Type} {S : Set (X → K)} (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S)
    {f g : X → K} (hf : f ∈ Submodule.span K S) (hg : g ∈ Submodule.span K S) :
    f * g ∈ Submodule.span K S := by
  have h := Submodule.mul_mem_mul hf hg
  rw [Submodule.span_mul_span] at h
  exact Submodule.span_mono (Set.mul_subset_iff.2 mul) h

theorem aux_lem_30872 {X : Type} {S : Set (X → K)} (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S) :
    IsSetRing (submoduleIndicatorDef S) := by
  classical
  refine ⟨?_, fun E F hE hF => ?_, fun E F hE hF => ?_⟩
  · simp only [submoduleIndicatorDef, Set.mem_setOf_eq, Set.indicator_empty]
    exact zero_mem _
  · have h : (E ∪ F).indicator (1 : X → K) =
        E.indicator 1 + F.indicator 1 - E.indicator 1 * F.indicator 1 := by
      funext a; by_cases ha : a ∈ E <;> by_cases hb : a ∈ F <;> simp [ha, hb]
    simp only [submoduleIndicatorDef, Set.mem_setOf_eq] at hE hF ⊢
    rw [h]
    exact sub_mem (add_mem hE hF) (submodule_mem_lem_41 mul hE hF)
  · have h : (E \ F).indicator (1 : X → K) = E.indicator 1 - E.indicator 1 * F.indicator 1 := by
      funext a; by_cases ha : a ∈ E <;> by_cases hb : a ∈ F <;> simp [ha, hb]
    simp only [submoduleIndicatorDef, Set.mem_setOf_eq] at hE hF ⊢
    rw [h]
    exact sub_mem hE (submodule_mem_lem_41 mul hE hF)

variable {C : AuxNs3234 X (M.Sub Unit)} {x y : M.F} {c : ℝ}

theorem of_submodule_lem_28 {S : Set (X → K)} (simp : ∀ f ∈ S, AuxNs3632 f)
    (sh : ∀ f ∈ S, AuxNs4561 (auxDef_8324 C f) x y c)
    {f : X → K} (hf : f ∈ Submodule.span K S) : AuxNs3632 f ∧ AuxNs4561 (auxDef_8324 C f) x y c := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact ⟨simp f hf, sh f hf⟩
  | zero =>
    have h : auxDef_8324 C (0 : X → K) = 0 := by
      simpa using aux_eq_lem_2854 (C := C) (0 : K) (AuxNs3632.const (X := X) (0 : K))
    exact ⟨.const 0, h ▸ AuxNs4561.aux_sym_256⟩
  | add f g _ _ hf hg =>
    exact ⟨hf.1.map₂ hg.1 (· + ·), (aux_eq_lem_1786 hf.1 hg.1).symm ▸ hf.2.add hg.2⟩
  | smul a f _ hf => exact ⟨hf.1.map (a * ·), (aux_eq_lem_2854 a hf.1).symm ▸ hf.2.smul a⟩

theorem of_measurable_lem_14 {S : Set (X → K)} (one : 1 ∈ S) (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S)
    (simp : ∀ f ∈ S, AuxNs3632 f) (sh : ∀ f ∈ S, AuxNs4561 (auxDef_8324 C f) x y c)
    {r : X → Y} (hr : Measurable[.generateFrom (submoduleIndicatorDef S)] r) {g : Y → K} (hg : AuxNs3632 g) :
    AuxNs4561 (auxDef_8324 C (g ∘ r)) x y c := by
  refine of_measurable_indicator_lem (aux_lem_30872 mul) ?_ (fun E hE => ?_)
    (fun E hE => (of_submodule_lem_28 simp sh hE).2) (hg.aux_sym_4293.mono (Set.range_comp_subset_range r g))
    fun k => hr (hg.aux_sym_8596 k)
  · simp only [submoduleIndicatorDef, Set.mem_setOf_eq, Set.indicator_univ]
    exact Submodule.subset_span one
  · convert (of_submodule_lem_28 simp sh hE).1.aux_sym_8596 1 using 1
    ext a; by_cases ha : a ∈ E <;> simp [ha]

theorem measurable_of_indicator_lem {X : Type} {S : Set (X → K)} {r : X → Y}
    (h : ∀ T, MeasurableSet T → (r ⁻¹' T).indicator 1 ∈ S) :
    Measurable[.generateFrom (submoduleIndicatorDef S)] r :=
  fun T hT => MeasurableSpace.measurableSet_generateFrom (Submodule.subset_span (h T hT))

theorem aux_eq_lem_8862 {f : X → Kˣ} (hf : AuxNs3632 f) {u : (aux_sym_340 M)ˣ} (hu : u.1 = auxDef_8324 C fun a => f a) :
    u⁻¹.1 = auxDef_8324 C fun a => ((f a)⁻¹ : Kˣ) :=
  Units.inv_eq_of_mul_eq_one_right <| by
    rw [hu, ← aux_eq_lem_7004 (hf.map Units.val) (hf.map fun k : Kˣ => ((k⁻¹ : Kˣ) : K))]
    exact (congrArg (auxDef_8324 C) (funext fun a => (f a).mul_inv)).trans aux_eq_lem_3111

theorem measurable_lem_18 (p D : ℕ) : Measurable (auxDef_820 p D) := (measurable_id.mul_const _).floor

theorem aux_sym_1610 (p D : ℕ) : AuxNs3632 (auxDef_820 p D) := .aux_lem_555 (measurable_lem_18 p D)

theorem aux_eq_lem_2478 {p : ℕ} {D : ℕ} (hp : (p : ℝ) ^ D ≠ 0) (a : ℝ) :
    auxDef_820 p D (a + 1 / (p : ℝ) ^ D) = auxDef_820 p D a + 1 := by
  unfold auxDef_820
  rw [add_mul, one_div_mul_cancel hp, Int.floor_add_one]

def aux_sym_27 (p D : ℕ) (a : ℝ) : ℝ := a - auxDef_820 p D a * (1 / (p : ℝ) ^ D)

theorem measurable_lem_111 (p D : ℕ) : Measurable (aux_sym_27 p D) :=
  measurable_id.sub
    (((measurable_of_countable ((↑) : ℤ → ℝ)).comp (measurable_lem_18 p D)).mul_const _)

theorem aux_lem_10311 (p D : ℕ) : Function.Periodic (aux_sym_27 p D) (1 / (p : ℝ) ^ D) := fun a => by
  by_cases hp : (p : ℝ) ^ D = 0
  · simp [hp]
  · simp only [aux_sym_27, aux_eq_lem_2478 hp]
    push_cast
    ring

theorem aux_eq_lem_1086 {β : Type} {p D : ℕ} {f : ℝ → β} (hf : Function.Periodic f (1 / (p : ℝ) ^ D))
    (a : ℝ) : f (aux_sym_27 p D a) = f a :=
  hf.sub_int_mul_eq _

end aux_sym_4249.AuxNs4096.AuxNs2534
