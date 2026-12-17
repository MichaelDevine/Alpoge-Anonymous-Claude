import Proofs.Measure.MeasureZmodNnreal
import Proofs.Measure.MeasureZmodPrime48
import Proofs.Measure.MeasurableMeasureFilterEq6
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.Real

open MeasureTheory
noncomputable section
namespace aux_sym_4781
open aux_sym_4249 aux_sym_4249.AuxNs1028

def auxDef_1253 : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → auxDef_3536)
  (z : σ → ℝ) (π : ℝ), measureDef_6 Z z π → ∀ e : τ ↪ σ, measureDef_6 (Z ∘ e) (z ∘ e) π

def auxDef_368 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → auxDef_3536)
  (z : σ → ℝ) (π : ℝ), measureDef_6 Z z π → ∀ α, aux_decl_627 (Z α) (z α) π

def auxDef_2973 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → auxDef_3536)
  (z : σ → ℝ) (π : ℝ), measureDef_6 Z z π → ∀ g : aux_sym_4202, measureDef_6 (auxDef_14037 g Z) z π

def auxDef_9482 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → auxDef_3536)
  (z : σ → ℝ) (π π' : ℝ), measureDef_6 Z z π → (∀ α, Loc (Z' α)) → auxDef_8549 Z Z' π' →
  measureDef_6 Z' z (π + π')

def auxDef_451 : Prop := ∀ {σ τ : Type} [Fintype σ] (Z Z' : σ → auxDef_3536) (π : ℝ),
  auxDef_8549 Z Z' π → ∀ f : τ → (σ → ℤ) → ℤ,
  auxDef_8549 (fun β ω => f β fun α => Z α ω) (fun β ω => f β fun α => Z' α ω) π

def expDef_60 : Prop := ∀ (X : auxDef_3536) (x π : ℝ), aux_decl_627 X x π →
  aux_sym_297 (fun ω => Real.exp x < |(X ω : ℝ)|) ≤ π

def auxDef_2256 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → auxDef_3536) (π : ℝ),
  auxDef_8549 Z Z' π → auxDef_8549 Z' Z π

def auxDef_6003 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' Z'' : σ → auxDef_3536) (π π' : ℝ),
  auxDef_8549 Z Z' π → auxDef_8549 Z' Z'' π' → auxDef_8549 Z Z'' (π + π')

def zmodDef_97 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → auxDef_3536) (E : σ → aux_sym_1797 → ZMod q) (p p' : ℝ), AuxNs2068 q Z E p → p ≤ p' → AuxNs2068 q Z E p'

def auxDef_4993 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → auxDef_3536) (π : ℝ)
  (g : aux_sym_4202), (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → auxDef_8549 Z Z' π →
  auxDef_8549 (auxDef_14037 g Z) (auxDef_14037 g Z') π

def auxDef_8394 : Prop := ∀ {σ : Type} (g g' : aux_sym_4202) (Z : σ → auxDef_3536),
  auxDef_14037 (g * g') Z = auxDef_14037 g (auxDef_14037 g' Z)

def auxDef_5507 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → auxDef_3536) (z : σ → ℝ)
  (π π' : ℝ), measureDef_6 Z z π → π ≤ π' → measureDef_6 Z z π'

private theorem aux_lem_3023 {σ : Type} [Finite σ] {Z : σ → auxDef_3536}
    (l : ∀ α, Loc (Z α)) : IsProbabilityMeasure (measureDef_5 Z) :=
  have := Fintype.ofFinite σ
  (Measure.isProbabilityMeasure_map_iff (measurable_lem_114 l).aemeasurable).2 inferInstance

private def auxDef_6865 (g : aux_sym_4202) : aux_sym_1797 ≃ᵐ aux_sym_1797 where
  toEquiv := g.1.symm
  measurable_toFun := measurable_lem_42 g⁻¹
  measurable_invFun := measurable_lem_42 g

theorem aux_lem_13364 : auxDef_1253 := by
  intro σ τ _ _ Z z π h e
  refine ⟨fun b => h.1 (e b), ?_⟩
  have := aux_lem_3023 h.1
  have h1 : measureDef_5 (Z ∘ e) = (measureDef_5 Z).map fun x b => x (e b) := by
    rw [measureDef_5, measureDef_5, Measure.map_map Measurable.of_discrete (measurable_lem_114 h.1)]
    rfl
  rw [h1, show (Measure.pi fun b => aux_decl_805 ((z ∘ e) b)) = _ from
    (measure_eq_lem_5 (fun α => aux_decl_805 (z α)) e).symm]
  exact (aux_le_lem_1140 _ _ _).trans h.2

theorem aux_lem_21675 : auxDef_368 := by
  intro σ _ Z z π h α
  refine ⟨h.1 α, ?_⟩
  have := aux_lem_3023 h.1
  have h1 : aux_sym_7730.map (Z α) = (measureDef_5 Z).map fun x => x α := by
    rw [measureDef_5, Measure.map_map Measurable.of_discrete (measurable_lem_114 h.1)]
    rfl
  rw [h1, ← (measurePreserving_eval (fun α => aux_decl_805 (z α)) α).map_eq]
  exact (aux_le_lem_1140 _ _ _).trans h.2

theorem aux_lem_22517 : auxDef_2973 := by
  intro σ _ Z z π h g
  refine ⟨fun α => (h.1 α).aux_decl_574 g, ?_⟩
  have e : measureDef_5 (auxDef_14037 g Z) = measureDef_5 Z := by
    have h' := Measure.map_map (μ := aux_sym_7730) (measurable_lem_114 h.1) (measurable_lem_42 g⁻¹)
    rw [aux_eq_lem_6480] at h'
    exact h'.symm
  rw [e]
  exact h.2

theorem aux_lem_32035 : auxDef_9482 := by
  intro σ _ Z Z' z π π' h l' hoff
  refine ⟨l', ?_⟩
  have := aux_lem_3023 h.1
  have := aux_lem_3023 l'
  have h1 : aux_sym_5955 (measureDef_5 Z') (measureDef_5 Z) ≤ π' := by
    refine (aux_le_lem_6903 (aux_sym_1256.Loc.aux_decl_151 l') (aux_sym_1256.Loc.aux_decl_151 h.1)).trans (le_trans ?_ hoff)
    refine measureReal_mono fun ω hω => ?_
    by_contra hc
    simp only [Set.mem_ofPred_eq, not_exists, not_not] at hc
    exact hω (funext fun α => (hc α).symm)
  linarith [h.2, aux_le_lem_5041 (measureDef_5 Z') (measureDef_5 Z) (Measure.pi fun α => aux_decl_805 (z α))]

theorem aux_lem_16210 : auxDef_451 := by
  intro σ τ _ Z Z' π h f
  refine le_trans (measureReal_mono fun ω ⟨β, hβ⟩ => ?_) h
  by_contra hc
  exact hβ (congrArg (f β) (funext fun α => not_not.1 fun hα => hc ⟨α, hα⟩))

theorem aux_lem_7717 : expDef_60 := by
  intro X x π ⟨hl, ht⟩
  have key := aux_le_lem_4699 (aux_sym_7730.map X) (aux_decl_805 x) {y : ℤ | Real.exp x < |(y : ℝ)|}
  rw [map_measureReal_apply (measurable_lem_45 hl) MeasurableSet.of_discrete,
    measureReal_def (aux_decl_805 _), AuxNs4295.exp_eq_zero_lem_12, ENNReal.toReal_zero, sub_zero] at key
  exact ((le_abs_self _).trans key).trans ht

theorem aux_lem_31508 : auxDef_2256 := by
  intro σ _ Z Z' π h
  refine le_trans (measureReal_mono fun ω ⟨α, hα⟩ => ?_) h
  exact ⟨α, Ne.symm hα⟩

theorem aux_lem_17291 : auxDef_6003 := by
  intro σ _ Z Z' Z'' π π' h h'
  refine le_trans ?_ (add_le_add h h')
  refine le_trans (measureReal_mono fun ω (hω : ∃ α, Z α ω ≠ Z'' α ω) => ?_)
    (measureReal_union_le (μ := aux_sym_7730) {ω | ∃ α, Z α ω ≠ Z' α ω} {ω | ∃ α, Z' α ω ≠ Z'' α ω})
  obtain ⟨α, hα⟩ := hω
  by_cases h1 : Z α ω = Z' α ω
  · exact Or.inr ⟨α, h1 ▸ hα⟩
  · exact Or.inl ⟨α, h1⟩

theorem aux_lem_21966 : zmodDef_97 := fun _ _ _ _ _ _ h hp => ⟨h.1, h.2.trans hp⟩

theorem aux_lem_17776 : auxDef_4993 := by
  intro σ _ Z Z' π g _ _ h
  have hP : aux_sym_7730.map (auxDef_6865 g) = aux_sym_7730 := aux_eq_lem_6480 g⁻¹
  refine le_of_eq_of_le ?_ h
  change aux_sym_7730.real (auxDef_6865 g ⁻¹' {ω | ∃ α, Z α ω ≠ Z' α ω}) = _
  rw [measureReal_def, ← (auxDef_6865 g).map_apply, hP]
  rfl

theorem aux_lem_6764 : auxDef_8394 := fun _ _ _ => rfl

theorem aux_lem_10335 : auxDef_5507 :=
  fun _ _ _ _ h le => ⟨h.1, h.2.trans le⟩

end aux_sym_4781
