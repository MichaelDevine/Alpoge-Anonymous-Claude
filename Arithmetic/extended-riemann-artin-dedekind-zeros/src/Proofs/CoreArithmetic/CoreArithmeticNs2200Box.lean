module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodZmodEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200

open PlacedTensorLiouville.MatrixLinearNs370

abbrev Box {σ : Type} (q : σ → ℕ) : Type := ∀ α, ZMod (q α)

abbrev CombinatoricsGraphPairNs (Pl h_step_hyp_49496 σ : Type) : Type := (Pl × Fin 2) ⊕ h_step_hyp_49496 ≃ σ

namespace CombinatoricsGraphPairNs

variable {Pl h_step_hyp_49496 σ : Type} (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)

def up (π : Pl) : σ := e (Sum.inl (π, 0))

def lo (π : Pl) : σ := e (Sum.inl (π, 1))

def IsCoreArithmeticExistsPred238 (α : σ) : Prop := ∃ π, e.lo π = α

def IsSchemesCurvesEqPred360 (α : σ) : Prop := ∃ π, e.up π = α

variable {q : σ → ℕ}

def absZmodDef (v : ℤ) (X : Box q) : Box q := fun α =>
  match e.symm α with
  | Sum.inl (π, i) =>
      if i = 0 then X α + (((v * ((X (e.lo π)).val : ℤ) : ℤ)) : ZMod (q α)) else X α
  | Sum.inr _ => X α

theorem zmod_eq_lem_116 (v : ℤ) (X : Box q) (π : Pl) :
    e.absZmodDef v X (e.up π) = X (e.up π) + (((v * ((X (e.lo π)).val : ℤ) : ℤ)) : ZMod (q (e.up π))) := by
  simp [absZmodDef, up]

theorem core_arithmetic_eq_lem_25624 (v : ℤ) (X : Box q) (π : Pl) : e.absZmodDef v X (e.lo π) = X (e.lo π) := by
  simp [absZmodDef, lo]

theorem core_arithmetic_eq_lem_19458 (v : ℤ) (X : Box q) (j : h_step_hyp_49496) : e.absZmodDef v X (e (Sum.inr j)) = X (e (Sum.inr j)) := by
  simp [absZmodDef]

theorem core_arithmetic_eq_lem_23916 (v : ℤ) (X : Box q) : e.absZmodDef (-v) (e.absZmodDef v X) = X := by
  funext α
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π, i⟩ | j
  · fin_cases i
    · show e.absZmodDef (-v) (e.absZmodDef v X) (e.up π) = X (e.up π)
      rw [zmod_eq_lem_116, zmod_eq_lem_116, core_arithmetic_eq_lem_25624]
      push_cast
      ring
    · show e.absZmodDef (-v) (e.absZmodDef v X) (e.lo π) = X (e.lo π)
      rw [core_arithmetic_eq_lem_25624, core_arithmetic_eq_lem_25624]
  · rw [core_arithmetic_eq_lem_19458, core_arithmetic_eq_lem_19458]

theorem core_arithmetic_eq_lem_23152 (v : ℤ) (X : Box q) : e.absZmodDef v (e.absZmodDef (-v) X) = X := by
  have h := e.core_arithmetic_eq_lem_23916 (-v) X
  rwa [neg_neg] at h

def wittSubspaceDef_454 (v : ℤ) : Box q ≃ Box q where
  toFun := e.absZmodDef v
  invFun := e.absZmodDef (-v)
  left_inv := e.core_arithmetic_eq_lem_23916 v
  right_inv := e.core_arithmetic_eq_lem_23152 v

theorem core_arithmetic_eq_lem_1172 (v : ℤ) (X : Box q) (α : σ) (hα : ¬ e.IsSchemesCurvesEqPred360 α) : e.wittSubspaceDef_454 v X α = X α := by
  show e.absZmodDef v X α = X α
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π, i⟩ | j
  · fin_cases i
    · exact absurd ⟨π, rfl⟩ hα
    · exact e.core_arithmetic_eq_lem_25624 v X π
  · exact e.core_arithmetic_eq_lem_19458 v X j

theorem zmod_eq_lem_522 (v : ℤ) (X : Box q) (π : Pl) :
    e.wittSubspaceDef_454 v X (e.up π) = X (e.up π) + (((v * ((X (e.lo π)).val : ℤ) : ℤ)) : ZMod (q (e.up π))) :=
  e.zmod_eq_lem_116 v X π

theorem core_arithmetic_prop_lem_1088 [Fintype σ] [DecidableEq σ] [∀ α, NeZero (q α)] (v : ℤ) :
    CoreArithmeticNs118 (e.wittSubspaceDef_454 (q := q) v) :=
  convex_measure_eq_lem_4216 _

end CombinatoricsGraphPairNs

end ArtinDedekindLSeries.CoreArithmeticNs2200
