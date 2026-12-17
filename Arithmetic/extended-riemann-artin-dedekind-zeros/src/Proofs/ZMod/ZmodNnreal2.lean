module

public import Proofs.Measure.MeasureZmodDist14

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838

open aux_sym_4249.aux_sym_1256

abbrev Box {σ : Type} (q : σ → ℕ) : Type := ∀ α, ZMod (q α)

abbrev aux_sym_6449 (Pl h_step_43816 σ : Type) : Type := (Pl × Fin 2) ⊕ h_step_43816 ≃ σ

namespace aux_sym_6449

variable {Pl h_step_43816 σ : Type} (e : aux_sym_6449 Pl h_step_43816 σ)

def up (π : Pl) : σ := e (Sum.inl (π, 0))

def lo (π : Pl) : σ := e (Sum.inl (π, 1))

def auxDef_6190 (α : σ) : Prop := ∃ π, e.lo π = α

def auxDef_12998 (α : σ) : Prop := ∃ π, e.up π = α

variable {q : σ → ℕ}

def zmodDef_7 (v : ℤ) (X : Box q) : Box q := fun α =>
  match e.symm α with
  | Sum.inl (π, i) =>
      if i = 0 then X α + (((v * ((X (e.lo π)).val : ℤ) : ℤ)) : ZMod (q α)) else X α
  | Sum.inr _ => X α

theorem zmod_eq_lem_32 (v : ℤ) (X : Box q) (π : Pl) :
    e.zmodDef_7 v X (e.up π) = X (e.up π) + (((v * ((X (e.lo π)).val : ℤ) : ℤ)) : ZMod (q (e.up π))) := by
  simp [zmodDef_7, up]

theorem aux_eq_lem_16538 (v : ℤ) (X : Box q) (π : Pl) : e.zmodDef_7 v X (e.lo π) = X (e.lo π) := by
  simp [zmodDef_7, lo]

theorem aux_eq_lem_12566 (v : ℤ) (X : Box q) (j : h_step_43816) : e.zmodDef_7 v X (e (Sum.inr j)) = X (e (Sum.inr j)) := by
  simp [zmodDef_7]

theorem aux_eq_lem_15422 (v : ℤ) (X : Box q) : e.zmodDef_7 (-v) (e.zmodDef_7 v X) = X := by
  funext α
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π, i⟩ | j
  · fin_cases i
    · show e.zmodDef_7 (-v) (e.zmodDef_7 v X) (e.up π) = X (e.up π)
      rw [zmod_eq_lem_32, zmod_eq_lem_32, aux_eq_lem_16538]
      push_cast
      ring
    · show e.zmodDef_7 (-v) (e.zmodDef_7 v X) (e.lo π) = X (e.lo π)
      rw [aux_eq_lem_16538, aux_eq_lem_16538]
  · rw [aux_eq_lem_12566, aux_eq_lem_12566]

theorem aux_eq_lem_14945 (v : ℤ) (X : Box q) : e.zmodDef_7 v (e.zmodDef_7 (-v) X) = X := by
  have h := e.aux_eq_lem_15422 (-v) X
  rwa [neg_neg] at h

def aux_sym_4519 (v : ℤ) : Box q ≃ Box q where
  toFun := e.zmodDef_7 v
  invFun := e.zmodDef_7 (-v)
  left_inv := e.aux_eq_lem_15422 v
  right_inv := e.aux_eq_lem_14945 v

theorem aux_eq_lem_869 (v : ℤ) (X : Box q) (α : σ) (hα : ¬ e.auxDef_12998 α) : e.aux_sym_4519 v X α = X α := by
  show e.zmodDef_7 v X α = X α
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π, i⟩ | j
  · fin_cases i
    · exact absurd ⟨π, rfl⟩ hα
    · exact e.aux_eq_lem_16538 v X π
  · exact e.aux_eq_lem_12566 v X j

theorem zmod_eq_lem_116 (v : ℤ) (X : Box q) (π : Pl) :
    e.aux_sym_4519 v X (e.up π) = X (e.up π) + (((v * ((X (e.lo π)).val : ℤ) : ℤ)) : ZMod (q (e.up π))) :=
  e.zmod_eq_lem_32 v X π

theorem aux_lem_9120 [Fintype σ] [DecidableEq σ] [∀ α, NeZero (q α)] (v : ℤ) :
    AuxNs234 (e.aux_sym_4519 (q := q) v) :=
  aux_lem_18682 _

end aux_sym_6449

end aux_sym_10207.aux_sym_5838
