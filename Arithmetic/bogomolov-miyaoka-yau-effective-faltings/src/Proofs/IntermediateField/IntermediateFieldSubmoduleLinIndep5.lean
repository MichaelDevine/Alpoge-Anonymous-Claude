import Proofs.IntermediateField.IntermediateFieldValuationDerivation30
import Proofs.Galois.GaloisIntermediateFieldDerivation3

noncomputable section

namespace aux_sym_5167.AuxNs6291.Pair

open Module IntermediateField
open scoped NNReal Classical

def aux_sym_311 {k F : Type} [Field k] [Field F] [Algebra k F] (U : Submodule k F) (E : AuxNs84 k F) : Prop :=
  U ≤ aux_sym_2217 k E ∧ ∀ P : aux_sym_9762 k F, ∃ u ∈ U, u ≠ 0 ∧ P.aux_sym_61 u = -E P

structure AuxNs4045 {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] (X : Frame k F)
    (X' : Frame k F') (g : ℕ) (U : Submodule k (F × F')) : Prop where
  aux_sym_2928 : aux_sym_2928 k F = g ∧ aux_sym_2928 k F' = g
  aux_sym_6434 : IsEmpty (F ≃ₐ[k] F')
  le : U ≤ (X.R 2 0).prod (X'.R 2 0)
  inj : ∀ u ∈ U, u.1 = 0 ∨ u.2 = 0 → u = 0

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (N : AuxNs345 L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω)

def auxDef_11864 (b : aux_sym_3292 L t) : ℝ := if ∀ c ∈ N.1, b.1 (σ c) = b.1 c then b.aux_sym_303 N else 0

variable {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ}

def aux_sym_138 (e : Fin r → V) : Set V := {v | ∃ g : Fin r → Ω, (∀ i, g i ∈ N.1) ∧ v = ∑ i, g i • e i}

structure AuxNs6310 (j : V ≃+ V') (ν : aux_sym_3292 L t → V → ℝ≥0) (ν' : aux_sym_3292 L t → V' → ℝ≥0) (e : Fin r → V) : Prop where
  aux_sym_8187 : ∃ c ∈ N.1, σ c ≠ c
  aux_sym_1933 : ∀ (c : Ω) v, j (c • v) = σ c • j v
  conj : ∀ b b', b.AuxNs3684 σ b' → ∀ v, ν' b (j v) = ν b' v
  ind : LinearIndependent Ω e
  fld_761 : AuxNs1126 ν (.span Ω (Set.range e))
  aux_sym_1762 : aux_sym_309 N ν e
  value : ∀ b, ∀ v ∈ aux_sym_138 N e, ∃ c ∈ N.1, ν b v = b.1 c

def aux_decl_353 (j : V ≃+ V') (ν : aux_sym_3292 L t → V → ℝ≥0) (ν' : aux_sym_3292 L t → V' → ℝ≥0) (e : Fin r → V) (b : aux_sym_3292 L t) :
    Set (V × V') :=
  {p | p.1 ∈ aux_sym_138 N e ∧ p.2 = j p.1 ∧ ν b p.1 ≤ 1 ∧ ν' b p.2 ≤ 1} ∪
    {p | p.1 ∈ Submodule.span Ω (Set.range e) ∧ p.2 ∈ Submodule.span Ω (Set.range (j ∘ e)) ∧
      (ν b p.1 ⊔ ν' b p.2 : ℝ≥0) ≤ Real.exp (-auxDef_11864 N σ b)}

def aux_sym_1470 (j : V ≃+ V') (ν : aux_sym_3292 L t → V → ℝ≥0) (ν' : aux_sym_3292 L t → V' → ℝ≥0) (e : Fin r → V) (b : aux_sym_3292 L t) :
    V × V' → ℝ≥0 := aux_sym_156 b.1 (aux_decl_353 N σ j ν ν' e b)

def both (Ω : Type) [Field Ω] [Module Ω V] [Module Ω V'] (j : V ≃+ V') (e : Fin r → V) : Submodule Ω (V × V') :=
  (Submodule.span Ω (Set.range e)).prod (.span Ω (Set.range (j ∘ e)))

def algHomNnrealDef_9 (p : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω) (_ : AuxNs345 L t) (_ : Ω ≃ₐ[L⟮t⟯] Ω)
    (V V' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] (r : ℕ) (_ : V ≃+ V')
    (_ : aux_sym_3292 L t → V → ℝ≥0) (_ : aux_sym_3292 L t → V' → ℝ≥0), (Fin r → V) → Prop) : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t → ∀ (N : AuxNs345 L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω)
    (V V' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] (r : ℕ) (j : V ≃+ V') ν ν'
    (e : Fin r → V), AuxNs6310 N σ j ν ν' e → p L Ω t N σ V V' r j ν ν' e

end aux_sym_5167.AuxNs6291.Pair
