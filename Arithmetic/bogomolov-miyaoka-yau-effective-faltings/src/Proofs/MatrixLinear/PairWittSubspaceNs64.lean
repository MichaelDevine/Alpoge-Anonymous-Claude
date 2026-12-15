import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearPred70
import Proofs.ArtinGalois.CoreArithmeticNs3662ArtinGalois748

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Pair

open Module IntermediateField
open scoped NNReal Classical

def WittSubspaceNs64 {k F : Type} [Field k] [Field F] [Algebra k F] (U : Submodule k F) (E : SchemesCurvesNs8 k F) : Prop :=
  U ≤ matrixDef_200 k E ∧ ∀ P : Place k F, ∃ u ∈ U, u ≠ 0 ∧ P.nat_deg_exists_lem u = -E P

structure ConvexMeasureIndexNs2 {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] (X : Frame k F)
    (X' : Frame k F') (g : ℕ) (U : Submodule k (F × F')) : Prop where
  genus : genus k F = g ∧ genus k F' = g
  IsMatrixLePred24 : IsEmpty (F ≃ₐ[k] F')
  le : U ≤ (X.R 2 0).prod (X'.R 2 0)
  inj : ∀ u ∈ U, u.1 = 0 ∨ u.2 = 0 → u = 0

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (N : CoreArithmeticNs172 L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω)

def IsMatrixLinearMemPred78 (b : ArtinGaloisDefsNs6 L t) : ℝ := if ∀ c ∈ N.1, b.1 (σ c) = b.1 c then b.tensor_liouville_prop_lem_2 N else 0

variable {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ}

def linear_recurrence_le_lem (e : Fin r → V) : Set V := {v | ∃ g : Fin r → Ω, (∀ i, g i ∈ N.1) ∧ v = ∑ i, g i • e i}

structure PolynomialRingsNs2126 (j : V ≃+ V') (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (ν' : ArtinGaloisDefsNs6 L t → V' → ℝ≥0) (e : Fin r → V) : Prop where
  core_arithmetic_exists_lem_1016 : ∃ c ∈ N.1, σ c ≠ c
  mvpoly_poly_eq_lem_416 : ∀ (c : Ω) v, j (c • v) = σ c • j v
  conj : ∀ b b', b.ConvexMeasureNs1152 σ b' → ∀ v, ν' b (j v) = ν b' v
  ind : LinearIndependent Ω e
  val_fld_1726 : MatrixLinearLocalNs ν (.span Ω (Set.range e))
  nat_deg_ne_zero_of_coeff_lem : WittSubspaceNs60 N ν e
  value : ∀ b, ∀ v ∈ linear_recurrence_le_lem N e, ∃ c ∈ N.1, ν b v = b.1 c

def core_arithmetic_eq_of_disjoint_lem (j : V ≃+ V') (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (ν' : ArtinGaloisDefsNs6 L t → V' → ℝ≥0) (e : Fin r → V) (b : ArtinGaloisDefsNs6 L t) :
    Set (V × V') :=
  {p | p.1 ∈ linear_recurrence_le_lem N e ∧ p.2 = j p.1 ∧ ν b p.1 ≤ 1 ∧ ν' b p.2 ≤ 1} ∪
    {p | p.1 ∈ Submodule.span Ω (Set.range e) ∧ p.2 ∈ Submodule.span Ω (Set.range (j ∘ e)) ∧
      (ν b p.1 ⊔ ν' b p.2 : ℝ≥0) ≤ Real.exp (-IsMatrixLinearMemPred78 N σ b)}

def matrixLinearDef_206 (j : V ≃+ V') (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (ν' : ArtinGaloisDefsNs6 L t → V' → ℝ≥0) (e : Fin r → V) (b : ArtinGaloisDefsNs6 L t) :
    V × V' → ℝ≥0 := expDef_2 b.1 (core_arithmetic_eq_of_disjoint_lem N σ j ν ν' e b)

def both (Ω : Type) [Field Ω] [Module Ω V] [Module Ω V'] (j : V ≃+ V') (e : Fin r → V) : Submodule Ω (V × V') :=
  (Submodule.span Ω (Set.range e)).prod (.span Ω (Set.range (j ∘ e)))

def IsMatrixLinearPropPred82 (p : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω) (_ : CoreArithmeticNs172 L t) (_ : Ω ≃ₐ[L⟮t⟯] Ω)
    (V V' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] (r : ℕ) (_ : V ≃+ V')
    (_ : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (_ : ArtinGaloisDefsNs6 L t → V' → ℝ≥0), (Fin r → V) → Prop) : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t → ∀ (N : CoreArithmeticNs172 L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω)
    (V V' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] (r : ℕ) (j : V ≃+ V') ν ν'
    (e : Fin r → V), PolynomialRingsNs2126 N σ j ν ν' e → p L Ω t N σ V V' r j ν ν' e

end Arithmetic2.CoreArithmeticNs3662.Pair
