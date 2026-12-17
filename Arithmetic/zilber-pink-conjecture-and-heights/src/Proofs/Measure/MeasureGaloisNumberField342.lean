module
public import Proofs.Measure.MeasureGaloisNumberField286
public import Proofs.Measure.MeasureGaloisNumberField304
public import Proofs.Measure.MeasureGaloisNumberField372
public import Proofs.Measure.MeasureGaloisNumberField367
public import Proofs.Measure.MeasureIntegralGalois24
public import Proofs.Measure.MeasureGaloisNumberField273

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2624
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {ν : Type} [Fintype ν] [DecidableEq ν]

abbrev aux_sym_1782 (x y : ν) : Type := {γ : ν // γ ≠ x ∧ γ ≠ y}

def aux_sym_6703 (x y : ν) (hxy : x ≠ y) : Option (aux_sym_1782 x y ⊕ Unit) ≃ ν where
  toFun := fun i => i.elim x (Sum.elim Subtype.val fun _ => y)
  invFun := fun γ => if h : γ = x then none else if h' : γ = y then some (.inr ()) else some (.inl ⟨γ, h, h'⟩)
  left_inv := by
    rintro (_ | (⟨γ, h, h'⟩ | ⟨⟩))
    · simp
    · simp [h, h']
    · simp [hxy.symm]
  right_inv := by
    intro γ
    by_cases h : γ = x
    · simp [h]
    · by_cases h' : γ = y
      · subst h'; simp [hxy.symm]
      · simp [h, h']

abbrev auxDef_7490 (aux_sym_4014 : ν → ℕ) (x y : ν) : aux_sym_1782 x y ⊕ Unit → ℕ := Sum.elim (fun γ => aux_sym_4014 γ.1) fun _ => aux_sym_4014 y

instance h_step_23545 (aux_sym_4014 : ν → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)] (x y : ν) : ∀ i, NeZero (auxDef_7490 aux_sym_4014 x y i)
  | .inl γ => inferInstanceAs (NeZero (aux_sym_4014 γ.1))
  | .inr _ => inferInstanceAs (NeZero (aux_sym_4014 y))

abbrev auxDef_5664 (w : AuxNs1686 L) (aux_sym_4014 : ν → ℕ) (x y : ν) : Type := ∀ γ : aux_sym_1782 x y, aux_sym_8728 w.D (aux_sym_4014 γ.1)

variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)]

def algHomNnrealDef_12 {c : ℕ} (x y : ν) (hxy : x ≠ y) (X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)) (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (τ : L ≃ₐ[ℚ] L) (aux_sym_998 : ℝ)
    (aux_sym_7877 : AuxNs4655 w sc g c (aux_sym_1782 x y) Unit (auxDef_5664 w aux_sym_4014 x y) (aux_sym_8728 w.D (aux_sym_4014 y)) (aux_sym_4014 x) (auxDef_7490 aux_sym_4014 x y)) :
    Prop :=
  aux_sym_7877.τ = τ ∧ aux_sym_7877.aux_sym_998 = aux_sym_998 ∧ aux_sym_7877.X = X x ∧ (aux_sym_7877.T₀ = fun o (γ : aux_sym_1782 x y) => X γ.1 o) ∧ aux_sym_7877.T₁ = X y ∧
    aux_sym_7877.U (.inr ()) = X y ∧ (∀ γ, aux_sym_7877.U (.inl γ) = X γ.1) ∧ ∀ i, aux_sym_7877.a i = a (aux_sym_6703 x y hxy i.1, i.2)

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2624
