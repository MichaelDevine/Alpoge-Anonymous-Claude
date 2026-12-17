module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs16

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2624

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace aux_sym_10159

variable {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {aux_sym_3172 : ℝ} {Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172}
  {X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : AlgHomNnrealCardStruct K aux_sym_4014 a aux_sym_3172 Λ X x y lo hi pos α₀ lo' hi'} {h_step_44466 : L ≃ₐ[ℚ] L} (aux_sym_5701 : AuxNs634 I h_step_44466)

theorem aux_eq_lem_3027 : aux_sym_5701.aux_decl_79 aux_sym_5701.D.c₀ = aux_sym_5701.aux_sym_10096.aux_sym_283 X := by
  have hX : aux_sym_5701.D.aux_sym_3073 aux_sym_5701.D.c₀ = X x := by
    funext o
    have h0 : aux_sym_5701.D.ul aux_sym_5701.D.c₀ = 0 := aux_sym_5701.D.fld_1501
    show auxDef_3892 _ (aux_sym_5701.D.aux_sym_7877.X o) (aux_sym_5701.D.ul aux_sym_5701.D.c₀ * _) = X x o
    rw [h0, zero_mul, aux_sym_5701.hD.2.2.1]
    funext j
    simp [auxDef_3892, zmodDef_268]
  show aux_sym_5701.aux_sym_10096.aux_sym_283 (Function.update X x (aux_sym_5701.D.aux_sym_3073 aux_sym_5701.D.c₀)) = aux_sym_5701.aux_sym_10096.aux_sym_283 X
  rw [hX, Function.update_eq_self]

end aux_sym_10159

end aux_sym_9833.Field.AuxNs305.AuxNs6869
