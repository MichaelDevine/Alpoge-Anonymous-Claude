module
public import Proofs.Measure.MeasureGaloisNumberFieldExists25

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs30
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem aux_eq_lem_5737 {q q' : ℕ} (h : q = q') {A : aux_sym_1797 → aux_sym_8728 w.D q} {B : aux_sym_1797 → aux_sym_8728 w.D q'} (hAB : HEq A B) :
    w.algHomDef_175 1 A = w.algHomDef_175 1 B := by
  subst h
  rw [eq_of_heq hAB]

open aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2624 in
theorem of_alg_hom_nnreal_lem_3 {ν : Type} [Fintype ν] [DecidableEq ν] {c₂ : ℕ} {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)]
    (K : AuxNs3404 w c₂ cF sc g aux_sym_5427 σ p κ) {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hK : K.algHomNnrealDef_10 aux_sym_4014 a)
    {X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} (hX : AuxNs2909 fun o γ => X γ o) {x y : ν} {hxy : x ≠ y} {τ : L ≃ₐ[ℚ] L}
    {aux_sym_998 : ℝ} {aux_sym_7877 : AuxNs4655 w sc g c (aux_sym_1782 x y) Unit (auxDef_5664 w aux_sym_4014 x y) (aux_sym_8728 w.D (aux_sym_4014 y)) (aux_sym_4014 x) (auxDef_7490 aux_sym_4014 x y)}
    (h_step_49945 : algHomNnrealDef_12 x y hxy X a τ aux_sym_998 aux_sym_7877) {h_step_41724 : ν → ℕ} [∀ γ, NeZero (h_step_41724 γ)] (hK' : K.algHomNnrealDef_10 h_step_41724 a)
    (hQ : ∀ γ, γ ≠ x → h_step_41724 γ = aux_sym_4014 γ) {o : ℝ} (Λ' : w.AuxStruct302 sc ν h_step_41724 a o) (X' : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (h_step_41724 γ))
    (hX' : ∀ γ, AuxNs2909 (X' γ)) (h_step_26865 : ∀ γ, γ ≠ x → HEq (X' γ) (X γ)) :
    w.AuxNs6522 sc aux_sym_7877.a (fun α => α.elim (w.algHomDef_175 1 (X' x)) fun γ => w.algHomDef_175 1 (aux_sym_7877.U γ)) (Λ'.aux_sym_283 X') := by
  have hω : w.AuxStruct101 sc.ω := K.aux_sym_7415.2.2.1.2.1
  have h := AuxNs1686.AuxNs6522.aux_sym_89 w hω (aux_sym_6703 x y hxy).symm (fun i => (hK'.1 i).1) (Λ'.aux_lem_22392 hX')
  obtain ⟨-, -, -, -, -, hUy, h_step_21345, ha⟩ := h_step_49945
  have ha' : aux_sym_7877.a = fun i => a ((aux_sym_6703 x y hxy).symm.symm i.1, i.2) := funext ha
  have hV : (fun α : Option (aux_sym_1782 x y ⊕ Unit) => α.elim (w.algHomDef_175 1 (X' x)) fun γ => w.algHomDef_175 1 (aux_sym_7877.U γ)) =
      fun β => w.algHomDef_175 1 (X' ((aux_sym_6703 x y hxy).symm.symm β)) := by
    funext β
    rcases β with _ | (γ | ⟨⟩)
    · rfl
    · show w.algHomDef_175 1 (aux_sym_7877.U (.inl γ)) = w.algHomDef_175 1 (X' γ.1)
      rw [h_step_21345]
      exact (aux_eq_lem_5737 (hQ γ.1 γ.2.1) (h_step_26865 γ.1 γ.2.1)).symm
    · show w.algHomDef_175 1 (aux_sym_7877.U (.inr ())) = w.algHomDef_175 1 (X' y)
      rw [hUy]
      exact (aux_eq_lem_5737 (hQ y hxy.symm) (h_step_26865 y hxy.symm)).symm
  rw [ha', hV]
  exact h

end aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs30
