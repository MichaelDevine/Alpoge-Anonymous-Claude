module
public import Proofs.Measure.MeasureGaloisNumberFieldNe10

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs634.MeasureGaloisNs79

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_ne_lem_190 (w : AuxNs1686 L) {ν : Type} [Fintype ν] [DecidableEq ν] {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)]
    (X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)) (hX : AuxNs2909 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) (u : 𝓞 L) :
    ∃ g : auxDef_4947, aux_decl_574 g (X x) = w.auxDef_6287 1 (X x) (fun o => u * w.algHomDef_175 1 (X y) o) ∧
      ∀ γ, γ ≠ x → aux_decl_574 g (X γ) = X γ := by
  let Z : aux_sym_1797 → (∀ γ : {γ // γ ≠ x}, aux_sym_8728 w.D (aux_sym_4014 γ)) := fun o γ => X γ o
  have hsplit : AuxNs2909 (aux_sym_352 (X x) Z) := aux_lem_17925 hX (Equiv.piSplitAt x fun γ => aux_sym_8728 w.D (aux_sym_4014 γ))
  obtain ⟨h_step_27892, -, hind⟩ := aux_sym_3104.1 hsplit
  let e : (∀ γ : {γ // γ ≠ x}, aux_sym_8728 w.D (aux_sym_4014 γ)) → aux_sym_8728 w.D (aux_sym_4014 x) ≃ aux_sym_8728 w.D (aux_sym_4014 x) := fun z =>
    Equiv.addRight (zmodDef_268 (w.aux_decl_33 1) (aux_sym_4014 x) (u * aux_sym_1850 (w.aux_decl_33 1) (z ⟨y, hxy.symm⟩)))
  obtain ⟨g, hg1, hg2⟩ := aux_lem_23983 h_step_27892 hind e
  refine ⟨g, by rw [hg1]; rfl, fun γ hγ => ?_⟩
  funext o
  exact congrFun (congrFun hg2 o) ⟨γ, hγ⟩

theorem aux_lem_20924 (w : AuxNs1686 L) {ν : Type} [Fintype ν] [DecidableEq ν] {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)]
    (X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)) (hX : AuxNs2909 fun o γ => X γ o) (x : ν) : AuxNs2909 (X x) :=
  (aux_sym_3104.1 (aux_lem_17925 hX (Equiv.piSplitAt x fun γ => aux_sym_8728 w.D (aux_sym_4014 γ)))).1

theorem aux_eq_lem_6174 {w : AuxNs1686 L} (g : auxDef_4947) (y : w.W.M.F) : aux_sym_2804 (g • y) = aux_sym_2804 y := by
  have h := aux_sym_5245 g y y
  rw [aux_sym_2604, aux_sym_2604] at h
  exact (pow_left_inj₀ (aux_sym_6881 _) (aux_sym_6881 _) two_ne_zero).1 h

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs634.MeasureGaloisNs79
