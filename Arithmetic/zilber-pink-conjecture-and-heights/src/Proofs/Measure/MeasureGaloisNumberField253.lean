module
public import Proofs.Measure.MeasureGaloisNumberField304
public import Proofs.Measure.MeasureGaloisNumberField354
public import Proofs.Galois.GaloisNumberFieldDist19

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs503
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

theorem of_alg_hom_nnreal_lem_19 {sc : AuxStruct286} {ν : Type} {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (aux_sym_4525 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ aux_sym_4525, a i = 0)
    (J : ∀ i : aux_sym_4525, w.AuxNs3805 sc i.1.2 (aux_sym_4014 i.1.1) (a i.1)) (hc : w.aux_sym_9065 ≤ sc.T) {o : ℝ}
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc.e * sc.T ^ 2 ≤ o) (γ : ν)
    {X : aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} (hX : AuxNs2909 X) :
    AuxNs3846 (w.algHomNnrealFinsetDef_3 aux_sym_4525 J γ X) := by
  have hC := w.toAuxStruct6.toExt.aux_lem_1820
  have h0 : AuxNs3846 (0 : w.W.M.F) := fun p _ => by simp
  have key : ∀ l : List w.W.M.F, (∀ x ∈ l, AuxNs3846 x) → AuxNs3846 (l.foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _; simpa using h0
    | cons y l ih =>
      intro hl
      simp only [List.foldr_cons]
      exact hC.2.1 _ _ (hl y List.mem_cons_self) (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
  unfold AuxNs1686.algHomNnrealFinsetDef_3 aux_sym_4518
  refine key _ fun x hx => ?_
  obtain ⟨τ', -, rfl⟩ := List.mem_map.1 hx
  split
  next h => exact (J ⟨(γ, τ'), h⟩).aux_sym_3123 X hX
  next => exact h0

end aux_sym_9833.Field.AuxNs305.AuxNs503
