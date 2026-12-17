module
public import Proofs.Measure.MeasureGaloisNumberField367
public import Proofs.Galois.GaloisNumberFieldDist27
public import Proofs.Galois.GaloisNumberFieldNnrealEq8
public import Proofs.ZMod.ZmodFinsetCard35
public import Proofs.Measure.MeasureFinsetCard2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs5569
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem of_nnreal_lem_28 (w : AuxNs1686 L) (p : aux_sym_360 L) {ν : Type} [Fintype ν] [DecidableEq ν] {aux_sym_4014 : ν → ℕ}
    [∀ γ, NeZero (aux_sym_4014 γ)] (X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)) (hX : AuxNs2909 fun o γ => X γ o) {κ : Type} [Fintype κ]
    (pos : κ → ν) (hpos : Function.Injective pos) (s : κ → ℝ≥0) :
    AuxNs6591 w.toAuxStruct6 (aux_sym_4646 w.W (fun α => auxDef_7175 p (X (pos α))) s) := by
  classical
  let r : (∀ γ, aux_sym_8728 w.D (aux_sym_4014 γ)) →+ (∀ α : κ, aux_sym_8728 w.D (aux_sym_4014 (pos α))) :=
    { toFun := fun y α => y (pos α)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hr : Function.Surjective r := by
    intro z
    refine ⟨fun γ => if h : ∃ α, pos α = γ then h.choose_spec ▸ z h.choose else 0, ?_⟩
    funext α
    have key : ∀ β (e : pos β = pos α), (e ▸ z β : aux_sym_8728 w.D (aux_sym_4014 (pos α))) = z α := by
      intro β e
      obtain rfl := hpos e
      rfl
    show (if h : ∃ β, pos β = pos α then h.choose_spec ▸ z h.choose else 0) = z α
    rw [dif_pos ⟨α, rfl⟩]
    exact key _ _
  have hU : AuxNs2909 fun o (α : κ) => X (pos α) o := hX.comp (aux_lem_30302 r hr)
  have hI : AuxNs2970 fun α => X (pos α) := (aux_iff_lem_1763.mp hU).2
  have hC : AuxNs2970 fun α => auxDef_7175 p (X (pos α)) :=
    aux_lem_30452 hI (fun _ x => p.1.ι (aux_sym_1850 (w.aux_decl_33 1) x))
  exact of_nnreal_lem_165 (h := w.toAuxStruct6) _ hC s

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs5569
