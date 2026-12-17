module
public import Proofs.Measure.MeasureIntegrableGalois3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace aux_sym_9833.Field.AuxNs4978
open aux_sym_4249 aux_sym_10020 AuxNs355

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem aux_lem_23350 {k : ℕ} (E : h.AuxNs4061 k) (p : 𝓞 L × 𝓞 L) (hp : p ≠ 0) :
    h.AuxNs1526 (E.aux_sym_228.aux_sym_347 ((p.1 : L), (p.2 : L))) := by
  classical
  have hq : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    intro h0
    apply hp
    have h1 : (p.1 : L) = 0 := congrArg Prod.fst h0
    have h2 : (p.2 : L) = 0 := congrArg Prod.snd h0
    exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)
  refine ⟨?_, fun a => ?_⟩
  · refine (E.toAuxStruct29.aux_lem_23067.image (fun b => b.aux_sym_347 ((p.1 : L), (p.2 : L)))).subset ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, (E.toAuxStruct29.aux_eq_lem_9634 _ a).symm⟩
  · rw [E.toAuxStruct29.aux_eq_lem_9634 _ a, E.toAuxStruct29.aux_eq_lem_8791 _ hq]
    exact AuxStruct26.AuxNs457.map _ (E.toAuxStruct29.aux_lem_23312 (fun v b => (E.fin v).2 b) _ _).1

end aux_sym_9833.Field.AuxNs4978
