module
public import Proofs.NumberField.NumberFieldMvpolyPoly86
public import Mathlib.Computability.Partrec

@[expose] public section

namespace AuxNs3019.AuxNs1893

private theorem computable_lem_639 {G : ℕ → ℕ} (hG : Computable G) :
    Computable fun p : ℕ × ℕ => G^[p.1] p.2 := by
  refine (Computable.nat_rec (g := Prod.snd) (h := fun _ q => G q.2) Computable.fst
    Computable.snd (hG.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun ⟨n, b⟩ => ?_
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg G ih).trans (Function.iterate_succ_apply' G n b).symm

theorem aux_lem_23801 : computableDef_192 := by
  intro G hG
  have hI := computable_lem_639 hG
  exact ⟨fun k => hI.comp ((Computable.const _).pair Computable.id),
    hI.comp ((hI.comp ((Computable.const 99).pair Computable.id)).pair Computable.id)⟩

end AuxNs3019.AuxNs1893
