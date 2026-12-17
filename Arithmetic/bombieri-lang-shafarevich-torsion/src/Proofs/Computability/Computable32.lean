module
public import Proofs.NumberField.NumberFieldComputableCard


@[expose] public section

namespace AuxNs3019

private theorem computable_lem_692 (a b : ℕ) : Computable fun n : ℕ => a * n + b :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const a) Primrec.id)
    (Primrec.const b)).to_comp

private theorem computable_lem_65 {A : ℕ → ℕ → ℕ} (hA : Computable₂ A) {f g : ℕ → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable₂ fun d m => f (A d (g m)) :=
  hf.comp (hA.comp Computable.fst (hg.comp Computable.snd))

theorem aux_lem_13270 : computableDef_55 := by
  intro A hA
  have hs : Computable szpiroIndex_2 := (computable_lem_692 36 40).of_eq fun _ => rfl
  have hf : Computable aux_sym_1522 := (computable_lem_692 3 7).of_eq fun _ => rfl
  have h1 : Computable₂ (auxDef_13226 A) := by
    have := computable_lem_65 hA (computable_lem_692 7 84) hs
    refine this.of_eq ?_
    intro p
    simp only [auxDef_13226]
    ring
  have h2 : Computable₂ (szpiroFieldSharpConst_2 A) :=
    computable_lem_65 hA (computable_lem_692 7 72) hs
  have h3 : Computable₂ (auxDef_5952 A) := by
    have := computable_lem_65 hA (computable_lem_692 2 24) hf
    refine this.of_eq ?_
    intro p
    simp only [auxDef_5952]
    ring
  have h4 : Computable₂ (auxDef_11739 A) :=
    computable_lem_65 hA (computable_lem_692 2 15) hf
  refine ⟨h1, h2, h3, h4, ?_⟩
  exact ((computable_lem_692 7 84).comp (hA.comp Computable.id (Computable.const 40))).of_eq
    fun d => by simp only [id_eq, auxDef_8322, auxDef_13226, szpiroIndex_2]; ring

end AuxNs3019
