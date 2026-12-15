module
public import Proofs.PolynomialRings.EffectiveFormCoreArithmeticNs3170

@[expose] public section

namespace Arithmetic2.V.EffectiveForm

private theorem computable_eq_lem_994 {G f g : ℕ → ℕ} (hG : Computable G) (hf : Computable f)
    (hg : Computable g) : Computable fun b => G^[f b] (g b) :=
  (Computable.nat_rec hf hg (hG.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun b => by
    induction f b <;> simp [*, -Function.iterate_succ, Function.iterate_succ']

theorem linear_recurrence_eq_lem_118 : IsComputableEqPred2 := fun _ hG =>
  computable_eq_lem_994 hG (computable_eq_lem_994 hG (Computable.const 99) Computable.id) Computable.id

end Arithmetic2.V.EffectiveForm
