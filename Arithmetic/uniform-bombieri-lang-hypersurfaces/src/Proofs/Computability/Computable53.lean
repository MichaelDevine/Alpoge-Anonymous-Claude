module
public import Proofs.MvPolynomial.MvpolyPolyMatrix48

@[expose] public section

namespace aux_sym_5167.V.aux_sym_7037

private theorem computable_lem_639 {G f g : ℕ → ℕ} (hG : Computable G) (hf : Computable f)
    (hg : Computable g) : Computable fun b => G^[f b] (g b) :=
  (Computable.nat_rec hf hg (hG.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun b => by
    induction f b <;> simp [*, -Function.iterate_succ, Function.iterate_succ']

theorem aux_sym_1529 : computableDef_3 := fun _ hG =>
  computable_lem_639 hG (computable_lem_639 hG (Computable.const 99) Computable.id) Computable.id

end aux_sym_5167.V.aux_sym_7037
