import Proofs.Polynomial.PolyMatrixSubmodule6
import Proofs.Polynomial.PolyLinearMapComplex2

set_option autoImplicit false

namespace aux_sym_7646.aux_sym_8701

theorem aux_lem_27112 : algHomComplexListDef → linearMapComplexDef_35 := by
  intro pl B _ _ _ A _ _ _ n O N θ θ' mv k s hs
  obtain ⟨o, -, -, -, -, -, x, y, -⟩ := (pl A n (N s)).2.2.1 (mv.aux_sym_8744 s hs)
  have e : ∀ T : A, Polynomial.aeval T (∑ j ∈ Finset.range k, Lagrange.basis (Finset.range (n + 1)) (aux_sym_118 n) j) = aux_sym_4638 n k T := fun T => map_sum _ _ _
  refine (aux_sym_8971.aux_decl_80 (N := N) ((aux_sym_8971.aux_sym_378 (θ s) s).sub (aux_sym_8971.aux_sym_19 (θ' s) s)) ((mv.deriv s hs).congr_left fun t => ?_)
    (∑ j ∈ Finset.range k, Lagrange.basis (Finset.range (n + 1)) (aux_sym_118 n) j)).congr_left fun t => ?_
  · rw [aux_sym_8971.wt (mv.wt s hs _).1 (mv.wt s hs _).2]
  · obtain ⟨x0, x1, -⟩ := x _ (mv.wt s hs (t - s)).1
    obtain ⟨aux_sym_3129, aux_sym_2778, -⟩ := y _ (mv.wt s hs (t - s)).2
    rw [e, e, aux_sym_8971.aux_sym_299 (fun j => aux_sym_297 n j (N s)) _ _ o x0 x1 aux_sym_3129 aux_sym_2778 k (P := aux_sym_4638 n k (N s)) rfl]

end aux_sym_7646.aux_sym_8701
