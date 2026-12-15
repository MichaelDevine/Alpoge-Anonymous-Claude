import Proofs.MatrixLinear.CoreArithmeticNs3214MatrixLinearNs696
import Proofs.CoreArithmetic.MatrixLinearNs1486MatrixLinearEq

set_option autoImplicit false

namespace ProjectiveVarieties.CoreArithmeticNs3214

theorem core_arithmetic_eq_lem_7034 : IsMatrixLinearMemPred6 → IsMatrixLinearExistsPred6 → IsContEqPred := by
  intro matrix_linear_eq_lem_7212 tr B _ _ _ S₀ _ _ P₀ O S _ _ P x x' e e' r b b₀ F fr h_step_hyp_40608 j
  have T := fun t ht => (tr (S t) (P t) S₀ P₀ (e t) (e' t) r r (b t) b₀ (F.pack t ht) F.val_fld_2256 (F.iso t ht) (fr t ht) h_step_hyp_40608).2.2.2.2.2.2.1 j
  have K := fun t ht => (matrix_linear_eq_lem_7212 (S t) (P t) (F.pack t ht).1).2.2.2.2
  refine MatrixLinearNs1486.cont_eq_lem O P₀.σ (fun t => sumDef_32 (e t) (e' t) (P t).σ) _ (b₀ j) F.cont
    (fun s hs => ⟨_, sq_nonneg _, MatrixLinearNs1486.norm_le_lem_262 P₀.σ (P s).σ (e s) (e' s) (F.iso s hs).right (F.iso s hs).Q (K s hs).1⟩) fun s hs t ht => ?_
  obtain ⟨_, _, -, h1⟩ := (T t ht).1
  obtain ⟨_, h2, h3⟩ := (T s hs).2 _ (K s hs).2.1
  exact MatrixLinearNs1486.matrix_linear_eq_zero_lem_1342 P₀.d P₀.σ F.val_fld_2256.1.prop_fld_1966 h1 h2 h3

end ProjectiveVarieties.CoreArithmeticNs3214
