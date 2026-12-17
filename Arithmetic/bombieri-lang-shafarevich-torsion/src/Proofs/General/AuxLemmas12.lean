import Proofs.Matrix.MatrixFinrankSubmoduleDefs
import Proofs.Topology.ComplexInnerProdTendstoEqZero

set_option autoImplicit false

namespace aux_sym_7646.aux_sym_8701

theorem aux_lem_9017 : normDef_6 → auxDef_181 → continuousDef_3 := by
  intro aux_sym_5736 tr B _ _ _ S₀ _ _ P₀ O S _ _ P x x' e e' r b b₀ F fr h_step_35887 j
  have T := fun t ht => (tr (S t) (P t) S₀ P₀ (e t) (e' t) r r (b t) b₀ (F.pack t ht) F.fld_1002 (F.iso t ht) (fr t ht) h_step_35887).2.2.2.2.2.2.1 j
  have K := fun t ht => (aux_sym_5736 (S t) (P t) (F.pack t ht).1).2.2.2.2
  refine aux_sym_5752.aux_decl_22 O P₀.σ (fun t => aux_decl_454 (e t) (e' t) (P t).σ) _ (b₀ j) F.cont
    (fun s hs => ⟨_, sq_nonneg _, aux_sym_5752.norm_le_lem_68 P₀.σ (P s).σ (e s) (e' s) (F.iso s hs).right (F.iso s hs).Q (K s hs).1⟩) fun s hs t ht => ?_
  obtain ⟨_, _, -, h1⟩ := (T t ht).1
  obtain ⟨_, h2, h3⟩ := (T s hs).2 _ (K s hs).2.1
  exact aux_sym_5752.aux_sym_8686 P₀.d P₀.σ F.fld_1002.1.aux_sym_9194 h1 h2 h3

end aux_sym_7646.aux_sym_8701
