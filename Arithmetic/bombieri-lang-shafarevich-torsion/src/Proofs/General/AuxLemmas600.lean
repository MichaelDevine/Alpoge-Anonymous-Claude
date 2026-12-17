import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly36
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrankEq4
set_option autoImplicit false

open aux_sym_3085.P.aux_sym_10430 in
theorem aux_sym_3085.P.aux_decl_212 (he : aux_sym_3085.auxDef_260) : aux_sym_3085.aux_sym_7685 := fun _ _ _ _ x y =>
  have : Algebra.IsAlgebraic ℚ aux_sym_3085.Q := AlgebraicClosure.isAlgebraic ℚ
  ⟨aux_sym_233 (h := @aux_sym_3085.ht) he x, fun x' ⟨_, n, e⟩ => e ▸ aux_sym_10448 (h := @aux_sym_3085.ht) he x' n, aux_sym_4629 (h := @aux_sym_3085.ht) he x, aux_sym_5630 (h := @aux_sym_3085.ht) he x y, aux_sym_6281 (h := @aux_sym_3085.ht) he x,
    aux_sym_6682 (h := @aux_sym_3085.ht) he x y, aux_sym_5035 (h := @aux_sym_3085.ht) he x y, fun a => aux_decl_292 (h := @aux_sym_3085.ht) he x fun p => a p.1 p.2⟩
