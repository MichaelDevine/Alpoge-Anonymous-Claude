module

public import Proofs.WittVector.WittNumberFieldPlace9

@[expose] public section

namespace aux_sym_5167.aux_sym_3096.AuxNs150

open Polynomial

private lemma alg_hom_aeval_eq_of_list_lem {k K : Type} [Field k] [Field K] [Algebra k K] (x : K)
    (L : List k) : aeval x (polyListProdDef L) = (L.map fun b => x - algebraMap k K b).prod := by
  simp [polyListProdDef, map_list_prod, Function.comp_def]

theorem aux_lem_3943 : auxDef_11721 := by
  intro hconst k K _ _ _ R x B hR L G hL
  induction L generalizing G with
  | nil => simpa [polyListProdDef, polyListEvalDef] using hR.reg G 1 (by simp)
  | cons b L ih =>
    have hxb : x - algebraMap k K b ≠ 0 :=
      sub_ne_zero.2 fun h => hR.transcendental (h ▸ isAlgebraic_algebraMap b)
    have hG : aeval x G = (x - algebraMap k K b) * aeval x (G /ₘ (X - C b)) +
        algebraMap k K (G.eval b) := by
      conv_lhs => rw [← modByMonic_add_div G (X - C b), modByMonic_X_sub_C_eq_C_eval]
      simp [add_comm]
    have hsplit : aeval x G / aeval x (polyListProdDef (b :: L)) =
        aeval x (G /ₘ (X - C b)) / aeval x (polyListProdDef L) +
          G.eval b • (aeval x (polyListProdDef (b :: L)))⁻¹ := by
      rw [hG, add_div, Algebra.smul_def, ← div_eq_mul_inv, alg_hom_aeval_eq_of_list_lem, alg_hom_aeval_eq_of_list_lem,
        List.map_cons, List.prod_cons, mul_div_mul_left _ _ hxb]
    have aux_sym_3753 := hconst k K R x B hR (b :: L) (List.cons_ne_nil _ _) hL
    rw [hsplit, map_add, map_smul, ih _ fun c hc => hL c (List.mem_cons_of_mem b hc),
      alg_hom_aeval_eq_of_list_lem, aux_sym_3753]
    cases L with
    | nil => simp [polyListEvalDef]
    | cons c L => simp [polyListEvalDef]

end aux_sym_5167.aux_sym_3096.AuxNs150
