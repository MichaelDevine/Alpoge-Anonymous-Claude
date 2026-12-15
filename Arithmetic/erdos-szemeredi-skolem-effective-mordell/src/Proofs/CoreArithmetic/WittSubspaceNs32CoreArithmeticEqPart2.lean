module

public import Proofs.WittSubspace.WittSubspaceNs32PrimeEqPred126

@[expose] public section

namespace Arithmetic2.CurveReduction.WittSubspaceNs32

open Polynomial

private lemma core_arithmetic_eq_lem_4508 {k K : Type} [Field k] [Field K] [Algebra k K] (x : K)
    (L : List k) : aeval x (wittSubspaceDef_916 L) = (L.map fun b => x - algebraMap k K b).prod := by
  simp [wittSubspaceDef_916, map_list_prod, Function.comp_def]

theorem abs_ne_zero_lem_40 : IsWittSubspaceEqPred1320 := by
  intro hconst k K _ _ _ R x B hR L G hL
  induction L generalizing G with
  | nil => simpa [wittSubspaceDef_916, absDef_324] using hR.reg G 1 (by simp)
  | cons b L ih =>
    have hxb : x - algebraMap k K b ≠ 0 :=
      sub_ne_zero.2 fun h => hR.transcendental (h ▸ isAlgebraic_algebraMap b)
    have hG : aeval x G = (x - algebraMap k K b) * aeval x (G /ₘ (X - C b)) +
        algebraMap k K (G.eval b) := by
      conv_lhs => rw [← modByMonic_add_div G (X - C b), modByMonic_X_sub_C_eq_C_eval]
      simp [add_comm]
    have hsplit : aeval x G / aeval x (wittSubspaceDef_916 (b :: L)) =
        aeval x (G /ₘ (X - C b)) / aeval x (wittSubspaceDef_916 L) +
          G.eval b • (aeval x (wittSubspaceDef_916 (b :: L)))⁻¹ := by
      rw [hG, add_div, Algebra.smul_def, ← div_eq_mul_inv, core_arithmetic_eq_lem_4508, core_arithmetic_eq_lem_4508,
        List.map_cons, List.prod_cons, mul_div_mul_left _ _ hxb]
    have matrix_linear_le_lem_796 := hconst k K R x B hR (b :: L) (List.cons_ne_nil _ _) hL
    rw [hsplit, map_add, map_smul, ih _ fun c hc => hL c (List.mem_cons_of_mem b hc),
      core_arithmetic_eq_lem_4508, matrix_linear_le_lem_796]
    cases L with
    | nil => simp [absDef_324]
    | cons c L => simp [absDef_324]

end Arithmetic2.CurveReduction.WittSubspaceNs32
