import Proofs.Matrix.MatrixZmodPrime8

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058

private theorem eq_of_zmod_prime_lem_26 {p : ℕ} [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) {k : ℕ}
    {N : Fin (k + 2) → OnePoint (AlgebraicClosure (ZMod p))} (hN : Function.Injective N) (a b : W.M.F)
    (s : OnePoint (AlgebraicClosure (ZMod p))) :
    aux_decl_254 p N (Fin.cons a (Fin.cons b 0) : Fin (k + 2) → W.M.F) s = a ⊞₂ b := by
  classical
  have aux_sym_3145 : N 0 ≠ N 1 := hN.ne (by simp)
  unfold aux_decl_254
  refine (aux_sym_1256.eq_of_finset_lem_73 p _ s (N := {N 0, N 1}) ?_ ?_).trans ?_
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro w hw hw'
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'
    rw [hN.extend_apply]
    refine Fin.cases (fun h => absurd rfl h.1) (fun i h => ?_) v hw'
    exact Fin.cases (fun h' => absurd rfl h'.2) (fun j _ => rfl) i h
  · refine (aux_sym_1256.aux_eq_lem_6162 p _ s aux_sym_3145).trans ?_
    rw [hN.extend_apply, hN.extend_apply]
    rfl

private theorem dist_sum_le_of_zmod_lem {p : ℕ} [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) {k : ℕ}
    {N : Fin k → OnePoint (AlgebraicClosure (ZMod p))} (hN : Function.Injective N) (z z' : Fin k → W.M.F)
    (s : OnePoint (AlgebraicClosure (ZMod p))) :
    dist (aux_decl_254 p N z s) (aux_decl_254 p N z' s) ≤ ∑ v, dist (z v) (z' v) := by
  classical
  unfold aux_decl_254
  refine (aux_sym_1256.dist_sum_le_lem_6 p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hN.injOn]
  simp only [hN.extend_apply]

theorem aux_lem_17575 : zmodPrimeDistDef_7 := by
  intro p _ _ W k N u s hN
  have hK : Function.Injective (fun v => algHomZmodDef_7 (N v : ZMod p)) := fun v w h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  set u' : Fin (k + 2) → W.M.F := Fin.cons (u 0) (Fin.cons (u 1) 0)
  have h_step_16059 := eq_of_zmod_prime_lem_26 W hK (u 0) (u 1) (auxDef_5373 s)
  calc dist (aux_decl_254 p (fun v => algHomZmodDef_7 (N v : ZMod p)) u (auxDef_5373 s)) (u 0 ⊞₂ u 1)
      = dist (aux_decl_254 p (fun v => algHomZmodDef_7 (N v : ZMod p)) u (auxDef_5373 s))
          (aux_decl_254 p (fun v => algHomZmodDef_7 (N v : ZMod p)) u' (auxDef_5373 s)) := by rw [h_step_16059]
    _ ≤ ∑ v, dist (u v) (u' v) := dist_sum_le_of_zmod_lem W hK u u' _
    _ = ∑ v : Fin k, aux_sym_10020.aux_sym_2804 (u v.succ.succ) := by
      simp [Fin.sum_univ_succ, u', aux_sym_10020.aux_sym_2804]

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
