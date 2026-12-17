import Proofs.General.AuxLemmas498
import Proofs.MvPolynomial.MvpolyMatrixComplex28
import Proofs.MvPolynomial.MvpolyMatrixComplex24
import Proofs.Finset.ExpFinsetCardEq2
import Proofs.MvPolynomial.MvpolyMatrixComplexIff
import Proofs.Matrix.MatrixDetLinearMap13
import Proofs.MvPolynomial.MvpolyMatrixDetMem5

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620.C
open aux_sym_9078 aux_sym_9078.aux_sym_5475 aux_sym_9078.AuxNs20 aux_sym_9078.AuxNs20.aux_sym_1701 Matrix MvPolynomial Filter Topology
variable {g : ℕ}

theorem aux_lem_7228 (h_step_3116 : mvpolyComplexNormDef_13) (aux_sym_4323 : AuxNs3786.auxDef_8018) (aux_sym_5948 : complexDef_634) (aux_sym_725 : aux_sym_8014) : AuxNs539 := by
  classical
  rintro g M b - hb ⟨I, _, _, L, K, τ, s, c1, c2, aux_sym_10146, aux_sym_10046, aux_sym_4544, aux_sym_6327, aux_sym_6317, aux_sym_4986⟩ δ e V he ⟨𝒢, aux_sym_10825, rfl⟩ T S v hT hS hc
  have al := AuxNs6402.A.aux_lem_12351
  obtain ⟨F, f1, f2⟩ := mvpoly_complex_eq_zero_lem_10 𝒢
  obtain ⟨c, aux_sym_5336, aux_sym_5555⟩ := aux_decl_445 (g := g)
  obtain ⟨X, x1, aux_sym_9368, aux_sym_9616, aux_sym_647, aux_sym_3929⟩ := aux_sym_373 al δ e (aux_eq_lem_5002 _ _ ▸ hb)
  have aux_sym_4960 : ∀ t, sym (aux_sym_1184 (τ t)) = τ t := fun t => aux_eq_lem_13595 (aux_sym_4544 t).1.1
  have hs : ∀ t, aux_sym_1184 (τ t) ∈ aux_sym_7103 g := fun t => show sym _ ∈ aux_sym_5808 g from (aux_sym_4960 t).symm ▸ (aux_sym_4544 t).1
  have cd : Fintype.card (aux_sym_2563 g) = 16 * g ^ 4 := by simp; ring
  choose k aux_sym_3657 aux_sym_9236 using fun n : F => (aux_sym_10825 n.1 (f1 n.2)).1
  choose! tt ht using fun p hp => aux_sym_6327 p (hS p hp).2.1
  obtain ⟨_, a1, _, a2, a3⟩ := aux_decl_297 (φ := fun (n : F) z => eval (aux_sym_9136 M (sym z)) n.1) (cf := fun l a z => eval z (c l a))
    aux_lem_31006 al aux_sym_4323 K (y := fun t => aux_sym_1184 (τ t)) (continuous_pi fun p => aux_sym_10146.matrix_elem _ _)
    (fun t t' h => aux_sym_10046 ((aux_sym_4960 t).symm.trans ((congrArg sym h).trans (aux_sym_4960 t'))))
    (fun n t => (AnalyticOnNhd.eval_mvPolynomial n.1 _ trivial).comp (analyticAt_pi_iff.2 fun i =>
      (aux_sym_5948 g fun j => ((i j : ℕ) : ℚ) / M).1.1 _ (hs t))) (fun l a t => AnalyticOnNhd.eval_mvPolynomial _ _ trivial)
    (u := ∑ n : F, fun t => ‖eval (fun i => s t * aux_sym_9136 M (τ t) i) n.1‖ ^ 2) (sum_mem fun n _ => (al.1 I L 0 _).1 X aux_sym_9368
      ((h_step_3116 I L _ 0 _ 0).2.2.1 ((h_step_3116 I L b δ 0 0).2.2.2.1 _ _ n.1 aux_sym_4986 ((aux_sym_9236 n).totalDegree_le.trans (aux_sym_3657 n)))).2.2.2.1)
    (fun t => by rw [Finset.sum_apply]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) (fun t => by
      rw [Finset.sum_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
      refine forall_congr' fun n => ?_
      rw [aux_lem_5346 (aux_sym_9236 n), aux_sym_4960]
      simp [(aux_sym_4544 t).2])
    (fun l a => (h_step_3116 I L b 4 0 0).2.2.2.1 _ (fun (p : aux_sym_6959 g) t => τ t p.1.1 p.1.2) (c l a) (fun p => aux_sym_6317 _ _) (aux_sym_5336 l a)) aux_sym_9616
    (c2 _ .inr X (by omega) (by rw [Fintype.card_sum, cd]; omega)) hT (S.image tt) (fun t a => v (τ t) a.1 a.2)
    (Finset.forall_mem_image.2 fun p hp => by
      rw [aux_sym_5555, aux_sym_4960, ht p hp]
      exact ⟨fun n => (hS p hp).1.2 _ (f1 n.2), (complex_iff_lem_73 _ _).1 (hS p hp).2.2.1, fun a => (hS p hp).2.2.2 _ _⟩) (by
      rw [Finset.card_image_of_injOn fun p hp q hq h => (ht p hp).symm.trans ((congrArg τ h).trans (ht q hq)), cd, aux_sym_3929,
        ← aux_eq_lem_5002]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT (one_div_le_one_div_of_le
        (Nat.cast_pos.2 he) (Nat.cast_le.2 aux_sym_647))) (Nat.cast_nonneg _)).trans_lt hc)
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 a1
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 a2
  have := aux_lem_10816 (Q := fun d σ => (∀ P ∈ 𝒢, eval (aux_sym_9136 M σ) P = 0) ∧ aux_sym_7328 (aux_decl_635 d) (aux_sym_604 σ))
    (fun d z h => ⟨f2 _ h.1, (aux_sym_5555 d z).1 h.2⟩) ((aux_sym_725 g).1.mem_nhds (hs _)) a3
  rw [aux_sym_4960, ht p hp, ht q hq] at this
  exact ⟨p, hp, q, hq, complex_dist_eq_lem_3 _ _ _ this⟩

end aux_sym_3620.C
