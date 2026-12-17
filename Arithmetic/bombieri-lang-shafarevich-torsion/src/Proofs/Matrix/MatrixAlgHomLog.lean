import Proofs.General.AuxDefs2
import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule
set_option autoImplicit false

namespace aux_sym_7646.K
open Set Matrix aux_sym_9017

theorem AuxNs5154 : AuxStruct310 → aux_sym_368 := fun o k E _ _ _ _ n z _ μ X _ b l m x π h_step_47251 tm h sl => by
  have := aux_sym_7755 k E
  have T := o.tensor E _ _ X.A _ b Unit (fun _ => ()) (fun _ => 0) m (fun _ => ()) π (fun _ _ _ u => absurd rfl u) (fun _ s S u w => sl s S u fun i y => absurd trivial y) h_step_47251 fun _ _ => rfl
  obtain ⟨I₀, i0⟩ := Function.ne_iff.1 h_step_47251
  have : Nonempty (Fin m → Fin n) := ⟨I₀⟩
  have f1 : (Function.support fun p => Real.log (⨆ I, X.A.v p (aux_sym_47 (X.co z p) (X.A.e p ∘ π) I))).Finite :=
    (b.2.union ((finite_iUnion fun I => X.A.fin (π I)).union (X.A.fin (π I₀)⁻¹))).subset fun p u => by_contra fun y => u (by
      have y2 : X.A.v p (X.A.e p (π I₀)⁻¹) ≤ 1 := not_lt.1 fun w => y (.inr (.inr w))
      rw [map_inv₀, map_inv₀, inv_le_one₀ ((X.A.v p).pos ((map_ne_zero _).2 i0))] at y2
      show Real.log _ = 0
      rw [(((o.loc _ _ Unit Unit (X.A.v p) (X.A.aux_sym_2268 p)).1 _ 0 1).1 (by_contra fun w => y (.inl w))).2.2, le_antisymm (ciSup_le (f := fun I => X.A.v p ((X.A.e p ∘ π) I)) fun I => not_lt.1 fun w => y (.inr (.inl (mem_iUnion.2 ⟨I, w⟩))))
        (y2.trans (le_ciSup (f := fun I => X.A.v p ((X.A.e p ∘ π) I)) (Finite.bddAbove_range _) I₀)), Real.log_one])
  have f2 : (Function.support fun p => Real.log (⨆ i, X.A.v p (algebraMap E _ (aux_sym_4033.aux_sym_62 x i)))).Finite := by_contra fun y => h.ne' (finsum_of_infinite_support y)
  rw [Finset.sum_const_zero, aux_decl_830, ← finsum_neg_distrib] at T
  refine not_le.2 h (le_trans (finsum_le_finsum f2 (f1.subset fun p u => neg_ne_zero.1 u) fun p => ?_) T)
  obtain ⟨I, e⟩ := exists_eq_ciSup_of_finite (f := fun I => X.A.v p (aux_sym_47 (X.co z p) (X.A.e p ∘ π) I))
  obtain ⟨j, e'⟩ := exists_eq_ciSup_of_finite (f := fun i => X.A.v p (algebraMap E _ (aux_sym_4033.aux_sym_62 x i)))
  have p1 : 0 < X.A.v p (aux_sym_47 (X.co z p) (X.A.e p ∘ π) I) := not_le.1 fun y => (map_ne_zero (X.A.e p)).2 i0 (by
    have := (o.fld_2742 _ _ m 0 0 (X.co z p)⁻¹ (X.co z p) (X.A.e p ∘ π))
    rw [nonsing_inv_mul _ (b.1 p).isUnit, this.2.1, show aux_sym_47 (X.co z p) (X.A.e p ∘ π) = 0 from funext fun J => (X.A.v p).nonpos_iff.1
      ((le_ciSup (f := fun I => X.A.v p (aux_sym_47 (X.co z p) (X.A.e p ∘ π) I)) (Finite.bddAbove_range _) J).trans (e.ge.trans y))] at this
    exact (congrFun this.1 I₀).trans (by simp [aux_sym_47]))
  have p2 : 0 < X.A.v p (algebraMap E _ (aux_sym_4033.aux_sym_62 x j)) := lt_of_lt_of_le (by simp [aux_sym_4033.aux_sym_62])
    ((le_ciSup (f := fun i => X.A.v p (algebraMap E _ (aux_sym_4033.aux_sym_62 x i))) (Finite.bddAbove_range _) 0).trans e'.ge)
  show Real.log _ ≤ -Real.log _
  rw [← e, ← e', ← Real.log_inv, Real.log_le_log_iff p2 (inv_pos.2 p1), ← one_div, le_div_iff₀ p1]
  obtain ⟨u, i, D, s, g1, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654, -⟩ := (X.germ p).frame
  have a : aux_sym_47 (X.co z p) (X.A.e p ∘ π) I = s ^ wt I i * algebraMap E _ (aux_decl_828 π fun t a => D (I t) (z a)) := by
    simp only [aux_sym_47, aux_decl_828, AuxNs157.co, of_apply, aux_sym_10718, X.emb, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, one_pow, mul_one, wt, map_sum, map_mul, map_prod, Finset.mul_sum,
      Function.comp_apply]
    exact Finset.sum_congr rfl fun J _ => by ring
  have c : (X.O p).valuation (aux_sym_4033.aux_sym_62 x j) ≤ ht x (X.O p) := Fin.cases ((map_one _).trans_le (le_max_left _ _)) (fun j => (aux_le_lem_10472 _ x j).trans (le_max_right _ _)) j
  have := ((X.germ p).val (aux_sym_4033.aux_sym_62 x j * _) 1).2 ((map_mul _ _ _).trans_le ((mul_le_mul' c (tm _ u i D g1 g2 aux_sym_8244 I)).trans_eq ((mul_inv_cancel₀ (aux_lt_lem_574 x _).ne').trans (map_one _).symm)))
  simp only [map_mul, map_pow, map_one] at this
  rw [a, map_mul, map_pow, mul_comm (_ ^ _)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (aux_sym_1654 _) ((X.A.v p).nonneg _)) p2.le).trans this

end aux_sym_7646.K
