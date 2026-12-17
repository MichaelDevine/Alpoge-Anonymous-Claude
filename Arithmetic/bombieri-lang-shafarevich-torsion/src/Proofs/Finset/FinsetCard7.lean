import Proofs.NumberField.NumberFieldMatrixDet2
import Proofs.Polynomial.PolyMatrixDetEq10
set_option autoImplicit false

open aux_sym_3085.PolyMatrixNs in
theorem aux_sym_3085.P.aux_lem_453 (ex : aux_sym_3085.auxDef_11769) : aux_sym_3085.detLogFinsetDef := by
  intro ι Z _ y S p v r k a t g z z' P P' ϖ I aux_sym_1303 aux_sym_3129 hS d d' sp hP h0 h1 cl fr
  have aux_sym_2268 := aux_sym_1303.2.1
  obtain ⟨θ, h_step_23852, ξ, h_step_32073, h⟩ := aux_sym_4382 aux_sym_2268 (aux_sym_262 t y) P P' hP (aux_ne_zero_lem_137 aux_sym_3129 t) (Sum.elim z z') h0 h1
  have q := fun i => h (.inl i) _ _ rfl rfl
  have q' := fun i => h (.inr i) _ _ rfl rfl
  simp only [Sum.elim_inl, Sum.elim_inr] at q q'
  have u : ∀ i, z i ∈ S ∧ (θ ^ a) (z i) ≠ 0 := fun i => ⟨(hS i).1, pow_ne_zero a (q i).1⟩
  have u' : ∀ i, z' i ∈ S ∧ (θ ^ a) (z' i) ≠ 0 := fun i => ⟨(hS i).2, pow_ne_zero a (q' i).1⟩
  obtain ⟨M, T, inj, e⟩ := matrix_finrank_ne_zero_of_det_lem aux_sym_3129 u d sp (aux_lem_8890 h_step_23852 a) (aux_lem_8890 h_step_32073 a)
  have w : ∀ x, v ((ξ ^ a) x / (θ ^ a) x) = v (ξ x / θ x) ^ a := fun x => by
    rw [Pi.pow_apply, Pi.pow_apply, ← div_pow, map_pow]
  have p0 := v.pos h0
  have aux_sym_3389 := pow_pos p0 a
  have lo : ∀ i, v ϖ ^ a ≤ v ((ξ ^ a) (z i) / (θ ^ a) (z i)) := fun i => by
    rw [w]
    exact pow_le_pow_left₀ p0.le (q i).2.1 a
  have f := ex v r (aux_sym_3085.aux_sym_332 k y S) _ _ M T _ _ ((v ϖ ^ a) ^ (r - I.card)) ((v ϖ ^ a) ^ aux_sym_3085.aux_sym_332 k y S) d d' inj
    (fun i => v.pos_iff.1 (aux_sym_3389.trans_le (lo i))) (e z u) (e z' u') (pow_pos aux_sym_3389 _) fun J aux_sym_5952 =>
      ⟨aux_sym_10405 aux_sym_3389.le (pow_le_one₀ p0.le h1.le) lo (fun i m => by
        have aux_sym_3759 := mul_pos (aux_decl_287 (v := v) (fr i m).1) (aux_decl_287 (v := v) (fr i m).2.1)
        rw [w]
        exact one_le_pow₀ ((q i).2.2.2 aux_sym_3759 (aux_sym_3399 aux_sym_3759 (fr i m).2.2))) J, by
        rw [← aux_sym_5952, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun i _ => by
          rw [w]
          exact pow_le_pow_left₀ (v.nonneg _) ((q' i).2.2.1 (cl i)) a⟩
  have c : I.card ≤ r := I.card_le_univ.trans_eq (Fintype.card_fin r)
  rw [aux_sym_3085.wt, if_pos aux_sym_2268, Real.log_one] at f
  simp only [Real.log_pow, Nat.cast_sub c] at f
  linarith
