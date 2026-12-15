import Proofs.MatrixLinear.CanonicalHeightsSubmodule172
import Proofs.MatrixLinear.MatrixLinearNs124MatrixLinearMvpoly
set_option autoImplicit false

open CanonicalHeights.MatrixLinearNs124 in
theorem CanonicalHeights.P.tensor_liouville_lt_lem (ex : CanonicalHeights.IsMatrixDetLogNeZeroPred) : CanonicalHeights.DetSumStruct2 := by
  intro ι Z _ y S p v r k a t g z z' P P' ϖ I matrixLinearDef_184 sumDef_200 hS d d' sp hP h0 h1 cl fr
  have sum_le_lem_288 := matrixLinearDef_184.2.1
  obtain ⟨θ, h_mem_hyp_1884, ξ, h_step_hyp_36352, h⟩ := core_arithmetic_eq_lem_9912 sum_le_lem_288 (polynomial_rings_eq_lem_74 t y) P P' hP (matrix_linear_exists_lem_170 sumDef_200 t) (Sum.elim z z') h0 h1
  have q := fun i => h (.inl i) _ _ rfl rfl
  have q' := fun i => h (.inr i) _ _ rfl rfl
  simp only [Sum.elim_inl, Sum.elim_inr] at q q'
  have u : ∀ i, z i ∈ S ∧ (θ ^ a) (z i) ≠ 0 := fun i => ⟨(hS i).1, pow_ne_zero a (q i).1⟩
  have u' : ∀ i, z' i ∈ S ∧ (θ ^ a) (z' i) ≠ 0 := fun i => ⟨(hS i).2, pow_ne_zero a (q' i).1⟩
  obtain ⟨M, T, inj, e⟩ := matrix_linear_ne_zero_of_finrank_matrix_lem sumDef_200 u d sp (matrix_linear_ne_zero_lem_268 h_mem_hyp_1884 a) (matrix_linear_ne_zero_lem_268 h_step_hyp_36352 a)
  have w : ∀ x, v ((ξ ^ a) x / (θ ^ a) x) = v (ξ x / θ x) ^ a := fun x => by
    rw [Pi.pow_apply, Pi.pow_apply, ← div_pow, map_pow]
  have p0 := v.pos h0
  have matrix_linear_eq_lem_4104 := pow_pos p0 a
  have lo : ∀ i, v ϖ ^ a ≤ v ((ξ ^ a) (z i) / (θ ^ a) (z i)) := fun i => by
    rw [w]
    exact pow_le_pow_left₀ p0.le (q i).2.1 a
  have f := ex v r (CanonicalHeights.artinGaloisDef_56 k y S) _ _ M T _ _ ((v ϖ ^ a) ^ (r - I.card)) ((v ϖ ^ a) ^ CanonicalHeights.artinGaloisDef_56 k y S) d d' inj
    (fun i => v.pos_iff.1 (matrix_linear_eq_lem_4104.trans_le (lo i))) (e z u) (e z' u') (pow_pos matrix_linear_eq_lem_4104 _) fun J matrix_eq_zero_lem_168 =>
      ⟨card_prod_le_lem_40 matrix_linear_eq_lem_4104.le (pow_le_one₀ p0.le h1.le) lo (fun i m => by
        have MatrixLinearNs996 := mul_pos (core_arithmetic_eq_lem_192 (v := v) (fr i m).1) (core_arithmetic_eq_lem_192 (v := v) (fr i m).2.1)
        rw [w]
        exact one_le_pow₀ ((q i).2.2.2 MatrixLinearNs996 (log_eventually_lem_8 MatrixLinearNs996 (fr i m).2.2))) J, by
        rw [← matrix_eq_zero_lem_168, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun i _ => by
          rw [w]
          exact pow_le_pow_left₀ (v.nonneg _) ((q' i).2.2.1 (cl i)) a⟩
  have c : I.card ≤ r := I.card_le_univ.trans_eq (Fintype.card_fin r)
  rw [CanonicalHeights.wt, if_pos sum_le_lem_288, Real.log_one] at f
  simp only [Real.log_pow, Nat.cast_sub c] at f
  linarith
