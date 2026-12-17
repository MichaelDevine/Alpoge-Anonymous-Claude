import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly36
import Proofs.MvPolynomial.MvpolyMatrixDetLe24
set_option autoImplicit false

noncomputable section
open MvPolynomial Matrix aux_sym_3085 aux_sym_3085.P.AuxNs796
open Fintype (card)

theorem aux_sym_3085.P.aux_sym_9136 (aux_sym_7488 : aux_sym_3085.auxDef_8356) (aux_sym_7111 : aux_sym_3085.mvpolyIdealCardDef_3) : aux_sym_3085.auxDef_6409 := by
  intro ι κ μ _ _ _ R δ β F G hR hz
  let s : κ ⊕ μ → MvPolynomial ι Q := Sum.elim (fun i => aux_decl_298 (F i)) fun i => aux_decl_298 (G i)
  obtain ⟨t, aux_sym_10356, hm⟩ := aux_sym_7111 ι R (Set.range s) (by omega) (by
      rintro _ ⟨i | i, rfl⟩
      exacts [⟨δ, by omega, aux_lem_6519 _⟩, ⟨β, by omega, aux_lem_6519 _⟩]) fun y h =>
    hz y (funext fun i => (eval_eq_lem_77 y (G i)).symm.trans (h _ ⟨.inr i, rfl⟩))
      (funext fun i => (eval_eq_lem_77 y (F i)).symm.trans (h _ ⟨.inl i, rfl⟩))
  have x1 := aux_sym_7488.2.1 1 R
  have aux_sym_9368 := aux_sym_7488.2.2.1 1 R (aux_sym_8248 1 R) le_rfl
  rw [one_add_one_eq_two] at aux_sym_9368
  generalize aux_sym_8248 1 R = x at aux_sym_10356 x1 aux_sym_9368
  generalize aux_sym_8248 2 R = Y at aux_sym_9368 ⊢
  have aux_sym_7898 : 4 ≤ x ∧ card ι ≤ x ∧ δ ≤ x ∧ β ≤ x := by
    clear aux_sym_9368
    omega
  have x0 : 0 < x := lt_of_lt_of_le four_pos aux_sym_7898.1
  obtain ⟨W, _, _, c, γ, j, M, aux_sym_3954, c1, c2, aux_sym_10146, hM, d0⟩ := aux_sym_216 t s hm
  obtain ⟨n1, aux_sym_6544⟩ := aux_sym_373 x t (card ι) (card W) aux_sym_7898.1 aux_sym_10356 aux_sym_7898.2.1 aux_sym_3954
  replace n1 := n1.trans aux_sym_9368
  replace aux_sym_6544 := aux_sym_6544.trans aux_sym_9368
  clear aux_sym_9368
  refine ⟨M.det, d0, fun k hk => ?_, fun v => ?_⟩
  · rw [det_apply']
    refine sum_mem fun σ _ => mul_mem (intCast_mem k _) (prod_mem fun i _ => ?_)
    rw [hM]
    generalize j (σ i) = q
    rcases q with l | l
    exacts [aux_sym_7001 k _ (fun w => hk (some (.inl (l, w)))) _ _, aux_sym_7001 k _ (fun w => hk (some (.inr (l, w)))) _ _]
  have aux_sym_10678 : 1 ≤ aux_sym_225 v (co F G) := (map_one v).ge.trans (aux_le_lem_4264 v (co F G) none)
  have aux_sym_3759 := zero_le_one.trans aux_sym_10678
  have aux_sym_9569 : ∀ e ≤ x, wt v (card ι ^ e) * aux_sym_225 v (co F G) ≤ wt v (x ^ x) * aux_sym_225 v (co F G) := fun e h =>
    mul_le_mul_of_nonneg_right (aux_lem_11278 v ((Nat.pow_le_pow_left aux_sym_7898.2.1 e).trans (Nat.pow_le_pow_right x0 h))) aux_sym_3759
  have en : ∀ a b, v (M a b) ≤ wt v (x ^ x) * aux_sym_225 v (co F G) := fun a b => by
    rw [hM]
    generalize j a = q
    rcases q with l | l
    · exact (aux_le_lem_4464 v (F l) _ aux_sym_3759 (fun w => aux_le_lem_4264 v (co F G) (some (.inl (l, w)))) _ _).trans (aux_sym_9569 δ aux_sym_7898.2.2.1)
    · exact (aux_le_lem_4464 v (G l) _ aux_sym_3759 (fun w => aux_le_lem_4264 v (co F G) (some (.inr (l, w)))) _ _).trans (aux_sym_9569 β aux_sym_7898.2.2.2)
  have aux_sym_10280 : 1 ≤ wt v (x ^ x) * aux_sym_225 v (co F G) := aux_sym_10678.trans (le_mul_of_one_le_left aux_sym_3759 (aux_le_lem_3235 v (pow_pos x0 x)))
  have tot : wt v (card W).factorial * (wt v (x ^ x) * aux_sym_225 v (co F G)) ^ card W ≤ wt v Y * aux_sym_225 v (co F G) ^ Y := by
    rw [mul_pow, ← mul_assoc, ← aux_eq_lem_6641]
    exact mul_le_mul (aux_lem_11278 v aux_sym_6544) (pow_le_pow_right₀ aux_sym_10678 n1) (pow_nonneg aux_sym_3759 _) (aux_le_lem_7761 v _)
  generalize wt v (x ^ x) * aux_sym_225 v (co F G) = E at en aux_sym_10280 tot
  generalize wt v Y * aux_sym_225 v (co F G) ^ Y = K at tot ⊢
  refine ⟨(aux_le_lem_104 v M (fun _ => E) en).trans (by rw [Finset.prod_const, Finset.card_univ]; exact tot), fun y aux_sym_3129 hG => ?_⟩
  obtain ⟨i0, aux_sym_8999⟩ := Function.ne_iff.1 aux_sym_3129
  have : Nonempty ι := ⟨i0⟩
  obtain ⟨i, hi⟩ : ∃ i, v (y i) = aux_sym_225 v y := exists_eq_ciSup_of_finite (f := fun i => v (y i))
  have m0 : 0 < aux_sym_225 v y := (v.pos aux_sym_8999).trans_le (aux_le_lem_4264 v y i0)
  obtain ⟨w, hw⟩ := c2 (Finsupp.single i t) (Finsupp.degree_single _ _)
  obtain ⟨z, hz⟩ : ∃ z : W → Q, ∀ b, z b = eval y (monomial (c b) 1) := ⟨_, fun _ => rfl⟩
  have aux_sym_2275 : v (z w) = aux_sym_225 v y ^ t := by rw [hz, hw, ← X_pow_eq_monomial, map_pow, eval_X, map_pow, hi]
  have hom : ∀ (P : MvPolynomial ι Q) d, P.IsHomogeneous d → ∑ b, z b • P.coeff (c b) = if d = t then eval y P else 0 := fun P d hP => by
    split_ifs with q
    · rw [q] at hP
      refine Eq.trans ?_ (congrArg (eval y) (aux_sym_10146 P hP)).symm
      rw [map_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [hz, eval_monomial, eval_monomial, one_mul, smul_eq_mul, mul_comm]
    · exact Finset.sum_eq_zero fun b _ => by rw [hP.coeff_eq_zero fun e => q (e.symm.trans (c1 b)), smul_zero]
  have aux_sym_9577 : 0 ≤ aux_sym_225 v y ^ t * aux_sym_225 v (F *ᵥ aux_sym_176 δ y) / aux_sym_225 v y ^ δ :=
    div_nonneg (mul_nonneg (pow_pos m0 t).le (aux_le_lem_10587 v _)) (pow_pos m0 δ).le
  have hb : ∀ a, v (∑ b, z b • M a b) ≤ aux_sym_225 v y ^ t * aux_sym_225 v (F *ᵥ aux_sym_176 δ y) / aux_sym_225 v y ^ δ := fun a => by
    simp only [hM]
    generalize j a = q
    rcases q with l | l
    · change v (∑ b, z b • (monomial (γ a) 1 * aux_decl_298 (F l)).coeff (c b)) ≤ _
      rw [hom _ _ ((isHomogeneous_monomial 1 rfl).mul (aux_lem_6519 (F l)))]
      split_ifs with q
      · rw [map_mul, map_mul, eval_eq_lem_77, le_div_iff₀ (pow_pos m0 δ), ← q, pow_add, mul_right_comm]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (aux_lem_196 v y _) (pow_pos m0 δ).le) (aux_le_lem_4264 v (F *ᵥ aux_sym_176 δ y) l) (v.nonneg _)
          (mul_nonneg (pow_pos m0 _).le (pow_pos m0 δ).le)
      · exact (map_zero v).trans_le aux_sym_9577
    · change v (∑ b, z b • (monomial (γ a) 1 * aux_decl_298 (G l)).coeff (c b)) ≤ _
      rw [hom _ _ ((isHomogeneous_monomial 1 rfl).mul (aux_lem_6519 (G l)))]
      have aux_sym_6713 : G l ⬝ᵥ aux_sym_176 β y = 0 := congrFun hG l
      rw [map_mul, eval_eq_lem_77, aux_sym_6713, mul_zero, ite_self]
      exact (map_zero v).trans_le aux_sym_9577
  have dl := aux_le_lem_104 v (M.updateCol w fun a => ∑ b, z b • M a b)
    (fun b => E * if b = w then aux_sym_225 v y ^ t * aux_sym_225 v (F *ᵥ aux_sym_176 δ y) / aux_sym_225 v y ^ δ else 1) fun a b => by
      rw [updateCol_apply]
      split_ifs
      · exact (hb a).trans (le_mul_of_one_le_left aux_sym_9577 aux_sym_10280)
      · exact (en a b).trans_eq (mul_one E).symm
  rw [det_updateCol_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_ite_eq', if_pos (Finset.mem_univ _),
    smul_eq_mul, map_mul, aux_sym_2275, ← mul_assoc] at dl
  have d2 := dl.trans (mul_le_mul_of_nonneg_right tot aux_sym_9577)
  rw [← mul_div_assoc, le_div_iff₀ (pow_pos m0 δ), mul_assoc, mul_left_comm K] at d2
  exact le_of_mul_le_mul_left d2 (pow_pos m0 t)
