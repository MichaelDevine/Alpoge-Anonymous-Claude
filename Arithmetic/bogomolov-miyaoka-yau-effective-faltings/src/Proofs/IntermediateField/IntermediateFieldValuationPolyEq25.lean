module
public import Proofs.IntermediateField.IntermediateFieldValuationPolyEq11
public import Proofs.IntermediateField.IntermediateFieldAlgHomFinsuppEq
public import Proofs.IntermediateField.IntermediateFieldValuationPolyLe10

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [aux_sym_6047 k L] {x u : L} {c : k[X]}

omit [IsAlgClosed k] [aux_sym_6047 k L] in
private theorem poly_aeval_eq_lem_27 {K : Type} [Field K] [Algebra k K] {P : aux_sym_360 k K} {z : K}
    (hz : 1 < P.1 z) {q : k[X]} (hq : q ≠ 0) : P.1 (aeval z q) = P.1 z ^ q.natDegree := by
  have h_step_18726 : z ≠ 0 := by rintro rfl; simp at hz
  have htop :
      P.1 (aeval z (monomial q.natDegree (q.coeff q.natDegree))) = P.1 z ^ q.natDegree := by
    rw [aeval_monomial, map_mul, map_pow, ← leadingCoeff, P.2.2 _ (leadingCoeff_ne_zero.2 hq),
      one_mul]
  rw [P.aux_eq_lem_12141 h_step_18726, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hz
  conv_lhs => rw [q.as_sum_range' (q.natDegree + 1) (Nat.lt_succ_self _)]
  rw [map_sum, Finset.sum_range_succ, Valuation.map_add_eq_of_lt_right, htop]
  rw [htop]
  refine Valuation.map_sum_lt _ (by simp [h_step_18726]) fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [aeval_monomial, map_mul, map_pow]
  calc _ ≤ 1 * P.1 z ^ i := by gcongr; exact alg_hom_le_lem_19 P _
    _ < _ := by
      rw [one_mul, P.aux_eq_lem_12141 h_step_18726, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.exp_lt_exp,
        nsmul_eq_mul, nsmul_eq_mul]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hi) hz

theorem eval_ne_zero_of_alg_hom_norm_lem (hx : auxDef_12956 k x) (hc : Algebra.norm k⟮x⟯ u = aeval (AdjoinSimple.gen k x) c) {a : k}
    (h : ∀ Q : aux_sym_360 k L, Q.1 (x - algebraMap k L a) < 1 → Q.1 u = 1) : c.eval a ≠ 0 := by
  have := aux_lem_20822 (k := k) hx
  obtain ⟨b, ⟨hb, -⟩, -⟩ := aux_lem_8958 hx a
  have hb1 : b.1 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ a) < 1 :=
    (b.aux_lem_281 fun e => by simp [e, aux_sym_360.aux_sym_61] at hb).1 hb
  have hn : b.1 ((intermediateFieldDef_25 (k := k) x).aux_sym_225 u) = 1 :=
    aux_eq_lem_3570 (intermediateFieldDef_25 x) fun Q hQ => h Q <| by
      have h0 := (aux_lem_14199 hx a Q b hb).1 hQ
      exact (Q.aux_lem_281 fun e => by simp [e, aux_sym_360.aux_sym_61] at h0).1 h0
  change b.1 (Algebra.norm k⟮x⟯ u) = 1 at hn
  rw [hc] at hn
  intro h0
  obtain ⟨d, hd⟩ := dvd_iff_isRoot.2 h0
  rw [hd, map_mul, map_mul, map_sub, aeval_X, aeval_C] at hn
  exact lt_irrefl _ (hn ▸ (mul_le_of_le_one_right' (aeval_le_of_poly_lem_7 b (le_of_alg_hom_lem_39 b hb1) d)).trans_lt hb1)

theorem poly_finrank_ne_zero_of_norm_lem (hx : auxDef_12956 k x) (hc : Algebra.norm k⟮x⟯ u = aeval (AdjoinSimple.gen k x) c) {D : ℕ}
    (h : ∀ Q : aux_sym_360 k L, 1 < Q.1 x → Q.1 u = Q.1 x ^ D) : c ≠ 0 ∧ c.natDegree = finrank k⟮x⟯ L * D := by
  have := aux_lem_20822 (k := k) hx
  have := aux_lem_9664 hx.1
  obtain ⟨b, ⟨hb, hb1⟩, -⟩ := aux_lem_5598 hx
  have h_step_52772 : ∀ Q, (intermediateFieldDef_25 (k := k) x).aux_sym_81 Q = b → 1 < Q.1 x := fun Q hQ => by
    have := (aux_lem_27435 hx Q b hb).1 hQ
    exact not_le.1 fun h' => by have := (Q.aux_lem_29087 x).2 h'; omega
  obtain ⟨Q, hQ⟩ := (intermediateFieldDef_25 (k := k) x).aux_surjective_lem_15 b
  have h_step_8187 := h_step_52772 Q hQ
  have hx0 : x ≠ 0 := by rintro rfl; simp at h_step_8187
  have hu0 : u ≠ 0 := by
    rintro rfl
    have := h Q h_step_8187
    rw [map_zero] at this
    exact pow_ne_zero D ((_root_.map_ne_zero _).2 hx0) this.symm
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact Algebra.norm_ne_zero_iff.2 hu0 hc
  refine ⟨hc0, ?_⟩
  have hn : b.1 ((intermediateFieldDef_25 (k := k) x).aux_sym_225 (u * (x ^ D)⁻¹)) = 1 :=
    aux_eq_lem_3570 (intermediateFieldDef_25 x) fun Q' hQ' => by
      rw [map_mul, map_inv₀, map_pow, h Q' (h_step_52772 Q' hQ'),
        mul_inv_cancel₀ (pow_ne_zero D ((_root_.map_ne_zero _).2 hx0))]
  change b.1 (Algebra.norm k⟮x⟯ (u * (x ^ D)⁻¹)) = 1 at hn
  have e : (x ^ D)⁻¹ = algebraMap k⟮x⟯ L ((AdjoinSimple.gen k x ^ D)⁻¹) := by
    rw [map_inv₀, map_pow, AdjoinSimple.algebraMap_gen]
  have h_step_12211 : AdjoinSimple.gen k x ≠ 0 := by rintro h0; simp [h0, aux_sym_360.aux_sym_61] at hb1
  have hξ : b.1 (AdjoinSimple.gen k x) = WithZero.exp 1 := by rw [b.aux_eq_lem_12141 h_step_12211, hb1, neg_neg]
  rw [e, map_mul, Algebra.norm_algebraMap, hc, map_mul, map_pow, map_inv₀, map_pow,
    poly_aeval_eq_lem_27 (hξ ▸ by decide) hc0, hξ, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul,
    ← WithZero.exp_neg, ← WithZero.exp_nsmul, ← WithZero.exp_add, ← WithZero.exp_zero,
    WithZero.exp_inj] at hn
  simp only [nsmul_eq_mul, mul_one] at hn
  have : (c.natDegree : ℤ) = finrank k⟮x⟯ L * D := by linarith
  exact_mod_cast this

omit [IsAlgClosed k] [aux_sym_6047 k L] in
theorem eq_of_poly_coeff_lem_10 {χ : k[X][Y]} (hχ : χ.Monic) (h0 : aevalAeval x u χ = 0) {P : aux_sym_360 k L}
    (hx : P.1 x ≤ 1) (h : P.1 (aeval x (χ.coeff 0)) = 1) : P.1 u = 1 := by
  have hu := le_of_poly_lem_2 P hχ h0 hx
  refine hu.antisymm (not_lt.1 fun hlt => ?_)
  have e := congrArg (aevalAeval x u) (divX_mul_X_add χ)
  rw [map_add, map_mul, aevalAeval_C, aevalAeval_Y, h0] at e
  have e' : aeval x (χ.coeff 0) = -(aevalAeval x u χ.divX * u) := eq_neg_of_add_eq_zero_right e
  rw [e', Valuation.map_neg, map_mul] at h
  exact lt_irrefl _ (h ▸ (mul_le_of_le_one_left'
    (le_of_poly_lem_13 P hx hu _)).trans_lt hlt)

end aux_sym_5167.aux_sym_3096
