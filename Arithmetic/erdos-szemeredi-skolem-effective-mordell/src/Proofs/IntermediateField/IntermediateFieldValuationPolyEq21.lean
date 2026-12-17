module
public import Proofs.IntermediateField.IntermediateFieldValuationPolyEq24
public import Proofs.IntermediateField.IntermediateFieldValuationPolyLe10

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [aux_sym_6047 k L]

omit [IsAlgClosed k] [aux_sym_6047 k L] in
private theorem aeval_eval_eq_of_poly_lem_19 (x : L) (c : k[X]) (p : k[X][Y]) :
    aevalAeval x (aeval x c) p = aeval x (p.eval c) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, eval_add, map_add, hp, hq]
  | monomial n q => simp [← C_mul_X_pow_eq_monomial]

private theorem exp_lt_lem_11 {v : ℤᵐ⁰} (h1 : v < 1) (h2 : v ≠ WithZero.exp (-1)) :
    v < WithZero.exp (-1) := by
  rcases eq_or_ne v 0 with rfl | h0
  · exact zero_lt_iff.2 WithZero.exp_ne_zero
  rw [← WithZero.exp_log h0] at h1 h2 ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h1
  rw [WithZero.exp_lt_exp]
  have : WithZero.log v ≠ -1 := fun e => h2 (by rw [e])
  omega

private theorem exp_lt_lem_18 {v : ℤᵐ⁰} (h1 : v < 1) : v * WithZero.exp (-1) < WithZero.exp (-1) := by
  rcases eq_or_ne v 0 with rfl | h0
  · simp
  rw [← WithZero.exp_log h0] at h1 ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h1
  rw [← WithZero.exp_add, WithZero.exp_lt_exp]
  omega

theorem AuxNs2547.of_poly_alg_hom_lem_9 {x y : L} {G : k[X][Y]} (h : AuxNs2547 x y G)
    (P : aux_sym_360 k L) {a b : k} (hx : P.aux_sym_61 (x - algebraMap k L a) = 1)
    (hy : P.1 (y - algebraMap k L b) < 1)
    (hsep : ∀ Q : aux_sym_360 k L, Q.1 (x - algebraMap k L a) < 1 → Q.1 (y - algebraMap k L b) < 1 → Q = P) :
    AuxNs6688 x y G P := by
  have hx0 : x - algebraMap k L a ≠ 0 := fun e => by simp [e, aux_sym_360.aux_sym_61] at hx
  have hxv : P.1 (x - algebraMap k L a) = WithZero.exp (-1) := by rw [P.aux_eq_lem_12141 hx0, hx]
  have h_step_39617 : P.1 (x - algebraMap k L a) < 1 := by
    rw [hxv, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have h_step_55359 : P.1 x ≤ 1 := le_of_alg_hom_lem_39 P h_step_39617
  refine ⟨h_step_55359, (le_of_poly_lem_13 P h_step_55359 (le_of_alg_hom_lem_39 P hy) _).eq_of_not_lt fun hlt => ?_⟩
  have hconst : ∀ {z : L} {c : k}, P.1 z < 1 → P.1 (z - algebraMap k L c) < 1 → c = 0 :=
    fun {z c} hz aux_sym_1439 => by
      by_contra hc
      have := P.1.map_sub_lt hz aux_sym_1439
      rw [sub_sub_cancel, P.2.2 c hc] at this
      exact lt_irrefl _ this
  obtain ⟨la, hla⟩ : ∃ la : k, P.1 (y - (algebraMap k L b + algebraMap k L la *
      (x - algebraMap k L a))) = WithZero.exp (-1) := by
    by_cases h1 : P.1 (y - algebraMap k L b) = WithZero.exp (-1)
    · exact ⟨0, by simpa using h1⟩
    · refine ⟨1, ?_⟩
      rw [map_one, one_mul, ← sub_sub,
        Valuation.map_sub_eq_of_lt_right _ (hxv ▸ exp_lt_lem_11 hy h1), hxv]
  set c : k[X] := C b + C la * (X - C a) with hc
  have hcx : aeval x c = algebraMap k L b + algebraMap k L la * (x - algebraMap k L a) := by
    simp [hc]
  rw [← hcx] at hla
  set u := y - aeval x c with hu
  have h_step_26621 : P.aux_sym_61 u = 1 := by simp [aux_sym_360.aux_sym_61, hla]
  have hcb : P.1 (aeval x c - algebraMap k L b) < 1 := by
    rw [hcx, add_sub_cancel_left, map_mul]
    exact (mul_le_of_le_one_left' (alg_hom_le_lem_19 P la)).trans_lt h_step_39617
  obtain ⟨r, hr⟩ := binomExpansion (G.map (C : k[X] →+* k[X][Y])) (C c) (Y - C c)
  rw [add_sub_cancel, eval_map, eval₂_C_X, derivative_map, eval_map, eval_map, eval₂_hom,
    eval₂_hom] at hr
  have e1 := congrArg (aevalAeval x y) hr
  simp only [map_add, map_mul, map_sub, map_pow, aevalAeval_C, aevalAeval_Y, h.aeval_eq_zero] at e1
  rw [← hu] at e1
  have hg' : P.1 (aeval x ((derivative G).eval c)) < 1 := by
    have := alg_hom_lt_of_poly_lem P h_step_39617 hcb (derivative G)
    have h0 := hconst hlt (alg_hom_lt_of_poly_lem P h_step_39617 hy (derivative G))
    rwa [h0, aeval_eval_eq_of_poly_lem_19, map_zero, sub_zero] at this
  have h_step_41736 : P.1 (aeval x (G.eval c)) < WithZero.exp (-1) := by
    have : aeval x (G.eval c) = -(aeval x ((derivative G).eval c) * u + aevalAeval x y r * u ^ 2) := by
      linear_combination -e1
    rw [this, Valuation.map_neg]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul, hla]
      exact exp_lt_lem_18 hg'
    · rw [map_mul, map_pow, hla]
      refine (mul_le_of_le_one_left' (le_of_poly_lem_13 P h_step_55359 (le_of_alg_hom_lem_39 P hy) r)).trans_lt ?_
      rw [← WithZero.exp_nsmul, WithZero.exp_lt_exp]; norm_num
  have hK : k⟮x⟯ ≠ ⊥ := fun e =>
    (alg_hom_iff_lem_7.1 h.transcendental) (IntermediateField.mem_bot.1 (adjoin_simple_eq_bot_iff.1 e))
  have : aux_sym_6047 k k⟮x⟯ := aux_sym_6047.aux_sym_60 _ hK
  have := h.aux_lem_142
  let m : aux_sym_328 k k⟮x⟯ k L := aux_sym_328.aux_sym_378 k⟮x⟯.val
  have hxm : m.φ (AdjoinSimple.gen k x - algebraMap k _ a) = x - algebraMap k L a := by
    simp [m, aux_sym_328.aux_sym_378]
  have hQ : ∀ Q : aux_sym_360 k L, m.aux_sym_81 Q = m.aux_sym_81 P → Q ≠ P → Q.aux_sym_61 u = 0 := fun Q hQP aux_sym_8036 => by
    have hQx : Q.1 (x - algebraMap k L a) < 1 := by
      rw [← hxm, aux_iff_lem_1133, hQP, ← aux_iff_lem_1133, hxm]; exact h_step_39617
    have h_step_34435 : Q.1 y ≤ 1 := le_of_poly_lem_2 Q h.monic h.aeval_eq_zero (le_of_alg_hom_lem_39 Q hQx)
    have h_step_55119 : Q.1 (y - algebraMap k L b) = 1 :=
      (Q.1.map_sub_le h_step_34435 (alg_hom_le_lem_19 Q b)).antisymm (not_lt.1 fun hl => aux_sym_8036 (hsep Q hQx hl))
    have h_step_40398 : Q.1 (aeval x c - algebraMap k L b) < 1 := by
      rw [hcx, add_sub_cancel_left, map_mul]
      exact (mul_le_of_le_one_left' (alg_hom_le_lem_19 Q la)).trans_lt hQx
    have : Q.1 u = 1 := by
      rw [hu, show y - aeval x c = (y - algebraMap k L b) - (aeval x c - algebraMap k L b) by ring,
        Valuation.map_sub_eq_of_lt_left _ (by rw [h_step_55119]; exact h_step_40398), h_step_55119]
    simp [aux_sym_360.aux_sym_61, this]
  have hsum := sum_eq_lem_151 m (m.aux_sym_81 P) u
  rw [Finset.sum_eq_single P (fun Q h_step_30683 aux_sym_8036 => hQ Q ((m.aux_lem_16053 _).mem_toFinset.1 h_step_30683) aux_sym_8036)
    (fun hP => absurd ((m.aux_lem_16053 _).mem_toFinset.2 rfl) hP), h_step_26621] at hsum
  have he : m.e P = 1 := by
    have := m.aux_eq_lem_12350 P (AdjoinSimple.gen k x - algebraMap k _ a)
    rw [hxm, hx] at this
    exact Int.eq_one_of_mul_eq_one_right (m.aux_sym_1729 P).le this.symm
  have hnm : P.aux_sym_61 (m.φ (m.aux_sym_225 u)) = 1 := by rw [m.aux_eq_lem_12350, he, hsum, one_mul]
  have hiu : IsIntegral k⟮x⟯ u := Algebra.IsIntegral.isIntegral u
  have hu' : u = y - algebraMap k⟮x⟯ L (aeval (AdjoinSimple.gen k x) c) := by
    rw [hu, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have aux_sym_1515 : m.φ (m.aux_sym_225 u) = ((-1) ^ (minpoly k⟮x⟯ u).natDegree * aeval x (G.eval c)) ^
      finrank k⟮x⟯⟮u⟯ L := by
    have h_step_36023 : algebraMap k⟮x⟯ L ((minpoly k⟮x⟯ u).coeff 0) = aeval x (G.eval c) := by
      rw [hu', minpoly.sub_algebraMap, coeff_zero_eq_eval_zero, eval_comp, h.aux_eq_lem_276]
      simp only [eval_add, eval_X, eval_C, zero_add]
      rw [← coe_aeval_eq_eval, ← aeval_algebraMap_apply, ← aeval_algebraMap_apply,
        AdjoinSimple.algebraMap_gen, poly_alg_hom_eq_lem_3, aeval_eval_eq_of_poly_lem_19]
    change algebraMap k⟮x⟯ L (Algebra.norm k⟮x⟯ u) = _
    rw [Algebra.norm_eq_norm_adjoin, ← adjoin.powerBasis_gen hiu,
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, adjoin.powerBasis_gen, minpoly_gen,
      adjoin.powerBasis_dim, map_pow, map_mul, map_pow, map_neg, map_one, h_step_36023]
  have aux_sym_8036 : m.φ (m.aux_sym_225 u) ≠ 0 := fun e => by simp [e, aux_sym_360.aux_sym_61] at hnm
  have h1 := P.aux_eq_lem_12141 aux_sym_8036
  rw [hnm, aux_sym_1515, map_pow, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul] at h1
  rcases Nat.eq_zero_or_pos (finrank k⟮x⟯⟮u⟯ L) with h0 | h0
  · rw [h0, pow_zero] at h1
    simpa using congrArg WithZero.log h1
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt h0
    have hv1 : P.1 (aeval x (G.eval c)) ≤ 1 := h_step_41736.le.trans (by
      rw [← WithZero.exp_zero, WithZero.exp_le_exp]; norm_num)
    rw [hn, zero_add, pow_succ] at h1
    exact lt_irrefl _ (h1 ▸ (mul_le_of_le_one_left' (pow_le_one' hv1 n)).trans_lt h_step_41736)

end aux_sym_5167.aux_sym_3096
