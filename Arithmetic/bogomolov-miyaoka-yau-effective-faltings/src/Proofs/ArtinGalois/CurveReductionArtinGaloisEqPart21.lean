module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart23
public import Proofs.ArtinGalois.VCoeffLe152

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [CoreArithmeticNs2252 k L]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] in
private theorem artin_galois_eq_lem_8398 (x : L) (c : k[X]) (p : k[X][Y]) :
    aevalAeval x (aeval x c) p = aeval x (p.eval c) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, eval_add, map_add, hp, hq]
  | monomial n q => simp [← C_mul_X_pow_eq_monomial]

private theorem artin_galois_lt_lem_328 {v : ℤᵐ⁰} (h1 : v < 1) (h2 : v ≠ WithZero.exp (-1)) :
    v < WithZero.exp (-1) := by
  rcases eq_or_ne v 0 with rfl | h0
  · exact zero_lt_iff.2 WithZero.exp_ne_zero
  rw [← WithZero.exp_log h0] at h1 h2 ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h1
  rw [WithZero.exp_lt_exp]
  have : WithZero.log v ≠ -1 := fun e => h2 (by rw [e])
  omega

private theorem abs_lt_lem_354 {v : ℤᵐ⁰} (h1 : v < 1) : v * WithZero.exp (-1) < WithZero.exp (-1) := by
  rcases eq_or_ne v 0 with rfl | h0
  · simp
  rw [← WithZero.exp_log h0] at h1 ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h1
  rw [← WithZero.exp_add, WithZero.exp_lt_exp]
  omega

theorem ArtinGaloisNs1122.artin_galois_prop_lem_920 {x y : L} {G : k[X][Y]} (h : ArtinGaloisNs1122 x y G)
    (P : CoreArithmeticNs226 k L) {a b : k} (hx : P.nat_deg_exists_lem (x - algebraMap k L a) = 1)
    (hy : P.1 (y - algebraMap k L b) < 1)
    (hsep : ∀ Q : CoreArithmeticNs226 k L, Q.1 (x - algebraMap k L a) < 1 → Q.1 (y - algebraMap k L b) < 1 → Q = P) :
    ArtinGaloisNs3078 x y G P := by
  have hx0 : x - algebraMap k L a ≠ 0 := fun e => by simp [e, CoreArithmeticNs226.nat_deg_exists_lem] at hx
  have hxv : P.1 (x - algebraMap k L a) = WithZero.exp (-1) := by rw [P.sum_eq_zero_lem_206 hx0, hx]
  have h_val_lt_hyp_24 : P.1 (x - algebraMap k L a) < 1 := by
    rw [hxv, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have h_le_hyp_15230 : P.1 x ≤ 1 := artin_galois_le_lem_1170 P h_val_lt_hyp_24
  refine ⟨h_le_hyp_15230, (artin_galois_le_lem_358 P h_le_hyp_15230 (artin_galois_le_lem_1170 P hy) _).eq_of_not_lt fun hlt => ?_⟩
  have hconst : ∀ {z : L} {c : k}, P.1 z < 1 → P.1 (z - algebraMap k L c) < 1 → c = 0 :=
    fun {z c} hz deriv_card_coeff_prop_lem => by
      by_contra hc
      have := P.1.map_sub_lt hz deriv_card_coeff_prop_lem
      rw [sub_sub_cancel, P.2.2 c hc] at this
      exact lt_irrefl _ this
  obtain ⟨la, hla⟩ : ∃ la : k, P.1 (y - (algebraMap k L b + algebraMap k L la *
      (x - algebraMap k L a))) = WithZero.exp (-1) := by
    by_cases h1 : P.1 (y - algebraMap k L b) = WithZero.exp (-1)
    · exact ⟨0, by simpa using h1⟩
    · refine ⟨1, ?_⟩
      rw [map_one, one_mul, ← sub_sub,
        Valuation.map_sub_eq_of_lt_right _ (hxv ▸ artin_galois_lt_lem_328 hy h1), hxv]
  set c : k[X] := C b + C la * (X - C a) with hc
  have hcx : aeval x c = algebraMap k L b + algebraMap k L la * (x - algebraMap k L a) := by
    simp [hc]
  rw [← hcx] at hla
  set u := y - aeval x c with hu
  have h_step_hyp_30152 : P.nat_deg_exists_lem u = 1 := by simp [CoreArithmeticNs226.nat_deg_exists_lem, hla]
  have hcb : P.1 (aeval x c - algebraMap k L b) < 1 := by
    rw [hcx, add_sub_cancel_left, map_mul]
    exact (mul_le_of_le_one_left' (abs_le_lem_1042 P la)).trans_lt h_val_lt_hyp_24
  obtain ⟨r, hr⟩ := binomExpansion (G.map (C : k[X] →+* k[X][Y])) (C c) (Y - C c)
  rw [add_sub_cancel, eval_map, eval₂_C_X, derivative_map, eval_map, eval_map, eval₂_hom,
    eval₂_hom] at hr
  have e1 := congrArg (aevalAeval x y) hr
  simp only [map_add, map_mul, map_sub, map_pow, aevalAeval_C, aevalAeval_Y, h.aeval_eq_zero] at e1
  rw [← hu] at e1
  have hg' : P.1 (aeval x ((derivative G).eval c)) < 1 := by
    have := artin_galois_lt_lem_728 P h_val_lt_hyp_24 hcb (derivative G)
    have h0 := hconst hlt (artin_galois_lt_lem_728 P h_val_lt_hyp_24 hy (derivative G))
    rwa [h0, artin_galois_eq_lem_8398, map_zero, sub_zero] at this
  have h_step_hyp_47216 : P.1 (aeval x (G.eval c)) < WithZero.exp (-1) := by
    have : aeval x (G.eval c) = -(aeval x ((derivative G).eval c) * u + aevalAeval x y r * u ^ 2) := by
      linear_combination -e1
    rw [this, Valuation.map_neg]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul, hla]
      exact abs_lt_lem_354 hg'
    · rw [map_mul, map_pow, hla]
      refine (mul_le_of_le_one_left' (artin_galois_le_lem_358 P h_le_hyp_15230 (artin_galois_le_lem_1170 P hy) r)).trans_lt ?_
      rw [← WithZero.exp_nsmul, WithZero.exp_lt_exp]; norm_num
  have hK : k⟮x⟯ ≠ ⊥ := fun e =>
    (artin_galois_iff_lem_116.1 h.transcendental) (IntermediateField.mem_bot.1 (adjoin_simple_eq_bot_iff.1 e))
  have : CoreArithmeticNs2252 k k⟮x⟯ := CoreArithmeticNs2252.core_arithmetic_prop_lem_12 _ hK
  have := h.matrix_linear_eq_lem_48
  let m : ArtinGaloisNs82 k k⟮x⟯ k L := ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 k⟮x⟯.val
  have hxm : m.φ (AdjoinSimple.gen k x - algebraMap k _ a) = x - algebraMap k L a := by
    simp [m, ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16]
  have hQ : ∀ Q : CoreArithmeticNs226 k L, m.tensor_liouville_le_lem_2 Q = m.tensor_liouville_le_lem_2 P → Q ≠ P → Q.nat_deg_exists_lem u = 0 := fun Q hQP coeff_ne_zero_of_val_lem => by
    have hQx : Q.1 (x - algebraMap k L a) < 1 := by
      rw [← hxm, abs_iff_lem_118, hQP, ← abs_iff_lem_118, hxm]; exact h_val_lt_hyp_24
    have h_step_hyp_38968 : Q.1 y ≤ 1 := artin_galois_le_lem_34 Q h.monic h.aeval_eq_zero (artin_galois_le_lem_1170 Q hQx)
    have h_step_hyp_62254 : Q.1 (y - algebraMap k L b) = 1 :=
      (Q.1.map_sub_le h_step_hyp_38968 (abs_le_lem_1042 Q b)).antisymm (not_lt.1 fun hl => coeff_ne_zero_of_val_lem (hsep Q hQx hl))
    have h_step_hyp_45758 : Q.1 (aeval x c - algebraMap k L b) < 1 := by
      rw [hcx, add_sub_cancel_left, map_mul]
      exact (mul_le_of_le_one_left' (abs_le_lem_1042 Q la)).trans_lt hQx
    have : Q.1 u = 1 := by
      rw [hu, show y - aeval x c = (y - algebraMap k L b) - (aeval x c - algebraMap k L b) by ring,
        Valuation.map_sub_eq_of_lt_left _ (by rw [h_step_hyp_62254]; exact h_step_hyp_45758), h_step_hyp_62254]
    simp [CoreArithmeticNs226.nat_deg_exists_lem, this]
  have hsum := sum_mem_lem_380 m (m.tensor_liouville_le_lem_2 P) u
  rw [Finset.sum_eq_single P (fun Q h_eq_hyp_5318 coeff_ne_zero_of_val_lem => hQ Q ((m.abs_eq_lem_744 _).mem_toFinset.1 h_eq_hyp_5318) coeff_ne_zero_of_val_lem)
    (fun hP => absurd ((m.abs_eq_lem_744 _).mem_toFinset.2 rfl) hP), h_step_hyp_30152] at hsum
  have he : m.e P = 1 := by
    have := m.artin_galois_iff_lem_626 P (AdjoinSimple.gen k x - algebraMap k _ a)
    rw [hxm, hx] at this
    exact Int.eq_one_of_mul_eq_one_right (m.polynomial_rings_lt_lem_40 P).le this.symm
  have hnm : P.nat_deg_exists_lem (m.φ (m.val_iff_lem_8 u)) = 1 := by rw [m.artin_galois_iff_lem_626, he, hsum, one_mul]
  have hiu : IsIntegral k⟮x⟯ u := Algebra.IsIntegral.isIntegral u
  have hu' : u = y - algebraMap k⟮x⟯ L (aeval (AdjoinSimple.gen k x) c) := by
    rw [hu, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have zmodDef_48 : m.φ (m.val_iff_lem_8 u) = ((-1) ^ (minpoly k⟮x⟯ u).natDegree * aeval x (G.eval c)) ^
      finrank k⟮x⟯⟮u⟯ L := by
    have h_step_hyp_40776 : algebraMap k⟮x⟯ L ((minpoly k⟮x⟯ u).coeff 0) = aeval x (G.eval c) := by
      rw [hu', minpoly.sub_algebraMap, coeff_zero_eq_eval_zero, eval_comp, h.matrix_linear_eq_of_lin_indep_nat_deg_lem]
      simp only [eval_add, eval_X, eval_C, zero_add]
      rw [← coe_aeval_eq_eval, ← aeval_algebraMap_apply, ← aeval_algebraMap_apply,
        AdjoinSimple.algebraMap_gen, artin_galois_eq_lem_234, artin_galois_eq_lem_8398]
    change algebraMap k⟮x⟯ L (Algebra.norm k⟮x⟯ u) = _
    rw [Algebra.norm_eq_norm_adjoin, ← adjoin.powerBasis_gen hiu,
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, adjoin.powerBasis_gen, minpoly_gen,
      adjoin.powerBasis_dim, map_pow, map_mul, map_pow, map_neg, map_one, h_step_hyp_40776]
  have coeff_ne_zero_of_val_lem : m.φ (m.val_iff_lem_8 u) ≠ 0 := fun e => by simp [e, CoreArithmeticNs226.nat_deg_exists_lem] at hnm
  have h1 := P.sum_eq_zero_lem_206 coeff_ne_zero_of_val_lem
  rw [hnm, zmodDef_48, map_pow, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul] at h1
  rcases Nat.eq_zero_or_pos (finrank k⟮x⟯⟮u⟯ L) with h0 | h0
  · rw [h0, pow_zero] at h1
    simpa using congrArg WithZero.log h1
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt h0
    have hv1 : P.1 (aeval x (G.eval c)) ≤ 1 := h_step_hyp_47216.le.trans (by
      rw [← WithZero.exp_zero, WithZero.exp_le_exp]; norm_num)
    rw [hn, zero_add, pow_succ] at h1
    exact lt_irrefl _ (h1 ▸ (mul_le_of_le_one_left' (pow_le_one' hv1 n)).trans_lt h_step_hyp_47216)

end Arithmetic2.CurveReduction
