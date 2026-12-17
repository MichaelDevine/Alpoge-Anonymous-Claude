module
public import Proofs.IntermediateField.IntermediateFieldValuationPolyEq25
public import Proofs.IntermediateField.IntermediateFieldPolyFinrankNeZero2
public import Proofs.IntermediateField.IntermediateFieldValuationPolyEq14

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [aux_sym_6047 k L] {A : aux_sym_4569 k L} {s s' : Fin 3 → L}
  {G G' : k[X][Y]} {n : ℕ}

theorem AuxNs5568.iff_of_poly_lem_23 (h : AuxNs5568 A s G) (h' : AuxNs5568 A s' G')
    (hn : G.natDegree = n) {P : aux_sym_360 k L} (hP : P.1 (auxDef_2065 s) ≤ 1) :
    P.1 (polyDef_216 s' G' / s 0 ^ n) = 1 ↔ AuxNs6688 (auxDef_2065 s') (auxDef_13601 s') G' P := by
  have hn' : G'.natDegree = n := by
    have e := h.poly_eq_lem_2
    have e' := h'.poly_eq_lem_2
    omega
  have hx : P.1 (s 0) = WithZero.exp (A P) := (h.aux_iff_lem_1540 P).1 hP
  rw [← h'.poly_iff_lem_4, AuxNs2323, hn', map_div₀, map_pow, hx,
    div_eq_one_iff_eq (pow_ne_zero _ WithZero.exp_ne_zero), ← WithZero.exp_nsmul]
  simp only [Finsupp.smul_apply, natCast_zsmul]

theorem AuxNs5568.poly_ne_zero_of_aeval_lem (h : AuxNs5568 A s G) (h' : AuxNs5568 A s' G') (hn : G.natDegree = n)
    (h_step_20624 : ∀ P : aux_sym_360 k L, (P.1 (auxDef_2065 s) ≤ 1 ∧ P.1 (aeval (auxDef_2065 s) (polyDef_142 n G)) = 1) ∨
      AuxNs6688 (auxDef_2065 s') (auxDef_13601 s') G' P) {N : k[X][Y]} (hN : N.natDegree ≤ n)
    (aux_sym_1515 : polyDef_216 s' G' / s 0 ^ n * aevalAeval (auxDef_2065 s) (auxDef_13601 s) (derivative G) =
      aevalAeval (auxDef_2065 s) (auxDef_13601 s) N) {c : k[X]} (hc : c * polyDef_142 n G = resultant G N n n) :
    c ≠ 0 ∧ c.natDegree = n * n ∧ IsCoprime c (polyDef_142 n G) := by
  set x := auxDef_2065 s
  set y := auxDef_13601 s
  set u := polyDef_216 s' G' / s 0 ^ n
  have hG := h.aux_sym_3472
  have hsep := h.aux_sym_4098
  have := hG.aux_lem_142
  have hn' : G'.natDegree = n := by
    have e := h.poly_eq_lem_2
    have e' := h'.poly_eq_lem_2
    omega
  have hgy : aevalAeval x y (derivative G) ≠ 0 := hG.aux_iff_lem_940.2 hsep
  have e1 := hG.poly_norm_lem_3 (derivative G) (m := n - 1)
    (by rw [← hn]; exact natDegree_derivative_le G)
  have e2 := hG.poly_norm_lem_3 N hN
  rw [hn] at e1 e2
  have hnorm : Algebra.norm k⟮x⟯ u = aeval (AdjoinSimple.gen k x) c := by
    have e := congrArg (Algebra.norm k⟮x⟯) aux_sym_1515
    rw [map_mul, ← e2, ← hc, map_mul, polyDef_142, e1] at e
    exact (mul_right_cancel₀ (Algebra.norm_ne_zero_iff.2 hgy) e)
  have h_step_52772 : ∀ Q : aux_sym_360 k L, 1 < Q.1 x → Q.1 u = Q.1 x ^ n := by
    intro Q hQ
    have h_step_52168 := (h_step_20624 Q).resolve_left fun hh => absurd hh.1 (not_le.2 hQ)
    have hex := (h'.poly_iff_lem_4 Q).2 h_step_52168
    have hs0 : ¬ AuxNs2323 A (s 0) Q := fun hh => absurd ((h.aux_iff_lem_1540 Q).2 hh) (not_le.2 hQ)
    have hs1 := (h.free Q).resolve_left hs0
    have hex' : Q.1 (polyDef_216 s' G') = WithZero.exp (A Q) ^ n := by
      rw [← WithZero.exp_nsmul, ← natCast_zsmul, ← hn', ← Finsupp.smul_apply]
      exact hex
    rw [AuxNs2323] at hs1
    simp only [u, x, auxDef_2065, map_div₀, map_pow, hex', hs1, div_pow]
  obtain ⟨hc0, aux_sym_8921⟩ := poly_finrank_ne_zero_of_norm_lem hsep hnorm h_step_52772
  rw [← hG.natDegree_eq, hn] at aux_sym_8921
  refine ⟨hc0, aux_sym_8921, ?_⟩
  refine (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k c (polyDef_142 n G)).2 fun a => ?_
  simp only [coe_aeval_eq_eval]
  by_contra hcon
  push Not at hcon
  obtain ⟨hca, hda⟩ := hcon
  refine eval_ne_zero_of_alg_hom_norm_lem hsep hnorm (a := a) (fun Q hQ => ?_) hca
  have hc1 : Q.1 (algebraMap k L a) ≤ 1 := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · exact (Q.2.2 a ha).le
  have hxQ : Q.1 x ≤ 1 := by
    rw [← sub_add_cancel x (algebraMap k L a)]
    exact (Q.1.map_add _ _).trans (max_le hQ.le hc1)
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 (hda : (polyDef_142 n G).IsRoot a)
  have hq' : aeval x (polyDef_142 n G) = (x - algebraMap k L a) * aeval x q := by
    simpa using congrArg (aeval x) hq
  have aux_sym_1386 : Q.1 (aeval x q) ≤ 1 := by
    simpa using le_of_poly_lem_13 Q hxQ
      (le_of_poly_lem_2 Q hG.monic hG.aeval_eq_zero hxQ) (C q)
  have h_step_2756 : Q.1 (aeval x (polyDef_142 n G)) < 1 := by
    rw [hq', map_mul]
    exact (mul_le_of_le_one_right' aux_sym_1386).trans_lt hQ
  have h_step_52168 := (h_step_20624 Q).resolve_left fun hh => (hh.2 ▸ h_step_2756).ne rfl
  exact (h.iff_of_poly_lem_23 h' hn hxQ).2 h_step_52168

end aux_sym_5167.aux_sym_3096
