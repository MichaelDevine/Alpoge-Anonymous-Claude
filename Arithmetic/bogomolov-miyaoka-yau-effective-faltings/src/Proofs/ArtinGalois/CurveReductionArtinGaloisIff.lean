module
public import Proofs.ArtinGalois.CurveReductionNatDegEqPart2
public import Proofs.ArtinGalois.CurveReductionMatrixLinearNe
public import Proofs.ArtinGalois.CurveReductionDetCardEq

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [CoreArithmeticNs2252 k L] {A : CoreArithmeticNs1746 k L} {s s' : Fin 3 → L}
  {G G' : k[X][Y]} {n : ℕ}

theorem ArtinGaloisNs2528.artin_galois_iff_of_nat_deg_lem (h : ArtinGaloisNs2528 A s G) (h' : ArtinGaloisNs2528 A s' G')
    (hn : G.natDegree = n) {P : CoreArithmeticNs226 k L} (hP : P.1 (artinGaloisDef_278 s) ≤ 1) :
    P.1 (derivNatDegDef s' G' / s 0 ^ n) = 1 ↔ ArtinGaloisNs3078 (artinGaloisDef_278 s') (artinGaloisDef_1564 s') G' P := by
  have hn' : G'.natDegree = n := by
    have e := h.coeff_nat_deg_eq_lem
    have e' := h'.coeff_nat_deg_eq_lem
    omega
  have hx : P.1 (s 0) = WithZero.exp (A P) := (h.artin_galois_iff_lem_610 P).1 hP
  rw [← h'.nat_deg_iff_lem_16, ArtinGaloisNs998, hn', map_div₀, map_pow, hx,
    div_eq_one_iff_eq (pow_ne_zero _ WithZero.exp_ne_zero), ← WithZero.exp_nsmul]
  simp only [Finsupp.smul_apply, natCast_zsmul]

theorem ArtinGaloisNs2528.nat_deg_ne_zero_of_deriv_lem (h : ArtinGaloisNs2528 A s G) (h' : ArtinGaloisNs2528 A s' G') (hn : G.natDegree = n)
    (h_step_hyp_23306 : ∀ P : CoreArithmeticNs226 k L, (P.1 (artinGaloisDef_278 s) ≤ 1 ∧ P.1 (aeval (artinGaloisDef_278 s) (derivDef_84 n G)) = 1) ∨
      ArtinGaloisNs3078 (artinGaloisDef_278 s') (artinGaloisDef_1564 s') G' P) {N : k[X][Y]} (hN : N.natDegree ≤ n)
    (zmodDef_48 : derivNatDegDef s' G' / s 0 ^ n * aevalAeval (artinGaloisDef_278 s) (artinGaloisDef_1564 s) (derivative G) =
      aevalAeval (artinGaloisDef_278 s) (artinGaloisDef_1564 s) N) {c : k[X]} (hc : c * derivDef_84 n G = resultant G N n n) :
    c ≠ 0 ∧ c.natDegree = n * n ∧ IsCoprime c (derivDef_84 n G) := by
  set x := artinGaloisDef_278 s
  set y := artinGaloisDef_1564 s
  set u := derivNatDegDef s' G' / s 0 ^ n
  have hG := h.CombinatoricsGraphNs350
  have hsep := h.IsMvpolyPolyExistsPred114
  have := hG.matrix_linear_eq_lem_48
  have hn' : G'.natDegree = n := by
    have e := h.coeff_nat_deg_eq_lem
    have e' := h'.coeff_nat_deg_eq_lem
    omega
  have hgy : aevalAeval x y (derivative G) ≠ 0 := hG.deriv_iff_lem_8.2 hsep
  have e1 := hG.nat_deg_eq_lem_178 (derivative G) (m := n - 1)
    (by rw [← hn]; exact natDegree_derivative_le G)
  have e2 := hG.nat_deg_eq_lem_178 N hN
  rw [hn] at e1 e2
  have hnorm : Algebra.norm k⟮x⟯ u = aeval (AdjoinSimple.gen k x) c := by
    have e := congrArg (Algebra.norm k⟮x⟯) zmodDef_48
    rw [map_mul, ← e2, ← hc, map_mul, derivDef_84, e1] at e
    exact (mul_right_cancel₀ (Algebra.norm_ne_zero_iff.2 hgy) e)
  have h_step_hyp_59630 : ∀ Q : CoreArithmeticNs226 k L, 1 < Q.1 x → Q.1 u = Q.1 x ^ n := by
    intro Q hQ
    have h_step_hyp_58940 := (h_step_hyp_23306 Q).resolve_left fun hh => absurd hh.1 (not_le.2 hQ)
    have hex := (h'.nat_deg_iff_lem_16 Q).2 h_step_hyp_58940
    have hs0 : ¬ ArtinGaloisNs998 A (s 0) Q := fun hh => absurd ((h.artin_galois_iff_lem_610 Q).2 hh) (not_le.2 hQ)
    have hs1 := (h.free Q).resolve_left hs0
    have hex' : Q.1 (derivNatDegDef s' G') = WithZero.exp (A Q) ^ n := by
      rw [← WithZero.exp_nsmul, ← natCast_zsmul, ← hn', ← Finsupp.smul_apply]
      exact hex
    rw [ArtinGaloisNs998] at hs1
    simp only [u, x, artinGaloisDef_278, map_div₀, map_pow, hex', hs1, div_pow]
  obtain ⟨hc0, IsPolyCoeffNatDegLePred6⟩ := finrank_nat_deg_ne_zero_lem hsep hnorm h_step_hyp_59630
  rw [← hG.natDegree_eq, hn] at IsPolyCoeffNatDegLePred6
  refine ⟨hc0, IsPolyCoeffNatDegLePred6, ?_⟩
  refine (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k c (derivDef_84 n G)).2 fun a => ?_
  simp only [coe_aeval_eq_eval]
  by_contra hcon
  push Not at hcon
  obtain ⟨hca, hda⟩ := hcon
  refine artin_galois_ne_zero_lem_800 hsep hnorm (a := a) (fun Q hQ => ?_) hca
  have hc1 : Q.1 (algebraMap k L a) ≤ 1 := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · exact (Q.2.2 a ha).le
  have hxQ : Q.1 x ≤ 1 := by
    rw [← sub_add_cancel x (algebraMap k L a)]
    exact (Q.1.map_add _ _).trans (max_le hQ.le hc1)
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 (hda : (derivDef_84 n G).IsRoot a)
  have hq' : aeval x (derivDef_84 n G) = (x - algebraMap k L a) * aeval x q := by
    simpa using congrArg (aeval x) hq
  have polynomial_rings_eq_lem_774 : Q.1 (aeval x q) ≤ 1 := by
    simpa using artin_galois_le_lem_358 Q hxQ
      (artin_galois_le_lem_34 Q hG.monic hG.aeval_eq_zero hxQ) (C q)
  have h_step_hyp_3190 : Q.1 (aeval x (derivDef_84 n G)) < 1 := by
    rw [hq', map_mul]
    exact (mul_le_of_le_one_right' polynomial_rings_eq_lem_774).trans_lt hQ
  have h_step_hyp_58940 := (h_step_hyp_23306 Q).resolve_left fun hh => (hh.2 ▸ h_step_hyp_3190).ne rfl
  exact (h.artin_galois_iff_of_nat_deg_lem h' hn hxQ).2 h_step_hyp_58940

end Arithmetic2.CurveReduction
