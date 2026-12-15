import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open Topology

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1032.CoreArithmeticNs2414.PolynomialRingsNs2232

variable {n : ℕ}

theorem mvpoly_poly_eq_lem_776 (f : MvPolynomial (Fin n) ℂ) (ξ : Space2 n) :
    AnalyticAt ℂ (fun ξ : Space2 n => MvPolynomial.eval ξ f) ξ := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.fun_add hq
  | mul_X p i hp =>
    have hi : AnalyticAt ℂ (fun ξ : Space2 n => ξ i) ξ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt ξ
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.fun_mul hi

theorem polynomial_rings_prop_of_mvpoly_poly_lem_274 (S : Polynomial (MvPolynomial (Fin n) ℂ)) (p : Space2 n × ℂ) :
    AnalyticAt ℂ (abelianHeightsDef_36 S) p := by
  have h : abelianHeightsDef_36 S = fun p : Space2 n × ℂ =>
      ∑ i ∈ Finset.range (S.natDegree + 1), MvPolynomial.eval p.1 (S.coeff i) * p.2 ^ i := by
    funext p
    simp [abelianHeightsDef_36, Polynomial.eval₂_eq_sum_range]
  rw [h]
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  exact ((mvpoly_poly_eq_lem_776 (S.coeff i) p.1).comp analyticAt_fst).mul (analyticAt_snd.pow i)

private def contDef_26 : Space2 (n + 1) →L[ℂ] Space2 n × ℂ :=
  (ContinuousLinearMap.pi fun i : Fin n => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i.succ).prod
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) 0)

private theorem mvpoly_poly_eq_lem_1126 (q : Space2 (n + 1)) : contDef_26 q = (Fin.tail q, q 0) := rfl

theorem mvpoly_poly_eq_lem_1666 (f : MvPolynomial (Fin n) ℂ) (q : Space2 (n + 1)) :
    AnalyticAt ℂ (fun q : Space2 (n + 1) => MvPolynomial.eval (Fin.tail q) f) q := by
  have ht : AnalyticAt ℂ (fun q : Space2 (n + 1) => Fin.tail q) q :=
    (ContinuousLinearMap.pi fun i : Fin n =>
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i.succ).analyticAt q
  exact (mvpoly_poly_eq_lem_776 f (Fin.tail q)).comp ht

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1108 (S : Polynomial (MvPolynomial (Fin n) ℂ)) (q : Space2 (n + 1)) :
    AnalyticAt ℂ (fun q : Space2 (n + 1) => abelianHeightsDef_36 S (Fin.tail q, q 0)) q := by
  have h := (polynomial_rings_prop_of_mvpoly_poly_lem_274 S (contDef_26 q)).comp (contDef_26.analyticAt q)
  simpa [Function.comp_def, mvpoly_poly_eq_lem_1126] using h

theorem polynomial_rings_prop_of_mvpoly_poly_lem_304 (S : Polynomial (MvPolynomial (Fin n) ℂ)) (p : Space2 n × ℂ) :
    ContDiffAt ℂ 1 (abelianHeightsDef_36 S) p :=
  (polynomial_rings_prop_of_mvpoly_poly_lem_274 S p).contDiffAt

theorem has_deriv_ne_zero_of_mvpoly_poly_lem (Z : CombinatoricsGraphNs30 n) {ξ : Space2 n} {t : ℂ} (hΔ : MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600 ≠ 0)
    (ht : abelianHeightsDef_36 Z.eqn (ξ, t) = 0) : ∃ c : ℂ, c ≠ 0 ∧ HasDerivAt (fun s => abelianHeightsDef_36 Z.eqn (ξ, s)) c t := by
  set p := Z.eqn.map (MvPolynomial.eval ξ) with hp
  have he : ∀ s, abelianHeightsDef_36 Z.eqn (ξ, s) = p.eval s := fun s => by simp [abelianHeightsDef_36, hp, Polynomial.eval_map]
  refine ⟨p.derivative.eval t, ?_, ?_⟩
  · obtain ⟨a, b, hab⟩ := Z.artin_galois_eq_lem_1140
    intro h0
    have h1 := congrArg (fun r => Polynomial.eval₂ (MvPolynomial.eval ξ) t r) hab
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h1
    have h2 : Polynomial.eval₂ (MvPolynomial.eval ξ) t Z.eqn = 0 := ht
    have h3 : Polynomial.eval₂ (MvPolynomial.eval ξ) t (Polynomial.derivative Z.eqn) = p.derivative.eval t := by
      rw [hp, Polynomial.derivative_map, Polynomial.eval_map]
    rw [h2, h3, h0] at h1
    exact hΔ (by simpa using h1.symm)
  · have : (fun s => abelianHeightsDef_36 Z.eqn (ξ, s)) = fun s => p.eval s := funext he
    rw [this]
    exact p.hasDerivAt t

end Arithmetic2.Hyperbolic.ConvexMeasureNs1032.CoreArithmeticNs2414.PolynomialRingsNs2232
