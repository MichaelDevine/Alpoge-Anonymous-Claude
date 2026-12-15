import Proofs.SchemesCurves.HyperbolicHyperbolicFinite

noncomputable section

open MvPolynomial

namespace Arithmetic2.Hyperbolic

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

def mvpolyPolyDef_444 (ξ : Fin n → K) (t : K) : Polynomial (MvPolynomial (Fin n) k) →+* K :=
  Polynomial.eval₂RingHom (aeval ξ : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom t

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1280 (ξ : Fin n → K) (t : K) (S : Polynomial (MvPolynomial (Fin n) k)) :
    mvpolyPolyDef_444 ξ t S = mvpolyPolyDef_778 ξ t S := rfl

theorem poly_eq_of_mvpoly_lem_40 (ξ : Fin n → K) (t : K) (h : MvPolynomial (Fin n) k) :
    mvpolyPolyDef_778 ξ t (Polynomial.C h) = aeval ξ h :=
  Polynomial.eval₂_C _ _

variable [Algebra k ℂ]

def mvpolyPolyDef_1128 (p : Space2 n × ℂ) : Polynomial (MvPolynomial (Fin n) k) →+* ℂ :=
  Polynomial.eval₂RingHom (aeval p.1 : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom p.2

theorem polynomial_rings_eq_of_mvpoly_poly_lem_610 (p : Space2 n × ℂ) (S : Polynomial (MvPolynomial (Fin n) k)) :
    mvpolyPolyDef_1128 p S = abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 S) p := by
  have hcomp : (eval p.1).comp (map (algebraMap k ℂ)) =
      (aeval p.1 : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom :=
    RingHom.ext fun h => by simp [eval_map, aeval_def]
  rw [abelianHeightsDef_36, mvpolyPolyMvpolyDef_172, Polynomial.eval₂_map, hcomp]
  rfl

theorem poly_eq_of_mvpoly_lem_48 (p : Space2 n × ℂ) (h : MvPolynomial (Fin n) k) :
    mvpolyPolyDef_1128 p (Polynomial.C h) = eval p.1 (map (algebraMap k ℂ) h) := by
  rw [mvpolyPolyDef_1128, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, eval_map]
  exact aeval_def p.1 h

variable {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : CombinatoricsGraphNs30 n}

theorem PolynomialRingsNs1774.polynomial_rings_eq_zero_of_mvpoly_poly_lem_40 (IsConvexMeasureExistsPred82 : PolynomialRingsNs1774 ξ t Δ Z)
    {S : Polynomial (MvPolynomial (Fin n) k)}
    (hS : mvpolyPolyDef_444 ξ t S = 0) {p : Space2 n × ℂ} (hp : p ∈ Z.matrix_linear_nonempty_lem_12) : mvpolyPolyDef_1128 p S = 0 := by
  obtain ⟨P, hP, -, det_exists_lem_30⟩ := IsConvexMeasureExistsPred82.2.1
  obtain ⟨Q, rfl⟩ := (det_exists_lem_30 S).1 hS
  have hPp : mvpolyPolyDef_1128 p P = 0 := by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_610, ← hP]
    exact hp.1
  rw [map_mul, hPp, zero_mul]

theorem PolynomialRingsNs1774.polynomial_rings_eq_of_mvpoly_poly_lem_1086 (IsConvexMeasureExistsPred82 : PolynomialRingsNs1774 ξ t Δ Z) {S S' : Polynomial (MvPolynomial (Fin n) k)}
    (hS : mvpolyPolyDef_444 ξ t S = mvpolyPolyDef_444 ξ t S') {p : Space2 n × ℂ}
    (hp : p ∈ Z.matrix_linear_nonempty_lem_12) : mvpolyPolyDef_1128 p S = mvpolyPolyDef_1128 p S' := by
  have hdiff := IsConvexMeasureExistsPred82.polynomial_rings_eq_zero_of_mvpoly_poly_lem_40 (S := S - S') (by rw [map_sub, hS, sub_self]) hp
  rwa [map_sub, sub_eq_zero] at hdiff

theorem PolynomialRingsNs1774.poly_eq_lem_346 (IsConvexMeasureExistsPred82 : PolynomialRingsNs1774 ξ t Δ Z) (p : Space2 n × ℂ) :
    mvpolyPolyDef_1128 p (Polynomial.C Δ) = eval p.1 Z.matrix_linear_eq_lem_10600 := by
  rw [IsConvexMeasureExistsPred82.1]
  exact poly_eq_of_mvpoly_lem_48 p Δ

end Arithmetic2.Hyperbolic
