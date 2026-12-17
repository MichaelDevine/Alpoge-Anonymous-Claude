import Proofs.Scheme.SchemeSheafIntermediateField2

noncomputable section

open MvPolynomial

namespace aux_sym_5167.AuxNs5459

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

def ringHomDef_45 (ξ : Fin n → K) (t : K) : Polynomial (MvPolynomial (Fin n) k) →+* K :=
  Polynomial.eval₂RingHom (aeval ξ : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom t

theorem eq_of_mvpoly_poly_lem_56 (ξ : Fin n → K) (t : K) (S : Polynomial (MvPolynomial (Fin n) k)) :
    ringHomDef_45 ξ t S = auxDef_7241 ξ t S := rfl

theorem poly_aeval_eq_of_mvpoly_lem_7 (ξ : Fin n → K) (t : K) (h : MvPolynomial (Fin n) k) :
    auxDef_7241 ξ t (Polynomial.C h) = aeval ξ h :=
  Polynomial.eval₂_C _ _

variable [Algebra k ℂ]

def auxDef_11006 (p : AuxStruct22 n × ℂ) : Polynomial (MvPolynomial (Fin n) k) →+* ℂ :=
  Polynomial.eval₂RingHom (aeval p.1 : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom p.2

theorem eq_of_mvpoly_poly_lem_27 (p : AuxStruct22 n × ℂ) (S : Polynomial (MvPolynomial (Fin n) k)) :
    auxDef_11006 p S = aux_sym_636 (aux_sym_4501 S) p := by
  have hcomp : (eval p.1).comp (map (algebraMap k ℂ)) =
      (aeval p.1 : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom :=
    RingHom.ext fun h => by simp [eval_map, aeval_def]
  rw [aux_sym_636, aux_sym_4501, Polynomial.eval₂_map, hcomp]
  rfl

theorem poly_alg_hom_eq_of_mvpoly_lem_5 (p : AuxStruct22 n × ℂ) (h : MvPolynomial (Fin n) k) :
    auxDef_11006 p (Polynomial.C h) = eval p.1 (map (algebraMap k ℂ) h) := by
  rw [auxDef_11006, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, eval_map]
  exact aeval_def p.1 h

variable {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : aux_sym_280 n}

theorem AuxNs5296.eq_zero_of_mvpoly_poly_lem_4 (aux_sym_5944 : AuxNs5296 ξ t Δ Z)
    {S : Polynomial (MvPolynomial (Fin n) k)}
    (hS : ringHomDef_45 ξ t S = 0) {p : AuxStruct22 n × ℂ} (hp : p ∈ Z.aux_sym_8060) : auxDef_11006 p S = 0 := by
  obtain ⟨P, hP, -, aux_sym_5181⟩ := aux_sym_5944.2.1
  obtain ⟨Q, rfl⟩ := (aux_sym_5181 S).1 hS
  have hPp : auxDef_11006 p P = 0 := by
    rw [eq_of_mvpoly_poly_lem_27, ← hP]
    exact hp.1
  rw [map_mul, hPp, zero_mul]

theorem AuxNs5296.eq_of_mvpoly_poly_lem_49 (aux_sym_5944 : AuxNs5296 ξ t Δ Z) {S S' : Polynomial (MvPolynomial (Fin n) k)}
    (hS : ringHomDef_45 ξ t S = ringHomDef_45 ξ t S') {p : AuxStruct22 n × ℂ}
    (hp : p ∈ Z.aux_sym_8060) : auxDef_11006 p S = auxDef_11006 p S' := by
  have hdiff := aux_sym_5944.eq_zero_of_mvpoly_poly_lem_4 (S := S - S') (by rw [map_sub, hS, sub_self]) hp
  rwa [map_sub, sub_eq_zero] at hdiff

theorem AuxNs5296.poly_eval_eq_of_complex_lem_4 (aux_sym_5944 : AuxNs5296 ξ t Δ Z) (p : AuxStruct22 n × ℂ) :
    auxDef_11006 p (Polynomial.C Δ) = eval p.1 Z.aux_sym_8326 := by
  rw [aux_sym_5944.1]
  exact poly_alg_hom_eq_of_mvpoly_lem_5 p Δ

end aux_sym_5167.AuxNs5459
