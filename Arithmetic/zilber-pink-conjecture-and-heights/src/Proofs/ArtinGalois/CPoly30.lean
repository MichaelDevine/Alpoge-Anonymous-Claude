import Mathlib
import Proofs.ArtinGalois.PolynomialRingsNs360ComplexAnalytic42
import Proofs.MatrixLinear.JMatrixLinearNs120

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.C

open Polynomial

noncomputable section

instance h_step_hyp_38014 : IsAlgClosed AlgebraicNumbers :=
  (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed

def polyDef_30 (k : Type) [Field k] [Algebra k ℂ] :
    Polynomial (Polynomial k) →+* Polynomial (Polynomial ℂ) :=
  Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap k ℂ))

def MatrixLinearNs972 {r : ℕ} (t : Fin r → ℂ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range t)

def SchemesCurvesNs34 : Prop :=
  ∀ (K : Type) [Field K] [Algebra K ℂ] (y : ℂ), Transcendental K y →
    ∀ m : ℤ, ∃ σ : ℂ →ₐ[K] ℂ, σ y = y + (m : ℂ)

def IsMatrixLinearEqPred740 : Prop :=
  ∀ (k : Type) [Field k] [Algebra k ℂ] (Φ : Polynomial (Polynomial ℂ)),
    ∃ (q : ℕ) (b : Fin q → ℂ) (Ψ : Fin q → Polynomial (Polynomial k)),
      LinearIndependent k b ∧ Φ = ∑ j, C (C (b j)) * polyDef_30 k (Ψ j)

def IsPolyLinIndepSumIffPred : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ Φ : Polynomial (Polynomial ℂ),
    (∀ x y : ℂ, evalEval x y Φ = 0 ↔ IsPolynomialRingsExistsPred266 N x y) →
      ∀ (q : ℕ) (b : Fin q → ℂ) (Ψ : Fin q → Polynomial (Polynomial AlgebraicNumbers)),
        LinearIndependent AlgebraicNumbers b → Φ = ∑ j, C (C (b j)) * polyDef_30 AlgebraicNumbers (Ψ j) →
          ∀ x y : ℂ, IsPolynomialRingsExistsPred266 N x y ↔ ∀ j, evalEval x y (polyDef_30 AlgebraicNumbers (Ψ j)) = 0

def MatrixLinearNs1582 : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ (q : ℕ) (Ψ : Fin q → Polynomial (Polynomial AlgebraicNumbers)),
    ∀ x y : ℂ, IsPolynomialRingsExistsPred266 N x y ↔ ∀ j, evalEval x y (polyDef_30 AlgebraicNumbers (Ψ j)) = 0

def IsArtinGaloisEqPred1496 : Prop :=
  ∀ (N : ℕ) (x y : ℂ), IsPolynomialRingsExistsPred266 N x y → IsAlgebraic ℚ x → IsAlgebraic ℚ y

def PolynomialRingsNs1868 : Prop :=
  ∀ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t →
    ∀ (m : ℕ) (x y : ℂ), IsAlgebraic (MatrixLinearNs972 t) x → IsAlgebraic (MatrixLinearNs972 t) y →
      (minpoly (MatrixLinearNs972 t) x).natDegree ≤ m → (minpoly (MatrixLinearNs972 t) y).natDegree ≤ m →
        ∀ b : Polynomial ℚ, aeval x b ≠ 0 →
          ∃ (a : Fin r → ℚ) (x' y' : AlgebraicNumbers), aeval (x' : ℂ) b ≠ 0 ∧
            (minpoly ℚ (x' : ℂ)).natDegree ≤ m ∧ (minpoly ℚ (y' : ℂ)).natDegree ≤ m ∧
              ∀ P : MvPolynomial (Fin r ⊕ Fin 2) AlgebraicNumbers,
                MvPolynomial.aeval (Sum.elim t ![x, y]) P = 0 →
                  MvPolynomial.aeval (Sum.elim (fun i => ((a i : ℚ) : ℂ)) ![(x' : ℂ), (y' : ℂ)]) P = 0

def IsNatDegLePred : Prop :=
  ∀ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t →
    ∀ (m : ℕ) (x : ℂ), x ∈ algebraicClosure ℚ ℂ → (minpoly (MatrixLinearNs972 t) x).natDegree ≤ m →
      (minpoly ℚ x).natDegree ≤ m

def ArtinGaloisStruct286 : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [Algebra K F] [Algebra.IsAlgebraic K F] [Algebra K ℂ]
    (ι ι' : F →ₐ[K] ℂ), ∃ σ : ℂ →ₐ[K] ℂ, σ.comp ι = ι'

def ArtinGaloisStruct178 : Prop :=
  ∀ (K : Type) [Field K] [Algebra K ℂ] (y : ℂ), IsAlgebraic K y →
    (∀ σ : ℂ →ₐ[K] ℂ, σ y = y) → y ∈ Set.range (algebraMap K ℂ)

def MatrixLinearNs1222 : Prop := ArtinGaloisStruct286 ∧ ArtinGaloisStruct178

def IsPolyEqPred4 : Prop := SchemesCurvesNs34 ∧ IsMatrixLinearEqPred740 ∧ IsPolyLinIndepSumIffPred ∧ IsArtinGaloisEqPred1496 ∧ PolynomialRingsNs1868 ∧ MatrixLinearNs1222

theorem artin_galois_eq_of_poly_lem_10 (k : Type) [Field k] [Algebra k ℂ] (x y : k)
    (p : Polynomial (Polynomial k)) :
    evalEval (algebraMap k ℂ x) (algebraMap k ℂ y) (polyDef_30 k p) = algebraMap k ℂ (evalEval x y p) := by
  unfold polyDef_30
  rw [Polynomial.coe_mapRingHom]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [evalEval_add, hp, hq]
  | monomial n a => simp [evalEval, eval_monomial, eval_map]

theorem sum_iff_of_poly_lin_indep_lem (k : Type) [Field k] [Algebra k ℂ] {q : ℕ} (b : Fin q → ℂ)
    (Ψ : Fin q → Polynomial (Polynomial k)) (hb : LinearIndependent k b) (x y : k) :
    evalEval (algebraMap k ℂ x) (algebraMap k ℂ y) (∑ j, C (C (b j)) * polyDef_30 k (Ψ j)) = 0 ↔
      ∀ j, evalEval x y (Ψ j) = 0 := by
  have hsum : evalEval (algebraMap k ℂ x) (algebraMap k ℂ y) (∑ j, C (C (b j)) * polyDef_30 k (Ψ j)) =
      ∑ j, evalEval x y (Ψ j) • b j := by
    rw [Polynomial.evalEval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.eval_C, artin_galois_eq_of_poly_lem_10,
      Algebra.smul_def, mul_comm]
  rw [hsum]
  constructor
  · intro h
    exact Fintype.linearIndependent_iff.1 hb _ h
  · intro h
    simp [h]

theorem artin_galois_eq_lem_3746 (matrix_eq_zero_lem_168 : PolynomialRingsNs360.J.IsPolyIffPred) (hD : IsMatrixLinearEqPred740) (hC : IsPolyLinIndepSumIffPred) : MatrixLinearNs1582 := by
  intro N hN
  obtain ⟨Φ, -, hΦ⟩ := matrix_eq_zero_lem_168 N hN
  obtain ⟨q, b, Ψ, hb, h_exists_hyp_268⟩ := hD AlgebraicNumbers Φ
  exact ⟨q, Ψ, hC N hN Φ hΦ q b Ψ hb h_exists_hyp_268⟩

theorem artin_galois_mem_lem_1368 (h : IsArtinGaloisEqPred1496) (N : ℕ) (x y : ℂ) (hxy : IsPolynomialRingsExistsPred266 N x y)
    (hx : x ∈ algebraicClosure ℚ ℂ) : y ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff.2 (h N x y hxy (mem_algebraicClosure_iff.1 hx))

theorem artin_galois_eq_lem_5950 (h : PolynomialRingsNs1868) : IsNatDegLePred := by
  intro r t ht m x hx IsPolyCoeffNatDegLePred6
  have halg : IsAlgebraic (MatrixLinearNs972 t) x :=
    (mem_algebraicClosure_iff.1 hx).extendScalars (algebraMap ℚ (MatrixLinearNs972 t)).injective
  obtain ⟨a, x', y', -, hx', -, hP⟩ := h r t ht m x x halg halg IsPolyCoeffNatDegLePred6 IsPolyCoeffNatDegLePred6 1 (by simp)
  have key := hP (MvPolynomial.X (Sum.inr 0) - MvPolynomial.C (⟨x, hx⟩ : AlgebraicNumbers)) (by simp)
  have hxx : (x' : ℂ) = x := by
    have := key
    simp at this
    exact sub_eq_zero.1 this
  rw [← hxx]
  exact hx'

end

end PolynomialRingsNs360.C
