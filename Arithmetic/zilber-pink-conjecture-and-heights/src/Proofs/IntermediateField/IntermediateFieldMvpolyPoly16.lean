import Mathlib
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly24
import Proofs.Polynomial.PolyMatrixDet13

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.C

open Polynomial

noncomputable section

instance h_step_33564 : IsAlgClosed aux_sym_4014 :=
  (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed

def polyRingHomAlgHomDef_4 (k : Type) [Field k] [Algebra k ℂ] :
    Polynomial (Polynomial k) →+* Polynomial (Polynomial ℂ) :=
  Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap k ℂ))

def aux_sym_3604 {r : ℕ} (t : Fin r → ℂ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range t)

def AuxNs335 : Prop :=
  ∀ (K : Type) [Field K] [Algebra K ℂ] (y : ℂ), Transcendental K y →
    ∀ m : ℤ, ∃ σ : ℂ →ₐ[K] ℂ, σ y = y + (m : ℂ)

def auxDef_5558 : Prop :=
  ∀ (k : Type) [Field k] [Algebra k ℂ] (Φ : Polynomial (Polynomial ℂ)),
    ∃ (q : ℕ) (b : Fin q → ℂ) (Ψ : Fin q → Polynomial (Polynomial k)),
      LinearIndependent k b ∧ Φ = ∑ j, C (C (b j)) * polyRingHomAlgHomDef_4 k (Ψ j)

def polyLinIndepComplexDef : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ Φ : Polynomial (Polynomial ℂ),
    (∀ x y : ℂ, evalEval x y Φ = 0 ↔ complexDef_349 N x y) →
      ∀ (q : ℕ) (b : Fin q → ℂ) (Ψ : Fin q → Polynomial (Polynomial aux_sym_4014)),
        LinearIndependent aux_sym_4014 b → Φ = ∑ j, C (C (b j)) * polyRingHomAlgHomDef_4 aux_sym_4014 (Ψ j) →
          ∀ x y : ℂ, complexDef_349 N x y ↔ ∀ j, evalEval x y (polyRingHomAlgHomDef_4 aux_sym_4014 (Ψ j)) = 0

def aux_sym_6164 : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ (q : ℕ) (Ψ : Fin q → Polynomial (Polynomial aux_sym_4014)),
    ∀ x y : ℂ, complexDef_349 N x y ↔ ∀ j, evalEval x y (polyRingHomAlgHomDef_4 aux_sym_4014 (Ψ j)) = 0

def complexDef_438 : Prop :=
  ∀ (N : ℕ) (x y : ℂ), complexDef_349 N x y → IsAlgebraic ℚ x → IsAlgebraic ℚ y

def aux_sym_8862 : Prop :=
  ∀ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t →
    ∀ (m : ℕ) (x y : ℂ), IsAlgebraic (aux_sym_3604 t) x → IsAlgebraic (aux_sym_3604 t) y →
      (minpoly (aux_sym_3604 t) x).natDegree ≤ m → (minpoly (aux_sym_3604 t) y).natDegree ≤ m →
        ∀ b : Polynomial ℚ, aeval x b ≠ 0 →
          ∃ (a : Fin r → ℚ) (x' y' : aux_sym_4014), aeval (x' : ℂ) b ≠ 0 ∧
            (minpoly ℚ (x' : ℂ)).natDegree ≤ m ∧ (minpoly ℚ (y' : ℂ)).natDegree ≤ m ∧
              ∀ P : MvPolynomial (Fin r ⊕ Fin 2) aux_sym_4014,
                MvPolynomial.aeval (Sum.elim t ![x, y]) P = 0 →
                  MvPolynomial.aeval (Sum.elim (fun i => ((a i : ℚ) : ℂ)) ![(x' : ℂ), (y' : ℂ)]) P = 0

def polyComplexDef : Prop :=
  ∀ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t →
    ∀ (m : ℕ) (x : ℂ), x ∈ algebraicClosure ℚ ℂ → (minpoly (aux_sym_3604 t) x).natDegree ≤ m →
      (minpoly ℚ x).natDegree ≤ m

def algHomComplexDef_13 : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [Algebra K F] [Algebra.IsAlgebraic K F] [Algebra K ℂ]
    (ι ι' : F →ₐ[K] ℂ), ∃ σ : ℂ →ₐ[K] ℂ, σ.comp ι = ι'

def algHomComplexDef_7 : Prop :=
  ∀ (K : Type) [Field K] [Algebra K ℂ] (y : ℂ), IsAlgebraic K y →
    (∀ σ : ℂ →ₐ[K] ℂ, σ y = y) → y ∈ Set.range (algebraMap K ℂ)

def aux_sym_4746 : Prop := algHomComplexDef_13 ∧ algHomComplexDef_7

def auxDef_6076 : Prop := AuxNs335 ∧ auxDef_5558 ∧ polyLinIndepComplexDef ∧ complexDef_438 ∧ aux_sym_8862 ∧ aux_sym_4746

theorem alg_hom_complex_eq_of_poly_lem_4 (k : Type) [Field k] [Algebra k ℂ] (x y : k)
    (p : Polynomial (Polynomial k)) :
    evalEval (algebraMap k ℂ x) (algebraMap k ℂ y) (polyRingHomAlgHomDef_4 k p) = algebraMap k ℂ (evalEval x y p) := by
  unfold polyRingHomAlgHomDef_4
  rw [Polynomial.coe_mapRingHom]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [evalEval_add, hp, hq]
  | monomial n a => simp [evalEval, eval_monomial, eval_map]

theorem alg_hom_complex_iff_of_poly_lem (k : Type) [Field k] [Algebra k ℂ] {q : ℕ} (b : Fin q → ℂ)
    (Ψ : Fin q → Polynomial (Polynomial k)) (hb : LinearIndependent k b) (x y : k) :
    evalEval (algebraMap k ℂ x) (algebraMap k ℂ y) (∑ j, C (C (b j)) * polyRingHomAlgHomDef_4 k (Ψ j)) = 0 ↔
      ∀ j, evalEval x y (Ψ j) = 0 := by
  have hsum : evalEval (algebraMap k ℂ x) (algebraMap k ℂ y) (∑ j, C (C (b j)) * polyRingHomAlgHomDef_4 k (Ψ j)) =
      ∑ j, evalEval x y (Ψ j) • b j := by
    rw [Polynomial.evalEval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.eval_C, alg_hom_complex_eq_of_poly_lem_4,
      Algebra.smul_def, mul_comm]
  rw [hsum]
  constructor
  · intro h
    exact Fintype.linearIndependent_iff.1 hb _ h
  · intro h
    simp [h]

theorem aux_lem_12182 (aux_sym_5952 : aux_sym_1422.J.polyComplexDef_5) (hD : auxDef_5558) (hC : polyLinIndepComplexDef) : aux_sym_6164 := by
  intro N hN
  obtain ⟨Φ, -, hΦ⟩ := aux_sym_5952 N hN
  obtain ⟨q, b, Ψ, hb, h_step_31253⟩ := hD aux_sym_4014 Φ
  exact ⟨q, Ψ, hC N hN Φ hΦ q b Ψ hb h_step_31253⟩

theorem complex_mem_lem_80 (h : complexDef_438) (N : ℕ) (x y : ℂ) (hxy : complexDef_349 N x y)
    (hx : x ∈ algebraicClosure ℚ ℂ) : y ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff.2 (h N x y hxy (mem_algebraicClosure_iff.1 hx))

theorem aux_lem_19066 (h : aux_sym_8862) : polyComplexDef := by
  intro r t ht m x hx aux_sym_8921
  have halg : IsAlgebraic (aux_sym_3604 t) x :=
    (mem_algebraicClosure_iff.1 hx).extendScalars (algebraMap ℚ (aux_sym_3604 t)).injective
  obtain ⟨a, x', y', -, hx', -, hP⟩ := h r t ht m x x halg halg aux_sym_8921 aux_sym_8921 1 (by simp)
  have key := hP (MvPolynomial.X (Sum.inr 0) - MvPolynomial.C (⟨x, hx⟩ : aux_sym_4014)) (by simp)
  have hxx : (x' : ℂ) = x := by
    have := key
    simp at this
    exact sub_eq_zero.1 this
  rw [← hxx]
  exact hx'

end

end aux_sym_1422.C
