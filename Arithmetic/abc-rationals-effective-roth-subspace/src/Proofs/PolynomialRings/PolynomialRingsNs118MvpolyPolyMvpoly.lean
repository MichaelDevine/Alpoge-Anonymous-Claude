import Proofs.CoreArithmetic.CurvesComputableEq252

noncomputable section

namespace ExplicitBounds.Curves.PolynomialRingsNs118

open NumberField Polynomial

section
variable {F : Type} [Field F]

structure MvpolyPolyMvpolyStruct14 (a N : ℕ) (G : (MvPolynomial (Fin 2) F)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

noncomputable def mvpolyPolyDetDef (G H : (MvPolynomial (Fin 2) F)[X]) : MvPolynomial (Fin 2) F :=
  Algebra.norm (MvPolynomial (Fin 2) F) (AdjoinRoot.mk G H)

noncomputable def mvpolyPolyMvpolyDef_98 (i : Fin 2) (G : (MvPolynomial (Fin 2) F)[X]) :
    (MvPolynomial (Fin 2) F)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))

noncomputable def mvpolyPolyDef_442 (G : (MvPolynomial (Fin 2) F)[X]) (α β : F)
    (lm : MvPolynomial (Fin 2) F) :=
  C (MvPolynomial.C α) * mvpolyPolyMvpolyDef_98 0 G + C (MvPolynomial.C β) * mvpolyPolyMvpolyDef_98 1 G +
    C lm * derivative G

structure MvpolyPolyStruct126 (a N : ℕ) (G : (MvPolynomial (Fin 2) F)[X]) (α β : F)
    (lm : MvPolynomial (Fin 2) F) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : MvpolyPolyMvpolyStruct14 a N G
  lam : lm.IsHomogeneous (a - 1)
  complex_analytic_eq_zero_of_mvpoly_poly_lem_12 : Irreducible (G.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F))))
  R : ∀ h : MvPolynomial (Fin 2) F, h ∣ mvpolyPolyDetDef G (derivative G) →
    h ∣ mvpolyPolyDetDef G (mvpolyPolyDef_442 G α β lm) → h.totalDegree + 2 * N < a * N * (N - 1)

end

section
variable {F : Type} [Field F]
variable [NumberField F]

noncomputable def linearRecurrenceDef_120 (P : MvPolynomial (Fin 2) F) : ℝ :=
  ∑ m ∈ P.support, AbcStatement.ht (P.coeff m)

noncomputable def matrix_linear_prop_lem_192 (G : (MvPolynomial (Fin 2) F)[X]) : ℝ :=
  ∑ i ∈ G.support, linearRecurrenceDef_120 (G.coeff i)

end

section

def IsCoreArithmeticLtPred48 (a N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (MvPolynomial (Fin 2) F)[X]) (α β : F) (lm : MvPolynomial (Fin 2) F),
    MvpolyPolyStruct126 a N G α β lm →
  ∀ s t : F, eval₂ (MvPolynomial.eval ![1, t]) s G = 0 →
    AbcStatement.ht t ≤ A * (1 + matrix_linear_prop_lem_192 G + AbcStatement.ht α + AbcStatement.ht β + linearRecurrenceDef_120 lm +
      Real.log |(discr F : ℝ)|)

def PolynomialRingsNs518 : Prop := ∀ a N d : ℕ, ∃ A : ℝ, IsCoreArithmeticLtPred48 a N d A

def IsComputableExistsPred18 : Prop :=
  ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ a N d, IsCoreArithmeticLtPred48 a N d (A (a, N, d))

theorem polynomial_rings_eq_lem_2342 {a N d : ℕ} {A : ℝ} (h : Arithmetic2.D.CoreArithmeticNs3096 a N d A) : IsCoreArithmeticLtPred48 a N d A :=
  fun F _ _ hd G α β lm hD ↦
    h F hd G α β lm
      ⟨hD.a1, hD.N2, ⟨hD.form.monic, hD.form.deg, hD.form.hom⟩, hD.lam, hD.complex_analytic_eq_zero_of_mvpoly_poly_lem_12, hD.R⟩

theorem polynomial_rings_eq_lem_632 (h : Arithmetic2.D.IsPolynomialRingsExistsPred120) : PolynomialRingsNs518 :=
  fun a N d ↦ (h a N d).imp fun _ ↦ polynomial_rings_eq_lem_2342

theorem polynomial_rings_eq_lem_1722 (h : Arithmetic2.D.IsComputableExistsPred124) : IsComputableExistsPred18 :=
  let ⟨A, hA, hc⟩ := h
  ⟨fun q ↦ A q.1 q.2.1 q.2.2, hA, fun a N d ↦ polynomial_rings_eq_lem_2342 (hc a N d)⟩

end

theorem abelianHeightsDef_108 : PolynomialRingsNs518 :=
  polynomial_rings_eq_lem_632 polynomialRingsDef_430

theorem polynomial_rings_eq_lem_6738 : IsComputableExistsPred18 :=
  polynomial_rings_eq_lem_1722 core_arithmetic_eq_lem_6462

end ExplicitBounds.Curves.PolynomialRingsNs118
