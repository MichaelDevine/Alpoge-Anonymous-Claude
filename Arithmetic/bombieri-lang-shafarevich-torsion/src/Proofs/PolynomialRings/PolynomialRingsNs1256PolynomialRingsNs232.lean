import Proofs.PolynomialRings.DPolynomialRingsLe

namespace Arithmetic2.PolynomialRingsNs1256
open NumberField Polynomial
section
variable {F : Type} [Field F]
structure PolynomialRingsNs232 (a N : ℕ) (G : (MvPolynomial (Fin 2) F)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))
noncomputable def tensor_liouville_le_lem_2 (G H : (MvPolynomial (Fin 2) F)[X]) : MvPolynomial (Fin 2) F :=
  Algebra.norm (MvPolynomial (Fin 2) F) (AdjoinRoot.mk G H)
noncomputable def val_iff_lem_160 (i : Fin 2) (G : (MvPolynomial (Fin 2) F)[X]) : (MvPolynomial (Fin 2) F)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))
noncomputable def mvpolyPolyDerivDef_68 (G : (MvPolynomial (Fin 2) F)[X]) (α β : F) (lm : MvPolynomial (Fin 2) F) :=
  C (MvPolynomial.C α) * val_iff_lem_160 0 G + C (MvPolynomial.C β) * val_iff_lem_160 1 G + C lm * derivative G
structure Data2 (a N : ℕ) (G : (MvPolynomial (Fin 2) F)[X]) (α β : F) (lm : MvPolynomial (Fin 2) F) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : PolynomialRingsNs232 a N G
  lam : lm.IsHomogeneous (a - 1)
  complex_analytic_eq_zero_of_mvpoly_poly_lem_12 : Irreducible (G.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F))))
  R : ∀ h : MvPolynomial (Fin 2) F, h ∣ tensor_liouville_le_lem_2 G (derivative G) → h ∣ tensor_liouville_le_lem_2 G (mvpolyPolyDerivDef_68 G α β lm) →
    h.totalDegree + 2 * N < a * N * (N - 1)
variable [NumberField F]
noncomputable def hP_2 (P : MvPolynomial (Fin 2) F) : ℝ := ∑ m ∈ P.support, AbcStatement.ht (P.coeff m)
noncomputable def suppCoeffSumDef (G : (MvPolynomial (Fin 2) F)[X]) : ℝ := ∑ i ∈ G.support, hP_2 (G.coeff i)
end
def CoreArithmeticNs3096 (a N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (MvPolynomial (Fin 2) F)[X]) (α β : F) (lm : MvPolynomial (Fin 2) F), Data2 a N G α β lm →
  ∀ s t : F, eval₂ (MvPolynomial.eval ![1, t]) s G = 0 →
    AbcStatement.ht t ≤ A * (1 + suppCoeffSumDef G + AbcStatement.ht α + AbcStatement.ht β + hP_2 lm + Real.log |(discr F : ℝ)|)
def IsPolynomialRingsExistsPred278 : Prop := ∀ a N d : ℕ, ∃ A : ℝ, CoreArithmeticNs3096 a N d A
def IsComputableExistsPred184 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ a N d, CoreArithmeticNs3096 a N d (A (a, N, d))

theorem polynomial_rings_eq_lem_874 {a N d : ℕ} {A : ℝ} (h : Arithmetic2.D.CoreArithmeticNs3096 a N d A) : CoreArithmeticNs3096 a N d A := by
  intro F _ _ hd G α β lm hD s t hst
  exact h F hd G α β lm ⟨hD.a1, hD.N2, ⟨hD.form.monic, hD.form.deg, hD.form.hom⟩, hD.lam, hD.complex_analytic_eq_zero_of_mvpoly_poly_lem_12, hD.R⟩ s t hst

theorem polynomial_rings_eq_lem_1126 (h : Arithmetic2.D.IsPolynomialRingsExistsPred120) : IsPolynomialRingsExistsPred278 := fun a N d => (h a N d).imp fun _ => polynomial_rings_eq_lem_874

theorem polynomial_rings_eq_lem_3328 (h : Arithmetic2.D.IsComputableExistsPred124) : IsComputableExistsPred184 := by
  obtain ⟨A, hA, hc⟩ := h
  exact ⟨fun q => A q.1 q.2.1 q.2.2, hA, fun a N d => polynomial_rings_eq_lem_874 (hc a N d)⟩

end Arithmetic2.PolynomialRingsNs1256
