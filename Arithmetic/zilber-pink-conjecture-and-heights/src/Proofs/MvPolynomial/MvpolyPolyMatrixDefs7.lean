import Proofs.NumberField.NumberFieldMvpolyPoly139

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.M
open aux_sym_6671 aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 Matrix MvPolynomial

structure aux_sym_2934 {T : aux_sym_6157} (m : T.aux_sym_6412) (R : ℕ) {r : ℕ} (π : Matrix (Fin r) m.κ ℤ) (x : Fin r → T.R) : Prop where
  sz : ∀ b i, |π b i| ≤ R
  eq : x = π.map (Int.cast : ℤ → T.R) *ᵥ m.z
  ind : AlgebraicIndependent aux_sym_4014 x
  int : ∀ i, IsIntegral (Algebra.adjoin aux_sym_4014 (Set.range x)) (m.z i)
variable (F : ℕ → ℕ)
def mvpolyPolyMatrixDef_5 : Prop := auxDef_2177 fun T m R => ∀ r (π : Matrix (Fin r) m.κ ℤ) x, r ≤ R → aux_sym_2934 m R π x → ∀ f ξ, AuxStruct27 ξ → aux_sym_9152 ℂ R (aux_sym_6799 m ξ) (T.ev ξ f) →
  ∃ Q : Polynomial (MvPolynomial (Fin r) aux_sym_4014), Q.Monic ∧ Irreducible Q ∧ Q.natDegree ≤ F R ∧ (∀ i, AuxNs30 (F R) (Q.coeff i)) ∧
    Q.eval₂ (aeval x : _ →ₐ[aux_sym_4014] T.R) f = 0
def polyMatrixAevalDef : Prop := auxDef_2177 fun T m R => ∃ (π : Matrix (Fin (T.n + 1)) m.κ ℤ) (x : _) (s : m.κ → ℤ), aux_sym_2934 m (F R) π x ∧ ∀ i, |s i| ≤ F R ∧
  let A := Algebra.adjoin aux_sym_4014 (Set.range x)
  Polynomial.aeval (∑ i, s i • m.z i) (minpoly A (∑ i, s i • m.z i)).derivative * m.z i ∈ Algebra.adjoin A {∑ i, s i • m.z i}

end aux_sym_4729.M
