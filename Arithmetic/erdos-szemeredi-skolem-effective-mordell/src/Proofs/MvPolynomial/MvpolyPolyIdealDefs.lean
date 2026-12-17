module
public import Proofs.MvPolynomial.MvpolyPolyMatrix39

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

structure AuxNs4691.MvpolyPolyIdealStruct {g M : ℕ} (T : AuxNs4691 g M) : Prop where
  poly_fld_6 : T.Φ = Polynomial.cyclotomic (8 * M ^ 2) ℤ
  aux_sym_4035 : ∀ σ : aux_sym_10374 g 2 → aux_sym_10374 g M, auxDef_13019 σ → prodDef_72 M σ ≠ 0 →
    ∃ k, T.ρ (T.ch k) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (prodDef_72 M σ).1
  mvpoly_ideal_fld : ∀ f : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ, T.ch T.k₂ * f ∈ T.cone.I ⊔ Ideal.span {T.ch T.k₁} →
    ∃ n : ℕ, 0 < n ∧ C (n : ℤ) * f ∈ T.cone.I ⊔ Ideal.span {T.ch T.k₁}

end aux_sym_5167.aux_sym_6953
