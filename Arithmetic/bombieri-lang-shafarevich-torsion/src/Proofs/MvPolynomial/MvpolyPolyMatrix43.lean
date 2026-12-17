module
public import Proofs.NumberField.NumberFieldMatrixDet20
public import Proofs.MvPolynomial.MvpolyPolySubmodule3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs109

open MvPolynomial

variable {g M : ℕ} {ε : Type}

def mvpolyMatrixIdealDef_4 {σ : Type} (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    Ideal (MvPolynomial σ ℚ) :=
  RingHom.ker (aeval (R := ℚ) fun s (τ : {τ : Matrix (Fin g) (Fin g) ℂ // AuxNs1421 τ}) => F s τ.1)

def matrixComplexDef_69 (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    aux_sym_10374 g M ⊕ (Frame g M ⊕ ε) → Matrix (Fin g) (Fin g) ℂ → ℂ :=
  Sum.elim (fun c τ => matrixComplexDef_138 M τ c) (Sum.elim (fun f τ => auxDef_8630 M τ f) E)

def auxDef_3269 (g M : ℕ) (h_step_15634 : ε → ℕ) : aux_sym_10374 g M ⊕ (Frame g M ⊕ ε) → ℕ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => auxDef_4242 g) h_step_15634)

abbrev mvpolyMatrixIdealDef_10 (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    Ideal (MvPolynomial (aux_sym_10374 g M ⊕ (Frame g M ⊕ ε)) ℚ) :=
  mvpolyMatrixIdealDef_4 (matrixComplexDef_69 M E)

abbrev mvpolyMatrixComplexDef_34 (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) : Type :=
  MvPolynomial (aux_sym_10374 g M ⊕ (Frame g M ⊕ ε)) ℚ ⧸ mvpolyMatrixIdealDef_10 M E

def matrixComplexDef_198 (g M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) (h_step_15634 : ε → ℕ) : Prop :=
  ∃ _ : (mvpolyMatrixIdealDef_10 M E).IsPrime,
    (∀ P ∈ mvpolyMatrixIdealDef_10 M E, ∀ m,
      weightedHomogeneousComponent (auxDef_3269 g M h_step_15634) m P ∈ mvpolyMatrixIdealDef_10 M E) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (aux_sym_10374 g M) ℚ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ mvpolyMatrixIdealDef_10 M E) ∧
    (∀ s, ContinuousOn (matrixComplexDef_69 M E s) {τ | AuxNs1421 τ}) ∧
    (∀ Q ∉ mvpolyMatrixIdealDef_10 M E, ∀ τ, AuxNs1421 τ →
      τ ∈ closure {τ' | AuxNs1421 τ' ∧ aeval (fun s => matrixComplexDef_69 M E s τ') Q ≠ 0}) ∧
    ∀ P Q : MvPolynomial (aux_sym_10374 g M ⊕ (Frame g M ⊕ ε)) ℚ,
      Q ∉ mvpolyMatrixIdealDef_10 M E →
      IsIntegral (mvpolyMatrixComplexDef_34 M E)
        (algebraMap (mvpolyMatrixComplexDef_34 M E) (FractionRing (mvpolyMatrixComplexDef_34 M E))
            (Ideal.Quotient.mk _ P) /
          algebraMap (mvpolyMatrixComplexDef_34 M E) (FractionRing (mvpolyMatrixComplexDef_34 M E))
            (Ideal.Quotient.mk _ Q)) →
      ∃ v : Matrix (Fin g) (Fin g) ℂ → ℂ, ContinuousOn v {τ | AuxNs1421 τ} ∧ ∀ τ, AuxNs1421 τ →
        aeval (fun s => matrixComplexDef_69 M E s τ) Q * v τ =
          aeval (fun s => matrixComplexDef_69 M E s τ) P

def mvpolyPolyMatrixDef_10 (g M : ℕ) : Prop :=
  ∃ (η : Type) (_ : Fintype η) (_ : DecidableEq η) (wt : η → ℕ)
    (I : Ideal (MvPolynomial (aux_sym_10374 g M ⊕ η) ℤ))
    (W : Frame g M → MvPolynomial (aux_sym_10374 g M ⊕ η) ℤ)
    (value : η → Matrix (Fin g) (Fin g) ℂ → ℂ) (c : ℂ), c ≠ 0 ∧ I.IsPrime ∧
    (∀ G ∈ I, ∀ m, weightedHomogeneousComponent (Sum.elim (fun _ => 1) wt) m G ∈ I) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (aux_sym_10374 g M) ℤ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ I) ∧
    (∀ f, (W f).IsWeightedHomogeneous (Sum.elim (fun _ => 1) wt) (auxDef_4242 g)) ∧
    (∀ G, G ∈ I ↔ ∀ τ, AuxNs1421 τ →
      aeval (Sum.elim (fun a => matrixComplexDef_138 M τ a) fun y => value y τ) G = 0) ∧
    (∀ τ, AuxNs1421 τ → ∀ f,
      aeval (Sum.elim (fun a => matrixComplexDef_138 M τ a) fun y => value y τ) (W f) =
        c * auxDef_8630 M τ f) ∧
    IsIntegrallyClosed
      (MvPolynomial (aux_sym_10374 g M ⊕ η) ℚ ⧸ Ideal.map (map (Int.castRingHom ℚ)) I)

def mvpolyPolyMatrixDef_3 (g M : ℕ) : Prop :=
  ∃ (η : Type) (_ : Fintype η) (_ : DecidableEq η) (wt : η → ℕ)
    (J : Ideal (MvPolynomial (aux_sym_10374 g M ⊕ η) ℚ)) (aux_sym_6132 : Frame g M → η)
    (value : η → Matrix (Fin g) (Fin g) ℂ → ℂ), J.IsPrime ∧
    (∀ G ∈ J, ∀ m, weightedHomogeneousComponent (Sum.elim (fun _ => 1) wt) m G ∈ J) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (aux_sym_10374 g M) ℚ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ J) ∧
    (∀ f, wt (aux_sym_6132 f) = auxDef_4242 g) ∧
    (∀ G, G ∈ J ↔ ∀ τ, AuxNs1421 τ →
      aeval (Sum.elim (fun a => matrixComplexDef_138 M τ a) fun y => value y τ) G = 0) ∧
    (∀ τ, AuxNs1421 τ → ∀ f, value (aux_sym_6132 f) τ = auxDef_8630 M τ f) ∧
    IsIntegrallyClosed (MvPolynomial (aux_sym_10374 g M ⊕ η) ℚ ⧸ J)

def matrixComplexDef_79 : Prop :=
  mvpolyPolyIdealDef_21 → ∀ (g M : ℕ) (ε : Type) [Finite ε]
    (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) (h_step_15634 : ε → ℕ), matrixComplexDef_198 g M E h_step_15634 →
    mvpolyPolyMatrixDef_3 g M

def auxDef_1981 : Prop :=
  ∀ g M : ℕ, mvpolyPolyMatrixDef_3 g M → mvpolyPolyMatrixDef_10 g M

theorem of_matrix_complex_lem_34 (h₁ : matrixComplexDef_79) (h₂ : auxDef_1981)
    (hN : mvpolyPolyIdealDef_21) (g M : ℕ) (ε : Type) [Finite ε]
    (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) (h_step_15634 : ε → ℕ) (hA : matrixComplexDef_198 g M E h_step_15634) :
    mvpolyPolyMatrixDef_10 g M :=
  h₂ g M (h₁ hN g M ε E h_step_15634 hA)

end aux_sym_5167.aux_sym_6953.AuxNs109
