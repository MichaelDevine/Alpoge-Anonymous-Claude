module
public import Proofs.AbelianHeights.Siegel
public import Proofs.WittSubspace.PolynomialRingsNs28SubmoduleSumStruct4

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.PolynomialRingsNs28

open MvPolynomial

variable {g M : ℕ} {ε : Type}

def mvpolyPolyIdealDef_58 {σ : Type} (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    Ideal (MvPolynomial σ ℚ) :=
  RingHom.ker (aeval (R := ℚ) fun s (τ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ}) => F s τ.1)

def matrixMatrixDef_120 (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    CoreArithmeticNs3768 g M ⊕ (Frame g M ⊕ ε) → Matrix (Fin g) (Fin g) ℂ → ℂ :=
  Sum.elim (fun c τ => matrixDef_668 M τ c) (Sum.elim (fun f τ => matrixDetMatrixDef_8 M τ f) E)

def mvpolyPolyIdealDef_50 (g M : ℕ) (h_prime_spectrum_hyp_2 : ε → ℕ) : CoreArithmeticNs3768 g M ⊕ (Frame g M ⊕ ε) → ℕ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => abelianHeightsDef_282 g) h_prime_spectrum_hyp_2)

abbrev mvpolyPolyIdealDef_176 (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    Ideal (MvPolynomial (CoreArithmeticNs3768 g M ⊕ (Frame g M ⊕ ε)) ℚ) :=
  mvpolyPolyIdealDef_58 (matrixMatrixDef_120 M E)

abbrev MvpolyPolyMatrixStruct46 (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) : Type :=
  MvPolynomial (CoreArithmeticNs3768 g M ⊕ (Frame g M ⊕ ε)) ℚ ⧸ mvpolyPolyIdealDef_176 M E

def IsAnalyticMatrixEqPred (g M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) (h_prime_spectrum_hyp_2 : ε → ℕ) : Prop :=
  ∃ _ : (mvpolyPolyIdealDef_176 M E).IsPrime,
    (∀ P ∈ mvpolyPolyIdealDef_176 M E, ∀ m,
      weightedHomogeneousComponent (mvpolyPolyIdealDef_50 g M h_prime_spectrum_hyp_2) m P ∈ mvpolyPolyIdealDef_176 M E) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (CoreArithmeticNs3768 g M) ℚ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ mvpolyPolyIdealDef_176 M E) ∧
    (∀ s, ContinuousOn (matrixMatrixDef_120 M E s) {τ | Siegel τ}) ∧
    (∀ Q ∉ mvpolyPolyIdealDef_176 M E, ∀ τ, Siegel τ →
      τ ∈ closure {τ' | Siegel τ' ∧ aeval (fun s => matrixMatrixDef_120 M E s τ') Q ≠ 0}) ∧
    ∀ P Q : MvPolynomial (CoreArithmeticNs3768 g M ⊕ (Frame g M ⊕ ε)) ℚ,
      Q ∉ mvpolyPolyIdealDef_176 M E →
      IsIntegral (MvpolyPolyMatrixStruct46 M E)
        (algebraMap (MvpolyPolyMatrixStruct46 M E) (FractionRing (MvpolyPolyMatrixStruct46 M E))
            (Ideal.Quotient.mk _ P) /
          algebraMap (MvpolyPolyMatrixStruct46 M E) (FractionRing (MvpolyPolyMatrixStruct46 M E))
            (Ideal.Quotient.mk _ Q)) →
      ∃ v : Matrix (Fin g) (Fin g) ℂ → ℂ, ContinuousOn v {τ | Siegel τ} ∧ ∀ τ, Siegel τ →
        aeval (fun s => matrixMatrixDef_120 M E s τ) Q * v τ =
          aeval (fun s => matrixMatrixDef_120 M E s τ) P

def MvpolyPolyIdealStruct114 (g M : ℕ) : Prop :=
  ∃ (η : Type) (_ : Fintype η) (_ : DecidableEq η) (wt : η → ℕ)
    (I : Ideal (MvPolynomial (CoreArithmeticNs3768 g M ⊕ η) ℤ))
    (W : Frame g M → MvPolynomial (CoreArithmeticNs3768 g M ⊕ η) ℤ)
    (value : η → Matrix (Fin g) (Fin g) ℂ → ℂ) (c : ℂ), c ≠ 0 ∧ I.IsPrime ∧
    (∀ G ∈ I, ∀ m, weightedHomogeneousComponent (Sum.elim (fun _ => 1) wt) m G ∈ I) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (CoreArithmeticNs3768 g M) ℤ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ I) ∧
    (∀ f, (W f).IsWeightedHomogeneous (Sum.elim (fun _ => 1) wt) (abelianHeightsDef_282 g)) ∧
    (∀ G, G ∈ I ↔ ∀ τ, Siegel τ →
      aeval (Sum.elim (fun a => matrixDef_668 M τ a) fun y => value y τ) G = 0) ∧
    (∀ τ, Siegel τ → ∀ f,
      aeval (Sum.elim (fun a => matrixDef_668 M τ a) fun y => value y τ) (W f) =
        c * matrixDetMatrixDef_8 M τ f) ∧
    IsIntegrallyClosed
      (MvPolynomial (CoreArithmeticNs3768 g M ⊕ η) ℚ ⧸ Ideal.map (map (Int.castRingHom ℚ)) I)

def MvpolyPolyIdealStruct2 (g M : ℕ) : Prop :=
  ∃ (η : Type) (_ : Fintype η) (_ : DecidableEq η) (wt : η → ℕ)
    (J : Ideal (MvPolynomial (CoreArithmeticNs3768 g M ⊕ η) ℚ)) (mvpolyPolyDef_820 : Frame g M → η)
    (value : η → Matrix (Fin g) (Fin g) ℂ → ℂ), J.IsPrime ∧
    (∀ G ∈ J, ∀ m, weightedHomogeneousComponent (Sum.elim (fun _ => 1) wt) m G ∈ J) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (CoreArithmeticNs3768 g M) ℚ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ J) ∧
    (∀ f, wt (mvpolyPolyDef_820 f) = abelianHeightsDef_282 g) ∧
    (∀ G, G ∈ J ↔ ∀ τ, Siegel τ →
      aeval (Sum.elim (fun a => matrixDef_668 M τ a) fun y => value y τ) G = 0) ∧
    (∀ τ, Siegel τ → ∀ f, value (mvpolyPolyDef_820 f) τ = matrixDetMatrixDef_8 M τ f) ∧
    IsIntegrallyClosed (MvPolynomial (CoreArithmeticNs3768 g M ⊕ η) ℚ ⧸ J)

def IsMatrixEqPred34 : Prop :=
  MvpolyPolyIdealStruct144 → ∀ (g M : ℕ) (ε : Type) [Finite ε]
    (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) (h_prime_spectrum_hyp_2 : ε → ℕ), IsAnalyticMatrixEqPred g M E h_prime_spectrum_hyp_2 →
    MvpolyPolyIdealStruct2 g M

def IsMatrixEqPred16 : Prop :=
  ∀ g M : ℕ, MvpolyPolyIdealStruct2 g M → MvpolyPolyIdealStruct114 g M

theorem witt_subspace_prop_of_matrix_lem_8 (h₁ : IsMatrixEqPred34) (h₂ : IsMatrixEqPred16)
    (hN : MvpolyPolyIdealStruct144) (g M : ℕ) (ε : Type) [Finite ε]
    (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) (h_prime_spectrum_hyp_2 : ε → ℕ) (hA : IsAnalyticMatrixEqPred g M E h_prime_spectrum_hyp_2) :
    MvpolyPolyIdealStruct114 g M :=
  h₂ g M (h₁ hN g M ε E h_prime_spectrum_hyp_2 hA)

end Arithmetic2.AbelianHeights.PolynomialRingsNs28
