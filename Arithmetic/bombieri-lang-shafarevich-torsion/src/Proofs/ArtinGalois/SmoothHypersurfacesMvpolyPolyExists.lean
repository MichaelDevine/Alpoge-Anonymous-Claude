import Proofs.ArtinGalois.SmoothHypersurfacesDefsPolynomialRingsNs10

noncomputable section

open MvPolynomial

namespace SmoothHypersurfaces

def IsMvpolyPolyExistsPred140 : Prop := ∀ (n d : ℕ), 3 ≤ d → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (T : Finset Ω),
  ∃ s : Finset (MvPolynomial (Fin n) Ω), ∀ F : MvPolynomial (Fin n) (Subring.closure (T : Set Ω)), F.IsHomogeneous d →
    IsSmoothForm F → ∃ g : GL (Fin n) Ω, subst g.val (map (Subring.subtype _) F) ∈ s

def MvpolyPolyValStruct6 : Prop := ∀ (K ι : Type) [Field K] [CharZero K] [Finite ι] (s p m : ℕ) (x : ι → K)
  (ψ : Fin s → MvPolynomial ι ℚ) (τ : Fin p → K) (f : K), IntermediateField.adjoin ℚ (Set.range x) = ⊤ →
  (∃ l, aeval x (ψ l) ≠ 0) → AlgebraicIndependent ℚ τ → f ≠ 0 → (∀ O : ValuationSubring K, Over ℚ O → ∃ ρ,
    Frame ℚ O {z | ((∀ i, x i ∈ O) ∧ ∃ l, O.valuation (aeval x (ψ l)) = 1) → O.valuation z = 1} τ ρ ∧
      ∀ i, f * mvpoly_poly_eq_lem τ i * ρ ^ m ∈ O) →
  ∃ (u : MvPolynomial ι ℚ) (w : Fin p → MvPolynomial ι ℚ), aeval x u ≠ 0 ∧ (∀ a, aeval x (w a) = aeval x u * τ a) ∧
    ∀ (F : Type) [Field F] [CharZero F] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
      {v : Fin p → F | ∃ y : ι → F, (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) ∧ aeval y u ≠ 0 ∧
        (∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) ∧
          ∀ a, v a = aeval y (w a) / aeval y u}.Finite

def IsMvpolyPolyNeZeroPred26 : Prop := ∀ (n d p : ℕ) (K : Type) [Field K] [CharZero K] (x : mvpolyPolyMatrixDef_40 n d → K) (τ : Fin p → K)
  (g : GL (Fin n) (AlgebraicClosure K)) (Q : ConvexMeasureNs88 n → Polynomial (MvPolynomial (Fin p) ℚ))
  (u₀ : MvPolynomial (mvpolyPolyMatrixDef_40 n d) ℚ) (w : Fin p → MvPolynomial (mvpolyPolyMatrixDef_40 n d) ℚ),
  IntermediateField.adjoin ℚ (Set.range x) = ⊤ → (∀ a, aeval x (w a) = aeval x u₀ * τ a) →
  (∀ α, aeval τ (Q α).leadingCoeff ≠ 0 ∧ (Q α).eval₂ ((algebraMap K (AlgebraicClosure K)).comp
    (aeval τ : MvPolynomial (Fin p) ℚ →ₐ[ℚ] K).toRingHom)
      ((subst g.val (map (algebraMap K (AlgebraicClosure K)) (mvpolyPolySumDef_66 x))).coeff α) = 0) →
  ∃ u : MvPolynomial (mvpolyPolyMatrixDef_40 n d) ℚ, aeval x u ≠ 0 ∧ ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (v : Fin p → Ω),
    ∃ s : Finset (MvPolynomial (Fin n) Ω), ∀ y : mvpolyPolyMatrixDef_40 n d → Ω,
      (∀ P : MvPolynomial (mvpolyPolyMatrixDef_40 n d) ℚ, aeval x P = 0 → aeval y P = 0) → aeval y (u * u₀) ≠ 0 →
      (∀ a, v a = aeval y (w a) / aeval y u₀) → ∃ h : GL (Fin n) Ω, subst h.val (mvpolyPolySumDef_66 y) ∈ s

def IsMvpolyPolyExistsPred208 : Prop := ∀ (n d : ℕ) (K : Type) [Field K] [CharZero K] (x : mvpolyPolyMatrixDef_40 n d → K), 3 ≤ d →
  IntermediateField.adjoin ℚ (Set.range x) = ⊤ → ∃ u : MvPolynomial (mvpolyPolyMatrixDef_40 n d) ℚ, aeval x u ≠ 0 ∧
    ∀ (F Ω : Type) [Field F] [CharZero F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] (T : Finset F),
      (⊤ : IntermediateField ℚ F).FG → ∃ s : Finset (MvPolynomial (Fin n) Ω), ∀ y : mvpolyPolyMatrixDef_40 n d → F,
        (∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → ArtinGaloisNs3078 O (mvpolyPolySumDef_66 y)) →
        (∀ P : MvPolynomial (mvpolyPolyMatrixDef_40 n d) ℚ, aeval x P = 0 → aeval y P = 0) → aeval y u ≠ 0 →
          ∃ h : GL (Fin n) Ω, subst h.val (map (algebraMap F Ω) (mvpolyPolySumDef_66 y)) ∈ s

structure CoreArithmeticStruct486 : Prop where
  val_fld_2094 : IsMvpolyPolyEqPred100 → IsMvpolyPolyNeZeroPred26
  val_fld_1566 : IsPolynomialRingsEqPred1062 → IsMvpolyPolyEqPred100 → IsMvpolyPolyCoeffIffPred12 → PolynomialRingsNs368 → MvpolyPolyValStruct6 → IsMvpolyPolyNeZeroPred26 → IsMvpolyPolyExistsPred208
  core_arithmetic_eq_lem_8156 : IsMvpolyPolyEqPred100 → IsMvpolyPolyExistsPred208 → IsMvpolyPolyExistsPred140

theorem artin_galois_prop_lem_836 (l : CoreArithmeticStruct486) (e : IsPolynomialRingsEqPred1062) (s : IsMvpolyPolyEqPred100) (g : IsMvpolyPolyCoeffIffPred12) (f : PolynomialRingsNs368) (x : MvpolyPolyValStruct6) :
    IsMvpolyPolyExistsPred140 := l.core_arithmetic_eq_lem_8156 s (l.val_fld_1566 e s g f x (l.val_fld_2094 s))

end SmoothHypersurfaces
