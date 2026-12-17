import Proofs.Galois.GaloisIntermediateFieldNumberField14

noncomputable section

open MvPolynomial

namespace aux_sym_4033

def mvpolySubringFinsetDef : Prop := ∀ (n d : ℕ), 3 ≤ d → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (T : Finset Ω),
  ∃ s : Finset (MvPolynomial (Fin n) Ω), ∀ F : MvPolynomial (Fin n) (Subring.closure (T : Set Ω)), F.IsHomogeneous d →
    mvpolyDef_82 F → ∃ g : GL (Fin n) Ω, subst g.val (map (Subring.subtype _) F) ∈ s

def intermediateFieldMvpolyFinsetDef_6 : Prop := ∀ (K ι : Type) [Field K] [CharZero K] [Finite ι] (s p m : ℕ) (x : ι → K)
  (ψ : Fin s → MvPolynomial ι ℚ) (τ : Fin p → K) (f : K), IntermediateField.adjoin ℚ (Set.range x) = ⊤ →
  (∃ l, aeval x (ψ l) ≠ 0) → AlgebraicIndependent ℚ τ → f ≠ 0 → (∀ O : ValuationSubring K, Over ℚ O → ∃ ρ,
    Frame ℚ O {z | ((∀ i, x i ∈ O) ∧ ∃ l, O.valuation (aeval x (ψ l)) = 1) → O.valuation z = 1} τ ρ ∧
      ∀ i, f * aux_sym_62 τ i * ρ ^ m ∈ O) →
  ∃ (u : MvPolynomial ι ℚ) (w : Fin p → MvPolynomial ι ℚ), aeval x u ≠ 0 ∧ (∀ a, aeval x (w a) = aeval x u * τ a) ∧
    ∀ (F : Type) [Field F] [CharZero F] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
      {v : Fin p → F | ∃ y : ι → F, (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) ∧ aeval y u ≠ 0 ∧
        (∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) ∧
          ∀ a, v a = aeval y (w a) / aeval y u}.Finite

def intermediateFieldMvpolyPolyDef_3 : Prop := ∀ (n d p : ℕ) (K : Type) [Field K] [CharZero K] (x : finsetDef_141 n d → K) (τ : Fin p → K)
  (g : GL (Fin n) (AlgebraicClosure K)) (Q : AuxNs408 n → Polynomial (MvPolynomial (Fin p) ℚ))
  (u₀ : MvPolynomial (finsetDef_141 n d) ℚ) (w : Fin p → MvPolynomial (finsetDef_141 n d) ℚ),
  IntermediateField.adjoin ℚ (Set.range x) = ⊤ → (∀ a, aeval x (w a) = aeval x u₀ * τ a) →
  (∀ α, aeval τ (Q α).leadingCoeff ≠ 0 ∧ (Q α).eval₂ ((algebraMap K (AlgebraicClosure K)).comp
    (aeval τ : MvPolynomial (Fin p) ℚ →ₐ[ℚ] K).toRingHom)
      ((subst g.val (map (algebraMap K (AlgebraicClosure K)) (aux_decl_791 x))).coeff α) = 0) →
  ∃ u : MvPolynomial (finsetDef_141 n d) ℚ, aeval x u ≠ 0 ∧ ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (v : Fin p → Ω),
    ∃ s : Finset (MvPolynomial (Fin n) Ω), ∀ y : finsetDef_141 n d → Ω,
      (∀ P : MvPolynomial (finsetDef_141 n d) ℚ, aeval x P = 0 → aeval y P = 0) → aeval y (u * u₀) ≠ 0 →
      (∀ a, v a = aeval y (w a) / aeval y u₀) → ∃ h : GL (Fin n) Ω, subst h.val (aux_decl_791 y) ∈ s

def intermediateFieldMvpolyAlgHomDef_7 : Prop := ∀ (n d : ℕ) (K : Type) [Field K] [CharZero K] (x : finsetDef_141 n d → K), 3 ≤ d →
  IntermediateField.adjoin ℚ (Set.range x) = ⊤ → ∃ u : MvPolynomial (finsetDef_141 n d) ℚ, aeval x u ≠ 0 ∧
    ∀ (F Ω : Type) [Field F] [CharZero F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] (T : Finset F),
      (⊤ : IntermediateField ℚ F).FG → ∃ s : Finset (MvPolynomial (Fin n) Ω), ∀ y : finsetDef_141 n d → F,
        (∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → AuxNs6688 O (aux_decl_791 y)) →
        (∀ P : MvPolynomial (finsetDef_141 n d) ℚ, aeval x P = 0 → aeval y P = 0) → aeval y u ≠ 0 →
          ∃ h : GL (Fin n) Ω, subst h.val (map (algebraMap F Ω) (aux_decl_791 y)) ∈ s

structure AuxStruct313 : Prop where
  fld_928 : derivationMvpolyMatrixDef_4 → intermediateFieldMvpolyPolyDef_3
  fld_706 : auxDef_9113 → derivationMvpolyMatrixDef_4 → mvpolyCoeffDef_21 → AuxNs1184 → intermediateFieldMvpolyFinsetDef_6 → intermediateFieldMvpolyPolyDef_3 → intermediateFieldMvpolyAlgHomDef_7
  aux_sym_3633 : derivationMvpolyMatrixDef_4 → intermediateFieldMvpolyAlgHomDef_7 → mvpolySubringFinsetDef

theorem aux_lem_8510 (l : AuxStruct313) (e : auxDef_9113) (s : derivationMvpolyMatrixDef_4) (g : mvpolyCoeffDef_21) (f : AuxNs1184) (x : intermediateFieldMvpolyFinsetDef_6) :
    mvpolySubringFinsetDef := l.aux_sym_3633 s (l.fld_706 e s g f x (l.fld_928 s))

end aux_sym_4033
