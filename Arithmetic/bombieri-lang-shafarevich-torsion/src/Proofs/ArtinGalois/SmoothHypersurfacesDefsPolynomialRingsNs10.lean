import Proofs.PolynomialRings.SmoothHypersurfacesDefsConvexMeasureNs88

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module

namespace SmoothHypersurfaces

section Defs
variable {n : ℕ} {L : Type} [Field L]

def PolynomialRingsNs10 (H : ℝ) (x : L) : Prop :=
  (∃ b : ℕ, 0 < b ∧ (b : ℝ) ≤ H ∧ IsIntegral ℤ ((b : L) * x)) ∧ ∀ ι : L →+* ℂ, ‖ι x‖ ≤ H

def PolynomialRingsNs56 (H : ℝ) (x : L) : Prop := IsIntegral ℤ x ∧ ∀ ι : L →+* ℂ, ‖ι x‖ ≤ H

def IsMvpolyPolyFinrankExistsPred102 (O : ValuationSubring L) (a : L) (F : MvPolynomial (Fin n) L) : Prop := ∀ x : Fin n → L, (∀ i, x i ∈ O) →
  (∃ i, O.valuation (x i) = 1) → ∃ j, O.valuation a ≤ O.valuation (eval x (pderiv j F))

def IsCoreArithmeticExistsPred14 (d : ℕ) (H : ℝ) (F : MatrixLinearNs2040 n) : Prop := (∀ α, ‖F.coeff α‖ ≤ H) ∧
  ∀ x : Fin n → ℂ, ‖x‖ ^ (d - 1) ≤ H * ‖fun j => eval x (pderiv j F)‖

def ArtinGaloisNs2378 (d D : ℕ) (H : ℝ) (F : MvPolynomial (Fin n) L) : Prop := (∀ α, IsIntegral ℤ (F.coeff α)) ∧
  (∀ O : ValuationSubring L, IsMvpolyPolyFinrankExistsPred102 O D F) ∧ ∀ ι : L →+* ℂ, IsCoreArithmeticExistsPred14 d H (map ι F)

def AbsStruct18 (N : ℕ) (F : MvPolynomial (Fin n) L) : Prop :=
  ∀ O : ValuationSubring L, O.valuation (N : L) = 1 → ArtinGaloisNs3078 O F

def MvpolyPolyPrimeSpectrumStruct14 (c N : ℕ) {K : Type} [Field K] [NumberField K] (F : MvPolynomial (Fin n) K) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (g : GL (Fin n) L), finrank ℚ L ≤ c ∧
    ∀ α, PolynomialRingsNs10 (c * ((N : ℝ) * |(discr K : ℝ)|) ^ c) ((subst g.val (map (algebraMap K L) F)).coeff α)

def GoodReduction {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (F : MvPolynomial (Fin n) K) :
    Prop := ∃ (a : Kˣ) (g : GL (Fin n) K), ArtinGaloisNs3078 (v.valuation K).valuationSubring (C (a : K) * subst g.val F)

end Defs

def Szpiro : Prop := ∀ (n d r : ℕ), 3 ≤ d → ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = r →
  ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (F : MvPolynomial (Fin n) K), F.IsHomogeneous d →
    (∀ v ∉ S, GoodReduction v F) → ∃ (a : Kˣ) (g : GL (Fin n) K), ∀ α,
      Height.logHeight₁ ((C (a : K) * subst g.val F).coeff α) ≤
        c * (1 + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) + Real.log |(discr K : ℝ)|)

def ArtinGaloisNs1736 : Prop := ∀ (n d : ℕ), 3 ≤ d → ∀ (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))), ∃ T : Finset (MvPolynomial (Fin n) K), ∀ F : MvPolynomial (Fin n) K,
    F.IsHomogeneous d → (∀ v ∉ S, GoodReduction v F) → ∃ (a : Kˣ) (g : GL (Fin n) K), C (a : K) * subst g.val F ∈ T

def CoreArithmeticNs1034 : Prop := ∀ n d r : ℕ, 3 ≤ d → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = r →
  ∀ (N : ℕ) (F : MvPolynomial (Fin n) K), 0 < N → F.IsHomogeneous d → AbsStruct18 N F → MvpolyPolyPrimeSpectrumStruct14 c N F

def WittSubspaceNs344 : Prop := ∀ n d r : ℕ, 3 ≤ d → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = r →
  ∀ (N : ℕ) (F : MvPolynomial (Fin n) K), 0 < N → F.IsHomogeneous d → AbsStruct18 N F →
    ∃ g : GL (Fin n) K, ∀ α, PolynomialRingsNs56 (c * ((N : ℝ) * |(discr K : ℝ)|) ^ c) ((subst g.val F).coeff α)

def PrimeSpectrumIdealValStruct2 : Prop := (∀ (L : Type) [Field L] [CharZero L] (N : ℕ) (y : L), 0 < N →
    ((∀ O : ValuationSubring L, O.valuation (N : L) = 1 → y ∈ O) ↔ ∃ e : ℕ, IsIntegral ℤ ((N : L) ^ e * y))) ∧
  ∀ (K : Type) [Field K] [NumberField K], (∀ O : ValuationSubring K, O = ⊤ ∨
    ∃ v : HeightOneSpectrum (𝓞 K), O = (v.valuation K).valuationSubring) ∧
    ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (v : HeightOneSpectrum (𝓞 K)), v ∈ S →
      (v.valuation K).valuationSubring.valuation ((∏ w ∈ S, Ideal.absNorm w.asIdeal : ℕ) : K) ≠ 1

def LogHeightFinrankLogStruct : Prop := ∀ (K : Type) [Field K] [NumberField K] (x : K), PolynomialRingsNs10 (Real.exp (Height.logHeight₁ x)) x ∧
  (∀ H, 1 ≤ H → PolynomialRingsNs56 H x → Height.logHeight₁ x ≤ finrank ℚ K * Real.log H) ∧
  ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (H : ℝ),
    (PolynomialRingsNs10 H (algebraMap K L x) ↔ PolynomialRingsNs10 H x) ∧ (PolynomialRingsNs56 H (algebraMap K L x) ↔ PolynomialRingsNs56 H x)

def IsMvpolyPolyFinrankExistsPred40 : Prop := ∀ (p r : ℕ) (Q : Polynomial (MvPolynomial (Fin p) ℚ)), ∃ c : ℕ, ∀ (L : Type) [Field L]
  [NumberField L] (a : Fin p → L) (y : L) (H : ℝ), finrank ℚ L ≤ r → 1 ≤ H → (∀ i, PolynomialRingsNs10 H (a i)) →
    aeval a Q.leadingCoeff ≠ 0 → Q.eval₂ (aeval a : MvPolynomial (Fin p) ℚ →ₐ[ℚ] L).toRingHom y = 0 → PolynomialRingsNs10 (c * H ^ c) y

def IsMvpolyPolyFinrankExistsPred : Prop := ∀ n d r : ℕ, 2 ≤ d → ∃ c : ℕ, ∀ (L : Type) [Field L] [NumberField L] (F : MvPolynomial (Fin n) L)
  (H : ℝ), finrank ℚ L ≤ r → 1 ≤ H → F.IsHomogeneous d → IsSmoothForm F → (∀ α, PolynomialRingsNs10 H (F.coeff α)) →
    ∃ b D : ℕ, 0 < b ∧ 0 < D ∧ (D : ℝ) ≤ c * H ^ c ∧ ArtinGaloisNs2378 d D (c * H ^ c) (C ((b : L) ^ d) * F)

def IsMvpolyPolyCoeffLePred22 : Prop := ∀ (n d : ℕ) (L : Type) [Field L] (O : ValuationSubring L) (F : MvPolynomial (Fin n) L),
  F.IsHomogeneous d → (ArtinGaloisNs3078 O F → IsMvpolyPolyFinrankExistsPred102 O d F) ∧ (∀ a b, b ∈ O → IsMvpolyPolyFinrankExistsPred102 O a F → IsMvpolyPolyFinrankExistsPred102 O (a * b) F) ∧
    ∀ (g : GL (Fin n) L) (a : L), 3 ≤ d → a ∈ O → (∀ α, F.coeff α ∈ O ∧ (subst g.val F).coeff α ∈ O) → IsMvpolyPolyFinrankExistsPred102 O a F →
      IsMvpolyPolyFinrankExistsPred102 O a (subst g.val F) → ∀ i j, a * g.val i j ∈ O ∧ a * (g⁻¹).val i j ∈ O

def IsMatrixCoeffNormExistsPred : Prop := ∀ n d : ℕ, ∃ c : ℕ, ∀ (F : MatrixLinearNs2040 n) (H : ℝ), F.IsHomogeneous d → 1 ≤ H →
  (∀ g : GL (Fin n) ℂ, 3 ≤ d → IsCoreArithmeticExistsPred14 d H F → IsCoreArithmeticExistsPred14 d H (subst g.val F) → ∀ i j, ‖g.val i j‖ ≤ c * H ^ 2) ∧
    ∀ (g : Matrix (Fin n) (Fin n) ℂ) (B : ℝ), (∀ α, ‖F.coeff α‖ ≤ H) → 1 ≤ B → (∀ i j, ‖g i j‖ ≤ B) →
      ∀ α, ‖(subst g F).coeff α‖ ≤ c * H * B ^ d

def CombinatoricsGraphNs10 : Prop := ∀ m : ℕ, ∃ c : ℝ, ∀ (M V : Type) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] (Q : M →+ V), finrank ℤ M = m → (∀ x, x ≠ 0 → 1 ≤ ‖Q x‖) →
    ∃ b : Basis (Fin m) ℤ M, ∀ x j, |(b.repr x j : ℝ)| ≤ c * ‖Q x‖

def WittSubspaceNs276 : Prop := ∀ (L : Type) [Field L] [NumberField L] (y : L),
  (∀ z : L, IsIntegral ℤ z → ∃ t : ℤ, Algebra.trace ℚ L (z * y) = t) → IsIntegral ℤ ((discr L : L) * y) ∧
    ∀ N : ℕ, IsGalois ℚ L → (∀ O : ValuationSubring L, O.valuation (N : L) = 1 → y ∈ O) →
      IsIntegral ℤ (((finrank ℚ L * N : ℕ) : L) * y)

def NormAbsStruct2 : Prop := ∀ (L : Type) [Field L] [NumberField L] (y : L) (A : ℝ),
  (∀ (z : L) (B : ℝ), (∀ ι : L →+* ℂ, ‖ι z‖ ≤ B) → |(Algebra.trace ℚ L (z * y) : ℝ)| ≤ A * B) →
    ∀ ι : L →+* ℂ, ‖ι y‖ ≤ 2 * A

def PolynomialRingsNs70 : Prop := ∀ n r : ℕ, ∃ c : ℕ, ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois ℚ L] (g : GL (Fin n) L) (b N : ℕ) (B : ℝ), finrank ℚ L ≤ r → 0 < b → 0 < N →
  (∀ (σ : L ≃ₐ[K] L) i j, IsIntegral ℤ ((b : L) * ((g⁻¹).val * g.val.map σ) i j) ∧
    ∀ ι : L →+* ℂ, ‖ι (((g⁻¹).val * g.val.map σ) i j)‖ ≤ B) →
  (∀ O : ValuationSubring L, O.valuation (N : L) = 1 → ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) →
    ∃ γ : GL (Fin n) K, ∀ i j,
      PolynomialRingsNs56 (c * b * N * |(discr K : ℝ)| * B) (((g⁻¹).val * γ.val.map (algebraMap K L)) i j)

def ArtinGaloisNs760 : Prop := ∀ n r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = r →
  ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (g : HeightOneSpectrum (𝓞 K) → GL (Fin n) K), (∀ v ∉ S, g v = 1) →
    ∃ (γ : GL (Fin n) K) (b : ℕ), 0 < b ∧ (b : ℝ) ≤ c * |(discr K : ℝ)| ^ c ∧ ∀ (v : HeightOneSpectrum (𝓞 K)) i j,
      v.valuation K (((g v)⁻¹ * γ).val i j) ≤ 1 ∧ v.valuation K ((b : K) * (γ⁻¹ * g v).val i j) ≤ 1

def WittSubspaceLawsNs8 : Prop := ∀ (n t : ℕ) (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))), 0 < t →
  ∃ T : Finset (GL (Fin n) K), ∀ g : GL (Fin n) K,
    (∀ i j, (t : K) * g.val i j ∈ S.integer K ∧ (t : K) * (g⁻¹).val i j ∈ S.integer K) →
      ∃ g₀ ∈ T, ∃ u : GL (Fin n) (S.integer K), g.val = g₀.val * u.val.map (algebraMap _ K)

def CoreArithmeticNs48 : Prop := ∀ (K L ι κ : Type) [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]
  [Algebra.IsAlgebraic K L] [Finite ι] [Finite κ] (x : ι → K) (T : κ → L), IntermediateField.adjoin ℚ (Set.range x) = ⊤ →
  ∃ (u : MvPolynomial ι ℚ) (r : ℕ), aeval x u ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (y : ι → F),
    (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) → aeval y u ≠ 0 →
      ∃ (F' : Type) (_ : Field F') (_ : NumberField F') (_ : Algebra F F') (A : Subring L) (ψ : A →+* F'),
        finrank F F' ≤ r ∧ (∀ j, T j ∈ A) ∧ ∀ P : MvPolynomial ι ℚ, ∃ h : algebraMap K L (aeval x P) ∈ A,
          ψ ⟨_, h⟩ = algebraMap F F' (aeval y P)

def MvpolyPolyValStruct2 : Prop := ∀ (K ι : Type) [Field K] [CharZero K] [Finite ι] (s p m : ℕ) (x : ι → K)
  (ψ : Fin s → MvPolynomial ι ℚ) (τ : Fin p → K) (f : K), IntermediateField.adjoin ℚ (Set.range x) = ⊤ →
  (∃ l, aeval x (ψ l) ≠ 0) → AlgebraicIndependent ℚ τ → f ≠ 0 → (∀ O : ValuationSubring K, Over ℚ O → ∃ ρ,
    Frame ℚ O {z | ((∀ i, x i ∈ O) ∧ ∃ l, O.valuation (aeval x (ψ l)) = 1) → O.valuation z = 1} τ ρ ∧
      ∀ i, f * mvpoly_poly_eq_lem τ i * ρ ^ m ∈ O) →
  ∃ (u : MvPolynomial ι ℚ) (w : Fin p → MvPolynomial ι ℚ), aeval x u ≠ 0 ∧ (∀ a, aeval x (w a) = aeval x u * τ a) ∧
    ∀ r, ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (y : ι → F) (N : ℕ), finrank ℚ F = r → 0 < N →
      (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) → aeval y u ≠ 0 →
      (∀ O : ValuationSubring F, O.valuation (N : F) = 1 → (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) →
        ∀ a, Height.logHeight₁ (aeval y (w a) / aeval y u) ≤ c * (1 + Real.log N + Real.log |(discr F : ℝ)|)

def mvpolyPolySumDef_66 {n d : ℕ} {A : Type} [CommRing A] (x : mvpolyPolyMatrixDef_40 n d → A) : MvPolynomial (Fin n) A :=
  ∑ α : mvpolyPolyMatrixDef_40 n d, monomial (α : ConvexMeasureNs88 n) (x α)

def ArtinGaloisNs1770 : Prop := ∀ (n d p : ℕ) (K : Type) [Field K] [CharZero K] (x : mvpolyPolyMatrixDef_40 n d → K) (τ : Fin p → K)
  (g : GL (Fin n) (AlgebraicClosure K)) (Q : ConvexMeasureNs88 n → Polynomial (MvPolynomial (Fin p) ℚ))
  (u₀ : MvPolynomial (mvpolyPolyMatrixDef_40 n d) ℚ) (w : Fin p → MvPolynomial (mvpolyPolyMatrixDef_40 n d) ℚ),
  IntermediateField.adjoin ℚ (Set.range x) = ⊤ → (∀ a, aeval x (w a) = aeval x u₀ * τ a) →
  (∀ α, aeval τ (Q α).leadingCoeff ≠ 0 ∧ (Q α).eval₂ ((algebraMap K (AlgebraicClosure K)).comp
    (aeval τ : MvPolynomial (Fin p) ℚ →ₐ[ℚ] K).toRingHom)
      ((subst g.val (map (algebraMap K (AlgebraicClosure K)) (mvpolyPolySumDef_66 x))).coeff α) = 0) →
  ∃ u : MvPolynomial (mvpolyPolyMatrixDef_40 n d) ℚ, aeval x u ≠ 0 ∧ ∀ r, ∃ c : ℕ, ∀ (F : Type) [Field F] [NumberField F]
    (y : mvpolyPolyMatrixDef_40 n d → F) (H : ℝ), finrank ℚ F = r → 1 ≤ H →
    (∀ P : MvPolynomial (mvpolyPolyMatrixDef_40 n d) ℚ, aeval x P = 0 → aeval y P = 0) → aeval y (u * u₀) ≠ 0 →
    (∀ a, PolynomialRingsNs10 H (aeval y (w a) / aeval y u₀)) →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (h : GL (Fin n) L), finrank ℚ L ≤ c ∧
        ∀ α, PolynomialRingsNs10 (c * H ^ c) ((subst h.val (map (algebraMap F L) (mvpolyPolySumDef_66 y))).coeff α)

def IsMvpolyPolyFinrankExistsPred88 : Prop := ∀ (n d : ℕ) (K : Type) [Field K] [CharZero K] (x : mvpolyPolyMatrixDef_40 n d → K), 3 ≤ d →
  IntermediateField.adjoin ℚ (Set.range x) = ⊤ → ∃ u : MvPolynomial (mvpolyPolyMatrixDef_40 n d) ℚ, aeval x u ≠ 0 ∧ ∀ r, ∃ c : ℕ,
    ∀ (F : Type) [Field F] [NumberField F] (N : ℕ) (y : mvpolyPolyMatrixDef_40 n d → F), finrank ℚ F = r → 0 < N →
      AbsStruct18 N (mvpolyPolySumDef_66 y) → (∀ P : MvPolynomial (mvpolyPolyMatrixDef_40 n d) ℚ, aeval x P = 0 → aeval y P = 0) → aeval y u ≠ 0 →
        MvpolyPolyPrimeSpectrumStruct14 c N (mvpolyPolySumDef_66 y)

def AbelianHeightsStruct226 : Prop := ∀ n r : ℕ, ∃ c : ℕ, ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] (g : GL (Fin n) L), finrank ℚ L ≤ r → ∃ γ : GL (Fin n) K, ∀ (φ : Fin n → K) (j : Fin n),
    ((∀ i, IsIntegral ℤ (∑ l, algebraMap K L (φ l) * g.val l i)) →
      ∃ t : ℤ, Algebra.trace ℚ K (∑ l, φ l * γ.val l j) = t) ∧
    ∀ B : ℝ, (∀ (ι : L →+* ℂ) i, ‖ι (∑ l, algebraMap K L (φ l) * g.val l i)‖ ≤ B) →
      |(Algebra.trace ℚ K (∑ l, φ l * γ.val l j) : ℝ)| ≤ c * B

def IsGaloisFinrankExistsPred2 : Prop := ∀ r : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ r →
  ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L'), IsGalois ℚ L' ∧ finrank ℚ L' ≤ c

end SmoothHypersurfaces
