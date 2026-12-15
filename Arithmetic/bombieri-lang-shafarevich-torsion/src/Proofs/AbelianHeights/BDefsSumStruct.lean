import Proofs.PolynomialRings.BDefsMvpolyPolyCoeff
import Proofs.AbelianHeights.BirationalCaseFunctionField
import Proofs.MatrixLinear.WCoreArithmeticNs134

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces IntermediateField

namespace ProjectiveVarieties.B

def ValSumStruct : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (p q s : ℕ) (τ : Fin p → K)
  (z : Fin q → K) (c : Fin s → Fin q → K) (M : Fin s → Fin p → K), Over ℚ O → (∀ i, z i ≠ 0 ∧ ∀ j, c j i ∈ O) →
  (∀ (D : Derivation ℚ K K) j, ∑ a, M j a * D (τ a) = ∑ i, c j i * (D (z i) / z i)) →
    ∃ (q' : ℕ) (u : Fin q' → K) (Ξ : Fin s → Fin q' → K), (∀ i, u i ≠ 0 ∧ u i ∈ adjoin ℚ (Set.range τ) ∧ ∀ j, Ξ j i ∈ O ∧
      ((∀ l, O.valuation (z l) = 1) → O.valuation (u i) = 1 ∨ O.valuation (Ξ j i) < 1)) ∧
      ∀ (D : Derivation ℚ K K) j, ∑ a, M j a * D (τ a) = ∑ i, Ξ j i * (D (u i) / u i)

def ValAbsSumStruct2 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (p m : ℕ) (τ : Fin p → K)
  (π : (Fin m → Fin p) → K) (g : Prop), Over ℚ O → AlgebraicIndependent ℚ τ →
  IsMatrixLinearPropPred66 ℚ O {z | g → O.valuation z = 1} τ π → ∃ (q : ℕ) (u : Fin q → K) (Ξ : Fin p → Fin q → K) (t : Fin p → Fin p → K),
    (∀ i, u i ≠ 0 ∧ u i ∈ adjoin ℚ (Set.range τ) ∧ ∀ j, Ξ j i ∈ O ∧
      (g → O.valuation (u i) = 1 ∨ O.valuation (Ξ j i) < 1)) ∧
    (∀ (D : Derivation ℚ K K) a, D (τ a) = ∑ j, t j a * ∑ i, Ξ j i * (D (u i) / u i)) ∧
      ∀ i (I : Fin m → Fin p), mvpoly_poly_eq_lem τ i * convexMeasureDef_624 π (t ∘ I) ∈ O

def IsSumExistsPred104 : Prop := IsMvpolyPolyPropPred170 fun K _ _ _ _ _ p m x ψ τ π => ∀ δ : Fin p → Derivation ℚ K K,
  (∀ a b, δ a (τ b) = if a = b then 1 else 0) → ∃ (q M₀ : ℕ) (z : Fin q → K) (T : Finset K), 0 < M₀ ∧
    (∀ l, z l ≠ 0 ∧ z l ∈ adjoin ℚ (Set.range τ)) ∧ ∀ (B : Subalgebra ℚ K) (F : Type) [Field F] [CharZero F] (φ : B →+* F)
    (ev : K → F) (v : AbsoluteValue F ℝ) (t : Fin m → Fin p → F) (a) (Λ : ℝ), (T : Set K) ⊆ B → (∀ u : B, ev u = φ u) →
    1 ≤ Λ → (∀ i l, v ((∑ c, t i c * ev (δ c (z l))) / ev (z l)) ≤ Λ) →
      ((∀ c : ℚ, v c = |(c : ℝ)|) → v (ev (mvpoly_poly_eq_lem τ a) * convexMeasureDef_624 (ev ∘ π) t) ≤ M₀ * Λ ^ m) ∧ (IsNonarchimedean v →
        v (M₀ * (ev (mvpoly_poly_eq_lem τ a) * convexMeasureDef_624 (ev ∘ π) t)) ≤ Λ ^ m ∧ (v M₀ = 1 → (∀ i, v (ev (x i)) ≤ 1) →
        (∃ l, v (aeval (ev ∘ x) (ψ l)) = 1) → (∀ b, v b < 1 → v b * Λ ≤ 1) →
        (∀ i l, v (ev (z l)) = 1 → v ((∑ c, t i c * ev (δ c (z l))) / ev (z l)) ≤ 1) →
          v (ev (mvpoly_poly_eq_lem τ a) * convexMeasureDef_624 (ev ∘ π) t) ≤ 1))

def MvpolyPolyFinPlaceStruct6 : Prop := (∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (τ : Fin p → K) (z : K), z ∈ adjoin ℚ (Set.range τ) →
    ∃ (R : MvPolynomial (Option (Fin p)) ℤ) (c : ℕ), aeval (fun o => o.elim z τ) R = 0 ∧
      aeval (fun o => o.elim z τ) (pderiv none R) ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (y : Option (Fin p) → F),
        aeval y R = 0 → aeval y (pderiv none R) ≠ 0 →
          Height.logHeight₁ (y none) ≤ c * (finrank ℚ F + ∑ a, Height.logHeight₁ (y (some a)))) ∧
  ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F) (b : F), w b < 1 →
    w b * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ 1

def IsMvpolyPolyFinrankExistsPred22 : Prop := IsMvpolyPolyPropPred170 fun _ ι _ _ _ _ p _ x ψ τ _ => ∀ (u₀ : MvPolynomial ι ℚ)
  (w : Fin p → MvPolynomial ι ℚ) (r : ℕ), (∀ a, aeval x (w a) = aeval x u₀ * τ a) → ∃ (u : MvPolynomial ι ℚ) (c : ℝ),
    aeval x u ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (y : ι → F) (M : ℕ), finrank ℚ F = r → 0 < M →
      (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) → aeval y (u * u₀) ≠ 0 →
      (∀ O : ValuationSubring F, O.valuation (M : F) = 1 → (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) →
        ∀ a, Height.logHeight₁ (aeval y (w a) / aeval y u₀) ≤ c * (1 + Real.log M + Real.log |(discr F : ℝ)|)

section Defs
variable {N : ℕ} {K J : Type} [Field K]

def IsIdealPrimeSchemeEqPred (G : J → CombinatoricsGraphNs8 N K) {R : Type} [Field R] [Algebra K R] (x : Fin N → R) : Prop :=
  ArtinGaloisNs1996 G x ∧ adjoin K {w | ∃ i j, w = x i / x j} = ⊤

def IsAbelianHeightsExistsPred108 (n d : ℕ) (G : J → CombinatoricsGraphNs8 N K) : Prop := IsMatrixLinearExistsPred82 n d 0 0 G ∧ ∃ (R : Type) (_ : Field R) (_ : Algebra K R)
  (x : Fin N → R), IsIdealPrimeSchemeEqPred G x ∧ Algebra.trdeg K R = n ∧ UniformBounds.CoreArithmeticNs184 K R ∧ GT.GeneralType K R

def FinrankCoeffTotDegStruct (n c : ℕ) (H : ℝ) [NumberField K] (G : J → CombinatoricsGraphNs8 N K) : Prop :=
  ∃ (L R : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : Field R) (_ : Algebra L R) (x : Fin N → R)
    (t : Fin (n + 1) → R) (χ : CombinatoricsGraphNs8 (n + 1) L), finrank ℚ L ≤ c ∧ IsIdealPrimeSchemeEqPred (complexAnalyticDef_134 (algebraMap K L) G) x ∧
    adjoin L (Set.range t) = ⊤ ∧ χ ≠ 0 ∧ aeval t χ = 0 ∧ χ.totalDegree ≤ c ∧ ∀ α, PolynomialRingsNs10 H (χ.coeff α)

end Defs

def IsAbelianHeightsExistsPred240 : Prop := ∀ (N d : ℕ) (K R J : Type) [Field K] [CharZero K] [Field R] [Algebra K R] [Fintype J]
  (G : J → CombinatoricsGraphNs8 N K) (x : Fin N → R), (∀ j, (G j).IsHomogeneous d) → IsIdealPrimeSchemeEqPred G x → CoreArithmeticNs390 G x ∧ UniformBounds.ArtinGaloisNs K R ∧
    (∀ (R₂ : Type) [Field R₂] [Algebra K R₂] (x₂ : Fin N → R₂), IsIdealPrimeSchemeEqPred G x₂ → Nonempty (R ≃ₐ[K] R₂)) ∧
    ∀ (Ω : Type) [Field Ω] (φ : K →+* Ω), (∃ (R' : Type) (_ : Field R') (_ : Algebra Ω R') (j : R →+* R'), IsArtinGaloisPropPred20 φ j) ∧
      ∀ (R' : Type) [Field R'] [Algebra Ω R'] (j : R →+* R'), UniformBounds.CoreArithmeticNs184 K R → IsArtinGaloisPropPred20 φ j → IsIdealPrimeSchemeEqPred (complexAnalyticDef_134 φ G) (j ∘ x) ∧
        UniformBounds.CoreArithmeticNs184 Ω R' ∧ (GT.GeneralType Ω R' ↔ GT.GeneralType K R)

def IsPrimeExistsPred184 : Prop := ∀ (N n d : ℕ) (K J : Type) [Field K] [CharZero K] [Fintype J] (G : J → CombinatoricsGraphNs8 N K), IsMatrixLinearExistsPred82 n d 0 0 G →
  (IsAbsExistsPred10 (gen (complexAnalyticDef_134 (algebraMap K (AlgebraicClosure K)) G))).IsPrime → ∃ (R : Type) (_ : Field R) (_ : Algebra K R)
    (x : Fin N → R), IsIdealPrimeSchemeEqPred G x ∧ Algebra.trdeg K R = n ∧ UniformBounds.CoreArithmeticNs184 K R

def IsAbelianHeightsExistsPred20 : Prop := ∀ (N n d : ℕ) (A E J : Type) [CommRing A] [IsDomain A] [CharZero A] [Field E] [Algebra A E]
  [IsFractionRing A E] [Fintype J] (G : J → CombinatoricsGraphNs8 N A), (∀ j, (G j).IsHomogeneous d) → IsIdealExistsPred84 A fun L _ φ => CharZero L →
    IsAbelianHeightsExistsPred108 n d (complexAnalyticDef_134 φ G) → IsMatrixLinearExistsPred82 n d 0 0 (complexAnalyticDef_134 (algebraMap A E) G) ∧ ∃ (R : Type) (_ : Field R) (_ : Algebra E R)
      (x : Fin N → R), IsIdealPrimeSchemeEqPred (complexAnalyticDef_134 (algebraMap A E) G) x ∧ Algebra.trdeg E R = n ∧ UniformBounds.CoreArithmeticNs184 E R

def IsMvpolyPolyPropPred102 (Q : ∀ (N _n _d : ℕ) (K J ι : Type) [Field K] [CharZero K] (_ : ι → K)
    (_ : J → CombinatoricsGraphNs8 N (MvPolynomial ι ℚ)), Prop) : Prop := ∀ (N n d : ℕ) (K J ι : Type) [Field K] [CharZero K] [Fintype J]
  [Fintype ι] (y : ι → K) (G : J → CombinatoricsGraphNs8 N (MvPolynomial ι ℚ)), adjoin ℚ (Set.range y) = ⊤ →
    (∀ j, (G j).IsHomogeneous d) → Q N n d K J ι y G

abbrev convex_measure_eq_lem_120 {N : ℕ} {K J ι : Type} [Field K] [CharZero K] (G : J → CombinatoricsGraphNs8 N (MvPolynomial ι ℚ)) (y : ι → K) : J → CombinatoricsGraphNs8 N K :=
  complexAnalyticDef_134 (aeval y : MvPolynomial ι ℚ →ₐ[ℚ] K).toRingHom G

def IsMvpolyPolyExistsPred118 : Prop := IsMvpolyPolyPropPred102 fun _ n d _ _ ι _ _ y G => ∃ u : MvPolynomial ι ℚ, aeval y u ≠ 0 ∧
  ∀ (F : Type) [Field F] [CharZero F] (y' : ι → F), (∀ P : MvPolynomial ι ℚ, aeval y P = 0 → aeval y' P = 0) →
    aeval y' u ≠ 0 → IsAbelianHeightsExistsPred108 n d (convex_measure_eq_lem_120 G y') → IsAbelianHeightsExistsPred108 n d (convex_measure_eq_lem_120 G y)

def ArtinGaloisNs490 : Prop := ∀ (n p : ℕ) (Ω R : Type) [Field Ω] [CharZero Ω] [Field R] [Algebra Ω R] (τ : Fin p → Ω),
  Algebra.trdeg Ω R = n → IsPolynomialRingsExistsPred504 n R τ → ∃ (t : Fin (n + 1) → R) (χ : CombinatoricsGraphNs8 (n + 1) (MvPolynomial (Fin p) ℚ)),
    adjoin Ω (Set.range t) = ⊤ ∧ map (aeval τ : _ →ₐ[ℚ] Ω).toRingHom χ ≠ 0 ∧
      aeval t (map (aeval τ : _ →ₐ[ℚ] Ω).toRingHom χ) = 0

def IsAbelianHeightsExistsPred70 : Prop := ∀ (N n d : ℕ) (Ω R J : Type) [Field Ω] [IsAlgClosed Ω] [Field R] [Algebra Ω R] [Fintype J]
  (G : J → CombinatoricsGraphNs8 N Ω) (x : Fin N → R) (t : Fin (n + 1) → R) (χ : CombinatoricsGraphNs8 (n + 1) Ω), (∀ j, (G j).IsHomogeneous d) → IsIdealPrimeSchemeEqPred G x →
  adjoin Ω (Set.range t) = ⊤ → aeval t χ = 0 → ∃ T : Set Ω, T.Finite ∧ ∀ (A : Subring Ω) (G₀ : J → CombinatoricsGraphNs8 N A)
    (χ₀ : CombinatoricsGraphNs8 (n + 1) A) (L R' : Type) [Field L] [Field R'] [Algebra L R'] (ψ : A →+* L) (x' : Fin N → R'), T ⊆ A →
    complexAnalyticDef_134 A.subtype G₀ = G → map A.subtype χ₀ = χ → IsIdealPrimeSchemeEqPred (complexAnalyticDef_134 ψ G₀) x' →
      ∃ t' : Fin (n + 1) → R', adjoin L (Set.range t') = ⊤ ∧ aeval t' (map ψ χ₀) = 0

def IsMvpolyPolyExistsPred310 : Prop := IsMvpolyPolyPropPred102 fun N n d K _ ι _ _ y G => ∀ (p : ℕ) (τ : Fin p → K) (u₀ : MvPolynomial ι ℚ)
  (w : Fin p → MvPolynomial ι ℚ) (R' : Type) [Field R'] [Algebra (AlgebraicClosure K) R'] (x : Fin N → R'),
  (∀ a, aeval y (w a) = aeval y u₀ * τ a) → IsIdealPrimeSchemeEqPred (complexAnalyticDef_134 (algebraMap K (AlgebraicClosure K)) (convex_measure_eq_lem_120 G y)) x →
  Algebra.trdeg (AlgebraicClosure K) R' = n → IsPolynomialRingsExistsPred504 n R' (algebraMap K (AlgebraicClosure K) ∘ τ) →
  ∃ u : MvPolynomial ι ℚ, aeval y u ≠ 0 ∧ ∀ r, ∃ c : ℕ, ∀ (F : Type) [Field F] [NumberField F] (y' : ι → F) (H : ℝ),
    finrank ℚ F = r → 1 ≤ H → (∀ P : MvPolynomial ι ℚ, aeval y P = 0 → aeval y' P = 0) → aeval y' (u * u₀) ≠ 0 →
    (∀ a, PolynomialRingsNs10 H (aeval y' (w a) / aeval y' u₀)) → IsAbelianHeightsExistsPred108 n d (convex_measure_eq_lem_120 G y') → FinrankCoeffTotDegStruct n c (c * H ^ c) (convex_measure_eq_lem_120 G y')

def IsDiscrFinrankAbsExistsPred26 : Prop := ∀ N n d q r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = r →
  ∀ (M : ℕ) (G : Fin q → CombinatoricsGraphNs8 N K), 0 < M → IsAbelianHeightsExistsPred108 n d G → (E.MatrixLinearNs2764 M fun O => IsPolynomialRingsExistsPred106 (N - (n + 1)) O G) →
    FinrankCoeffTotDegStruct n c (c * ((M : ℝ) * |(discr K : ℝ)|) ^ c) G

def IsIdealDiscrFinrankIffPred : Prop := ∀ N d r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = r →
  ∀ I : Ideal (CombinatoricsGraphNs8 N K), ∃ (t : ℕ) (G : Fin c → CombinatoricsGraphNs8 N K), 0 < t ∧ (t : ℝ) ≤ c * |(discr K : ℝ)| ^ c ∧ E.MatrixLinearNs2764 t fun O =>
    ∃ G₀ : Fin c → CombinatoricsGraphNs8 N O, complexAnalyticDef_134 O.subtype G₀ = G ∧
      ∀ f, f ∈ Submodule.span O (Set.range G₀) ↔ map O.subtype f ∈ I ∧ f.IsHomogeneous d

def IsPrimeSpectrumIdealNormIdealExistsPred54 : Prop := ∀ N n d r : ℕ, ∃ c D : ℕ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = r →
  ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (CombinatoricsGraphNs8 N K)), BirationalCase.ArtinGaloisNs20 n d S I →
    ∃ (g : GL (Fin N) K) (t : ℕ) (G : Fin c → CombinatoricsGraphNs8 N K), 0 < t ∧ (t : ℝ) ≤ c * |(discr K : ℝ)| ^ c ∧
      IsAbsExistsPred10 (gen G) = move g I ∧ IsAbelianHeightsExistsPred108 n D G ∧
        E.MatrixLinearNs2764 (t * ∏ w ∈ S, Ideal.absNorm w.asIdeal) fun O => IsPolynomialRingsExistsPred106 (N - (n + 1)) O G

end ProjectiveVarieties.B
