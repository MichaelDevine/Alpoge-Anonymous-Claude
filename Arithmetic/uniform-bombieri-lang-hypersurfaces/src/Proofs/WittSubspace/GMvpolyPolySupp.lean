import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446AffineHeight

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.G

open NumberField Polynomial

noncomputable section

def mvpolyPolySuppDef_6 {σ : Type} (f : MvPolynomial σ ℤ) : ℕ :=
  ∑ m ∈ f.support, (f.coeff m).natAbs

def polySuppCoeffDef_2 (f : ℤ[X]) : ℕ :=
  ∑ i ∈ f.support, (f.coeff i).natAbs

def mvpolyPolySuppDef_34 {ι : Type} (v : ι →₀ ℤ) : ℕ :=
  ∑ x ∈ v.support, (v x).natAbs

def CoreArithmeticNs2664 {σ : Type} (f : MvPolynomial σ ℤ) (n : ℕ) : Prop :=
  f.totalDegree ≤ n ∧ mvpolyPolySuppDef_6 f ≤ 2 ^ n

def IsWittSubspaceExistsPred164 : Prop :=
  ∀ (R A B : Type) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B] (M : Submonoid A) [IsLocalization M B]
    (D : Derivation R A A),
    ∃! D' : Derivation R B B, ∀ a : A, D' (algebraMap A B a) = algebraMap A B (D a)

def IsWittSubspaceExistsPred158 : Prop :=
  ∀ (R K L : Type) [CommRing R] [Field K] [Field L] [CharZero K] [Algebra R K] [Algebra R L]
    [Algebra K L] [IsScalarTower R K L] [FiniteDimensional K L] (D : Derivation R K K),
    ∃! D' : Derivation R L L, ∀ a : K, D' (algebraMap K L a) = algebraMap K L (D a)

def IsWittSubspacePropPred56 {κ K : Type} [Field κ] [Field K] [Algebra κ K] (s : K)
    (v : AddValuation K (WithTop ℤ)) (π : K) : Prop :=
  (∀ c : κ, c ≠ 0 → v (algebraMap κ K c) = 0) ∧ 0 ≤ v s ∧ v π = 1

def IsWittSubspacePropPred22 {κ K : Type} [Field κ] [Field K] [Algebra κ K] (s : K)
    (d : Derivation ℤ K K) : Prop :=
  ∀ p : κ[X], ∃ q : κ[X], d (aeval s p) = aeval s q

def WittSubspaceStruct56 : Prop :=
  ∀ (κ K : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] (s : K), Transcendental κ s →
    FiniteDimensional (IntermediateField.adjoin κ {s}) K →
    ∀ (v : AddValuation K (WithTop ℤ)) (π : K), IsWittSubspacePropPred56 (κ := κ) s v π →
    ∀ d : Derivation ℤ K K, IsWittSubspacePropPred22 (κ := κ) s d →
      ∀ f : K, v f ≤ v (d f) +
        ((Module.finrank (IntermediateField.adjoin κ {s}) K : ℤ) : WithTop ℤ)

def WittSubspaceStruct156 : Prop :=
  ∀ (κ K : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] (s : K), Transcendental κ s →
    FiniteDimensional (IntermediateField.adjoin κ {s}) K →
    ∀ (v : AddValuation K (WithTop ℤ)) (π : K), IsWittSubspacePropPred56 (κ := κ) s v π →
    ∀ d : Derivation ℤ K K,
      (∀ c : κ, d (algebraMap κ K c) = 0) → d ≠ 0 →
        π / d π * d π = π ∧ ∀ g : K, 0 ≤ v g → 1 ≤ v (π / d π * d g)

def wittSubspaceDef_46 {A L : Type} [CommRing A] [CommRing L] [Algebra ℚ L]
    (D : Derivation ℤ A A) (α : A →+* L) (b : A) : PowerSeries L :=
  PowerSeries.mk fun j => ((Nat.factorial j : ℚ)⁻¹) • α ((⇑D)^[j] b)

def DerivStruct14 : Prop :=
  ∀ (A L : Type) [CommRing A] [CommRing L] [Algebra ℚ L] (D : Derivation ℤ A A) (α : A →+* L),
    (∃ Φ : A →+* PowerSeries L, ∀ b, Φ b = wittSubspaceDef_46 D α b) ∧
      ∀ b, PowerSeries.derivative (wittSubspaceDef_46 D α b) = wittSubspaceDef_46 D α (D b)

def CoeffStruct16 : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℚ A] (D : Derivation ℤ A A) (b : A),
    wittSubspaceDef_46 D (RingHom.id A) (D b) =
      PowerSeries.mk fun j => D (PowerSeries.coeff j (wittSubspaceDef_46 D (RingHom.id A) b))

def DerivStruct16 : Prop :=
  ∀ (Y L : Type) [CommRing Y] [CommRing L] [Algebra ℚ L] (D : Derivation ℤ Y Y) (S : Set Y),
    Subring.closure S = ⊤ → ∀ Φ : Y →+* PowerSeries L,
      (∀ g ∈ S, PowerSeries.derivative (Φ g) = Φ (D g)) →
        ∀ b, Φ b = wittSubspaceDef_46 D ((PowerSeries.constantCoeff (R := L)).comp Φ) b

def IdealSumStruct : Prop :=
  ∀ (A O : Type) [CommRing A] [CommRing O] (D : Derivation ℤ A A) (α : A →+* O) (t : O) (T : ℕ),
    IsUnit (Nat.factorial T : O) →
      ∃ ψ : A →+* O ⧸ Ideal.span {t ^ T}, ∀ b : A,
        ψ b = Ideal.Quotient.mk _
          (∑ j ∈ Finset.range T, α ((⇑D)^[j] b) * t ^ j * Ring.inverse (Nat.factorial j : O))

def MvpolyPolyTotDegStruct14 : Prop :=
  ∀ (σ ι : Type) (s : Finset ι) (f : ι → MvPolynomial σ ℤ),
    mvpolyPolySuppDef_6 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvpolyPolySuppDef_6 (f i) ∧
      (∑ i ∈ s, f i).totalDegree ≤ s.sup fun i => (f i).totalDegree

def MvpolyPolyTotDegStruct30 : Prop :=
  ∀ (σ : Type) (f g : MvPolynomial σ ℤ),
    mvpolyPolySuppDef_6 (f * g) ≤ mvpolyPolySuppDef_6 f * mvpolyPolySuppDef_6 g ∧ (f * g).totalDegree ≤ f.totalDegree + g.totalDegree

def MvpolyPolyDerivStruct20 : Prop :=
  ∀ (σ : Type) (i : σ) (f : MvPolynomial σ ℤ),
    mvpolyPolySuppDef_6 (MvPolynomial.pderiv i f) ≤ f.totalDegree * mvpolyPolySuppDef_6 f ∧
      (MvPolynomial.pderiv i f).totalDegree ≤ f.totalDegree

def MvpolyPolyTotDegStruct36 : Prop :=
  ∀ (σ τ : Type) (f : MvPolynomial σ ℤ) (lam : σ → MvPolynomial τ ℤ),
    (∀ M : ℕ, 1 ≤ M → (∀ i, mvpolyPolySuppDef_6 (lam i) ≤ M) →
      mvpolyPolySuppDef_6 (MvPolynomial.bind₁ lam f) ≤ mvpolyPolySuppDef_6 f * M ^ f.totalDegree) ∧
    ((∀ i, (lam i).totalDegree ≤ 1) → (MvPolynomial.bind₁ lam f).totalDegree ≤ f.totalDegree)

def CoreArithmeticNs2394 : Prop :=
  ∀ (ι : Type) (n h : ℕ) (Ψ : Fin n → ι →₀ ℤ) (i₀ : Fin n),
    (∀ i, mvpolyPolySuppDef_34 (Ψ i) ≤ 2 ^ h) →
    (∃ v : Fin n → ℚ, v i₀ ≠ 0 ∧ ∀ x : ι, ∑ i, v i * (Ψ i x : ℚ) = 0) →
      ∃ w : Fin n → ℤ, w i₀ ≠ 0 ∧ (∀ i, |w i| ≤ 2 ^ (n * (2 * h + n))) ∧
        ∀ x : ι, ∑ i, w i * Ψ i x = 0

def MatrixLinearNs628 : Prop :=
  ∀ (n : ℕ) (P χ : MvPolynomial (Fin 11) ℤ), χ ≠ 0 → P ∣ χ → χ.totalDegree ≤ n →
    mvpolyPolySuppDef_6 P ≤ 2 ^ ((n + 1) ^ 11) * mvpolyPolySuppDef_6 χ

def wittSubspaceDef_482 {F ι : Type} [Field F] (ξ : ι → F) : Option ι → F :=
  fun o => o.elim 1 ξ

def FinPlaceLogHeightLogStruct2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (FinitePlace F)) (b : F),
    ∑ w ∈ S, Real.log (w b)⁻¹ ≤ Height.logHeight₁ b

def MvpolyPolyLogHeightStruct16 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (G : MvPolynomial ι ℤ)
    (ξ : ι → K),
    Height.logHeight₁ (MvPolynomial.aeval ξ G) ≤
      G.totalDegree * Height.logHeight (wittSubspaceDef_482 ξ) +
        Module.finrank ℚ K * Real.log (mvpolyPolySuppDef_6 G)

def InfPlaceFinPlaceLogHeightStruct6 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (y : ι → K) (l : K) (k m n : ℕ)
    (c : ℝ), 1 ≤ n → 1 ≤ c →
    (∀ (v : FinitePlace K) (i : ι), v (y i) ≤ max 1 (v l) ^ k * ((v (n : K))⁻¹) ^ m) →
    (∀ (v : InfinitePlace K) (i : ι), v (y i) ≤ c * max 1 (v l) ^ k) →
      Height.logHeight (wittSubspaceDef_482 y) ≤
        k * Height.logHeight₁ l + Module.finrank ℚ K * (m * Real.log n + Real.log c)

def LogNatDegStruct : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (G : ℤ[X]) (l : F), G ≠ 0 → aeval l G = 0 →
    affineHeight l ≤ Real.log (polySuppCoeffDef_2 G) + Real.log G.natDegree

def MatrixLinearNs2260 : Prop :=
  ∀ n : ℕ, n.divisors.card ^ 3 ≤ 64 * n

open Classical in
def MatrixLinearNs756 : Prop :=
  ∀ (F : Type) [Field F] (w : AddValuation F (WithTop ℤ)) (s : Multiset F) (t : WithTop ℤ),
    w (s.esymm (s.filter fun x => w x ≤ t).card) = ((s.filter fun x => w x ≤ t).map w).sum

end

end AbelianHeightsNs446.G
