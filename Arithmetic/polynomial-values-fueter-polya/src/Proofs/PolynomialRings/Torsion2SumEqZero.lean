module
public import Proofs.CoreArithmetic.CountingFieldsArtinGaloisNs2514
public import Proofs.WittSubspace.TensorLiouvilleTellNsPolyFinrankTendsto
public import Proofs.WittSubspace.Arithmetic2PolyFinrankStruct

@[expose] public section

noncomputable section
namespace Arithmetic2.V.Torsion2
open NumberField Module AbcStatement Filter Polynomial Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.MatrixLinearNs1664.TensorLiouvilleTellNs

def IsSumEqZeroPred14 {n : ℕ} {F : Type} [Field F] (π : Fin n → Fin n) (y : Fin n → F) : Prop :=
  ∀ a, ∑ b ∈ Finset.univ.filter fun b => π b = a, y b = 0

def IsPrimeDvdPred28 (m : ℕ) (x : ℂ) : Prop := ∀ (R : ℚ[X]) (q k : ℕ), q.Prime → ¬ q ∣ m →
  IsIntegral ℤ (aeval x R ^ (k + 1) / q) → IsIntegral ℤ (aeval x R / q)

structure IsAbelianHeightsLePred {n : ℕ} (m : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (z : Fin (n + 1) → ℂ) : Prop where
  integral : IsIntegral ℤ (z 0)
  conjugate : ∀ x : ℂ, aeval x (minpoly ℚ (z 0)) = 0 ↔ ∃ b, z b = x
  fibre : IsSumEqZeroPred14 π z
  ne : z 0 ≠ 0
  least : ∀ R : ℚ[X], IsIntegral ℤ (aeval (z 0) R) → (IsSumEqZeroPred14 π fun b => aeval (z b) R) →
    ‖fun b => aeval (z b) R‖ < ‖z‖ → aeval (z 0) R = 0
  radical : IsPrimeDvdPred28 m (z 0)

structure IsFinPlaceCardLePred {n k : ℕ} (π : Fin (n + 1) → Fin (n + 1)) (δ c J : ℝ) (m : ℕ)
    (z : Option (Fin k) → Fin (n + 1) → ℂ) : Prop where
  modulus : 0 < m ∧ (m : ℝ) ≤ Real.exp J
  minimal : ∀ j, IsAbelianHeightsLePred m π (z j)
  size : ∀ j, ‖z j‖ ≤ Real.exp (c * J)
  close : ∀ j, ‖z (some j) - z none‖ ≤ Real.exp (-δ * J) * ‖z (some j)‖

def IsMvpolyPolyExpEqZeroPred {k : ℕ} (ρ : ℕ → ℝ) (e : ℕ) (J : ℝ) (t : Fin k → ℂ) : Prop := ∀ P : MvPolynomial (Fin k) ℤ,
  P.totalDegree ≤ e → (∀ a, |(P.coeff a : ℝ)| ≤ Real.exp (ρ P.totalDegree * J)) → MvPolynomial.aeval t P = 0 → P = 0

def IsExpCardExistsPred2 : Prop := ∀ k : ℕ, ∀ δ > (0 : ℝ), ∃ ρ : ℕ → ℝ, (∀ r, 0 < ρ r) ∧ ∀ e : ℕ, ∃ J₀ : ℝ, ∀ J ≥ J₀,
  ∀ T : Finset ℂ, Real.exp (δ * J) ≤ T.card → ∃ t : Fin k → ℂ, (∀ j, t j ∈ T) ∧ IsMvpolyPolyExpEqZeroPred ρ e J t

def IsMvpolyPolyInjExistsPred12 : Prop := ∀ (n r : ℕ) (s : ℝ), 0 < s → ∃ cell : (Fin n → ℂ) → Fin ((4 * r + 1) ^ (2 * n)),
  ∀ y y', ‖y‖ ≤ r * s → ‖y'‖ ≤ r * s → cell y = cell y' → ‖y - y'‖ < s

def IrredStruct4 : Prop := ∀ (K K₁ : Type) [Field K] [CharZero K] [Field K₁] [CharZero K₁] [Algebra K K₁]
  (D : Derivation ℚ K K) (D₁ : Derivation ℚ K₁ K₁) (h : K[X]),
  (∀ f, D₁ (algebraMap K K₁ f) = algebraMap K K₁ (D f)) → Irreducible h →
    ∃ R : K[X], ∀ y : K₁, aeval y h = 0 → D₁ y = aeval y R

def MvpolyPolyLinIndepStruct6 : Prop := ∀ (K K₁ : Type) [Field K] [CharZero K] [Field K₁] [CharZero K₁] [Algebra K K₁] (s k : ℕ)
  (𝒯 : TowerConstants K K₁ s) (t : Fin k → K₁),
  (∀ P : MvPolynomial (Fin k) K, (∀ a, P.coeff a ∈ 𝒯.κ) → MvPolynomial.aeval t P = 0 → P = 0) →
    LinearIndependent K₁ fun j a => 𝒯.D a (t j)

def FinPlacePrimeStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (τ : F →+* ℂ) (m q : ℕ) (x : F) (R : ℚ[X]),
  IsPrimeDvdPred28 m (τ x) → q.Prime → ¬ q ∣ m → (∀ w : FinitePlace F, w (q : F) < 1 → w (q * aeval x R) < 1) →
    ∀ w : FinitePlace F, w (q : F) < 1 → w (aeval x R) ≤ 1

def PrimeZmodStruct10 : Prop := ∀ (Φ : Type) [Fintype Φ] (k m N : ℕ) (E : Finset Nat.Primes) (Λ : ℝ) (f : Φ → ℚ)
  (μ : Φ → Fin k → ℚ), 0 < m → 0 < N → (∀ φ, f φ ≠ 0) → (∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) → IsPadicNormPadicValExpExistsPred E Λ f μ →
    ∃ cl : (Fin k → ℤ) →+ ZMod m, ∀ (F : Type) [Field F] [NumberField F] (τ : F →+* ℂ) (x : F) (R : Fin k → ℚ[X]),
      x ≠ 0 → IsIntegral ℤ x → IsPrimeDvdPred28 m (τ x) →
      (ArtinGaloisNs134 N x (fun r => aeval x (R r) / x) (fun φ => (f φ : F)) fun φ r => (μ φ r : F)) →
      (ArtinGaloisNs134 N (1 + x) (fun r => aeval x (R r) / (1 + x)) (fun φ => (f φ : F)) fun φ r => (μ φ r : F)) →
      ∀ v, cl v = 0 → IsIntegral ℤ (N * ∑ r, v r * aeval x (R r))

def IsMvpolyPolyEqPred : Prop := ∀ (n k N M : ℕ) (δ : ℝ), 0 < δ → 0 < N → 3 + 3 * (n + 1) * δ ≤ k * δ → ∃ J₀ : ℝ, ∀ J ≥ J₀,
  ∀ (F Φ : Type) [Field F] [NumberField F] [Fintype Φ] (τ : F →+* ℂ) (π : Fin (n + 1) → Fin (n + 1)) (c : ℝ) (m : ℕ)
    (x : Option (Fin k) → Fin (n + 1) → F) (R : Fin k → Option (Fin k) → ℚ[X]) (E : Finset Nat.Primes) (f : Φ → ℚ)
    (μ : Φ → Fin k → ℚ), Fintype.card Φ ≤ M → (IsFinPlaceCardLePred π δ c J m fun j b => τ (x j b)) → (∀ φ, f φ ≠ 0) →
    (∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) → IsPadicNormPadicValExpExistsPred E (δ * J / 8) f μ →
    (∀ r j, IsSumEqZeroPred14 π fun b => aeval (x j b) (R r j)) →
    (∀ j b, (ArtinGaloisNs134 N (x j b) (fun r => aeval (x j b) (R r j) / x j b) (fun φ => (f φ : F)) fun φ r => (μ φ r : F)) ∧
      (ArtinGaloisNs134 N (1 + x j b) (fun r => aeval (x j b) (R r j) / (1 + x j b)) (fun φ => (f φ : F))
        fun φ r => (μ φ r : F)) ∧
      ∃ ℓ : Fin k → F, (∀ r, aeval (x j b) (R r j) - aeval (x none b) (R r none) = (x j b - x none b) * ℓ r) ∧
        ArtinGaloisNs134 N (x j b - x none b) ℓ (fun φ => (f φ : F)) fun φ r => (μ φ r : F)) →
    (Matrix.of fun r j => aeval (x (some j) 0) (R r (some j))).det = 0

structure FinrankDegStruct {n : ℕ} (k : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (δ c : ℝ) (ρ : ℕ → ℝ) : Type 1 where
  𝒮 : MatrixLinearNs708
  F : ℕ → Type
  [field : ∀ i, Field (F i)]
  [numberField : ∀ i, NumberField (F i)]
  d : ℕ
  degree : ∀ i, finrank ℚ (F i) = d
  𝔸 : MatrixLinearNs2800 𝒮.U 𝒮.J F
  τ : ∀ i, F i →+* ℂ
  x : Option (Fin k) → Fin (n + 1) → 𝔸.L
  cluster : ∀ᶠ i in 𝒮.U, ∃ m, IsFinPlaceCardLePred π δ c (𝒮.J i) m fun j b => τ i (𝔸.val i (x j b))
  prop_fld_776 : ∀ e, ∀ᶠ i in 𝒮.U, IsMvpolyPolyExpEqZeroPred ρ e (𝒮.J i) fun j => τ i (𝔸.val i (x (some j) 0))

attribute [instance] FinrankDegStruct.field FinrankDegStruct.numberField

def IsMvpolyPolyCoeffEqZeroPred4 : Prop := ∀ (n k : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (δ c : ℝ) (ρ : ℕ → ℝ)
  (Z : FinrankDegStruct k π δ c ρ) (j : Z.𝒮.𝔸.L →+* Z.𝔸.L), (∀ r, 0 < ρ r) →
  (∀ y, ∀ᶠ i in Z.𝒮.U, Z.𝔸.val i (j y) = (Z.𝒮.𝔸.val i y : ℚ)) → ∀ P : MvPolynomial (Fin k) Z.𝒮.𝔸.L,
    (∀ a, Z.𝒮.𝔸.ArtinGaloisNs60 (P.coeff a)) → MvPolynomial.eval₂ j (fun r => Z.x (some r) 0) P = 0 → P = 0

def IsMvpolyPolyExistsPred8 : Prop := ∀ (n k : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (δ c : ℝ) (ρ : ℕ → ℝ), 0 < δ → (∀ r, 0 < ρ r) →
  3 + 3 * (n + 1) * δ ≤ k * δ → IsEmpty (FinrankDegStruct k π δ c ρ)

def IsPolynomialRingsExistsPred248 : Prop := ∀ (n k : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (δ c : ℝ) (ρ : ℕ → ℝ), 0 < δ →
  (∀ r, 0 < ρ r) → 3 + 3 * (n + 1) * δ ≤ k * δ → ∃ e : ℕ, ∀ J ≥ (e : ℝ), ∀ (m : ℕ)
    (z : Option (Fin k) → Fin (n + 1) → ℂ), IsFinPlaceCardLePred π δ c J m z → ¬ IsMvpolyPolyExpEqZeroPred ρ e J fun j => z (some j) 0

def IsExpCardNormExistsPred4 : Prop := ∀ (n : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (c : ℝ), ∀ ε > (0 : ℝ), ∃ J₀ : ℝ, ∀ J ≥ J₀,
  ∀ (m : ℕ) (T : Finset ℂ), 0 < m → (m : ℝ) ≤ Real.exp J →
    (∀ t ∈ T, ∃ z, IsAbelianHeightsLePred m π z ∧ ‖z‖ ≤ Real.exp (c * J) ∧ z 0 = t) → (T.card : ℝ) ≤ Real.exp (ε * J)

def DiscrPrimeStruct : Prop := ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (m : ℕ) (x : K),
  (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) → IsPrimeDvdPred28 m (σ x)

def IsDiscrFinrankLogExistsPred12 : Prop := ∀ n : ℕ, ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (m : ℕ),
  finrank ℚ K = n + 1 → (∀ x, IsPrimeDvdPred28 m (σ x)) → ∃ α : (Fin (n + 1) → Fin (n + 1)) → K,
    IntermediateField.adjoin ℚ (Set.range α) = ⊤ ∧ ∀ π, α π = 0 ∨
      ∃ z, IsAbelianHeightsLePred m π z ∧ ‖z‖ ≤ Real.exp (c * (1 + Real.log |(discr K : ℝ)|)) ∧ z 0 = σ (α π)

def IsPolynomialRingsEqPred784 : Prop := MatrixLinearNs2526.PolynomialRingsStruct130 → WittSubspaceNs58.SumStruct56 → MvpolyPolyLinIndepStruct6
def IsPolynomialRingsEqPred892 : Prop := WittSubspaceNs912 → FinPlacePrimeStruct → PrimeZmodStruct10
def IsWittSubspaceEqPred940 : Prop := IsMvpolyPolyInjExistsPred12 → PrimeZmodStruct10 → IsMvpolyPolyEqPred
def IsWittSubspaceEqPred1550 : Prop := WittSubspaceNs58.SchemesCurvesNs258 → IsMvpolyPolyCoeffEqZeroPred4
def IsWittSubspaceEqPred1448 : Prop := WittSubspaceNs58.SchemesCurvesNs258 → WittSubspaceNs58.IsPolynomialRingsEventuallyPred16 → IsPolyFinrankTendstoEventuallyPred → PolynomialRingsNs1948 → WittSubspaceStruct30 →
  ArtinGaloisValuesNs6 → IrredStruct4 → MvpolyPolyLinIndepStruct6 → IsMvpolyPolyCoeffEqZeroPred4 → IsMvpolyPolyEqPred → IsMvpolyPolyExistsPred8
def IsPolynomialRingsEqPred828 : Prop := IsTendstoEqPred8 → IsMvpolyPolyExistsPred8 → IsPolynomialRingsExistsPred248
def IsPolynomialRingsEqPred424 : Prop := IsMvpolyPolyInjExistsPred12 → IsExpCardExistsPred2 → IsPolynomialRingsExistsPred248 → IsExpCardNormExistsPred4
def IsPolynomialRingsEqPred1510 : Prop := PolyFinrankStruct → IsDiscrFinrankLogExistsPred12
def CoreArithmeticNs1854 : Prop := DiscrPrimeStruct → IsDiscrFinrankLogExistsPred12 → IsExpCardNormExistsPred4 → CountingFields.ArtinGaloisNs2514

theorem polynomial_rings_prop_of_discr_deriv_lem (dual : MatrixLinearNs2526.PolynomialRingsStruct130) (expansion : WittSubspaceNs58.SumStruct56) (values : WittSubspaceNs58.SchemesCurvesNs258)
    (points : WittSubspaceNs58.IsPolynomialRingsEventuallyPred16) (schemeDef_56 : IsTendstoEqPred8) (core_arithmetic_prop_lem_1492 : IsPolyFinrankTendstoEventuallyPred) (tower : PolynomialRingsNs1948)
    (sum_mem_of_val_lem : WittSubspaceStruct30) (pole : ArtinGaloisValuesNs6) (card_le_lem_860 : WittSubspaceNs912) (theta : PolyFinrankStruct)
    (choice : IsExpCardExistsPred2) (val_fld_2656 : IsMvpolyPolyInjExistsPred12) (derivative : IrredStruct4) (radical : FinPlacePrimeStruct)
    (discriminant : DiscrPrimeStruct) (rank : IsPolynomialRingsEqPred784) (mvpoly_poly_eq_lem_1410 : IsPolynomialRingsEqPred892)
    (h_step_hyp_34120 : IsWittSubspaceEqPred940) (witt_subspace_prop_of_exp_tot_deg_lem : IsWittSubspaceEqPred1550) (sequence : IsWittSubspaceEqPred1448) (relation : IsPolynomialRingsEqPred828)
    (count : IsPolynomialRingsEqPred424) (generated : IsPolynomialRingsEqPred1510) (core : CoreArithmeticNs1854) : CountingFields.ArtinGaloisNs2514 :=
  core discriminant (generated theta) (count val_fld_2656 choice (relation schemeDef_56 (sequence values points core_arithmetic_prop_lem_1492 tower
    sum_mem_of_val_lem pole derivative (rank dual expansion) (witt_subspace_prop_of_exp_tot_deg_lem values) (h_step_hyp_34120 val_fld_2656 (mvpoly_poly_eq_lem_1410 card_le_lem_860 radical)))))

end Arithmetic2.V.Torsion2
