module
public import Proofs.NumberField.NumberFieldFinrankPrime
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace22
public import Proofs.WittVector.WittNumberFieldMvpoly4

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs219
open NumberField Module aux_sym_4157 Filter Polynomial aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.aux_sym_6479.aux_sym_340

def finsetSumDef_27 {n : ℕ} {F : Type} [Field F] (π : Fin n → Fin n) (y : Fin n → F) : Prop :=
  ∀ a, ∑ b ∈ Finset.univ.filter fun b => π b = a, y b = 0

def polyPrimeComplexDef (m : ℕ) (x : ℂ) : Prop := ∀ (R : ℚ[X]) (q k : ℕ), q.Prime → ¬ q ∣ m →
  IsIntegral ℤ (aeval x R ^ (k + 1) / q) → IsIntegral ℤ (aeval x R / q)

structure aux_decl_161 {n : ℕ} (m : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (z : Fin (n + 1) → ℂ) : Prop where
  integral : IsIntegral ℤ (z 0)
  conjugate : ∀ x : ℂ, aeval x (minpoly ℚ (z 0)) = 0 ↔ ∃ b, z b = x
  fibre : finsetSumDef_27 π z
  ne : z 0 ≠ 0
  least : ∀ R : ℚ[X], IsIntegral ℤ (aeval (z 0) R) → (finsetSumDef_27 π fun b => aeval (z b) R) →
    ‖fun b => aeval (z b) R‖ < ‖z‖ → aeval (z 0) R = 0
  radical : polyPrimeComplexDef m (z 0)

structure aux_decl_768 {n k : ℕ} (π : Fin (n + 1) → Fin (n + 1)) (δ c J : ℝ) (m : ℕ)
    (z : Option (Fin k) → Fin (n + 1) → ℂ) : Prop where
  modulus : 0 < m ∧ (m : ℝ) ≤ Real.exp J
  minimal : ∀ j, aux_decl_161 m π (z j)
  size : ∀ j, ‖z j‖ ≤ Real.exp (c * J)
  close : ∀ j, ‖z (some j) - z none‖ ≤ Real.exp (-δ * J) * ‖z (some j)‖

def mvpolyExpCoeffDef_2 {k : ℕ} (ρ : ℕ → ℝ) (e : ℕ) (J : ℝ) (t : Fin k → ℂ) : Prop := ∀ P : MvPolynomial (Fin k) ℤ,
  P.totalDegree ≤ e → (∀ a, |(P.coeff a : ℝ)| ≤ Real.exp (ρ P.totalDegree * J)) → MvPolynomial.aeval t P = 0 → P = 0

def complexExpFinsetDef_2 : Prop := ∀ k : ℕ, ∀ δ > (0 : ℝ), ∃ ρ : ℕ → ℝ, (∀ r, 0 < ρ r) ∧ ∀ e : ℕ, ∃ J₀ : ℝ, ∀ J ≥ J₀,
  ∀ T : Finset ℂ, Real.exp (δ * J) ≤ T.card → ∃ t : Fin k → ℂ, (∀ j, t j ∈ T) ∧ mvpolyExpCoeffDef_2 ρ e J t

def auxDef_10182 : Prop := ∀ (n r : ℕ) (s : ℝ), 0 < s → ∃ cell : (Fin n → ℂ) → Fin ((4 * r + 1) ^ (2 * n)),
  ∀ y y', ‖y‖ ≤ r * s → ‖y'‖ ≤ r * s → cell y = cell y' → ‖y - y'‖ < s

def derivationPolyAlgHomDef_5 : Prop := ∀ (K K₁ : Type) [Field K] [CharZero K] [Field K₁] [CharZero K₁] [Algebra K K₁]
  (D : Derivation ℚ K K) (D₁ : Derivation ℚ K₁ K₁) (h : K[X]),
  (∀ f, D₁ (algebraMap K K₁ f) = algebraMap K K₁ (D f)) → Irreducible h →
    ∃ R : K[X], ∀ y : K₁, aeval y h = 0 → D₁ y = aeval y R

def mvpolyLinIndepCoeffDef : Prop := ∀ (K K₁ : Type) [Field K] [CharZero K] [Field K₁] [CharZero K₁] [Algebra K K₁] (s k : ℕ)
  (𝒯 : AuxStruct14 K K₁ s) (t : Fin k → K₁),
  (∀ P : MvPolynomial (Fin k) K, (∀ a, P.coeff a ∈ 𝒯.κ) → MvPolynomial.aeval t P = 0 → P = 0) →
    LinearIndependent K₁ fun j a => 𝒯.D a (t j)

def numberFieldPlacePolyDef_10 : Prop := ∀ (F : Type) [Field F] [NumberField F] (τ : F →+* ℂ) (m q : ℕ) (x : F) (R : ℚ[X]),
  polyPrimeComplexDef m (τ x) → q.Prime → ¬ q ∣ m → (∀ w : FinitePlace F, w (q : F) < 1 → w (q * aeval x R) < 1) →
    ∀ w : FinitePlace F, w (q : F) < 1 → w (aeval x R) ≤ 1

def numberFieldPolyRingHomDef_5 : Prop := ∀ (Φ : Type) [Fintype Φ] (k m N : ℕ) (E : Finset Nat.Primes) (Λ : ℝ) (f : Φ → ℚ)
  (μ : Φ → Fin k → ℚ), 0 < m → 0 < N → (∀ φ, f φ ≠ 0) → (∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) → auxDef_7966 E Λ f μ →
    ∃ cl : (Fin k → ℤ) →+ ZMod m, ∀ (F : Type) [Field F] [NumberField F] (τ : F →+* ℂ) (x : F) (R : Fin k → ℚ[X]),
      x ≠ 0 → IsIntegral ℤ x → polyPrimeComplexDef m (τ x) →
      (AuxNs562 N x (fun r => aeval x (R r) / x) (fun φ => (f φ : F)) fun φ r => (μ φ r : F)) →
      (AuxNs562 N (1 + x) (fun r => aeval x (R r) / (1 + x)) (fun φ => (f φ : F)) fun φ r => (μ φ r : F)) →
      ∀ v, cl v = 0 → IsIntegral ℤ (N * ∑ r, v r * aeval x (R r))

def auxDef_27 : Prop := ∀ (n k N M : ℕ) (δ : ℝ), 0 < δ → 0 < N → 3 + 3 * (n + 1) * δ ≤ k * δ → ∃ J₀ : ℝ, ∀ J ≥ J₀,
  ∀ (F Φ : Type) [Field F] [NumberField F] [Fintype Φ] (τ : F →+* ℂ) (π : Fin (n + 1) → Fin (n + 1)) (c : ℝ) (m : ℕ)
    (x : Option (Fin k) → Fin (n + 1) → F) (R : Fin k → Option (Fin k) → ℚ[X]) (E : Finset Nat.Primes) (f : Φ → ℚ)
    (μ : Φ → Fin k → ℚ), Fintype.card Φ ≤ M → (aux_decl_768 π δ c J m fun j b => τ (x j b)) → (∀ φ, f φ ≠ 0) →
    (∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) → auxDef_7966 E (δ * J / 8) f μ →
    (∀ r j, finsetSumDef_27 π fun b => aeval (x j b) (R r j)) →
    (∀ j b, (AuxNs562 N (x j b) (fun r => aeval (x j b) (R r j) / x j b) (fun φ => (f φ : F)) fun φ r => (μ φ r : F)) ∧
      (AuxNs562 N (1 + x j b) (fun r => aeval (x j b) (R r j) / (1 + x j b)) (fun φ => (f φ : F))
        fun φ r => (μ φ r : F)) ∧
      ∃ ℓ : Fin k → F, (∀ r, aeval (x j b) (R r j) - aeval (x none b) (R r none) = (x j b - x none b) * ℓ r) ∧
        AuxNs562 N (x j b - x none b) ℓ (fun φ => (f φ : F)) fun φ r => (μ φ r : F)) →
    (Matrix.of fun r j => aeval (x (some j) 0) (R r (some j))).det = 0

structure NumberFieldFinrankRingHomStruct2 {n : ℕ} (k : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (δ c : ℝ) (ρ : ℕ → ℝ) : Type 1 where
  𝒮 : AuxNs1802
  F : ℕ → Type
  [field : ∀ i, Field (F i)]
  [numberField : ∀ i, NumberField (F i)]
  d : ℕ
  degree : ∀ i, finrank ℚ (F i) = d
  𝔸 : AuxNs6563 𝒮.U 𝒮.J F
  τ : ∀ i, F i →+* ℂ
  x : Option (Fin k) → Fin (n + 1) → 𝔸.L
  cluster : ∀ᶠ i in 𝒮.U, ∃ m, aux_decl_768 π δ c (𝒮.J i) m fun j b => τ i (𝔸.val i (x j b))
  eventually_fld : ∀ e, ∀ᶠ i in 𝒮.U, mvpolyExpCoeffDef_2 ρ e (𝒮.J i) fun j => τ i (𝔸.val i (x (some j) 0))

attribute [instance] NumberFieldFinrankRingHomStruct2.field NumberFieldFinrankRingHomStruct2.numberField

def mvpolyCoeffEvalDef_4 : Prop := ∀ (n k : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (δ c : ℝ) (ρ : ℕ → ℝ)
  (Z : NumberFieldFinrankRingHomStruct2 k π δ c ρ) (j : Z.𝒮.𝔸.L →+* Z.𝔸.L), (∀ r, 0 < ρ r) →
  (∀ y, ∀ᶠ i in Z.𝒮.U, Z.𝔸.val i (j y) = (Z.𝒮.𝔸.val i y : ℚ)) → ∀ P : MvPolynomial (Fin k) Z.𝒮.𝔸.L,
    (∀ a, Z.𝒮.𝔸.AuxNs296 (P.coeff a)) → MvPolynomial.eval₂ j (fun r => Z.x (some r) 0) P = 0 → P = 0

def auxDef_485 : Prop := ∀ (n k : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (δ c : ℝ) (ρ : ℕ → ℝ), 0 < δ → (∀ r, 0 < ρ r) →
  3 + 3 * (n + 1) * δ ≤ k * δ → IsEmpty (NumberFieldFinrankRingHomStruct2 k π δ c ρ)

def complexOptionDef_4 : Prop := ∀ (n k : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (δ c : ℝ) (ρ : ℕ → ℝ), 0 < δ →
  (∀ r, 0 < ρ r) → 3 + 3 * (n + 1) * δ ≤ k * δ → ∃ e : ℕ, ∀ J ≥ (e : ℝ), ∀ (m : ℕ)
    (z : Option (Fin k) → Fin (n + 1) → ℂ), aux_decl_768 π δ c J m z → ¬ mvpolyExpCoeffDef_2 ρ e J fun j => z (some j) 0

def complexNormExpDef_23 : Prop := ∀ (n : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (c : ℝ), ∀ ε > (0 : ℝ), ∃ J₀ : ℝ, ∀ J ≥ J₀,
  ∀ (m : ℕ) (T : Finset ℂ), 0 < m → (m : ℝ) ≤ Real.exp J →
    (∀ t ∈ T, ∃ z, aux_decl_161 m π z ∧ ‖z‖ ≤ Real.exp (c * J) ∧ z 0 = t) → (T.card : ℝ) ≤ Real.exp (ε * J)

def numberFieldRingHomPrimeDef_2 : Prop := ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (m : ℕ) (x : K),
  (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) → polyPrimeComplexDef m (σ x)

def intermediateFieldNumberFieldFinrankDef_21 : Prop := ∀ n : ℕ, ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (m : ℕ),
  finrank ℚ K = n + 1 → (∀ x, polyPrimeComplexDef m (σ x)) → ∃ α : (Fin (n + 1) → Fin (n + 1)) → K,
    IntermediateField.adjoin ℚ (Set.range α) = ⊤ ∧ ∀ π, α π = 0 ∨
      ∃ z, aux_decl_161 m π z ∧ ‖z‖ ≤ Real.exp (c * (1 + Real.log |(discr K : ℝ)|)) ∧ z 0 = σ (α π)

def auxDef_6974 : Prop := AuxNs5957.intermediateFieldDerivationDef_9 → AuxNs370.intermediateFieldDerivationSumDef_2 → mvpolyLinIndepCoeffDef
def auxDef_7763 : Prop := AuxNs5228 → numberFieldPlacePolyDef_10 → numberFieldPolyRingHomDef_5
def auxDef_8447 : Prop := auxDef_10182 → numberFieldPolyRingHomDef_5 → auxDef_27
def auxDef_13771 : Prop := AuxNs370.AuxNs1781 → mvpolyCoeffEvalDef_4
def auxDef_12905 : Prop := AuxNs370.AuxNs1781 → AuxNs370.numberFieldRingHomEventuallyDef → numberFieldPolyFinrankDef_48 → AuxNs5811 → numberFieldAlgHomFinsetDef →
  AuxNs5821 → derivationPolyAlgHomDef_5 → mvpolyLinIndepCoeffDef → mvpolyCoeffEvalDef_4 → auxDef_27 → auxDef_485
def auxDef_7351 : Prop := numberFieldTendstoFilterDef → auxDef_485 → complexOptionDef_4
def auxDef_4085 : Prop := auxDef_10182 → complexExpFinsetDef_2 → complexOptionDef_4 → complexNormExpDef_23
def auxDef_12656 : Prop := numberFieldPolyFinrankDef_28 → intermediateFieldNumberFieldFinrankDef_21
def AuxNs3174 : Prop := numberFieldRingHomPrimeDef_2 → intermediateFieldNumberFieldFinrankDef_21 → complexNormExpDef_23 → AuxNs5023.AuxNs5536

theorem aux_lem_7220 (dual : AuxNs5957.intermediateFieldDerivationDef_9) (expansion : AuxNs370.intermediateFieldDerivationSumDef_2) (values : AuxNs370.AuxNs1781)
    (points : AuxNs370.numberFieldRingHomEventuallyDef) (aux_sym_2645 : numberFieldTendstoFilterDef) (aux_sym_4310 : numberFieldPolyFinrankDef_48) (aux_sym_8097 : AuxNs5811)
    (aux_sym_3732 : numberFieldAlgHomFinsetDef) (pole : AuxNs5821) (aux_sym_7738 : AuxNs5228) (theta : numberFieldPolyFinrankDef_28)
    (choice : complexExpFinsetDef_2) (aux_sym_4485 : auxDef_10182) (derivative : derivationPolyAlgHomDef_5) (radical : numberFieldPlacePolyDef_10)
    (discriminant : numberFieldRingHomPrimeDef_2) (rank : auxDef_6974) (aux_sym_5974 : auxDef_7763)
    (h_step_30080 : auxDef_8447) (aux_sym_4420 : auxDef_13771) (sequence : auxDef_12905) (relation : auxDef_7351)
    (count : auxDef_4085) (generated : auxDef_12656) (core : AuxNs3174) : AuxNs5023.AuxNs5536 :=
  core discriminant (generated theta) (count aux_sym_4485 choice (relation aux_sym_2645 (sequence values points aux_sym_4310 aux_sym_8097
    aux_sym_3732 pole derivative (rank dual expansion) (aux_sym_4420 values) (h_step_30080 aux_sym_4485 (aux_sym_5974 aux_sym_7738 radical)))))

end aux_sym_5167.V.AuxNs219
