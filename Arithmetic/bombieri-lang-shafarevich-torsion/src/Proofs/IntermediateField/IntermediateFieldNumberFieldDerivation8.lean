import Mathlib
import Proofs.Weierstrass.WeierstrassDerivationMvpoly4
import Proofs.NumberField.NumberFieldMvpolyFinrank32
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace10

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.E

open MvPolynomial aux_sym_8266.G

noncomputable section

def aux_sym_277 {n : ℕ} (j : Fin n) : Finset (Fin n) := Finset.univ.filter fun i => i ≤ j

def aux_sym_6156 {n : ℕ} (z : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => z ≤ i.val

def aux_sym_5967 (z : ℕ) : Finset (Fin 10) := Finset.univ.filter fun i => i.val < z

def auxDef_428 (z : ℕ) : Set (Fin 10) := {i | i.val < z}

def aux_sym_7793 (δ : ℕ) : ℕ := δ ^ 10

@[irreducible] def aux_sym_318 (δ : ℕ) : ℕ := δ ^ 20000

def auxDef_7947 (δ : ℕ) : ℕ := δ ^ 28

def auxDef_7537 (δ : ℕ) : ℕ := δ ^ 27

def auxDef_13698 (δ : ℕ) : ℕ := 11 ^ 10 * aux_sym_7793 δ

def mvpolyCoeffFinsuppDef_12 {R : Type*} [CommSemiring R] {n : ℕ} (j : Fin n) (m : MvPolynomial (Fin n) R) : Prop :=
  m.vars ⊆ aux_sym_277 j ∧ m.coeff (Finsupp.single j m.totalDegree) ≠ 0

def AuxNs5705 {R : Type*} [CommSemiring R] {n : ℕ} (j : Fin n) (m : MvPolynomial (Fin n) R) : Prop :=
  mvpolyCoeffFinsuppDef_12 j m ∧ 0 < m.totalDegree

def aux_sym_4519 {n : ℕ} (j : Fin n) (c : Fin n → ℕ) : Fin n → MvPolynomial (Fin n) ℤ :=
  fun i => if i < j then X i + C (c i : ℤ) * X j else X i

def auxDef_696 {n : ℕ} (j : Fin n) (c : Fin n → ℕ) : Fin n → MvPolynomial (Fin n) ℤ :=
  fun i => if i < j then X i - C (c i : ℤ) * X j else X i

def auxDef_2825 {F : Type*} (y q : Fin 5 → F) : Fin 10 → F := Fin.append y q

def AuxNs2322 (z δ : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) : Prop :=
  ∀ j : Fin 10, z ≤ j.val → AuxNs5705 j (m j) ∧ (m j).totalDegree ≤ δ ∧ aux_sym_1060 (m j) ≤ 2 ^ (δ ^ 2)

def mvpolyDef_206 (δ : ℕ) (lam mu : Fin 10 → MvPolynomial (Fin 10) ℤ) : Prop :=
  (∀ i, (lam i).IsHomogeneous 1 ∧ aux_sym_1060 (lam i) ≤ 2 ^ (δ ^ 2)) ∧
    (∀ i, (mu i).IsHomogeneous 1 ∧ aux_sym_1060 (mu i) ≤ 2 ^ (δ ^ 2)) ∧
    (∀ i, bind₁ lam (mu i) = X i) ∧ (∀ i, bind₁ mu (lam i) = X i)

def auxDef_13735 {F : Type*} [Field F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) : Prop :=
  z ≤ 10 ∧ mvpolyDef_206 δ lam mu ∧ (∀ i, aeval ξ (lam i) = x i) ∧ AuxNs2322 z δ m ∧
    ∀ j : Fin 10, z ≤ j.val → aeval ξ (m j) = 0 ∧ aeval ξ (pderiv j (m j)) ≠ 0

def AuxNs4317 {F : Type*} [Field F] (z δ : ℕ) (ξ : Fin 10 → F) : Prop :=
  ∀ G : MvPolynomial (Fin 10) ℤ, G ≠ 0 → G.vars ⊆ aux_sym_5967 z → AuxStruct232 G (aux_sym_318 δ) → aeval ξ G ≠ 0

section AuxNs6245

variable {aux_sym_9700 : Type*} [Field aux_sym_9700] [CharZero aux_sym_9700]

def subalgebraDef_17 (z : ℕ) (η : Fin 10 → aux_sym_9700) : Subalgebra ℚ aux_sym_9700 := Algebra.adjoin ℚ (η '' auxDef_428 z)

def intermediateFieldDef_16 (z : ℕ) (η : Fin 10 → aux_sym_9700) : IntermediateField ℚ aux_sym_9700 :=
  IntermediateField.adjoin ℚ (η '' auxDef_428 z)

def intermediateFieldDef_78 (z : ℕ) (η : Fin 10 → aux_sym_9700) : IntermediateField ℚ aux_sym_9700 :=
  IntermediateField.adjoin ℚ (η '' {i | i.val + 1 < z})

def auxDef_2285 (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → aux_sym_9700) : Fin 5 → aux_sym_9700 :=
  fun i => aeval η (lam (Fin.castAdd 5 i))

def mvpolyAevalDef_71 (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → aux_sym_9700) : Fin 5 → aux_sym_9700 :=
  fun i => aeval η (lam (Fin.natAdd 5 i))

def mvpolyDef_114 (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → aux_sym_9700) : aux_sym_9700 :=
  mvpolyAevalDef_71 lam η 0 - auxDef_2285 lam η 0

def mvpolyAevalDef_89 {F : Type*} [Field F] [CharZero F] (z δ : ℕ) (ξ : Fin 10 → F)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → aux_sym_9700) : Prop :=
  IntermediateField.adjoin ℚ (Set.range η) = ⊤ ∧
    AlgebraicIndependent ℚ (fun i : {i : Fin 10 // i.val < z} => η i.1) ∧
    (∀ i, IsIntegral (subalgebraDef_17 z η) (η i)) ∧
    (∀ j : Fin 10, z ≤ j.val → aeval η (m j) = 0) ∧
    FiniteDimensional (intermediateFieldDef_16 z η) aux_sym_9700 ∧ Module.finrank (intermediateFieldDef_16 z η) aux_sym_9700 ≤ aux_sym_7793 δ ∧
    ∀ G : MvPolynomial (Fin 10) ℚ, aeval η G = 0 → aeval ξ G = 0

def AuxNs1177 (z : ℕ) (η : Fin 10 → aux_sym_9700) (d : Derivation ℚ aux_sym_9700 aux_sym_9700) (i : Fin 10) : Prop :=
  ∀ j : Fin 10, j.val < z → d (η j) = if j = i then 1 else 0

def AuxNs359 (z : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℤ :=
  ∏ j ∈ aux_sym_6156 z, pderiv j (m j)

def aux_sym_10153 (z : ℕ) (lam m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → aux_sym_9700) : aux_sym_9700 :=
  aeval η (AuxNs359 z m) * aeval (auxDef_2285 lam η) (AuxNs261 ℤ) * aeval (mvpolyAevalDef_71 lam η) (AuxNs261 ℤ)

def aux_sym_2504 (z δ : ℕ) (lam m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → aux_sym_9700) (k : ℕ) : Set aux_sym_9700 :=
  {φ | ∃ G : MvPolynomial (Fin 10) ℚ, G.totalDegree ≤ 30 * δ * k ∧ φ = aeval η G / aux_sym_10153 z lam m η ^ k}

end AuxNs6245

def auxDef_2734 (i : Fin 5) : MvPolynomial (Fin 10) ℤ := X (Fin.castAdd 5 i)

def mvpolyDef_290 (i : Fin 5) : MvPolynomial (Fin 10) ℤ := X (Fin.natAdd 5 i)

def mvpolySumDef_5 (μ : ℕ) (i : Fin 5) : MvPolynomial (Fin 10) ℤ :=
  (μ.factorial : MvPolynomial (Fin 10) ℤ) * mvpolyDef_290 i -
    ∑ j ∈ Finset.range (μ + 1), ((μ.factorial / j.factorial : ℕ) : MvPolynomial (Fin 10) ℤ) *
      bind₁ auxDef_2734 ((D ℤ)^[j] (X i)) * (mvpolyDef_290 0 - auxDef_2734 0) ^ j

def mvpolyDef_53 : Prop :=
  ∀ (n : ℕ) (j : Fin n) (G : MvPolynomial (Fin n) ℤ), G ≠ 0 → G.vars ⊆ aux_sym_277 j →
    ∀ (L : Type) [Field L] [CharZero L] (aux_sym_7933 : L) (l1 : Fin n → L),
      (aux_sym_7933 ≠ 0 ∨ ∃ i, i < j ∧ l1 i ≠ 0) →
        ∃ c : Fin n → ℕ, (∀ i, c i ≤ G.totalDegree + 1) ∧ (∀ i, j ≤ i → c i = 0) ∧
          aux_sym_7933 + ∑ i ∈ Finset.univ.filter (fun i => i < j), l1 i * (c i : L) ≠ 0 ∧
          mvpolyCoeffFinsuppDef_12 j (bind₁ (aux_sym_4519 j c) G)

def mvpolyDef_115 : Prop :=
  ∀ (n : ℕ) (j : Fin n) (c : Fin n → ℕ) (b : ℕ), (∀ i, c i ≤ b) → ∀ H : MvPolynomial (Fin n) ℤ,
    (bind₁ (aux_sym_4519 j c) H).totalDegree = H.totalDegree ∧
    (bind₁ (auxDef_696 j c) H).totalDegree = H.totalDegree ∧
    aux_sym_1060 (bind₁ (aux_sym_4519 j c) H) ≤ aux_sym_1060 H * (b + 1) ^ H.totalDegree ∧
    aux_sym_1060 (bind₁ (auxDef_696 j c) H) ≤ aux_sym_1060 H * (b + 1) ^ H.totalDegree ∧
    bind₁ (aux_sym_4519 j c) (bind₁ (auxDef_696 j c) H) = H ∧
    bind₁ (auxDef_696 j c) (bind₁ (aux_sym_4519 j c) H) = H ∧
    ∀ j' : Fin n, j < j' →
      (mvpolyCoeffFinsuppDef_12 j' H → mvpolyCoeffFinsuppDef_12 j' (bind₁ (aux_sym_4519 j c) H)) ∧
        pderiv j' (bind₁ (aux_sym_4519 j c) H) = bind₁ (aux_sym_4519 j c) (pderiv j' H)

def AuxNs119 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : Fin 10 → F) (K : ℕ), 1024 ≤ K →
    ∃ z δ : ℕ, K ≤ δ ∧ δ ≤ K ^ (50000 ^ 10) ∧
      ∃ (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
        auxDef_13735 x z δ ξ lam mu m ∧ AuxNs4317 z δ ξ ∧
          (∀ j : Fin 10, z ≤ j.val → aux_sym_1060 (m j) ≤ 2 ^ δ) ∧
          ∀ i, aux_sym_1060 (lam i) ≤ 2 ^ δ ∧ aux_sym_1060 (mu i) ≤ 2 ^ δ

def mvpolyDef_305 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ), 1024 ≤ δ → auxDef_13735 x z δ ξ lam mu m →
      ∃ (aux_sym_9700 : Type) (_ : Field aux_sym_9700) (_ : CharZero aux_sym_9700) (η : Fin 10 → aux_sym_9700), mvpolyAevalDef_89 z δ ξ m η

def mvpolyAevalDef_26 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (aux_sym_9700 : Type) [Field aux_sym_9700] [CharZero aux_sym_9700] (z δ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → aux_sym_9700)
    (j : Fin 10) (c : Fin 10 → ℕ), j.val < z → mvpolyAevalDef_89 z δ ξ m η →
      mvpolyAevalDef_89 z δ (fun i => aeval ξ (auxDef_696 j c i)) (fun i => bind₁ (aux_sym_4519 j c) (m i))
        (fun i => aeval η (auxDef_696 j c i))

def mvpolyPolyCardDef_6 : Prop :=
  ∀ (n z0 T' ω aux_sym_1531 : ℕ) (Rel : Fin n → Polynomial (MvPolynomial (Fin n) ℚ)) (I : Type) [Fintype I]
    (Ψ : I → MvPolynomial (Fin n) ℚ),
    (∀ j : Fin n, z0 ≤ j.val → AuxNs5705 j ((Rel j).coeff 0)) →
    (∀ j : Fin n, z0 ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ ω * i) →
    (∀ ι, (Ψ ι).totalDegree ≤ aux_sym_1531) →
    T' * (∏ j ∈ aux_sym_6156 (n := n) z0, ((Rel j).coeff 0).totalDegree) * (aux_sym_1531 + ω * T' + 1) ^ z0 <
      Fintype.card I →
    ∃ v : I → ℚ, v ≠ 0 ∧ ∃ A : Fin n → Polynomial (MvPolynomial (Fin n) ℚ),
      (∀ j i, ((A j).coeff i).totalDegree ≤ aux_sym_1531 + ω * i) ∧
      ∀ i < T', (Polynomial.C (∑ ι, v ι • Ψ ι) - ∑ j ∈ aux_sym_6156 (n := n) z0, A j * Rel j).coeff i = 0

def mvpolyPolyCardDef_2 : Prop :=
  ∀ (n z0 T' ω aux_sym_1531 h : ℕ) (Rel : Fin n → Polynomial (MvPolynomial (Fin n) ℤ)) (I : Type) [Fintype I]
    (Ψ : I → MvPolynomial (Fin n) ℤ),
    (∀ j : Fin n, z0 ≤ j.val → AuxNs5705 j ((Rel j).coeff 0)) →
    (∀ j : Fin n, z0 ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ ω * i) →
    (∀ ι, (Ψ ι).totalDegree ≤ aux_sym_1531) →
    (∀ ι, aux_sym_1060 (Ψ ι) ≤ 2 ^ h) →
    (∀ j : Fin n, z0 ≤ j.val → ∑ i ∈ (Rel j).support, aux_sym_1060 ((Rel j).coeff i) ≤ 2 ^ h) →
    T' * (∏ j ∈ aux_sym_6156 (n := n) z0, ((Rel j).coeff 0).totalDegree) * (aux_sym_1531 + ω * T' + 1) ^ z0 <
      Fintype.card I →
    let aux_sym_4414 := Fintype.card I + n * T' * (aux_sym_1531 + ω * T' + 1) ^ n
    ∃ v : I → ℤ, v ≠ 0 ∧ (∀ ι, |v ι| ≤ 2 ^ (aux_sym_4414 * (2 * h + aux_sym_4414))) ∧
      ∃ A : Fin n → Polynomial (MvPolynomial (Fin n) ℤ),
        (∀ j i, ((A j).coeff i).totalDegree ≤ aux_sym_1531 + ω * i) ∧
        (∀ j i mon, |((A j).coeff i).coeff mon| ≤ 2 ^ (aux_sym_4414 * (2 * h + aux_sym_4414))) ∧
        ∀ i < T', (Polynomial.C (∑ ι, v ι • Ψ ι) - ∑ j ∈ aux_sym_6156 (n := n) z0, A j * Rel j).coeff i = 0

@[irreducible] def auxDef_11546 (z δ γ : ℕ) : ℕ := (auxDef_13698 δ * γ + 1) ^ z * (auxDef_13698 δ + 1) + 10 * (δ ^ 14 * γ + 1) ^ 10

@[irreducible] def auxDef_3150 (z δ γ β : ℕ) : ℕ := 2 ^ (auxDef_11546 z δ γ * (2 * (β * auxDef_13698 δ) + auxDef_11546 z δ γ))

def mvpolyCoeffSumDef_2 : Prop :=
  ∀ (z δ γ β : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (u v : MvPolynomial (Fin 10) ℤ),
    z ≤ 10 → 1024 ≤ δ → 1 ≤ γ → 1 ≤ β → AuxNs2322 z δ m →
    u.totalDegree ≤ γ → v.totalDegree ≤ γ → aux_sym_1060 u ≤ 2 ^ β → aux_sym_1060 v ≤ 2 ^ β →
      ∃ b : Fin (auxDef_13698 δ + 1) → MvPolynomial (Fin 10) ℤ, (∃ i, b i ≠ 0) ∧
        (∀ i, (b i).vars ⊆ aux_sym_5967 z ∧ (b i).totalDegree ≤ δ ^ 14 * γ ∧
          ∀ mon, |(b i).coeff mon| ≤ (auxDef_3150 z δ γ β : ℤ)) ∧
        ∃ A : Fin 10 → MvPolynomial (Fin 10) ℤ, (∀ j, (A j).totalDegree ≤ δ ^ 14 * γ) ∧
          ∑ i : Fin (auxDef_13698 δ + 1), b i * u ^ (auxDef_13698 δ - i.val) * v ^ i.val = ∑ j ∈ aux_sym_6156 z, A j * m j

def mvpolyCoeffAevalDef_5 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (aux_sym_9700 : Type) [Field aux_sym_9700] [CharZero aux_sym_9700] (z δ γ β : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → aux_sym_9700)
    (v : MvPolynomial (Fin 10) ℤ),
    z ≤ 10 → 1024 ≤ δ → 1 ≤ γ → 1 ≤ β → AuxNs2322 z δ m → mvpolyAevalDef_89 z δ ξ m η →
    v.totalDegree ≤ γ → aux_sym_1060 v ≤ 2 ^ β → aeval η v ≠ 0 →
      ∃ b : Fin (auxDef_13698 δ + 1) → MvPolynomial (Fin 10) ℤ, b 0 ≠ 0 ∧
        (∀ i, (b i).vars ⊆ aux_sym_5967 z ∧ (b i).totalDegree ≤ δ ^ 14 * γ ∧
          ∀ mon, |(b i).coeff mon| ≤ (auxDef_3150 z δ γ β : ℤ)) ∧
        ∑ i : Fin (auxDef_13698 δ + 1), aeval η (b i) * aeval η v ^ i.val = 0

def mvpolyAevalDef_44 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (aux_sym_9700 : Type) [Field aux_sym_9700] [CharZero aux_sym_9700] (z δ γ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → aux_sym_9700)
    (v : MvPolynomial (Fin 10) ℤ) (w : Fin 10), w.val + 1 = z →
    1024 ≤ δ → 1 ≤ γ → AuxNs2322 z δ m → mvpolyAevalDef_89 z δ ξ m η →
    v.totalDegree ≤ γ → aeval η v ≠ 0 →
    ∀ (nu : AddValuation aux_sym_9700 (WithTop ℤ)) (π : aux_sym_9700), algHomDef_258 (κ := intermediateFieldDef_78 z η) (η w) nu π →
      nu (aeval η v) ≤ (((δ ^ 24 * γ : ℕ) : ℤ) : WithTop ℤ)

def intermediateFieldPolyFinrankDef : Prop :=
  ∀ (κ K : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] (s : K), Transcendental κ s →
    FiniteDimensional (IntermediateField.adjoin κ {s}) K →
    ∀ (v : AddValuation K (WithTop ℤ)) (π : K), algHomDef_258 (κ := κ) s v π →
    ∀ p : Polynomial κ, Irreducible p → 0 < v (Polynomial.aeval s p) →
      v (Polynomial.aeval s p) ≤
        ((Module.finrank (IntermediateField.adjoin κ {s}) K : ℤ) : WithTop ℤ)

def mvpolyAevalDef_57 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (y q : Fin 5 → F), aux_sym_8606 y → aux_sym_8606 q → q 0 - y 0 ≠ 0 →
    ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
    1024 ≤ δ → auxDef_13735 (auxDef_2825 y q) z δ ξ lam mu m → AuxNs4317 z δ ξ →
    ∀ (aux_sym_9700 : Type) [Field aux_sym_9700] [CharZero aux_sym_9700] (η : Fin 10 → aux_sym_9700), mvpolyAevalDef_89 z δ ξ m η →
      aeval (auxDef_2285 lam η) (aux_sym_6612 ℤ) = 0 ∧ aeval (mvpolyAevalDef_71 lam η) (aux_sym_6612 ℤ) = 0 ∧ mvpolyDef_114 lam η ≠ 0 ∧
        aeval (auxDef_2285 lam η) (AuxNs261 ℤ) ≠ 0 ∧ aeval (mvpolyAevalDef_71 lam η) (AuxNs261 ℤ) ≠ 0 ∧ aeval η (AuxNs359 z m) ≠ 0

def derivationMvpolyDef_9 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (aux_sym_9700 : Type) [Field aux_sym_9700] [CharZero aux_sym_9700] (z δ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → aux_sym_9700),
    mvpolyAevalDef_89 z δ ξ m η → ∀ i : Fin 10, i.val < z → ∃! d : Derivation ℚ aux_sym_9700 aux_sym_9700, AuxNs1177 z η d i

def derivationMvpolyAevalDef_10 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (aux_sym_9700 : Type) [Field aux_sym_9700] [CharZero aux_sym_9700] (z δ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → aux_sym_9700)
    (d : Derivation ℚ aux_sym_9700 aux_sym_9700) (i : Fin 10),
    1 ≤ δ → AuxNs2322 z δ m → mvpolyAevalDef_89 z δ ξ m η → aeval η (AuxNs359 z m) ≠ 0 → i.val < z → AuxNs1177 z η d i →
      ∀ j : Fin 10, ∃ G : MvPolynomial (Fin 10) ℚ, G.totalDegree ≤ 10 * δ ∧
        aeval η (AuxNs359 z m) * d (η j) = aeval η G

def derivationMvpolyDef_7 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (aux_sym_9700 : Type) [Field aux_sym_9700] [CharZero aux_sym_9700] (z δ : ℕ)
    (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → aux_sym_9700),
    1 ≤ δ → mvpolyDef_206 δ lam mu → AuxNs2322 z δ m → mvpolyAevalDef_89 z δ ξ m η → aux_sym_10153 z lam m η ≠ 0 →
      (∀ k, (0 : aux_sym_9700) ∈ aux_sym_2504 z δ lam m η k ∧
        ∀ φ ψ, φ ∈ aux_sym_2504 z δ lam m η k → ψ ∈ aux_sym_2504 z δ lam m η k →
          φ + ψ ∈ aux_sym_2504 z δ lam m η k ∧ -φ ∈ aux_sym_2504 z δ lam m η k) ∧
      (∀ k k' φ ψ, φ ∈ aux_sym_2504 z δ lam m η k → ψ ∈ aux_sym_2504 z δ lam m η k' → φ * ψ ∈ aux_sym_2504 z δ lam m η (k + k')) ∧
      (∀ k k', k ≤ k' → aux_sym_2504 z δ lam m η k ⊆ aux_sym_2504 z δ lam m η k') ∧
      (∀ (d : Derivation ℚ aux_sym_9700 aux_sym_9700) (i : Fin 10), i.val < z → AuxNs1177 z η d i →
        ∀ k φ, φ ∈ aux_sym_2504 z δ lam m η k → d φ ∈ aux_sym_2504 z δ lam m η (k + 2))

def mvpolyDef_19 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (aux_sym_9700 : Type) [Field aux_sym_9700] [CharZero aux_sym_9700] (z δ : ℕ)
    (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → aux_sym_9700) (w : Fin 10),
    w.val + 1 = z → 1024 ≤ δ → mvpolyDef_206 δ lam mu → AuxNs2322 z δ m → mvpolyAevalDef_89 z δ ξ m η →
    aux_sym_10153 z lam m η ≠ 0 →
    ∀ (nu : AddValuation aux_sym_9700 (WithTop ℤ)) (π : aux_sym_9700), algHomDef_258 (κ := intermediateFieldDef_78 z η) (η w) nu π →
      ∀ φ ∈ aux_sym_2504 z δ lam m η 20, φ ≠ 0 →
        ((-(auxDef_7537 δ : ℤ) : ℤ) : WithTop ℤ) ≤ nu φ ∧ nu φ ≤ (((auxDef_7537 δ : ℕ) : ℤ) : WithTop ℤ)

def numberFieldDerivationMvpolyDef_4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (aux_sym_9700 : Type) [Field aux_sym_9700] [CharZero aux_sym_9700]
    (η : Fin 10 → aux_sym_9700) (d : Fin 10 → Derivation ℚ aux_sym_9700 aux_sym_9700),
    1024 ≤ δ → auxDef_13735 (auxDef_2825 y q) z δ ξ lam mu m → mvpolyAevalDef_89 z δ ξ m η →
    (∀ i : Fin 10, i.val < z → AuxNs1177 z η (d i) i) →
    (∀ i : Fin 10, i.val < z → d i (auxDef_2285 lam η 0) = 0) →
      aux_decl_372 (y 0) ≤ (aux_sym_318 δ : ℝ)

end

end aux_sym_8266.E
