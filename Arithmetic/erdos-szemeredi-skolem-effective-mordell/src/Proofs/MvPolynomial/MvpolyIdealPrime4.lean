module
public import Proofs.MvPolynomial.MvpolyPrimeComputable
public import Proofs.MvPolynomial.MvpolyIdealPrime3
public import Proofs.MvPolynomial.MvpolyMatrixDet82
public import Proofs.MvPolynomial.MvpolyIdealPrime
public import Proofs.WittVector.WittMvpolyPoly35
public import Proofs.WittVector.WittIntermediateFieldNumberField
public import Proofs.WittVector.WittMvpolyPoly38

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167

def mvpolyAevalSumDef_4 (T C : ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : AuxNs426 ι) (s : ℕ), V.AuxNs597 s →
    ∀ (K : Type) [Field K] (f : MvPolynomial ι K),
      (∀ (S : Type) [Field S] [Algebra K S] (x : ι → S), (∀ i, aeval x (V.eqn i) = 0) →
        aeval x V.Δ ≠ 0 → aeval x f = 0) →
      ∃ c : V.dependent → MvPolynomial ι K,
        (∀ i, (c i).totalDegree ≤ C s * (f.totalDegree + 1)) ∧
        map (Int.castRingHom K) V.Δ ^ (T s * (f.totalDegree + 1)) * f =
          ∑ i, c i * map (Int.castRingHom K) (V.eqn i)

def auxDef_12307 : Prop :=
  mvpolyIdealAevalDef_5 → ∀ G : ℕ → ℕ, aux_sym_5167.AuxNs2876.auxDef_95 G →
    mvpolyAevalSumDef_4 (fun s => G (2 * s) + 1) (fun s => G (2 * s) + (G (2 * s) + 1) * s)

def primeCoeffSumDef_2 (T k₁ p₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : AuxNs426 ι) (s k : ℕ), V.AuxNs597 s →
    ∀ (p : ℕ) [Fact p.Prime], p₀ s k < p →
    ∀ A : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2), A ∈ submoduleDef_45 p _ _ 1 k →
      (∀ (S : Type) [Field S] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (x : aux_sym_3628 p ι S), V.aux_decl_954 x →
        ev (aux_sym_1256.aux_sym_7932 p) _ x A = 0) →
      ∃ B : V.dependent → Fin 2 → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2),
        (∀ i j, B i j ∈ submoduleDef_45 p _ _ 1 (k₁ s k)) ∧
        V.primeDef_119 p ^ T s k * A = ∑ i, ∑ j, B i j * (V.aux_decl_31 p i).coeff j

def auxDef_9330 : Prop :=
  ∀ T C : ℕ → ℕ, mvpolyAevalSumDef_4 T C →
    primeCoeffSumDef_2 (auxDef_8019 T) (auxDef_5424 T C)
      (fun _ _ => 0)

def primeEvalDef_2 (J₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : AuxNs426 ι) (N k n : ℕ),
    V.AuxNs597 N → 0 < k → k ≤ N →
    ∀ (J : ℝ) (z : ι → ℤ) (τ : ι → ℝ) (u : ι) (γ : ℝ) (M : ℤ),
      (J₀ N n : ℝ) ≤ J → (∀ l, aux_sym_17 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
      (∀ i, eval z (V.eqn i) = 0) → 0 < z u → 0 ≤ γ → M ≠ 0 → eval z V.Δ ∣ M → aux_sym_17 M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
        ∃ P R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2),
          P ∈ submoduleDef_45 p _ _ 1 k ∧ R ∈ submoduleDef_45 p _ _ 1 k ∧ P ∈ submoduleDef_45 p _ _ τ γ ∧
          ev (aux_sym_1256.aux_sym_7932 p) _ (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) z) P ≠ 0 ∧
          ∀ (S : Type) [Field S] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (x : aux_sym_3628 p ι S), V.aux_decl_954 x →
            ev (aux_sym_1256.aux_sym_7932 p) _ x P = ev (aux_sym_1256.aux_sym_7932 p) _ x (aux_sym_2528 p _ _ (X u) * R)) →
      aux_sym_17 (z u) ≤ (γ + 1 / (n + 1 : ℝ)) * J

def auxDef_10953 (T k₁ : ℕ → ℕ → ℕ) (N : ℕ) : ℕ := N + 1 + T N (N + 1) + k₁ N (N + 1)

def auxDef_3937 (C₀ : ℕ → ℕ) (T k₁ : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  (C₀ (auxDef_10953 T k₁ N) + 1) * (n + 1) + 1

def auxDef_6350 (T k₁ p₀ : ℕ → ℕ → ℕ) (C₀ p₁ : ℕ → ℕ) (k' : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  N + k' (auxDef_10953 T k₁ N) (auxDef_3937 C₀ T k₁ N n) + auxDef_3937 C₀ T k₁ N n +
    p₀ N (N + 1) + p₁ (auxDef_10953 T k₁ N) + 2 * N + 2

def auxDef_11455 (B : ℕ → ℕ) (T k₁ p₀ : ℕ → ℕ → ℕ) (C₀ p₁ : ℕ → ℕ)
    (k' : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  B (auxDef_6350 T k₁ p₀ C₀ p₁ k' N n) * (N + 1) + 1

def auxDef_7517 : Prop :=
  ∀ (B : ℕ → ℕ) (T k₁ p₀ : ℕ → ℕ → ℕ) (C₀ p₁ : ℕ → ℕ) (k' : ℕ → ℕ → ℕ),
    cardDef_25 B → primeCoeffSumDef_2 T k₁ p₀ → primeCoeffEvalDef_2 C₀ p₁ k' →
      primeEvalDef_2 (auxDef_11455 B T k₁ p₀ C₀ p₁ k')

def auxDef_14122 (g : ℕ) : ℕ := 2 ^ g + 2 * g

def idealDef_39 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : aux_sym_5167.aux_sym_3096.aux_sym_7037.AuxNs385 ι) (g : ℕ), 𝒟.AuxNs302 g →
    ∃ V : AuxNs426 ι, V.AuxNs597 (auxDef_14122 g) ∧ V.Δ = 𝒟.E ∧
      Ideal.span (Set.range V.eqn) = Ideal.span (Set.range 𝒟.rel)

def mvpolyCoeffAevalDef_3 (aux_sym_5986 : ℕ → ℕ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ)
    (D : MvPolynomial ι ℤ) (N : ℕ), mvpolyCardCoeffDef_2 ρ N → D.totalDegree ≤ N →
    (∀ a, |D.coeff a| ≤ N) → ∀ z : ι → ℤ, (∀ j, eval z (ρ j) = 0) → eval z D ≠ 0 →
    ∃ V : AuxNs426 ι, V.AuxNs597 (aux_sym_5986 N) ∧ (∀ i, eval z (V.eqn i) = 0) ∧ eval z V.Δ ≠ 0 ∧
      ∀ (R : Type) [CommRing R] (x : ι → R), (∀ i, aeval x (V.eqn i) = 0) →
        IsUnit (aeval x V.Δ) → (∀ j, aeval x (ρ j) = 0) ∧ IsUnit (aeval x D)

def auxDef_4671 (N : ℕ) : ℕ := N * N + 2 * N + 2

def auxDef_13842 (G₁ G₂ T : ℕ → ℕ) (N : ℕ) : ℕ :=
  auxDef_14122 (G₁ (auxDef_4671 N)) +
    G₂ ((T (auxDef_14122 (G₁ (auxDef_4671 N))) * (N + 1) + 1) *
        (auxDef_14122 (G₁ (auxDef_4671 N)) + 1) * (auxDef_4671 N + 1) + 2) ^ N *
      2 ^ auxDef_14122 (G₁ (auxDef_4671 N))

def auxDef_9763 : Prop :=
  ∀ (G₁ G₂ T C : ℕ → ℕ), aux_sym_5167.aux_sym_3096.aux_sym_7037.auxDef_11713 G₁ → idealDef_39 →
    mvpolyAevalSumDef_4 T C → aux_sym_5167.AuxNs2876.auxDef_46 G₂ →
      mvpolyCoeffAevalDef_3 (auxDef_13842 G₁ G₂ T)

def auxDef_1774 (aux_sym_5986 : ℕ → ℕ) (J₀ : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  J₀ (aux_sym_5986 N + N + 1) n + 8 * (aux_sym_5986 N + 1) ^ 2

def auxDef_9126 : Prop :=
  ∀ (aux_sym_5986 : ℕ → ℕ) (J₀ : ℕ → ℕ → ℕ), mvpolyCoeffAevalDef_3 aux_sym_5986 → primeEvalDef_2 J₀ →
    mvpolyPrimeCoeffDef_16 (auxDef_1774 aux_sym_5986 J₀)


def auxDef_10571 (J₀ : ℕ → ℕ → ℕ) (F : ℕ → ℕ → ℕ → ℕ) (a' p₀ : ℕ → ℕ → ℕ) (a₁ : ℕ → ℕ)
    (aux_sym_9729 : ℕ → ℕ → ℕ → ℕ → ℕ) (aux_sym_6941 : ℕ → ℕ) (N d n : ℕ) : ℕ :=
  let N' := N + d
  let a := a₁ n + 1
  let b' := a' N' a
  let c := aux_sym_9729 N' n a b' + 1
  let f := F N' a b'
  let k := 1 + a * N + b' + 2 + N + p₀ N' a + f + f * (f + 1)
  let j := J₀ (k + f) (64 * c * (n + 1)) + 4 * (n + 1) * b' * c + 1
  (c + 1) * (N' + 1) * (N' * j + aux_sym_6941 N' + 1)

def auxDef_8971 : Prop :=
  ∀ (J₀ : ℕ → ℕ → ℕ) (F : ℕ → ℕ → ℕ → ℕ) (a' p₀ : ℕ → ℕ → ℕ) (a₁ : ℕ → ℕ)
    (aux_sym_9729 : ℕ → ℕ → ℕ → ℕ → ℕ) (aux_sym_6941 : ℕ → ℕ),
    mvpolyPrimeCoeffDef_16 J₀ → mvpolyIdealPrimeDef_13 → mvpolyFinsetCardDef_2 F → wittPolyPrimeDef →
    primeDef_136 a' p₀ → primeCoeffAevalDef_2 → wittPolyPrimeDef_2 →
    wittPrimeCoeffDef_24 → intermediateFieldNumberFieldFinrankDef_57 a₁ aux_sym_9729 → auxDef_1255 →
    numberFieldFinrankAevalDef aux_sym_6941 → auxDef_5574 (auxDef_10571 J₀ F a' p₀ a₁ aux_sym_9729 aux_sym_6941)

def auxDef_10939 (G M₀ : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → 0 < M₀ g ∧ ∀ M : ℕ, 0 < M → M₀ g ∣ M →
    ∃ 𝒞 : Cone, ∃ b ≤ G (g + M), 𝒞.AuxNs431 g M ∧ 𝒞.AuxNs597 (G (g + M)) ∧
      𝒞.wittMvpolyPrimeDef_17 g (g * auxDef_4242 g - 2) b fun _ => G (g + M)

def auxDef_8115 (G F : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ) (g n M d : ℕ) : ℕ :=
  d * C (G (g + M) + g + g * G (g + M) + 1) (F (G (g + M)) * d) n

def auxDef_6255 : Prop :=
  ∀ (G M₀ F : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ), auxDef_10939 G M₀ → auxDef_5574 C →
    numberFieldMatrixFinrankDef_9 F → numberFieldRingHomAlgHomDef_7 →
      auxDef_11753 M₀ (auxDef_8115 G F C)

end aux_sym_5167.aux_sym_6953
