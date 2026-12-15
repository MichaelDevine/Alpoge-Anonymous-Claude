module
public import Proofs.PolynomialRings.AbelianHeightsPrimeStruct106
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyIdeal
public import Proofs.MatrixLinear.ArtinGaloisNs1256MatrixLinearNs1432
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsNs810
public import Proofs.WittSubspace.EffectiveFormMvpolyPolyMvpoly
public import Proofs.WittSubspace.AbelianHeightsMvpolyPoly220
public import Proofs.WittSubspace.AbelianHeightsAbelianHeightsNs38

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2

def MvpolyPolyTotDegStruct10 (T C : ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : WittSubspaceNs72 ι) (s : ℕ), V.AbelianHeightsNs38 s →
    ∀ (K : Type) [Field K] (f : MvPolynomial ι K),
      (∀ (S : Type) [Field S] [Algebra K S] (x : ι → S), (∀ i, aeval x (V.eqn i) = 0) →
        aeval x V.Δ ≠ 0 → aeval x f = 0) →
      ∃ c : V.dependent → MvPolynomial ι K,
        (∀ i, (c i).totalDegree ≤ C s * (f.totalDegree + 1)) ∧
        map (Int.castRingHom K) V.Δ ^ (T s * (f.totalDegree + 1)) * f =
          ∑ i, c i * map (Int.castRingHom K) (V.eqn i)

def IsPolynomialRingsEqPred1478 : Prop :=
  MvpolyPolyIdealStruct44 → ∀ G : ℕ → ℕ, Arithmetic2.ArtinGaloisNs1256.MvpolyPolyCardStruct G →
    MvpolyPolyTotDegStruct10 (fun s => G (2 * s) + 1) (fun s => G (2 * s) + (G (2 * s) + 1) * s)

def PrimeStruct40 (T k₁ p₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : WittSubspaceNs72 ι) (s k : ℕ), V.AbelianHeightsNs38 s →
    ∀ (p : ℕ) [Fact p.Prime], p₀ s k < p →
    ∀ A : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2), A ∈ IsSubmoduleAbsLePred p _ _ 1 k →
      (∀ (S : Type) [Field S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p ι S), V.IsWittSubspacePropPred52 x →
        ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x A = 0) →
      ∃ B : V.dependent → Fin 2 → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2),
        (∀ i j, B i j ∈ IsSubmoduleAbsLePred p _ _ 1 (k₁ s k)) ∧
        V.primeDef_178 p ^ T s k * A = ∑ i, ∑ j, B i j * (V.primePrimeDef p i).coeff j

def IsPolynomialRingsEqPred1090 : Prop :=
  ∀ T C : ℕ → ℕ, MvpolyPolyTotDegStruct10 T C →
    PrimeStruct40 (polynomialRingsDef_720 T) (polynomialRingsDef_484 T C)
      (fun _ _ => 0)

def PrimeStruct20 (J₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : WittSubspaceNs72 ι) (N k n : ℕ),
    V.AbelianHeightsNs38 N → 0 < k → k ≤ N →
    ∀ (J : ℝ) (z : ι → ℤ) (τ : ι → ℝ) (u : ι) (γ : ℝ) (M : ℤ),
      (J₀ N n : ℝ) ≤ J → (∀ l, artinGaloisDef (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
      (∀ i, eval z (V.eqn i) = 0) → 0 < z u → 0 ≤ γ → M ≠ 0 → eval z V.Δ ∣ M → artinGaloisDef M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
        ∃ P R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2),
          P ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧ R ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧ P ∈ IsSubmoduleAbsLePred p _ _ τ γ ∧
          ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) z) P ≠ 0 ∧
          ∀ (S : Type) [Field S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p ι S), V.IsWittSubspacePropPred52 x →
            ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x P = ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (IsPolynomialRingsExistsPred102 p _ _ (X u) * R)) →
      artinGaloisDef (z u) ≤ (γ + 1 / (n + 1 : ℝ)) * J

def polynomialRingsDef_972 (T k₁ : ℕ → ℕ → ℕ) (N : ℕ) : ℕ := N + 1 + T N (N + 1) + k₁ N (N + 1)

def polynomialRingsDef_360 (C₀ : ℕ → ℕ) (T k₁ : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  (C₀ (polynomialRingsDef_972 T k₁ N) + 1) * (n + 1) + 1

def polynomialRingsDef_568 (T k₁ p₀ : ℕ → ℕ → ℕ) (C₀ p₁ : ℕ → ℕ) (k' : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  N + k' (polynomialRingsDef_972 T k₁ N) (polynomialRingsDef_360 C₀ T k₁ N n) + polynomialRingsDef_360 C₀ T k₁ N n +
    p₀ N (N + 1) + p₁ (polynomialRingsDef_972 T k₁ N) + 2 * N + 2

def polynomialRingsDef_1022 (B : ℕ → ℕ) (T k₁ p₀ : ℕ → ℕ → ℕ) (C₀ p₁ : ℕ → ℕ)
    (k' : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  B (polynomialRingsDef_568 T k₁ p₀ C₀ p₁ k' N n) * (N + 1) + 1

def IsPolynomialRingsEqPred852 : Prop :=
  ∀ (B : ℕ → ℕ) (T k₁ p₀ : ℕ → ℕ → ℕ) (C₀ p₁ : ℕ → ℕ) (k' : ℕ → ℕ → ℕ),
    IsCardLePred14 B → PrimeStruct40 T k₁ p₀ → PrimeStruct106 C₀ p₁ k' →
      PrimeStruct20 (polynomialRingsDef_1022 B T k₁ p₀ C₀ p₁ k')

def polynomialRingsDef_1238 (g : ℕ) : ℕ := 2 ^ g + 2 * g

def IdealStruct36 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : Arithmetic2.CurveReduction.EffectiveForm.PlaquetteModels ι) (g : ℕ), 𝒟.Sized2 g →
    ∃ V : WittSubspaceNs72 ι, V.AbelianHeightsNs38 (polynomialRingsDef_1238 g) ∧ V.Δ = 𝒟.E ∧
      Ideal.span (Set.range V.eqn) = Ideal.span (Set.range 𝒟.rel)

def MvpolyPolyCoeffStruct16 (IsPrimeAbsMemPred : ℕ → ℕ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ)
    (D : MvPolynomial ι ℤ) (N : ℕ), IsMvpolyPolyPropPred88 ρ N → D.totalDegree ≤ N →
    (∀ a, |D.coeff a| ≤ N) → ∀ z : ι → ℤ, (∀ j, eval z (ρ j) = 0) → eval z D ≠ 0 →
    ∃ V : WittSubspaceNs72 ι, V.AbelianHeightsNs38 (IsPrimeAbsMemPred N) ∧ (∀ i, eval z (V.eqn i) = 0) ∧ eval z V.Δ ≠ 0 ∧
      ∀ (R : Type) [CommRing R] (x : ι → R), (∀ i, aeval x (V.eqn i) = 0) →
        IsUnit (aeval x V.Δ) → (∀ j, aeval x (ρ j) = 0) ∧ IsUnit (aeval x D)

def polynomialRingsDef_432 (N : ℕ) : ℕ := N * N + 2 * N + 2

def polynomialRingsDef_1206 (G₁ G₂ T : ℕ → ℕ) (N : ℕ) : ℕ :=
  polynomialRingsDef_1238 (G₁ (polynomialRingsDef_432 N)) +
    G₂ ((T (polynomialRingsDef_1238 (G₁ (polynomialRingsDef_432 N))) * (N + 1) + 1) *
        (polynomialRingsDef_1238 (G₁ (polynomialRingsDef_432 N)) + 1) * (polynomialRingsDef_432 N + 1) + 2) ^ N *
      2 ^ polynomialRingsDef_1238 (G₁ (polynomialRingsDef_432 N))

def IsPolynomialRingsEqPred1154 : Prop :=
  ∀ (G₁ G₂ T C : ℕ → ℕ), Arithmetic2.CurveReduction.EffectiveForm.IsArtinGaloisExistsPred468 G₁ → IdealStruct36 →
    MvpolyPolyTotDegStruct10 T C → Arithmetic2.ArtinGaloisNs1256.IsMvpolyPolyMatrixExistsPred G₂ →
      MvpolyPolyCoeffStruct16 (polynomialRingsDef_1206 G₁ G₂ T)

def polynomialRingsDef_164 (IsPrimeAbsMemPred : ℕ → ℕ) (J₀ : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  J₀ (IsPrimeAbsMemPred N + N + 1) n + 8 * (IsPrimeAbsMemPred N + 1) ^ 2

def IsPolynomialRingsEqPred1064 : Prop :=
  ∀ (IsPrimeAbsMemPred : ℕ → ℕ) (J₀ : ℕ → ℕ → ℕ), MvpolyPolyCoeffStruct16 IsPrimeAbsMemPred → PrimeStruct20 J₀ →
    MvpolyPolyCoeffStruct48 (polynomialRingsDef_164 IsPrimeAbsMemPred J₀)


def polynomialRingsDef_942 (J₀ : ℕ → ℕ → ℕ) (F : ℕ → ℕ → ℕ → ℕ) (a' p₀ : ℕ → ℕ → ℕ) (a₁ : ℕ → ℕ)
    (CoreArithmeticNs3552 : ℕ → ℕ → ℕ → ℕ → ℕ) (MatrixLinearNs1762 : ℕ → ℕ) (N d n : ℕ) : ℕ :=
  let N' := N + d
  let a := a₁ n + 1
  let b' := a' N' a
  let c := CoreArithmeticNs3552 N' n a b' + 1
  let f := F N' a b'
  let k := 1 + a * N + b' + 2 + N + p₀ N' a + f + f * (f + 1)
  let j := J₀ (k + f) (64 * c * (n + 1)) + 4 * (n + 1) * b' * c + 1
  (c + 1) * (N' + 1) * (N' * j + MatrixLinearNs1762 N' + 1)

def IsPolynomialRingsEqPred1042 : Prop :=
  ∀ (J₀ : ℕ → ℕ → ℕ) (F : ℕ → ℕ → ℕ → ℕ) (a' p₀ : ℕ → ℕ → ℕ) (a₁ : ℕ → ℕ)
    (CoreArithmeticNs3552 : ℕ → ℕ → ℕ → ℕ → ℕ) (MatrixLinearNs1762 : ℕ → ℕ),
    MvpolyPolyCoeffStruct48 J₀ → IsMvpolyPolyIdealNeZeroPred14 → IsMvpolyPolyCardLePred8 F → IsPrimeEqPred2 →
    IsPrimeExistsPred178 a' p₀ → IsPrimeLePred94 → IsWittPrimeLePred →
    IsWittPrimeEqPred2 → IsFinrankEqZeroPred8 a₁ CoreArithmeticNs3552 → IsAbelianHeightsEqPred94 →
    IsLogHeightFinrankEqZeroPred MatrixLinearNs1762 → IsWittSubspaceLePred94 (polynomialRingsDef_942 J₀ F a' p₀ a₁ CoreArithmeticNs3552 MatrixLinearNs1762)

def IsPolynomialRingsExistsPred398 (G M₀ : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → 0 < M₀ g ∧ ∀ M : ℕ, 0 < M → M₀ g ∣ M →
    ∃ 𝒞 : Cone, ∃ b ≤ G (g + M), 𝒞.CoreArithmeticNs218 g M ∧ 𝒞.AbelianHeightsNs38 (G (g + M)) ∧
      𝒞.IsWeightedHomogPrimeTotDegExistsPred2 g (g * abelianHeightsDef_282 g - 2) b fun _ => G (g + M)

def polynomialRingsDef_734 (G F : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ) (g n M d : ℕ) : ℕ :=
  d * C (G (g + M) + g + g * G (g + M) + 1) (F (G (g + M)) * d) n

def IsPolynomialRingsEqPred692 : Prop :=
  ∀ (G M₀ F : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ), IsPolynomialRingsExistsPred398 G M₀ → IsWittSubspaceLePred94 C →
    IsMatrixExistsPred98 F → IsAbelianHeightsNeZeroPred16 →
      IsAbelianHeightsLePred92 M₀ (polynomialRingsDef_734 G F C)

end Arithmetic2.AbelianHeights
