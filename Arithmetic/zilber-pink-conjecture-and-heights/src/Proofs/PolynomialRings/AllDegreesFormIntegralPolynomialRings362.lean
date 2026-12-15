import Proofs.CoreArithmetic.DCoreArithmetic2294
import Proofs.ArtinGalois.PlaneModelModelCoreArithmeticNs2430
import Proofs.CoreArithmetic.AllDegreesFormFinrankLog14

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Polynomial Module PlacedTensorLiouville Arithmetic2.D WittSubspaceNs70
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

def polynomialRingsDef_362 {F : Type} [Field F] [NumberField F] (G : (ArtinGaloisNs1316 F)[X]) (α β : F) (lam : ArtinGaloisNs1316 F) : ℝ :=
  suppCoeffSumDef G + AbcStatement.ht α + AbcStatement.ht β + hP_2 lam

def MvpolyPolyStruct114 (a N B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : (ArtinGaloisNs1316 F)[X]) (α β : F) (lam : ArtinGaloisNs1316 F), Data2 a N G α β lam →
    ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 → AbcStatement.ht t ≤ B * polynomialRingsDef_362 G α β lam + artinGaloisDef_10 B F

def IsPolynomialRingsEqPred746 (B : ℕ → ℕ → ℕ) : Prop := ∀ a N, MvpolyPolyStruct114 a N (B a N)

def IsMvpolyPolyCoeffEqZeroPred6 (B : ℕ → ℕ) : Prop :=
  ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* PlaneModel.AlgebraicNumbers) (G : MvPolynomial (Fin 2) K) (H : ℝ),
    G.totalDegree ≤ δ → PlaneModel.HasLargeHeight (MvPolynomial.map i G) → (∀ m, AbcStatement.ht (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, AbcStatement.ht (P j) ≤ B δ * H + artinGaloisDef_10 (B δ) K

section Integral
variable {F : Type} [Field F] [NumberField F] (a N : ℕ) (Λ : ℝ) (G : (MvPolynomial (Fin 2) (𝓞 F))[X])
structure WittSubspaceNs84 : Prop where
  nonneg : 0 ≤ Λ
  form : PolynomialRingsBoxNs2 a N G
  size : ∀ i m, logHeightFinrankDef_2 ((G.coeff i).coeff m) ≤ Λ
  lead : MvPolynomial.eval ![0, 1] (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 G) (derivative (wittMvpolyPolyDef_48 G))) ≠ 0
structure MvpolyPolyStruct398 (α β : 𝓞 F) (lam : MvPolynomial (Fin 2) (𝓞 F)) : Prop extends WittSubspaceNs84 a N Λ G where
  data : Data2 a N (wittMvpolyPolyDef_48 G) (α : F) (β : F) (lam.map (algebraMap (𝓞 F) F))
  small : logHeightFinrankDef_2 α ≤ Λ ∧ logHeightFinrankDef_2 β ≤ Λ ∧ ∀ m, logHeightFinrankDef_2 (lam.coeff m) ≤ Λ
structure PolynomialRingsNs2298 (h : ℝ) (m₀ : 𝓞 F) (z : Fin 5 → 𝓞 F) : Prop where
  rel : ∀ i, (rho G m₀ i).totalDegree ≤ polynomialRingsDef_192 a N ∧ (∀ m, logHeightFinrankDef_2 ((rho G m₀ i).coeff m) ≤ Λ) ∧
    MvPolynomial.eval z (rho G m₀ i) = 0
  witt_subspace_prop_of_exp_tot_deg_lem : logHeightFinrankDef_2 m₀ ≤ Λ
  size : ∀ l, logHeightFinrankDef_2 (z l) ≤ wt a l * (h + Λ)
  norm : h - Λ ≤ logNorm (z 0)
  ne : m₀ ≠ 0 ∧ z 0 ≠ 0
  off : MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 G) (derivative (wittMvpolyPolyDef_48 G))) ≠ 0
end Integral

def IsMvpolyPolyExistsPred242 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (G : (ArtinGaloisNs1316 F)[X]) (α β : F) (lam : ArtinGaloisNs1316 F) (Λ : ℝ), Data2 a N G α β lam →
    Λ = c a N * (polynomialRingsDef_362 G α β lam + finrankLogDef_14 F) → ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    AbcStatement.ht t ≤ Λ ∨ ∃ (G' : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α' β' : 𝓞 F) (h_step_hyp_60558 : MvPolynomial (Fin 2) (𝓞 F)) (s' t' : F),
      MvpolyPolyStruct398 a N Λ G' α' β' h_step_hyp_60558 ∧
      MvPolynomial.eval ![1, t'] (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 G') (derivative (wittMvpolyPolyDef_48 G'))) ≠ 0 ∧
      (wittMvpolyPolyDef_48 G').eval₂ (MvPolynomial.eval ![1, t']) s' = 0 ∧ AbcStatement.ht t ≤ AbcStatement.ht t' + Λ ∧
      ∀ w : InfinitePlace F, w t' ≤ 2

def IsMvpolyPolyInfPlaceExistsPred4 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) (s t : F) (Λ : ℝ), 1 ≤ a → 2 ≤ N →
    WittSubspaceNs84 a N Λ G → MvPolynomial.eval ![1, t] (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 G) (derivative (wittMvpolyPolyDef_48 G))) ≠ 0 →
    (wittMvpolyPolyDef_48 G).eval₂ (MvPolynomial.eval ![1, t]) s = 0 → (∀ w : InfinitePlace F, w t ≤ 2) →
    ∃ m₀ z, PolynomialRingsNs2298 a N (c a N * (Λ + finrankLogDef_14 F)) G (AbcStatement.ht t) m₀ z

def MatrixLogPrimeStruct2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (m n : ℕ) (A : Matrix (Fin m) (Fin n) (𝓞 F)) (l : ℝ), 0 ≤ l → (∀ i j, logHeightFinrankDef_2 (A i j) ≤ l) →
    ∃ E : 𝓞 F, E ≠ 0 ∧ logHeightFinrankDef_2 E ≤ (m + n) * (l + Real.log (m + n + 1)) ∧
      ∀ (K : Type) [Field K] (φ : 𝓞 F →+* K), φ E ≠ 0 → (A.map (algebraMap (𝓞 F) F)).rank ≤ (A.map φ).rank

def IsPrimePropPred10 (c : ℕ → ℕ → ℕ)
    (Q : ℕ → ℕ → ∀ (p : ℕ) [Fact p.Prime], (ArtinGaloisNs1316 (AlgClosureLoc6 p))[X] → AlgClosureLoc6 p → AlgClosureLoc6 p → ArtinGaloisNs1316 (AlgClosureLoc6 p) → Prop) : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α β : 𝓞 F)
    (lam : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), MvpolyPolyStruct398 a N Λ G α β lam →
    ∃ E : 𝓞 F, E ≠ 0 ∧ logHeightFinrankDef_2 E ≤ c a N * (1 + Λ) ∧ ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittSubspaceNs46 p), IsUnit (σ E) → polynomialRingsDef_192 a N < p →
      Q a N p (wittMvpolyDef_10 σ G) (wittPrimeDef_28 (σ α)) (wittPrimeDef_28 (σ β)) (lam.map (wittPrimeDef_28.comp σ))

def IsIrredEqPred4 (c : ℕ → ℕ → ℕ) : Prop := IsPrimePropPred10 c fun _ _ _ _ G _ _ _ => Irreducible G
def IsDerivTotDegLtPred (c : ℕ → ℕ → ℕ) : Prop := IsPrimePropPred10 c fun a N _ _ G α β lam =>
  ∀ h, h ∣ tensor_liouville_le_lem_2 G (derivative G) → h ∣ tensor_liouville_le_lem_2 G (mvpolyPolyDerivDef_68 G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)
def IsPolynomialRingsEqPred554 (c : ℕ → ℕ → ℕ) : Prop := IsPrimePropPred10 c fun a N _ _ G α β lam => DerivIrredStruct a N G α β lam

def IsMvpolyPolyPrimeExistsPred62 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) (Λ h : ℝ) (m₀ : 𝓞 F)
    (z : Fin 5 → 𝓞 F), WittSubspaceNs84 a N Λ G → PolynomialRingsNs2298 a N Λ G h m₀ z →
    ∃ E : 𝓞 F, E ≠ 0 ∧ logHeightFinrankDef_2 E ≤ c a N * (1 + Λ) + 2 * (a * N ^ 2 + 1) * (h + Λ) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittSubspaceNs46 p), IsUnit (σ E) → PolynomialRingsBoxNs2 a N (G.map (MvPolynomial.map σ)) ∧
        MvPolynomial.eval ![0, 1] (tensor_liouville_le_lem_2 (wittMvpolyDef_10 σ G) (derivative (wittMvpolyDef_10 σ G))) ≠ 0 ∧
        MvPolynomial.eval ![wittPrimeDef_28 (σ (z 0)), wittPrimeDef_28 (σ (z 2))] (tensor_liouville_le_lem_2 (wittMvpolyDef_10 σ G) (derivative (wittMvpolyDef_10 σ G))) ≠ 0 ∧
        wittPrimeDef_28 (σ (z 0)) ≠ 0 ∧ wittPrimeDef_28 (σ m₀) ≠ 0

def IsMvpolyPolyCoeffExistsPred30 : Prop :=
  ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* PlaneModel.AlgebraicNumbers) (G : MvPolynomial (Fin 2) K) (H : ℝ),
    G.totalDegree ≤ δ → PlaneModel.HasLargeHeight (MvPolynomial.map i G) → (∀ m, AbcStatement.ht (G.coeff m) ≤ H) →
    ∃ (M : PlaneModel.ArtinGaloisNs80 K δ ((δ + 2) ^ 16 * (H + finrankLogDef_14 K))) (Ω : Type) (_ : Field Ω) (_ : Algebra PlaneModel.AlgebraicNumbers Ω)
      (C : PlaneModel.CoreArithmeticNs2430 Ω) (y : Ω) (g : ℕ), M.ArtinGaloisNs1996 i C y ∧ C.IsArtinGaloisLtPred14 ∧ 2 ≤ g ∧ PlaneModel.Genus Ω g ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, AbcStatement.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1) ∨
        ∃ t₀ y₀ : K, PlaneModel.value_2 (RingHom.id K) t₀ y₀ M.g = 0 ∧ AbcStatement.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1 + AbcStatement.ht t₀)

def IsMvpolyPolyCoeffExistsPred26 : Prop :=
  ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* PlaneModel.AlgebraicNumbers) (G : MvPolynomial (Fin 2) K) (H : ℝ),
    G.totalDegree ≤ δ → PlaneModel.HasLargeHeight (MvPolynomial.map i G) → (∀ m, AbcStatement.ht (G.coeff m) ≤ H) →
    ∃ N ≤ δ, ∃ (G' : (ArtinGaloisNs1316 K)[X]) (α β : K) (lam : ArtinGaloisNs1316 K), Data2 (28 * δ ^ 9) N G' α β lam ∧
      polynomialRingsDef_362 G' α β lam ≤ (δ + 2) ^ 210 * (H + finrankLogDef_14 K) ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, AbcStatement.ht (P j) ≤ (δ + 2) ^ 210 * (H + finrankLogDef_14 K) ∨
        ∃ s t : K, G'.eval₂ (MvPolynomial.eval ![1, t]) s = 0 ∧ AbcStatement.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1 + AbcStatement.ht t)
end Arithmetic2.AllDegreesForm

namespace Arithmetic2.AllDegreesForm
open Arithmetic2.D
def polynomialRingsDef_430 (cm matrix_linear_prop_of_prime_lem_26 cd cp : ℕ → ℕ → ℕ) (B : ℕ → ℕ) (a N : ℕ) : ℕ :=
  8 * polynomialRingsDef_192 a N * (cm a N + 1) * (matrix_linear_prop_of_prime_lem_26 a N + 1) * (cd a N + cp a N + 1) * (B (polynomialRingsDef_192 a N) + 1)
def sumDef_630 (B : ℕ → ℕ → ℕ) (δ : ℕ) : ℕ := 4 * (δ + 2) ^ 216 * (∑ N ∈ Finset.range (δ + 1), B (28 * δ ^ 9) N + 1)

def IsPolynomialRingsEqPred826 : Prop := ∀ ci cg, IsIrredEqPred4 ci → IsDerivTotDegLtPred cg → IsPolynomialRingsEqPred554 fun a N => ci a N + cg a N
def IsPolynomialRingsEqPred1032 : Prop := ∀ cm matrix_linear_prop_of_prime_lem_26 cd cp B, FinrankLogStruct6 → IsMvpolyPolyExistsPred242 cm → IsMvpolyPolyInfPlaceExistsPred4 matrix_linear_prop_of_prime_lem_26 → IsPolynomialRingsEqPred554 cd →
  IsMvpolyPolyPrimeExistsPred62 cp → IsWittMvpolyPolyLtPred18 → IsWittSubspaceEqPred1580 B → IsPolynomialRingsEqPred746 (polynomialRingsDef_430 cm matrix_linear_prop_of_prime_lem_26 cd cp B)
def IsPolynomialRingsEqPred104 : Prop := ∀ B, IsDiscrLogAbsLePred → IsPolynomialRingsEqPred746 B →
  IsPolynomialRingsEqPred228 fun a N _ => 9 * B a N * (B a N).factorial
def IsPolynomialRingsEqPred848 : Prop := IsMvpolyPolyCoeffExistsPred30 → PlaneModel.ArtinGaloisNs3092 → PlaneModel.ArtinGaloisStruct512 →
  PlaneModel.ArtinGaloisStruct124 → PlaneModel.CardNatDegStruct → PlaneModel.PolynomialRingsNs1190 → IsMvpolyPolyCoeffExistsPred26
def IsPolynomialRingsEqPred934 : Prop := ∀ B, FinrankLogStruct6 → IsMvpolyPolyCoeffExistsPred26 → IsPolynomialRingsEqPred746 B → IsMvpolyPolyCoeffEqZeroPred6 (sumDef_630 B)
end Arithmetic2.AllDegreesForm
