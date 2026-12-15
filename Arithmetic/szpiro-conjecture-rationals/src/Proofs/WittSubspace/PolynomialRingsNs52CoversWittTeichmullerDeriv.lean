module
public import Proofs.WittSubspace.PolynomialRingsNs52PolynomialRingsNs1084
public import Proofs.WittSubspace.CombinatoricsGraphNs30WittSubmoduleWitt
public import Proofs.WittSubspace.CoreArithmeticNs174MvpolyPolyPred184

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 NumberField Module AbcStatement Arithmetic2.V.CombinatoricsGraphNs30 Arithmetic2.V.CoreArithmeticNs174 Arithmetic2.V.WittSubspaceNs48
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80 PolynomialRingsNs1582)
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 PolynomialRingsNs54)
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4 (WittSubspaceNs1086)
open Fintype (card)
variable (G : ℕ → ℕ)

section Covers
open Polynomial

def IsWittTeichmullerDerivExistsPred : Prop := ∀ N c n : ℕ, ∃ c' ≤ G (N + c + n), ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
  (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S)
  (u : S), g.natDegree ≤ N → (∀ k, ArtinGaloisNs544 p K n x c (g.coeff k)) → g.eval θ = 0 →
    u * ((derivative g).eval θ).coeff 0 = 1 → ArtinGaloisNs544 p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
    ArtinGaloisNs544 p K n x c (WittVector.teichmuller p u) → ArtinGaloisNs544 p K n x c' θ

def IsWittPrimeCoeffExistsPred4 : Prop := ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + n + k) ∧ 0 < E ∧
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p] (η ζ Ω : Type) [Field Ω] [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
  (Z : Fin N → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η) (R : CoreArithmeticNs16 K fun _ : ζ => n) (y : Ω),
    (∀ i, (mvpolyPolyIdealDef ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
    (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) → R ∈ IsSubmoduleAbsLePred p _ K 1 k → (∀ i, y = ev K _ (Z i) R) →
    (∑ i, mvpolyPolyIdealDef ε i ^ E).coeff 0 ^ p ^ (n - 1) * y ∈ wittSubmoduleWittDef_2 p K n x k'

def IsMvpolyPolyExistsPred22 : Prop := ∀ N E : ℕ, ∃ τ : MvPolynomial (Fin N) ℤ, Bounded2 (G (N + E)) τ ∧ WittMvpolyPolyStruct34 E τ

def IsMvpolyPolyNatDegExistsPred16 : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : CombinatoricsGraphNs30 γ (σ ⊕ ν) ζ φ) (M g : ℕ)
  (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ), M + card ζ + card φ ≤ g → PolynomialRingsNs1084 g 𝒜 → Bounded2 g τ →
    ∃ ℬ, PolynomialRingsNs1084 (G g) ℬ ∧ CoreArithmeticValuesNs 𝒜 M τ ℬ

def IsWittMvpolyPolyExistsPred54 : Prop := ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + n + k) ∧ 0 < E ∧ k ≤ k' ∧
  ∀ (γ σ ν ζ φ : Type) (𝒜 : CombinatoricsGraphNs30 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) τ ℬ, 𝒜.W.natDegree = N →
    (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) → 𝒜.ArtinGaloisNs90 I → WittMvpolyPolyStruct34 E τ → CoreArithmeticValuesNs 𝒜 M τ ℬ →
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) f Q₀, MatrixLinearNs402 I c → SchemesCurvesNs62 𝒜 p n k c f Q₀ →
      ∃ R' ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 k', ℬ.PolynomialRingsNs232 p n c f Q₀ R'

def IsMvpolyPolyIdealLtPred4 : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : CombinatoricsGraphNs30 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ))
  (M E : ℕ) τ ℬ (d e : ℕ) (δ C r ρ : ℝ), 0 < E → 𝒜.ArtinGaloisNs90 I → WittMvpolyPolyStruct34 E τ → CoreArithmeticValuesNs 𝒜 M τ ℬ →
    IsMvpolyPolyPropPred164 ℬ I d e δ C r ρ → IsMvpolyPolyPropPred164 𝒜 I d e δ C r ρ
end Covers

open MvPolynomial

def WittMvpolyPolyStruct8 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ArtinGaloisNs80 γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), PolyDerivProdStruct 𝓜 I → IsPolyDerivMvpolyExistsPred 𝓜 I → PolynomialRingsNs1628 g 𝓜 → ∃ N ≤ G g,
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n t : ℕ)
    (c : γ → WittVector p K), 0 < n → MatrixLinearNs402 I c → ∃ ρ : ArtinGaloisNs1088 p Φ (CoreArithmeticNs16 (MatrixLinearNs166 K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧ ∀ J, ((ρ f).coeff j).coeff J ∈ IsSubmoduleAbsLePred p _ K 1 (N * deg_ne_lem p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : ArtinGaloisNs1088 p (Fin s) A) (Θ : WittVector p A) (v : ArtinGaloisNs1088 p Φ A),
        IsWittSubspacePropPred52 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : CombinatoricsGraphNs4 fun _ : Fin s => n, t ≤ deg_ne_lem p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (witt_fld : WittVector p A) (v' : ArtinGaloisNs1088 p Φ A),
          IsWittSubspacePropPred52 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) witt_fld v' ∧ ∀ f, PolynomialRingsNs1582 n (v' f) (v f *
            (1 + WittVector.map (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f)))

def WittMvpolyPolyStruct36 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ArtinGaloisNs80 γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), PolyDerivProdStruct 𝓜 I → IsPolyDerivMvpolyExistsPred 𝓜 I → PolynomialRingsNs1628 g 𝓜 →
  ∀ n t : ℕ, 0 < n → ∃ D' ≤ G (g + n + t), ∀ (p : ℕ) [Fact p.Prime]
    (c : γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)), MatrixLinearNs402 I c → ∀ (κ : WittSubspaceNs76 Φ B s) (l E k : ℕ) Q R,
    R ∈ IsSubmoduleAbsLePred p _ _ 1 k → κ.PolynomialRingsNs232 𝓜 l E p n c Q R → ∀ J, deg_ne_lem p 1 J ≤ t →
      ∃ R', R' ∈ IsSubmoduleAbsLePred p _ _ 1 (k + D' : ℕ) ∧ κ.PolynomialRingsNs232 𝓜 l (E + D') p n c (D p _ J Q) R'

def IsMvpolyPolyPrimeExistsPred48 : Prop := ∀ s n k : ℕ, 0 < n → ∃ e ≤ G (s + n + k), ∀ (p : ℕ) [Fact p.Prime], e < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : MatrixLinearNs166 K n (Fin s)), Q ≠ 0 → Q ∈ IsSubmoduleAbsLePred p _ K 1 k →
    ∃ (m : ℕ) (J : Fin m → CombinatoricsGraphNs4 fun _ : Fin s => n) (A : Fin m → MatrixLinearNs166 K n (Fin s)) (h : MvPolynomial (Fin s) K),
      h ≠ 0 ∧ h.totalDegree ≤ e ∧ IsPolynomialRingsExistsPred102 p _ K h = ∑ i, A i * D p K (J i) Q ∧
      ∀ i, deg_ne_lem p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ IsSubmoduleAbsLePred p _ K 1 e

def WittMvpolyPolyStruct22 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ArtinGaloisNs80 γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), PolyDerivProdStruct 𝓜 I → IsPolyDerivMvpolyExistsPred 𝓜 I → PolynomialRingsNs1628 g 𝓜 →
  ∀ n : ℕ, 0 < n → ∃ D' ≤ G (g + n), ∀ k a : ℕ, ∃ e ≤ G (g + n + k + a), ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ c : γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p), MatrixLinearNs402 I c → ∀ Q₀ : MatrixLinearNs166 (MatrixLinearNs370.AlgClosureLoc6 p) n (Fin s), Q₀ ≠ 0 →
    Q₀ ∈ IsSubmoduleAbsLePred p _ _ 1 k → ∃ (m : ℕ) (Q A : Fin m → MatrixLinearNs166 (MatrixLinearNs370.AlgClosureLoc6 p) n (Fin s))
      (h : MvPolynomial (Fin s) (MatrixLinearNs370.AlgClosureLoc6 p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ IsPolynomialRingsExistsPred102 p _ _ h = ∑ i, A i * Q i ∧
      ∀ i, A i ∈ IsSubmoduleAbsLePred p _ _ 1 e ∧ ∀ (κ : WittSubspaceNs76 Φ B s) (l E : ℕ) R₀, R₀ ∈ IsSubmoduleAbsLePred p _ _ 1 k → κ.PolynomialRingsNs232 𝓜 l E p n c Q₀ R₀ →
        ∃ R, R ∈ IsSubmoduleAbsLePred p _ _ 1 e ∧ WittSubspaceNs76.PolynomialRingsNs232 𝓜 { κ with N := a * κ.N } (a * l) (a * E + D') p n c (Q i) R

def MvpolyPolyIdealStruct94 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ArtinGaloisNs80 γ s Φ B)
  (g₀ : ℕ), PolynomialRingsNs1628 g₀ 𝓜 → ∃ g ρ : ℕ, g + ρ ≤ G g₀ ∧ ∀ I : Ideal (MvPolynomial γ ℤ), PolyDerivProdStruct 𝓜 I →
    ∀ (Λ : Type) [CommRing Λ] (c : γ → Λ), MatrixLinearNs402 I c →
    ∃ (𝒜 : Type) (_ : CommRing 𝒜) (_ : Algebra Λ 𝒜) (M : WittSubspaceNs1086 Λ 𝒜 s g ρ Φ B), IsWittSubspacePropPred32 𝓜 c M

def IsWittSubspaceLePred56 (g : ℕ) {Φ B : Type} {s : ℕ} (κ : WittSubspaceNs76 Φ B s) : Prop := (∀ i, (κ.e i).natAbs ≤ g) ∧ κ.ε + κ.N ≤ g

def WittPrimeStruct6 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ArtinGaloisNs80 γ s Φ B)
  (φ : Type) [Fintype φ] (κ : φ → WittSubspaceNs76 Φ B s) (l D g : ℕ), PolynomialRingsNs1628 g 𝓜 → l + D + card φ ≤ g →
  (∀ f, IsWittSubspaceLePred56 g (κ f)) → ∃ 𝒜 : CombinatoricsGraphNs30 γ (Fin s ⊕ Bool) (TowerConstants Φ s) φ, PolynomialRingsNs1084 (G g) 𝒜 ∧
    (∀ I, PolyDerivProdStruct 𝓜 I → 𝒜.ArtinGaloisNs90 I) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) (f : φ) Q R,
      (κ f).PolynomialRingsNs232 𝓜 l D p n c Q R → 𝒜.PolynomialRingsNs232 p n c f Q R) ∧
    ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ),
      abelianHeightsDef_36 c t 𝓜.dl ≠ 0 → mvpolyPolyDef_1352 c t ϑ 𝓜.W = 0 → (∀ f, abelianHeightsDef_36 c t 𝓜.dl * v f = mvpolyPolyDef_1352 c t ϑ (𝓜.el f)) →
      let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
      abelianHeightsDef_36 c x 𝒜.D ≠ 0 ∧ mvpolyPolyDef_1352 c x ϑ 𝒜.W = 0 ∧
        (∀ f i, mvpolyPolyDef_1352 c x ϑ (𝒜.z f i) / abelianHeightsDef_36 c x 𝒜.D = (κ f).tower 𝓜 v u i) ∧
        ∀ f, mvpolyPolyDef_1352 c x ϑ (𝒜.β f) / abelianHeightsDef_36 c x 𝒜.D = (κ f).wittSubspaceDef_534 𝓜 l D v u

def NcardAbsStruct2 : Prop := ∀ (Φ B : Type) [Fintype Φ] [Fintype B] (s g : ℕ), s + card Φ + card B ≤ g →
  {κ : WittSubspaceNs76 Φ B s | IsWittSubspaceLePred56 g κ}.Finite ∧ {κ : WittSubspaceNs76 Φ B s | IsWittSubspaceLePred56 g κ}.ncard ≤ G g

def MvpolyPolyIdealStruct196 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ArtinGaloisNs80 γ s Φ B) (g : ℕ),
  0 < s → PolynomialRingsNs1628 g 𝓜 → ∃ D c : ℕ, D + c ≤ G g ∧ ∀ l : ℕ, ∃ n W k : ℕ, n + W + k ≤ G (g + l) ∧ 0 < n ∧
    ∀ (A : ℕ) (I : Ideal (MvPolynomial γ ℤ)), PolyDerivProdStruct 𝓜 I →
      IsMvpolyPolyPropPred184 𝓜 I {κ | κ.MatrixLinearNs106 l c W A} l D n k (max k A)

def IsMvpolyPolyIdealExistsPred142 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ArtinGaloisNs80 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (n k g : ℕ) (C : ℝ), PolyDerivProdStruct 𝓜 I → IsPolyDerivMvpolyExistsPred 𝓜 I → PolynomialRingsNs1628 g 𝓜 → 0 < n → n + k ≤ g → C ≤ g →
    ∃ e ≤ G g, ∀ (𝒞 : Set (WittSubspaceNs76 Φ B s)) (l D p₀ d g' : ℕ) (C' r : ℝ), g + l + D + p₀ + d ≤ g' → C' ≤ g' →
    1 ≤ g' * r → (∀ κ ∈ 𝒞, IsWittSubspaceLePred56 g' κ) → IsMvpolyPolyPropPred184 𝓜 I 𝒞 l D n k p₀ → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
          (a : InfinitePlace F → WittSubspaceNs76 Φ B s) (b : FinitePlace F → WittSubspaceNs76 Φ B s),
          1 + Real.log |(discr F : ℝ)| ≤ ρ * J → MatrixLinearNs402 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
          (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → abelianHeightsDef_36 c t 𝓜.dl ≠ 0 → mvpolyPolyDef_1352 c t ϑ 𝓜.W = 0 →
          (∀ f, abelianHeightsDef_36 c t 𝓜.dl * v f = mvpolyPolyDef_1352 c t ϑ (𝓜.el f)) →
          (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).tower 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).tower 𝓜 v u i) ≤ 1) →
          d * J ≤ infPlaceFinPlaceDef_2 (fun κ : WittSubspaceNs76 Φ B s => κ.wittSubspaceDef_534 𝓜 l D v u) a b → IsMvpolyPolyExistsPred246 e (r * J) t

def WittSubspaceNs502 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → IsWittTeichmullerDerivExistsPred G'
def IsWittSubspaceEqPred968 : Prop := ∀ G G', Lift G G' → IsWittTeichmullerDerivExistsPred G → IsWittPrimeCoeffExistsPred4 G'
def MatrixLinearNs156 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → IsMvpolyPolyExistsPred22 G'
def CombinatoricsGraphNs44 : Prop := ∀ G G', Lift G G' → IsMvpolyPolyNatDegExistsPred16 G'
def IsWittSubspaceEqPred212 : Prop := ArtinGaloisNs2880 → ∀ G G', Lift G G' → IsWittPrimeCoeffExistsPred4 G → IsWittMvpolyPolyExistsPred54 G'
def PolynomialRingsNs1570 : Prop := IsMvpolyPolyIdealLtPred4 → ∀ G G', Lift G G' → IsMvpolyPolyExistsPred22 G → IsMvpolyPolyNatDegExistsPred16 G →
  IsWittMvpolyPolyExistsPred54 G → IsMvpolyPolyIdealExistsPred100 G (· = 1) → IsMvpolyPolyIdealExistsPred100 G' fun _ => True
def WittSubspaceNs1128 : Prop := ComplexAnalyticNs4 → WittSubspaceNs704 → ∀ G G', Lift G G' → WittMvpolyPolyStruct8 G'
def WittSubspaceNs924 : Prop := IsWittPrimeCoeffExistsPred2 → ∀ G G', Lift G G' → WittMvpolyPolyStruct8 G → WittMvpolyPolyStruct36 G'
def WittSubspaceNs642 : Prop := IsWittPrimeCoeffExistsPred2 → ∀ G G', CoreArithmeticNs78 1 G G' → IsMvpolyPolyPrimeExistsPred48 G'
def PolynomialRingsNs1284 : Prop := ∀ G G', Lift G G' → WittMvpolyPolyStruct36 G → IsMvpolyPolyPrimeExistsPred48 G → WittMvpolyPolyStruct22 G'
def PolynomialRingsFrameNs : Prop := ∀ G G', Lift G G' → MvpolyPolyIdealStruct94 G'
def WittSubspaceNs434 : Prop := ∀ G G', Lift G G' → WittPrimeStruct6 G'
def CombinatoricsGraphNs346 : Prop := ∀ G G', Lift G G' → NcardAbsStruct2 G'
def IsPrimeEqPred104 : Prop := WittMvpolyPolyStruct30 → (∀ (p : ℕ) [Fact p.Prime], WittSubspaceWeightNs10.WittSubspaceWeightsNs4.IsWittCardExistsPred p (MatrixLinearNs370.AlgClosureLoc6 p)) →
  ∀ G G', Lift G G' → MvpolyPolyIdealStruct94 G → MvpolyPolyIdealStruct196 G'
def WittSubspaceNs438 : Prop := ∀ G G', Lift G G' → WittMvpolyPolyStruct22 G → WittPrimeStruct6 G → NcardAbsStruct2 G →
  (IsMvpolyPolyIdealExistsPred100 G fun _ => True) → IsMvpolyPolyIdealExistsPred142 G'
def IsWittSubspaceEqPred1428 : Prop := CoreArithmeticNs3694 → ∀ G G', Lift G G' → MvpolyPolyIdealStruct196 G → IsMvpolyPolyIdealExistsPred142 G →
  IsMvpolyPolyIdealExistsPred148 G'

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
