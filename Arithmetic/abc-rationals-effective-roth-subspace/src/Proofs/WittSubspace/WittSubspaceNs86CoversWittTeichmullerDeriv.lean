import Proofs.WittSubspace.WittSubspaceNs86MvpolyPolyIdeal
import Proofs.WittSubspace.WittSubspaceNs626WittSubmoduleWitt
import Proofs.WittSubspace.WittSubspaceWeightsNs12WittSubspacePred14

noncomputable section
namespace ExplicitBounds.WittSubspaceNs86

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 NumberField Module _root_.AbcStatement
open Fintype (card)
open WittSubspaceNs626 WittSubspaceNs940 WittSubspaceNs612 WittSubspaceWeightsNs12
variable (G : ℕ → ℕ)

section Covers
open Polynomial

def IsWittTeichmullerDerivExistsPred : Prop :=
  ∀ N c n : ℕ, ∃ c' ≤ G (N + c + n),
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
      (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S)
      (g : (WittVector p S)[X]) (θ : WittVector p S) (u : S),
      g.natDegree ≤ N → (∀ k, WittSubspaceCharPNs p K n x c (g.coeff k)) → g.eval θ = 0 →
      u * ((derivative g).eval θ).coeff 0 = 1 →
      WittSubspaceCharPNs p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
      WittSubspaceCharPNs p K n x c (WittVector.teichmuller p u) → WittSubspaceCharPNs p K n x c' θ

def IsWittPrimeCoeffExistsPred4 : Prop :=
  ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + n + k) ∧ 0 < E ∧
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type) [Field Ω]
      [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
      (Z : Fin N → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η) (R : CoreArithmeticNs16 K fun _ : ζ => n)
      (y : Ω),
      (∀ i, (derivProdDef ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) → R ∈ IsSubmoduleAbsLePred p _ K 1 k →
      (∀ i, y = ev K _ (Z i) R) →
      (∑ i, derivProdDef ε i ^ E).coeff 0 ^ p ^ (n - 1) * y ∈ wittSubmoduleWittDef_2 p K n x k'

def IsMvpolyPolyExistsPred22 : Prop :=
  ∀ N E : ℕ, ∃ τ : MvPolynomial (Fin N) ℤ, Arithmetic2.V.EffectiveForm.Bounded2 (G (N + E)) τ ∧ WittMvpolyPolyStruct34 E τ

def IsMvpolyPolyNatDegExistsPred16 : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : WittSubspaceNs526 γ (σ ⊕ ν) ζ φ) (M g : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ), M + card ζ + card φ ≤ g →
    IsMvpolyPolyIdealEqPred g 𝒜 → Arithmetic2.V.EffectiveForm.Bounded2 g τ →
    ∃ ℬ, IsMvpolyPolyIdealEqPred (G g) ℬ ∧ MvpolyPolyStruct248 𝒜 M τ ℬ

def IsWittMvpolyPolyExistsPred54 : Prop :=
  ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + n + k) ∧ 0 < E ∧ k ≤ k' ∧
    ∀ (γ σ ν ζ φ : Type) (𝒜 : WittSubspaceNs526 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) τ ℬ,
      𝒜.W.natDegree = N → (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) →
      𝒜.ConvexMeasureNs2102 I → WittMvpolyPolyStruct34 E τ → MvpolyPolyStruct248 𝒜 M τ ℬ →
      ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) f Q₀,
        IsMvpolyPolyPropPred66 I c →
        SchemesCurvesNs62 𝒜 p n k c f Q₀ →
          ∃ R' ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 k', ℬ.IsMvpolyPolySumExistsPred8 p n c f Q₀ R'

def IsMvpolyPolyIdealLtPred4 : Prop :=
  ∀ (γ σ ν ζ φ : Type) (𝒜 : WittSubspaceNs526 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ))
    (M E : ℕ) τ ℬ (d e : ℕ) (δ C r ρ : ℝ), 0 < E → 𝒜.ConvexMeasureNs2102 I → WittMvpolyPolyStruct34 E τ →
        MvpolyPolyStruct248 𝒜 M τ ℬ →
    IsMvpolyPolyPropPred164 ℬ I d e δ C r ρ → IsMvpolyPolyPropPred164 𝒜 I d e δ C r ρ

end Covers

open MvPolynomial

def WittMvpolyPolyStruct8 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ArtinGaloisNs3096 γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), IsMvpolyPolyPropPred122 𝓜 I → IsMvpolyPolyPropPred108 𝓜 I →
    IsWittSubspacePropPred4 g 𝓜 → ∃ N ≤ G g,
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n t : ℕ) (c : γ → WittVector p K),
      0 < n → IsMvpolyPolyPropPred66 I c →
      ∃ ρ : ArtinGaloisNs1088 p Φ (CoreArithmeticNs16 (WittMvpolyPolyStruct12 K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧
        ∀ J, ((ρ f).coeff j).coeff J ∈ IsSubmoduleAbsLePred p _ K 1 (N * deg_ne_lem p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : ArtinGaloisNs1088 p (Fin s) A) (Θ : WittVector p A)
        (v : ArtinGaloisNs1088 p Φ A),
        IsWittSubspacePropPred14 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : CombinatoricsGraphNs4 fun _ : Fin s => n, t ≤ deg_ne_lem p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (witt_fld : WittVector p A) (v' : ArtinGaloisNs1088 p Φ A),
          IsWittSubspacePropPred14 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) witt_fld v' ∧
          ∀ f, IsCoeffWittLtPred n (v' f) (v f * (1 + WittVector.map
            (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f)))

def WittMvpolyPolyStruct36 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ArtinGaloisNs3096 γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), IsMvpolyPolyPropPred122 𝓜 I → IsMvpolyPolyPropPred108 𝓜 I →
    IsWittSubspacePropPred4 g 𝓜 → ∀ n t : ℕ, 0 < n → ∃ D' ≤ G (g + n + t),
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)), IsMvpolyPolyPropPred66 I c →
      ∀ (κ : WittSubspaceNs338 Φ B s) (l E k : ℕ) Q R, R ∈ IsSubmoduleAbsLePred p _ _ 1 k → κ.PolynomialRingsNs232 𝓜 l E p n c Q R →
      ∀ J, deg_ne_lem p 1 J ≤ t →
        ∃ R', R' ∈ IsSubmoduleAbsLePred p _ _ 1 (k + D' : ℕ) ∧ κ.PolynomialRingsNs232 𝓜 l (E + D') p n c (D p _ J Q) R'

def IsMvpolyPolyPrimeExistsPred48 : Prop :=
  ∀ s n k : ℕ, 0 < n → ∃ e ≤ G (s + n + k), ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : WittMvpolyPolyStruct12 K n (Fin s)), Q ≠ 0 →
    Q ∈ IsSubmoduleAbsLePred p _ K 1 k →
    ∃ (m : ℕ) (J : Fin m → CombinatoricsGraphNs4 fun _ : Fin s => n) (A : Fin m → WittMvpolyPolyStruct12 K n (Fin s))
      (h : MvPolynomial (Fin s) K),
      h ≠ 0 ∧ h.totalDegree ≤ e ∧ IsPolynomialRingsExistsPred102 p _ K h = ∑ i, A i * D p K (J i) Q ∧
      ∀ i, deg_ne_lem p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ IsSubmoduleAbsLePred p _ K 1 e

def WittMvpolyPolyStruct22 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ArtinGaloisNs3096 γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), IsMvpolyPolyPropPred122 𝓜 I → IsMvpolyPolyPropPred108 𝓜 I →
    IsWittSubspacePropPred4 g 𝓜 → ∀ n : ℕ, 0 < n →
    ∃ D' ≤ G (g + n), ∀ k a : ℕ, ∃ e ≤ G (g + n + k + a), ∀ (p : ℕ) [Fact p.Prime], e < p →
      ∀ c : γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p), IsMvpolyPolyPropPred66 I c →
      ∀ Q₀ : WittMvpolyPolyStruct12 (MatrixLinearNs370.AlgClosureLoc6 p) n (Fin s), Q₀ ≠ 0 → Q₀ ∈ IsSubmoduleAbsLePred p _ _ 1 k →
      ∃ (m : ℕ) (Q A : Fin m → WittMvpolyPolyStruct12 (MatrixLinearNs370.AlgClosureLoc6 p) n (Fin s))
        (h : MvPolynomial (Fin s) (MatrixLinearNs370.AlgClosureLoc6 p)),
        h ≠ 0 ∧ h.totalDegree ≤ e ∧ IsPolynomialRingsExistsPred102 p _ _ h = ∑ i, A i * Q i ∧
        ∀ i, A i ∈ IsSubmoduleAbsLePred p _ _ 1 e ∧
          ∀ (κ : WittSubspaceNs338 Φ B s) (l E : ℕ) R₀, R₀ ∈ IsSubmoduleAbsLePred p _ _ 1 k → κ.PolynomialRingsNs232 𝓜 l E p n c Q₀ R₀ →
            ∃ R, R ∈ IsSubmoduleAbsLePred p _ _ 1 e ∧
              WittSubspaceNs338.PolynomialRingsNs232 𝓜 { κ with N := a * κ.N } (a * l) (a * E + D') p n c (Q i) R

def MvpolyPolyIdealStruct94 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ArtinGaloisNs3096 γ s Φ B)
      (g₀ : ℕ),
    IsWittSubspacePropPred4 g₀ 𝓜 → ∃ g ρ : ℕ, g + ρ ≤ G g₀ ∧
    ∀ I : Ideal (MvPolynomial γ ℤ), IsMvpolyPolyPropPred122 𝓜 I →
    ∀ (Λ : Type) [CommRing Λ] (c : γ → Λ), IsMvpolyPolyPropPred66 I c →
    ∃ (𝒜 : Type) (_ : CommRing 𝒜) (_ : Algebra Λ 𝒜) (M : CoreArithmeticNs1198 Λ 𝒜 s g ρ Φ B),
      IsWittSubspacePropPred32 𝓜 c M

def IsWittSubspaceLePred30 (g : ℕ) {Φ B : Type} {s : ℕ} (κ : WittSubspaceNs338 Φ B s) : Prop :=
  (∀ i, (κ.e i).natAbs ≤ g) ∧ κ.ε + κ.N ≤ g

def WittPrimeStruct6 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ArtinGaloisNs3096 γ s Φ B)
    (φ : Type) [Fintype φ] (κ : φ → WittSubspaceNs338 Φ B s) (l D g : ℕ), IsWittSubspacePropPred4 g 𝓜 →
    l + D + card φ ≤ g → (∀ f, IsWittSubspaceLePred30 g (κ f)) →
    ∃ 𝒜 : WittSubspaceNs526 γ (Fin s ⊕ Bool) (TowerConstants Φ s) φ, IsMvpolyPolyIdealEqPred (G g) 𝒜 ∧
      (∀ I, IsMvpolyPolyPropPred122 𝓜 I → 𝒜.ConvexMeasureNs2102 I) ∧
      (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) (f : φ) Q R,
        (κ f).PolynomialRingsNs232 𝓜 l D p n c Q R → 𝒜.IsMvpolyPolySumExistsPred8 p n c f Q R) ∧
      ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ),
        mvpolyPolyDef_56 c t 𝓜.dl ≠ 0 → mvpolyPolyDef_1012 c t ϑ 𝓜.W = 0 →
        (∀ f, mvpolyPolyDef_56 c t 𝓜.dl * v f = mvpolyPolyDef_1012 c t ϑ (𝓜.el f)) →
        let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
        mvpolyPolyDef_56 c x 𝒜.D ≠ 0 ∧ mvpolyPolyDef_1012 c x ϑ 𝒜.W = 0 ∧
          (∀ f i, mvpolyPolyDef_1012 c x ϑ (𝒜.z f i) / mvpolyPolyDef_56 c x 𝒜.D =
              (κ f).tower 𝓜 v u i) ∧
          ∀ f, mvpolyPolyDef_1012 c x ϑ (𝒜.β f) / mvpolyPolyDef_56 c x 𝒜.D = (κ f).wittSubspaceDef_534 𝓜 l D v u

def NcardAbsStruct2 : Prop :=
  ∀ (Φ B : Type) [Fintype Φ] [Fintype B] (s g : ℕ), s + card Φ + card B ≤ g →
    {κ : WittSubspaceNs338 Φ B s | IsWittSubspaceLePred30 g κ}.Finite ∧
      {κ : WittSubspaceNs338 Φ B s | IsWittSubspaceLePred30 g κ}.ncard ≤ G g

def MvpolyPolyIdealStruct196 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ArtinGaloisNs3096 γ s Φ B) (g : ℕ),
    0 < s → IsWittSubspacePropPred4 g 𝓜 →
    ∃ D c : ℕ, D + c ≤ G g ∧ ∀ l : ℕ, ∃ n W k : ℕ, n + W + k ≤ G (g + l) ∧ 0 < n ∧
      ∀ (A : ℕ) (I : Ideal (MvPolynomial γ ℤ)), IsMvpolyPolyPropPred122 𝓜 I →
        IsMvpolyPolyPropPred184 𝓜 I {κ | κ.MatrixLinearNs106 l c W A} l D n k (max k A)

def IsMvpolyPolyIdealExistsPred142 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ArtinGaloisNs3096 γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (n k g : ℕ) (C : ℝ), IsMvpolyPolyPropPred122 𝓜 I →
    IsMvpolyPolyPropPred108 𝓜 I → IsWittSubspacePropPred4 g 𝓜 → 0 < n → n + k ≤ g → C ≤ g →
    ∃ e ≤ G g, ∀ (𝒞 : Set (WittSubspaceNs338 Φ B s)) (l D p₀ d g' : ℕ) (C' r : ℝ),
      g + l + D + p₀ + d ≤ g' → C' ≤ g' → 1 ≤ g' * r → (∀ κ ∈ 𝒞, IsWittSubspaceLePred30 g' κ) →
      IsMvpolyPolyPropPred184 𝓜 I 𝒞 l D n k p₀ → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
        (a : InfinitePlace F → WittSubspaceNs338 Φ B s) (b : FinitePlace F → WittSubspaceNs338 Φ B s),
        1 + Real.log |(discr F : ℝ)| ≤ ρ * J → IsMvpolyPolyPropPred66 I c → (∀ g, ht (c g) ≤ ρ * J) →
        ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) →
        mvpolyPolyDef_56 c t 𝓜.dl ≠ 0 → mvpolyPolyDef_1012 c t ϑ 𝓜.W = 0 →
        (∀ f, mvpolyPolyDef_56 c t 𝓜.dl * v f = mvpolyPolyDef_1012 c t ϑ (𝓜.el f)) →
        (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).tower 𝓜 v u i) ≤ 1) →
        (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).tower 𝓜 v u i) ≤ 1) →
        d * J ≤ ExplicitBounds.infPlaceFinPlaceDef_2
            (fun κ : WittSubspaceNs338 Φ B s => κ.wittSubspaceDef_534 𝓜 l D v u) a b → ExplicitBounds.IsMvpolyPolyInfPlaceExistsPred10 e (r * J) t

def IsWittSubspaceEqPred272 : Prop := ∀ G G', Arithmetic2.V.EffectiveForm.CoreArithmeticNs78 1 G G' → IsWittTeichmullerDerivExistsPred G'

def IsWittSubspaceEqPred178 : Prop := ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' → IsWittTeichmullerDerivExistsPred G → IsWittPrimeCoeffExistsPred4 G'

def IsWittSubspaceEqPred948 : Prop := ∀ G G', Arithmetic2.V.EffectiveForm.CoreArithmeticNs78 1 G G' → IsMvpolyPolyExistsPred22 G'

def IsWittSubspaceEqPred1360 : Prop := ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' → IsMvpolyPolyNatDegExistsPred16 G'

def IsWittSubspaceEqPred1164 : Prop :=
  ArtinGaloisNs2880 → ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' → IsWittPrimeCoeffExistsPred4 G → IsWittMvpolyPolyExistsPred54 G'

def IsWittSubspaceEqPred1442 : Prop :=
  IsMvpolyPolyIdealLtPred4 → ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' → IsMvpolyPolyExistsPred22 G → IsMvpolyPolyNatDegExistsPred16 G →
    IsWittMvpolyPolyExistsPred54 G → Arithmetic2.V.EffectiveForm.PolynomialRingsNs52.IsMvpolyPolyIdealExistsPred100 G (· = 1) →
      Arithmetic2.V.EffectiveForm.PolynomialRingsNs52.IsMvpolyPolyIdealExistsPred100 G' fun _ => True

def IsWittSubspaceEqPred1420 : Prop :=
  IsWittMvpolyPolyExistsPred20 → IsWittPolyDerivExistsPred4 → ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' → WittMvpolyPolyStruct8 G'

def IsWittSubspaceEqPred796 : Prop :=
  IsWittPrimeCoeffExistsPred6 → ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' → WittMvpolyPolyStruct8 G → WittMvpolyPolyStruct36 G'

def IsWittSubspaceEqPred642 : Prop :=
  IsWittPrimeCoeffExistsPred6 → ∀ G G', Arithmetic2.V.EffectiveForm.CoreArithmeticNs78 1 G G' → IsMvpolyPolyPrimeExistsPred48 G'

def IsWittSubspaceEqPred1344 : Prop :=
  ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' → WittMvpolyPolyStruct36 G → IsMvpolyPolyPrimeExistsPred48 G → WittMvpolyPolyStruct22 G'

def IsWittSubspaceEqPred1306 : Prop := ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' → MvpolyPolyIdealStruct94 G'

def IsWittSubspaceEqPred62 : Prop := ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' → WittPrimeStruct6 G'

def IsWittSubspaceEqPred104 : Prop := ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' → NcardAbsStruct2 G'

def IsPrimeEqPred100 : Prop :=
  WittMvpolyPolyStruct30 → (∀ (p : ℕ) [Fact p.Prime], IsWittCardExistsPred p (MatrixLinearNs370.AlgClosureLoc6 p)) →
    ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' → MvpolyPolyIdealStruct94 G → MvpolyPolyIdealStruct196 G'

def IsWittSubspaceEqPred836 : Prop :=
  ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' → WittMvpolyPolyStruct22 G → WittPrimeStruct6 G → NcardAbsStruct2 G →
    (Arithmetic2.V.EffectiveForm.PolynomialRingsNs52.IsMvpolyPolyIdealExistsPred100 G fun _ => True) → IsMvpolyPolyIdealExistsPred142 G'

def IsWittSubspaceEqPred1590 : Prop :=
  CoreArithmeticNs3694 → ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' → MvpolyPolyIdealStruct196 G → IsMvpolyPolyIdealExistsPred142 G →
      Arithmetic2.V.EffectiveForm.IsMvpolyPolyIdealExistsPred148 G'

end ExplicitBounds.WittSubspaceNs86
