import Proofs.WittSubspace.WittSubspaceNs138RationalMvpolyPoly66

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module _root_.AbcStatement
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)
open Fintype (card)

structure WittSubspaceAtPrimeNs (Φ η ψ ζ : Type) where
  β : ψ → Φ × (η → ℤ)
  z : ψ → ζ → Option (Φ × (η → ℤ))

def prodDef_142 {Φ η S : Type} [Fintype η] [CommRing S] (v : Φ → S) (u : η → Sˣ)
    (μ : Φ × (η → ℤ)) : S :=
  v μ.1 * (∏ j, u j ^ μ.2 j : Sˣ)

namespace WittSubspaceAtPrimeNs
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : WittSubspaceAtPrimeNs Φ η ψ ζ)

def wittSubspaceDef_534 {S : Type} [CommRing S] (v : Φ → S) (u : η → Sˣ) (f : ψ) : S := prodDef_142 v u (𝒞.β f)

def wittSubspaceDef_20 {S : Type} [CommRing S] (v : Φ → S) (u : η → Sˣ) (f : ψ) (i : ζ) : S :=
  (𝒞.z f i).elim 0 (prodDef_142 v u)

def PolynomialRingsNs10 [Fintype ψ] [Fintype ζ] (g : ℕ) : Prop := card η + card ψ + card ζ ≤ g ∧
  ∀ f j, ((𝒞.β f).2 j).natAbs ≤ g ∧ ∀ i μ, 𝒞.z f i = some μ → (μ.2 j).natAbs ≤ g

def wittSubspaceDef_800 {S : Type} [CommRing S] (b D : ℕ) (v : Φ → S) (u : η → Sˣ) (f : ψ × Φ) : S :=
  𝒞.wittSubspaceDef_534 v u f.1 ^ b * v f.2 ^ D

def wittPrimeDef_16 {S : Type} [CommRing S] (inv : Φ → Φ) (v : Φ → S) (u : η → Sˣ) (f : ψ × Φ) :
    ζ ⊕ Option Φ → S :=
  Sum.elim (𝒞.wittSubspaceDef_20 v u f.1) fun o => o.elim 1 v * v (inv f.2)
end WittSubspaceAtPrimeNs

section AtPrime
variable {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ} (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ Unit) (𝒞 : WittSubspaceAtPrimeNs Φ
    η ψ ζ) (p : ℕ)
  [Fact p.Prime]
  (n : ℕ) (c : γ → WittVector p (AlgClosureLoc6 p))

def ArtinGaloisNs1010 {S : Type} [CommRing S] [Algebra (AlgClosureLoc6 p) S] (T : ArtinGaloisNs1088 p (Fin s) S) (Θ : WittVector p S)
    (v : ArtinGaloisNs1088 p Φ S) :
    Prop := WittSubspaceWeightsNs12.IsWittSubspacePropPred14 𝓜
        (fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c g)) T Θ v

def WittInjStruct (k : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra (AlgClosureLoc6 p) Ω] T Θ (v : ArtinGaloisNs1088 p Φ Ω),
  ArtinGaloisNs1010 𝓜 p c T Θ v → Function.Injective (ev (AlgClosureLoc6 p) (fun _ : Fin s => n) T) →
    ∃ Q ∈ IsSubmoduleAbsLePred p (fun _ : Φ => n) (AlgClosureLoc6 p) 1 k, ev (AlgClosureLoc6 p) _ v Q ≠ 0 ∧ ∀ f,
      ∃ R ∈ IsSubmoduleAbsLePred p (fun _ : ζ => n) (AlgClosureLoc6 p) 1 k,
          ∀ (Ω' : Type) [Field Ω'] [Algebra (AlgClosureLoc6 p) Ω'] [Algebra Ω Ω'] [IsScalarTower (AlgClosureLoc6 p) Ω Ω']
        (u : η → (WittVector p Ω')ˣ), algebraMap Ω Ω' (ev (AlgClosureLoc6 p) _ v Q) =
          mvpolyPolyDef_66 (𝒞.wittSubspaceDef_534 (ArtinGaloisNs1088.map (algebraMap Ω Ω') v) u f) R
              (𝒞.wittSubspaceDef_20 (ArtinGaloisNs1088.map (algebraMap Ω Ω') v) u f)

def AbelianHeightsNs520 (b D k : ℕ) (P : WittSubspaceNs940.WittMvpolyPolyStruct12 (AlgClosureLoc6 p) n Φ) : Prop :=
  ∀ f, ∃ R ∈ IsSubmoduleAbsLePred p (fun _ : ζ ⊕ Option Φ => n) (AlgClosureLoc6 p) 1 k,
      ∀ (S : Type) [CommRing S] [Algebra (AlgClosureLoc6 p) S] T Θ
    (v : ArtinGaloisNs1088 p Φ S) (u : η → (WittVector p S)ˣ), ArtinGaloisNs1010 𝓜 p c T Θ v →
      ev (AlgClosureLoc6 p) _ v P = mvpolyPolyDef_66 (𝒞.wittSubspaceDef_800 b D v u f) R (𝒞.wittPrimeDef_16 𝓜.inv v u f)

def InjStruct (P : WittSubspaceNs940.WittMvpolyPolyStruct12 (AlgClosureLoc6 p) n Φ) : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra (AlgClosureLoc6 p) Ω] T Θ (v : ArtinGaloisNs1088 p Φ Ω),
  ArtinGaloisNs1010 𝓜 p c T Θ v → Function.Injective (ev (AlgClosureLoc6 p) (fun _ : Fin s => n) T) →
      ev (AlgClosureLoc6 p) _ v P ≠ 0

def IsMvpolyPolyTotDegExistsPred4 (b D e : ℕ) : Prop :=
  ∃ (m : ℕ) (A : Fin m → WittSubspaceNs940.WittMvpolyPolyStruct12 (AlgClosureLoc6 p) n (Fin s)) (P : Fin m →
      WittSubspaceNs940.WittMvpolyPolyStruct12 (AlgClosureLoc6 p) n Φ)
    (h : MvPolynomial (Fin s) (AlgClosureLoc6 p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧
        (∀ i, A i ∈ IsSubmoduleAbsLePred p _ _ 1 e ∧ AbelianHeightsNs520 𝓜 𝒞 p n c b D e (P i)) ∧
    ∀ (S : Type) [CommRing S] [Algebra (AlgClosureLoc6 p) S] T Θ (v : ArtinGaloisNs1088 p Φ S), ArtinGaloisNs1010 𝓜 p c T Θ v →
      ev (AlgClosureLoc6 p) _ T (IsPolynomialRingsExistsPred102 p (fun _ : Fin s => n) _ h) = ∑ i,
          ev (AlgClosureLoc6 p) _ T (A i) * ev (AlgClosureLoc6 p) _ v (P i)
end AtPrime

def CoreArithmeticModelNs (g : ℕ) {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ Unit)
    (I : Ideal (MvPolynomial γ ℤ)) :
    Prop := IsMvpolyPolyPropPred122 𝓜 I ∧ IsMvpolyPolyPropPred108 𝓜 I ∧ WittSubspaceNs86.IsWittSubspacePropPred4 g 𝓜

variable (a : ℕ) (G : ℕ → ℕ)

def WittPrimeNatDegStruct : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 :
    WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ Unit) I
  (n g : ℕ), CoreArithmeticModelNs g 𝓜 I → 0 < n → n ≤ a → ∃ E ≤ G g,
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (AlgClosureLoc6 p)), IsMvpolyPolyPropPred66 I c →
      ∀ P ∈ IsSubmoduleAbsLePred p
          (fun _ : Φ => n) (AlgClosureLoc6 p) 1 g, ∃ A : Fin 𝓜.W.natDegree →
              WittSubspaceNs940.WittMvpolyPolyStruct12 (AlgClosureLoc6 p) n (Fin s),
          (∀ j, A j ∈ IsSubmoduleAbsLePred p _ _ 1 (G g)) ∧
              ∀ (S : Type) [CommRing S] [Algebra (AlgClosureLoc6 p) S] T Θ (v : ArtinGaloisNs1088 p Φ S),
        ArtinGaloisNs1010 𝓜 p c T Θ v →
        (mvpolyPolyDef_56 (fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c g)) T 𝓜.dl).coeff
          0 ^ (E * p ^ (n - 1)) * ev (AlgClosureLoc6 p) _ v P = ∑ j, ev (AlgClosureLoc6 p) _ T (A j) * Θ.coeff 0 ^ (j : ℕ)

def WittPrimeInjStruct : Prop := ∀ (γ Φ η : Type) [Fintype η] (s : ℕ) (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ
    Unit) I,
  IsMvpolyPolyPropPred122 𝓜 I → ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (AlgClosureLoc6 p))
    (P : WittSubspaceNs940.WittMvpolyPolyStruct12 (AlgClosureLoc6 p) n (Φ ⊕ η ⊕ η)), IsMvpolyPolyPropPred66 I c → 0 < n → (∀ (Ω :
        Type) [Field Ω]
      [Algebra (AlgClosureLoc6 p) Ω] T Θ (v : ArtinGaloisNs1088 p Φ Ω) (u : η → (WittVector p Ω)ˣ), ArtinGaloisNs1010 𝓜 p c T Θ v →
      Function.Injective (ev (AlgClosureLoc6 p) (fun _ : Fin s => n) T) → ev (AlgClosureLoc6 p) _
      (Sum.elim v (Sum.elim (fun j => u j) fun j => ((u j)⁻¹ : (WittVector p Ω)ˣ))) P = 0) →
    ∀ (S : Type) [CommRing S] [Algebra (AlgClosureLoc6 p) S] T Θ (v : ArtinGaloisNs1088 p Φ S) (u : η → (WittVector p S)ˣ),
      ArtinGaloisNs1010 𝓜 p c T Θ v → ev (AlgClosureLoc6 p) _
          (Sum.elim v (Sum.elim (fun j => u j) fun j => ((u j)⁻¹ : (WittVector p S)ˣ))) P = 0

def MatrixLinearNs1894 : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ
    s Φ Unit) I
  (n g : ℕ), CoreArithmeticModelNs g 𝓜 I → 0 < n → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (AlgClosureLoc6 p)),
    IsMvpolyPolyPropPred66 I c → ∃ (m : ℕ) (Ω : Fin m → Type) (_ : ∀ i, Field (Ω i))
        (_ : ∀ i, Algebra (AlgClosureLoc6 p) (Ω i)) (T : ∀ i, ArtinGaloisNs1088 p (Fin s) (Ω i))
      (Θ : ∀ i, WittVector p (Ω i)) (v : ∀ i, ArtinGaloisNs1088 p Φ (Ω i)) (Γ : Fin m → MvPolynomial Φ (AlgClosureLoc6 p)),
      (∀ i, ArtinGaloisNs1010 𝓜 p c (T i) (Θ i) (v i) ∧
        Function.Injective (ev (AlgClosureLoc6 p) (fun _ : Fin s => n) (T i)) ∧ (Γ i).totalDegree ≤ 2 * g ∧ ∀ j,
        aeval (fun f => (v j f).coeff 0) (Γ i) ≠ 0 ↔ i = j) ∧
      ∀ (Ω' : Type) [Field Ω'] [Algebra (AlgClosureLoc6 p) Ω'] T' witt_fld (v' : ArtinGaloisNs1088 p Φ Ω'),
        ArtinGaloisNs1010 𝓜 p c T' witt_fld v' → Function.Injective (ev (AlgClosureLoc6 p) (fun _ : Fin s => n) T') →
        ∃ (i : Fin m) (χ : Ω i →ₐ[AlgClosureLoc6 p] Ω'), ∀ f, ∀ j < n, χ ((v i f).coeff j) = (v' f).coeff j

def IsWittPrimeExistsPred12 : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] (s : ℕ)
    (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ Unit) I
  (𝒞 : WittSubspaceAtPrimeNs Φ η ψ ζ) (n g k b : ℕ), CoreArithmeticModelNs g 𝓜 I → 0 < n →
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (AlgClosureLoc6 p)), IsMvpolyPolyPropPred66 I c →
      WittInjStruct 𝓜 𝒞 p n c k → ∃ P ∈ IsSubmoduleAbsLePred p (fun _ : Φ => n) (AlgClosureLoc6 p) 1 (b * k + 2 * g : ℕ),
          InjStruct 𝓜 p n c P ∧ AbelianHeightsNs520 𝓜 𝒞 p n c b (2 * g) (b * k + 2 * g) P

def WittPrimeStruct4 : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ
    Unit) I
  (n g : ℕ), CoreArithmeticModelNs g 𝓜 I → 0 < n → n ≤ a → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (AlgClosureLoc6 p)),
    IsMvpolyPolyPropPred66 I c → ∀ P ∈ IsSubmoduleAbsLePred p (fun _ : Φ => n) (AlgClosureLoc6 p) 1 g, InjStruct 𝓜 p n c P →
      ∃ N ∈ IsSubmoduleAbsLePred p (fun _ : Fin s => n) (AlgClosureLoc6 p) 1 (G g),
        ∃ P' ∈ IsSubmoduleAbsLePred p (fun _ : Φ => n) (AlgClosureLoc6 p) 1 (G g), N ≠ 0 ∧
          ∀ (S : Type) [CommRing S] [Algebra (AlgClosureLoc6 p) S] T Θ (v : ArtinGaloisNs1088 p Φ S), ArtinGaloisNs1010 𝓜 p c T Θ v →
              ev (AlgClosureLoc6 p) _ T N = ev (AlgClosureLoc6 p) _ v P * ev (AlgClosureLoc6 p) _ v P'

def WittPrimeStruct : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096
    γ s Φ Unit) I
  (n t g : ℕ), CoreArithmeticModelNs g 𝓜 I → 0 < n → ∃ D' ≤ G (g + n + t),
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (AlgClosureLoc6 p)), IsMvpolyPolyPropPred66 I c → ∃ Δ :
      (CombinatoricsGraphNs4 fun _ : Fin s => n) → WittSubspaceNs940.WittMvpolyPolyStruct12 (AlgClosureLoc6 p) n Φ →
          WittSubspaceNs940.WittMvpolyPolyStruct12 (AlgClosureLoc6 p) n Φ, ∀ J, deg_ne_lem p 1 J ≤ t →
          (∀ (k : ℕ) P, P ∈ IsSubmoduleAbsLePred p _ _ 1 k → Δ J P ∈ IsSubmoduleAbsLePred p _ _ 1 (k + D' : ℕ)) ∧
      (∀ (η ψ ζ : Type) [Fintype η] [Fintype ζ] (𝒞 : WittSubspaceAtPrimeNs Φ η ψ ζ) (b E k : ℕ) P,
        AbelianHeightsNs520 𝓜 𝒞 p n c b E k P → AbelianHeightsNs520 𝓜 𝒞 p n c b (E + D') (k + D') (Δ J P)) ∧
      ∀ (N : WittSubspaceNs940.WittMvpolyPolyStruct12 (AlgClosureLoc6 p) n (Fin s)) P P',
          (∀ (S : Type) [CommRing S] [Algebra (AlgClosureLoc6 p) S] T Θ (v : ArtinGaloisNs1088 p Φ S), ArtinGaloisNs1010 𝓜 p c T Θ v →
              ev (AlgClosureLoc6 p) _ T N = ev (AlgClosureLoc6 p) _ v P * ev (AlgClosureLoc6 p) _ v P') →
        ∀ (S : Type) [CommRing S] [Algebra (AlgClosureLoc6 p) S] T Θ (v : ArtinGaloisNs1088 p Φ S), ArtinGaloisNs1010 𝓜 p c T Θ v →
          ev (AlgClosureLoc6 p) _ T (D p _ J N) =
            ∑ q ∈ Finset.HasAntidiagonal.antidiagonal J,
                ev (AlgClosureLoc6 p) _ v (Δ q.1 P) * ev (AlgClosureLoc6 p) _ v (Δ q.2 P')

def IsWittPrimeExistsPred8 : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η]
    [Fintype ζ] (s : ℕ)
  (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ Unit) I (𝒞 : WittSubspaceAtPrimeNs Φ η ψ ζ) (n g : ℕ), CoreArithmeticModelNs g 𝓜 I → 0 < n → n +
      s ≤ a → ∃ D ≤
    G g, ∀ b : ℕ, ∀ (p : ℕ) [Fact p.Prime], G (g + b) < p → ∀ c : γ → WittVector p (AlgClosureLoc6 p),
      IsMvpolyPolyPropPred66 I c → WittInjStruct 𝓜 𝒞 p n c g → IsMvpolyPolyTotDegExistsPred4 𝓜 𝒞 p n c b D (G (g + b))

def IsWittPrimeExistsPred : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] [Fintype ψ]
    [Fintype ζ] (s : ℕ)
  (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ Unit) (𝒞 : WittSubspaceAtPrimeNs Φ η ψ ζ) (b D g : ℕ),
      WittSubspaceNs86.IsWittSubspacePropPred4 g 𝓜 → 𝒞.PolynomialRingsNs10 g →
      b + D ≤ g →
  ∃ 𝒜 : WittSubspaceNs526 γ (Fin s ⊕ η) (ζ ⊕ Option Φ) (ψ × Φ), WittSubspaceNs86.IsMvpolyPolyIdealEqPred
      (G g) 𝒜 ∧
    (∀ I, IsMvpolyPolyPropPred122 𝓜 I → 𝒜.ConvexMeasureNs2102 I) ∧ (∀ (p : ℕ) [Fact p.Prime] (n e : ℕ)
      (c : γ → WittVector p (AlgClosureLoc6 p)), IsMvpolyPolyTotDegExistsPred4 𝓜 𝒞 p n c b D e → IsWittPrimePropPred2 𝒜 p n e e c) ∧
    ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : η → Fˣ),
      WittSubspaceWeightsNs12.IsWittSubspacePropPred14 𝓜 c t ϑ v → let x : Fin s ⊕ η → F := Sum.elim t fun j => u j
      mvpolyPolyDef_56 c x 𝒜.D ≠ 0 ∧ mvpolyPolyDef_1012 c x ϑ 𝒜.W = 0 ∧
        (∀ f i, mvpolyPolyDef_1012 c x ϑ (𝒜.z f i) / mvpolyPolyDef_56 c x 𝒜.D = 𝒞.wittPrimeDef_16 𝓜.inv v u f
            i) ∧
        ∀ f, mvpolyPolyDef_1012 c x ϑ (𝒜.β f) / mvpolyPolyDef_56 c x 𝒜.D = 𝒞.wittSubspaceDef_800 b D v u f

def IsInfPlaceFinPlaceFinrankLePred12 : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] [Fintype ψ]
    [Fintype ζ] (s : ℕ)
  (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ Unit) I (𝒞 : WittSubspaceAtPrimeNs Φ η ψ ζ) (n g Q : ℕ), CoreArithmeticModelNs g 𝓜 I → 𝒞.PolynomialRingsNs10 g
      →
      0 < s → 0 < n →
  (∀ (p : ℕ) [Fact p.Prime], g < p → ∀ c, IsMvpolyPolyPropPred66 I c → WittInjStruct 𝓜 𝒞 p n c g) →
  ∀ (F : Type) [Field F] [NumberField F], n + s + finrank ℚ F ≤ a →
      ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F)
    (v : Φ → F) (u : η → Fˣ) (f₀ : InfinitePlace F → ψ) (f₁ : FinitePlace F → ψ),
    (Q + 2) ^ G g * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, (Q + 2) ^ G g * ht (c j) ≤ J) →
        IsMvpolyPolyPropPred66 I c →
    WittSubspaceWeightsNs12.IsWittSubspacePropPred14 𝓜 c t ϑ v → (∀ f, ht (v f) ≤ g * J) → (∀ j, ht (u j : F) ≤ g *
        J) →
    (∀ (w : InfinitePlace F) i, w (𝒞.wittSubspaceDef_20 v u (f₀ w) i) ≤ 1) →
    (∀ (w : FinitePlace F) i, w (𝒞.wittSubspaceDef_20 v u (f₁ w) i) ≤ 1) →
    J ≤ g * ExplicitBounds.infPlaceFinPlaceDef_2 (𝒞.wittSubspaceDef_534 v u) f₀ f₁ → IsMvpolyPolyInfPlaceExistsPred10 (G g) (J / (Q + 1)) t

def WittSubspaceReductionNs : Prop := ∀ a G G', CoreArithmeticNs24 a G G' → IsWittTeichmullerDerivExistsPred4 a G → WittPrimeNatDegStruct a G'
def IsWittSubspaceEqPred674 : Prop := MatrixLinearNs1894 → WittPrimeInjStruct → IsWittPrimeExistsPred12
def WittSubspaceDegreesNs8 : Prop := ∀ a G G', CoreArithmeticNs24 a G G' → WittPrimeNatDegStruct a G → WittPrimeStruct4 a G'
def IsWittSubspaceEqPred246 : Prop := WittSubspaceWeightsNs12.IsWittPrimeCoeffExistsPred6 → ∀ a G G', CoreArithmeticNs24 a G G' →
    WittSubspaceNs86.WittMvpolyPolyStruct8 G →
    WittPrimeStruct G'
def IsWittSubspaceEqPred706 : Prop := IsWittPrimeExistsPred12 → ∀ a G G', CoreArithmeticNs24 a G G' → WittPrimeNatDegStruct a G →
  WittPrimeStruct4 a G → WittPrimeStruct G → IsMvpolyPolyPrimeExistsPred68 a G → IsWittPrimeExistsPred8 a G'
def IsWittSubspaceEqPred558 : Prop := ∀ a G G', CoreArithmeticNs24 a G G' → IsWittPrimeExistsPred8 a G →
  IsWittPrimeExistsPred G → (IsMvpolyPolyIdealLePred20 a G fun _ => True) → IsInfPlaceFinPlaceFinrankLePred12 a G'

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
