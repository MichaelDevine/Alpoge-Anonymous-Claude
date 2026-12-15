module
public import Proofs.WittSubspace.VAbelianHeights36
public import Proofs.WittSubspace.WittSubspaceWeightsNs4WittSubspaceNs1086

@[expose] public section

noncomputable section
namespace Arithmetic2.V.CoreArithmeticNs174
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 NumberField Module AbcStatement Height
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4 (WittSubspaceNs1086)

structure WittSubspaceNs76 (Φ B : Type) (s : ℕ) where
  frame : B
  top : Φ
  side : Bool
  e : Fin s → ℤ
  ε : ℕ
  N : ℕ

abbrev TowerConstants (Φ : Type) (s : ℕ) : Type := Option Φ ⊕ Option (Fin s) ⊕ Fin s

namespace WittSubspaceNs76
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ArtinGaloisNs80 γ s Φ B) (κ : WittSubspaceNs76 Φ B s)

def tower {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : TowerConstants Φ s → S :=
  Sum.elim (fun o => o.elim 1 v * v (𝓜.inv κ.top))
    (Sum.elim (fun o => o.elim (u κ.side : S) fun i => v (𝓜.fr κ.frame i) * (u κ.side ^ (-κ.e i) : Sˣ))
      fun i => v (𝓜.inv (𝓜.fr κ.frame i)) * (u κ.side ^ (κ.e i + κ.ε) : Sˣ))

def wittSubspaceDef_534 (l D : ℕ) {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : S :=
  v (𝓜.absDef_232 κ.frame) ^ l * v κ.top ^ D * ((u κ.side)⁻¹ ^ κ.N : Sˣ)

def MatrixLinearNs106 (l c W A : ℕ) : Prop := (∀ i, (κ.e i).natAbs ≤ A) ∧
  ((κ.e = 0 ∧ κ.ε = 0 ∧ κ.N = 0) ∨ (κ.e ≠ 0 ∧ κ.ε = 0 ∧ κ.N = min (l + c + ∑ i, (κ.e i).natAbs) W) ∨
    (κ.ε = 1 ∧ κ.N = W))

def PolynomialRingsNs232 (l D : ℕ) (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))
    (Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin s => n) (R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : TowerConstants Φ s => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (T : ArtinGaloisNs1088 p (Fin s) S) (Θ : WittVector p S) (v : ArtinGaloisNs1088 p Φ S)
    (u : Bool → (WittVector p S)ˣ), let c' := fun g => WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S) (c g)
    IsUnit (abelianHeightsDef_36 c' T 𝓜.dl) → mvpolyPolyDef_1352 c' T Θ 𝓜.W = 0 →
    (∀ f, abelianHeightsDef_36 c' T 𝓜.dl * v f = mvpolyPolyDef_1352 c' T Θ (𝓜.el f)) →
    ev (MatrixLinearNs370.AlgClosureLoc6 p) _ T Q =
      (κ.wittSubspaceDef_534 𝓜 l D v u).coeff 0 ^ p ^ (n - 1) * ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (κ.tower 𝓜 v u) R
end WittSubspaceNs76

def IsWittSubspacePropPred32 {γ Φ B Λ 𝒜 : Type} {s g ρ : ℕ} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] (𝓜 : ArtinGaloisNs80 γ s Φ B) (c : γ → Λ)
    (M : WittSubspaceNs1086 Λ 𝒜 s g ρ Φ B) : Prop :=
  M.fr = 𝓜.fr ∧ M.root = 𝓜.root ∧ (∀ β, M.val_exists_lem β = M.gen (𝓜.absDef_232 β)) ∧
    ∀ (S : Type) [CommRing S] (τ : Λ →+* S) (T : Fin s → S) (Θ : S) (v : Φ → S),
      IsUnit (abelianHeightsDef_36 (τ ∘ c) T 𝓜.dl) → mvpolyPolyDef_1352 (τ ∘ c) T Θ 𝓜.W = 0 →
      (∀ f, abelianHeightsDef_36 (τ ∘ c) T 𝓜.dl * v f = mvpolyPolyDef_1352 (τ ∘ c) T Θ (𝓜.el f)) →
      ∃ χ : 𝒜 →+* S, (∀ a, χ (algebraMap Λ 𝒜 a) = τ a) ∧ ∀ f, χ (M.gen f) = v f

def MvpolyPolyIdealStruct16 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ArtinGaloisNs80 γ s Φ B),
  ∃ g ρ : ℕ, ∀ I : Ideal (MvPolynomial γ ℤ), PolyDerivProdStruct 𝓜 I → ∀ (Λ : Type) [CommRing Λ] (c : γ → Λ), MatrixLinearNs402 I c →
    ∃ (𝒜 : Type) (_ : CommRing 𝒜) (_ : Algebra Λ 𝒜) (M : WittSubspaceNs1086 Λ 𝒜 s g ρ Φ B), IsWittSubspacePropPred32 𝓜 c M

def WittMvpolyPolyStruct30 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : ArtinGaloisNs80 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
  PolyDerivProdStruct 𝓜 I → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)), MatrixLinearNs402 I c →
  ∀ (𝒜 : Type) [CommRing 𝒜] [Algebra (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) 𝒜] (g ρ : ℕ)
    (M : WittSubspaceNs1086 (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) 𝒜 s g ρ Φ B), IsWittSubspacePropPred32 𝓜 c M →
  ∀ (l m D k : ℕ) (Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin s => m + 1) (κ : WittSubspaceNs76 Φ B s),
    M.IsWittPropPred p (MatrixLinearNs370.AlgClosureLoc6 p) (RingHom.id _) l m (D * p ^ m) (k * p ^ m) Q κ.frame κ.e κ.ε (κ.N * p ^ m) →
    ∃ R, R ∈ IsSubmoduleAbsLePred p _ _ 1 (D + k : ℕ) ∧ κ.PolynomialRingsNs232 𝓜 l D p (m + 1) c Q R

def WittSubspaceEvalNs10 : Prop := ∀ (γ Φ B : Type) (s : ℕ) (𝓜 : ArtinGaloisNs80 γ s Φ B) (φ : Type) [Fintype φ] (κ : φ → WittSubspaceNs76 Φ B s)
  (l D : ℕ), ∃ 𝒜 : CombinatoricsGraphNs30 γ (Fin s ⊕ Bool) (TowerConstants Φ s) φ,
    (∀ I, PolyDerivProdStruct 𝓜 I → 𝒜.ArtinGaloisNs90 I) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) (f : φ) Q R,
      (κ f).PolynomialRingsNs232 𝓜 l D p n c Q R → 𝒜.PolynomialRingsNs232 p n c f Q R) ∧
    ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ),
      abelianHeightsDef_36 c t 𝓜.dl ≠ 0 → mvpolyPolyDef_1352 c t ϑ 𝓜.W = 0 → (∀ f, abelianHeightsDef_36 c t 𝓜.dl * v f = mvpolyPolyDef_1352 c t ϑ (𝓜.el f)) →
      let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
      abelianHeightsDef_36 c x 𝒜.D ≠ 0 ∧ mvpolyPolyDef_1352 c x ϑ 𝒜.W = 0 ∧
        (∀ f i, mvpolyPolyDef_1352 c x ϑ (𝒜.z f i) / abelianHeightsDef_36 c x 𝒜.D = (κ f).tower 𝓜 v u i) ∧
        ∀ f, mvpolyPolyDef_1352 c x ϑ (𝒜.β f) / abelianHeightsDef_36 c x 𝒜.D = (κ f).wittSubspaceDef_534 𝓜 l D v u

def AbsStruct90 : Prop := ∀ (Φ B : Type) [Fintype Φ] [Fintype B] (s l c W A : ℕ),
  {κ : WittSubspaceNs76 Φ B s | κ.MatrixLinearNs106 l c W A}.Finite

def InfPlaceFinPlaceLogHeightStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (Φ : Type) [Fintype Φ] (v : Φ → F)
  (a : InfinitePlace F → Φ) (b : FinitePlace F → Φ),
  (Function.support fun w : FinitePlace F => Real.posLog (w (v (b w)))).Finite ∧
    ∑ w : InfinitePlace F, w.mult * Real.posLog (w (v (a w))) + ∑ᶠ w : FinitePlace F, Real.posLog (w (v (b w))) ≤
      ∑ f, logHeight₁ (v f)

def FinPlaceIdealNormIdealStruct6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F),
  2 ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧
    ∀ x : F, x ≠ 0 → ∃ e : ℤ, w x = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ (-e)

def FinPlaceIdealNormIdealStruct2 : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ q : FinitePlace F → ℕ,
  (∀ w, (q w).Prime ∧ q w ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧ w (q w : F) ≤ (q w : ℝ)⁻¹ ∧
    (∀ q' : ℕ, q'.Prime → q' ≠ q w → w (q' : F) = 1) ∧
    (¬ (q w : ℤ) ∣ discr F → w (q w : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹)) ∧
  ∀ (m : ℕ) (S : Finset (FinitePlace F)), m ≠ 0 → ∑ w ∈ S, -Real.log (w (m : F)) ≤ finrank ℚ F * Real.log m

def ArtinGaloisNs3092 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ) (A : ℕ), 0 < A →
  (Function.support n).Finite → (∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : ℕ) (S : Finset (FinitePlace F)), u ≠ 0 ∧ Real.log u ≤ 2 * ∑ᶠ w, n w ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ finrank ℚ F * (2 * (∑ᶠ w, n w) / A + Real.log |(discr F : ℝ)|)

def LogStruct26 : Prop := ∀ (γ Φ B : Type) (s : ℕ) (𝓜 : ArtinGaloisNs80 γ s Φ B) (l D c W A : ℕ) (F : Type) [Field F]
  (w : AbsoluteValue F ℝ) (v : Φ → F) (u : Bool → Fˣ) (β : B) (f : Φ) (j : Bool), (∀ g, v g * v (𝓜.inv g) = 1) →
  (∀ g, w (v g) ≤ w (v f)) → w (u j : F) ≤ 1 →
  (w (u j : F) < 1 → Real.log (w (v f)) ≤ A * -Real.log (w (u j : F)) → ∃ κ : WittSubspaceNs76 Φ B s, κ.MatrixLinearNs106 l c W A ∧
    (∀ i, w (κ.tower 𝓜 v u i) ≤ 1) ∧ Real.log (w (κ.wittSubspaceDef_534 𝓜 l D v u)) ≤
      l * Real.log (w (v (𝓜.absDef_232 β))) + D * Real.log (w (v f)) + W * -Real.log (w (u j : F))) ∧
  ((∀ i, w (v (𝓜.fr β i)) = 1) → ∃ κ : WittSubspaceNs76 Φ B s, κ.MatrixLinearNs106 l c W A ∧ (∀ i, w (κ.tower 𝓜 v u i) ≤ 1) ∧
    Real.log (w (κ.wittSubspaceDef_534 𝓜 l D v u)) = l * Real.log (w (v (𝓜.absDef_232 β))) + D * Real.log (w (v f))) ∧
  (w (u j : F) < 1 → Real.log (w (v f)) ≤ A * -Real.log (w (u j : F)) →
    (∀ i, ∃ e : ℤ, w (v (𝓜.fr β i)) = w (u j : F) ^ e) → ∃ κ : WittSubspaceNs76 Φ B s, κ.MatrixLinearNs106 l c W A ∧
    (∀ i, w (κ.tower 𝓜 v u i) ≤ 1) ∧ Real.log (w (κ.wittSubspaceDef_534 𝓜 l D v u)) ≤
      l * (Real.log (w (v (𝓜.absDef_232 β))) + -Real.log (w (u j : F))) + (D + c + s) * Real.log (w (v f)))

def LogStruct2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ), m ≠ 0 →
  ht (m : F) ≤ Real.log m ∧ ht (m : F)⁻¹ ≤ Real.log m

def CoreArithmeticNs3694 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ArtinGaloisNs80 γ s Φ B) (l D c W A : ℕ), 0 < A →
  ∀ (F : Type) [Field F] [NumberField F] (v : Φ → F) (a : InfinitePlace F → B) (b : FinitePlace F → B),
    (∀ g, v g * v (𝓜.inv g) = 1) →
    ∃ (u : Bool → Fˣ) (a' : InfinitePlace F → WittSubspaceNs76 Φ B s) (b' : FinitePlace F → WittSubspaceNs76 Φ B s),
      (∀ j, ht (u j : F) ≤ 2 * ∑ f, logHeight₁ (v f) + 1) ∧
      (∀ w, (a' w).MatrixLinearNs106 l c W A ∧ ∀ i, w ((a' w).tower 𝓜 v u i) ≤ 1) ∧
      (∀ w, (b' w).MatrixLinearNs106 l c W A ∧ ∀ i, w ((b' w).tower 𝓜 v u i) ≤ 1) ∧
      l * infPlaceFinPlaceDef_4 (fun β => (v (𝓜.absDef_232 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b - (D + c + s) * ∑ f, logHeight₁ (v f) -
        W * finrank ℚ F * (3 * (∑ f, logHeight₁ (v f)) / A + (1 + Real.log |(discr F : ℝ)|)) ≤
        infPlaceFinPlaceDef_2 (fun κ : WittSubspaceNs76 Φ B s => κ.wittSubspaceDef_534 𝓜 l D v u) a' b'

def WittSubspaceNs490 : Prop := FinPlaceIdealNormIdealStruct2 → ArtinGaloisNs3092

def IsWittSubspaceEqPred786 : Prop :=
  InfPlaceFinPlaceLogHeightStruct → FinPlaceIdealNormIdealStruct6 → ArtinGaloisNs3092 → LogStruct26 → LogStruct2 → CoreArithmeticNs3694

end Arithmetic2.V.CoreArithmeticNs174
