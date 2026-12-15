module
public import Proofs.WittSubspace.WittSubspaceNs48WittSubspacePred52

@[expose] public section

noncomputable section
namespace Arithmetic2.V.CoreArithmeticNs174
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 NumberField Module AbcStatement
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)

def IsMvpolyPolyPropPred184 {γ Φ B : Type} {s : ℕ} (𝓜 : ArtinGaloisNs80 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (𝒞 : Set (WittSubspaceNs76 Φ B s)) (l D n k p₀ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ c : γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p), MatrixLinearNs402 I c →
    ∃ Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin s => n, Q ≠ 0 ∧ Q ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧
      ∀ κ ∈ 𝒞, ∃ R, R ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧ κ.PolynomialRingsNs232 𝓜 l D p n c Q R

def MvpolyPolyIdealStruct122 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ArtinGaloisNs80 γ s Φ B), 0 < s →
  ∃ D c : ℕ, ∀ l : ℕ, ∃ n W k : ℕ, 0 < n ∧ ∀ (A : ℕ) (I : Ideal (MvPolynomial γ ℤ)), PolyDerivProdStruct 𝓜 I →
    IsMvpolyPolyPropPred184 𝓜 I {κ | κ.MatrixLinearNs106 l c W A} l D n k (max k A)

def IsMvpolyPolyIdealExistsPred14 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ArtinGaloisNs80 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    PolyDerivProdStruct 𝓜 I → IsPolyDerivMvpolyExistsPred 𝓜 I → ∀ n k : ℕ, 0 < n → ∀ C : ℝ, ∃ e : ℕ,
    ∀ (𝒞 : Set (WittSubspaceNs76 Φ B s)) (l D p₀ d : ℕ) (C' : ℝ), 𝒞.Finite → IsMvpolyPolyPropPred184 𝓜 I 𝒞 l D n k p₀ →
    ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
          (a : InfinitePlace F → WittSubspaceNs76 Φ B s) (b : FinitePlace F → WittSubspaceNs76 Φ B s),
          1 + Real.log |(discr F : ℝ)| ≤ ρ * J → MatrixLinearNs402 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
          (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → abelianHeightsDef_36 c t 𝓜.dl ≠ 0 → mvpolyPolyDef_1352 c t ϑ 𝓜.W = 0 →
          (∀ f, abelianHeightsDef_36 c t 𝓜.dl * v f = mvpolyPolyDef_1352 c t ϑ (𝓜.el f)) →
          (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).tower 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).tower 𝓜 v u i) ≤ 1) →
          d * J ≤ infPlaceFinPlaceDef_2 (fun κ : WittSubspaceNs76 Φ B s => κ.wittSubspaceDef_534 𝓜 l D v u) a b → IsMvpolyPolyExistsPred246 e (r * J) t

def MatrixLinearNs474 : Prop := MvpolyPolyIdealStruct16 → WittMvpolyPolyStruct30 →
  (∀ (p : ℕ) [Fact p.Prime], Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.IsWittCardExistsPred p (MatrixLinearNs370.AlgClosureLoc6 p)) → MvpolyPolyIdealStruct122

def IsWittSubspaceEqPred682 : Prop :=
  WittSubspaceNs48.WittMvpolyPolyStruct24 → WittSubspaceEvalNs10 → InfPlaceFinPlaceLogHeightStruct → (IsMvpolyPolyIdealLtPred2 fun _ => True) → IsMvpolyPolyIdealExistsPred14

def IsPrimeEqPred60 : Prop := MvpolyPolyIdealStruct122 → IsMvpolyPolyIdealExistsPred14 → AbsStruct90 → CoreArithmeticNs3694 → IsMvpolyPolyIdealExistsPred94 Set.univ

theorem witt_subspace_prop_of_prime_lem_54 (prime_eq_lem_156 : ∀ (p : ℕ) [Fact p.Prime], Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.IsWittCardExistsPred p (MatrixLinearNs370.AlgClosureLoc6 p))
    (family : WittSubspaceNs48.WittMvpolyPolyStruct24) (mvpolyPolyDef_1390 : MvpolyPolyIdealStruct16) (mvpolyPolySuppDef_58 : WittMvpolyPolyStruct30) (cover : WittSubspaceEvalNs10)
    (finite : AbsStruct90) (sizes : InfPlaceFinPlaceLogHeightStruct) (values : FinPlaceIdealNormIdealStruct6) (below : FinPlaceIdealNormIdealStruct2) (loc : LogStruct26)
    (height : LogStruct2) (deriv_norm_eventually_lem : WittSubspaceNs490) (choice : IsWittSubspaceEqPred786) (forms : MatrixLinearNs474)
    (formula : IsWittSubspaceEqPred682) (gate : IsPrimeEqPred60) : IsWittSubspaceEqPred474 := fun product =>
  gate (forms mvpolyPolyDef_1390 mvpolyPolySuppDef_58 prime_eq_lem_156) (formula family cover sizes product) finite
    (choice sizes values (deriv_norm_eventually_lem below) loc height)

end Arithmetic2.V.CoreArithmeticNs174
