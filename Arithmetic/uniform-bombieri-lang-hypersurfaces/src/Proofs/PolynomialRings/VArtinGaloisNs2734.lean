import Proofs.PolynomialRings.WArtinGaloisNs2734
import Proofs.PolynomialRings.PolynomialRingsNs2042MatrixLinearNs24
import Proofs.PolynomialRings.UniformPoints2MvpolyPolyEq
import Proofs.ArtinGalois.UniformBoundsPolynomialRingsNs1928

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.V
open IntermediateField GT ArtinGaloisNs3042 Submodule Set Filter Module
open UniformBounds hiding PolynomialRingsNs1928
open UniformPoints2.W (AbelianHeightsNs490 SchemesCurvesNs264)
open MatrixLinearNs2160.MatrixLinearNs718 (CombinatoricsGraphNs812 PolynomialRingsNs1156 matrixLinearDef_666 ArtinGaloisNs2824)
open MatrixLinearNs2160.MatrixLinearNs2412 (CoreArithmeticNs2910 PolynomialRingsNs6)
open Fintype (card)
open DynamicalSetting (ArtinGaloisStruct462)
def ArtinGaloisNs2734 (d : ℕ) (p : ℕ → ℕ → Prop) : Prop := ∃ C : ℕ → ℕ, (∀ s, C s ≤ SchemesCurvesNs264 6 (100 ^ d) s) ∧ ∀ s, p s (C s)
abbrev polynomial_rings_eq_lem_74 {τ α : Type} [Fintype τ] (t : τ → α) : Fin (card τ) → α := t ∘ (Fintype.equivFin τ).symm
section
variable {Ω R τ κ : Type} [Field Ω] [Field R] [Algebra ArtinGaloisStruct462 Ω] [Algebra Ω R] [Algebra ArtinGaloisStruct462 R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (W : CoreArithmeticNs2910 ArtinGaloisStruct462) (t : τ → Ω) (y : κ → R) (D : κ → Derivation Ω R R)
def PolynomialRingsNs1066 (s m : ℕ) (F : ℕ → Set R) : Prop := (∀ p, ∀ g ∈ F p, g ∈ CombinatoricsGraphNs470 D m ∧ g ∈ W R p) ∧ ∀ (I : Type) [Fintype I] [DecidableEq I], IsMatrixLinearPropPred30 ArtinGaloisStruct462 Ω R I fun L _ _ _ _ ι => ∃ M : Submodule ArtinGaloisStruct462 L, M.FG ∧
  (∀ g ∈ M, CoreArithmeticNs3170 ArtinGaloisStruct462 t y ι m ((card τ + 1) * m) (polynomial_rings_eq_lem_74 t) g ∧ g ∈ ∏ i, (CombinatoricsGraphNs470 D m).map (ι i).toLinearMap) ∧ ∀ᶠ p in CombinatoricsGraphNs812, p % s = 1 → MatrixLinearNs1724 W ι p (F p) M
end
def IsPolynomialRingsExistsPred452 : Prop := IsMatrixLinearEqPred1128 fun Ω R _ _ _ _ _ _ y D => ∀ (ι : Type) [Fintype ι] (z : ι → R), ∀ l > 0, ∀ g ≠ (0 : R), GeneralType Ω R → (∀ a ∈ insert 1 (range z), g * a ∈ CombinatoricsGraphNs470 D l) → ∃ e, ∀ J, ∃ (M : ℕ) (x : Fin M → R) (θ : R) (N : ℕ),
  MatrixLinearNs1644 Ω y (D ·) x θ (e + l * J) N ∧ span Ω (insert 1 (range z)) ^ J ≤ coreArithmeticDef_62 Ω x
def IsAbsMemPred40 : Prop := UniformBounds.IsPolynomialRingsEqPred1150 ArtinGaloisStruct462 fun Ω R _ κ _ _ _ _ _ _ _ _ _ _ t y D => ∀ W, PolynomialRingsNs6 W → ∀ M (x : Fin M → R) θ e N, MatrixLinearNs1644 Ω y (D ·) x θ e N → let m := e * (card κ + 2) + 1
  ∃ F, PolynomialRingsNs1066 W t y D m m F ∧ ∀ p, ∀ g ∈ span Ω {θ ^ (card κ + 2)} * coreArithmeticDef_62 Ω x, g ∈ W R p → g ∈ F p
def IsPolynomialRingsEventuallyPred2 : Prop := UniformBounds.IsPolynomialRingsEqPred1150 ArtinGaloisStruct462 fun Ω R _ κ _ _ _ _ _ _ _ _ _ _ t y D => ∀ W, PolynomialRingsNs6 W → ∀ (z : Option κ → R), ∀ l > 0, ∀ g ≠ (0 : R), IsTranscendenceBasis ArtinGaloisStruct462 (Sum.elim (algebraMap Ω R ∘ t) (z ∘ some)) →
  (∀ a ∈ insert 1 (range z), g * a ∈ CombinatoricsGraphNs470 D l) → ∃ s > 1, ∃ F, PolynomialRingsNs1066 W t y D s ((card κ + 2) ^ 2 * (l + 1) + 1) F ∧
    ∀ᶠ p in CombinatoricsGraphNs812, p % s = 1 → ∃ h ∈ F p, matrixLinearDef_666 (W R p) h ≠ 0 ∧ ∀ i, ∃ g ∈ F p, matrixLinearDef_666 (W R p) g = matrixLinearDef_666 _ h * matrixLinearDef_666 _ (z i)
def CoreArithmeticNs3758 (k : Type) [Field k] (Q : ℕ) : Prop := UniformBounds.IsPolynomialRingsEqPred1150 k fun Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D => ∃ m > 0, m ≤ 2 ^ 2 ^ (card κ + 14) ∧ ∃ (r : ℕ) (ψ : Fin r → R), IsArtinGaloisExistsPred242 Ω ψ ∧ (∀ i, ψ i ∈ CombinatoricsGraphNs470 D m) ∧
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω), IsMatrixLinearPropPred30 k Ω R (Λ × Fin r) fun _ _ _ _ _ ι => CoreArithmeticNs3170 k t y ι m ((Q + card τ + 1) * m) (polynomial_rings_eq_lem_74 t) (g • matrix_linear_le_of_matrix_lem_2 ψ ι)
def IsPolynomialRingsEqPred412 : Prop := PolynomialRingsNs2042.IsAbsExistsPred164 → CoreArithmeticNs3758 ArtinGaloisStruct462 0
def IsCardEqPred4 : Prop := CoreArithmeticNs3758 ArtinGaloisStruct462 0 → ∀ (k : Type) [Field k] [Algebra ArtinGaloisStruct462 k] (Q : ℕ), ArtinGaloisNs ArtinGaloisStruct462 k → Algebra.trdeg ArtinGaloisStruct462 k ≤ Q → CoreArithmeticNs3758 k Q
def MatrixLinearNs466 (k : Type) {K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] (s : ℕ) (z : σ → K) : Prop := card σ ≤ s ∧ IsTranscendenceBasis k z ∧ finrank (adjoin k (range z)) K ≤ s ∧
  ∃ θ : K, adjoin k (insert θ (range z)) = ⊤ ∧ AbelianHeightsNs490 k z s ![θ]
def IsFinrankLePred58 : Prop := ArtinGaloisNs2734 1 fun s C => IsMatrixLinearEqPred1128 fun k K _ _ _ _ _ _ z D => MatrixLinearNs466 k s z → ∀ m ≤ s, finrank k (CombinatoricsGraphNs470 D m) ≤ C ∧ ∀ g g', ArtinGaloisNs636 D m (fun O => ht z O ^ s) g → ArtinGaloisNs636 D m (fun O => ht z O ^ s) g' → AbelianHeightsNs490 k z C ![g / g']
def IsMvpolyPolyTotDegExistsPred14 : Prop := ArtinGaloisNs2734 1 fun s C => MatrixLinearStruct36 fun k K _ _ _ => ∀ (σ : Type) [Fintype σ] (z u : σ → K), MatrixLinearNs466 k s z → IsTranscendenceBasis k u → AbelianHeightsNs490 k z s u → ∃ (p : MvPolynomial σ k) (θ : K) (χ : Polynomial (adjoin k (range u))),
  p ≠ 0 ∧ p.totalDegree ≤ C ∧ adjoin (adjoin k (range u)) {θ} = ⊤ ∧ AbelianHeightsNs490 k u C z ∧ ∀ O : ValuationSubring K, Over k O → (∀ i, u i ∈ O) → O.valuation (MvPolynomial.aeval u p) = 1 → SchemesCurvesNs856 O θ χ
def MatrixAbsStruct2 : Prop := ArtinGaloisNs2734 1 fun s C => MatrixLinearStruct70 fun k _ => UniformBounds.IsPolynomialRingsEqPred1150 k fun Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y _ => MatrixLinearNs466 k s (Sum.elim (algebraMap Ω R ∘ t) y) → MatrixLinearNs466 Ω s y ∧ ∀ (I : Type) [Fintype I] [Nonempty I], card I ≤ s →
  ∀ (A : Set τ) [Fintype ↥Aᶜ], IsMatrixLinearPropPred30 (adjoin k (t '' A)) Ω R I fun _ _ _ _ _ ι => MatrixLinearNs466 (adjoin k (t '' A)) C (Z (fun i : ↥Aᶜ => t i) y ι)
def mvpolyPolyMvpolyDef_246 (k : Type) [Field k] (s : ℕ) : Prop := UniformBounds.IsPolynomialRingsEqPred1150 k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => MatrixLinearNs466 k s (Sum.elim (algebraMap Ω R ∘ t) y) → ∃ n > 0, n ≤ SchemesCurvesNs264 6 (100 ^ 3 * (s + 1)) s ∧
  IsMatrixLinearPropPred30 k Ω R (Fin n) fun L _ _ _ _ _ => ∃ W : IntermediateField k L, GeneralType k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L
def IsPolynomialRingsEqPred1350 : Prop := MatrixLinearStruct70 fun k _ => ∀ s, CoreArithmeticNs3758 k s → mvpolyPolyMvpolyDef_246 k s
def IsSuppCoeffTotDegExistsPred : Prop := PolynomialRingsNs2042.IsAbsExistsPred164 → IsPolynomialRingsEqPred412 → IsCardEqPred4 → IsPolynomialRingsEqPred1350 → IsMvpolyPolyEqPred26
end UniformPoints2.V
