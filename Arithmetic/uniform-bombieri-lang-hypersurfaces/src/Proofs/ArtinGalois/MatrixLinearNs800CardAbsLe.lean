import Proofs.MatrixLinear.MatrixLinearNs800ArtinGaloisMem
import Proofs.PolynomialRings.UniformBoundsCombinatoricsGraphNs888

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs800
open IntermediateField GT ArtinGaloisNs3042 Submodule Set Filter UniformBounds Classical Pointwise
open MatrixLinearNs2160.MatrixLinearNs718 (MatrixLinearNs718 MatrixLinearNs240 CombinatoricsGraphNs812 PolynomialRingsNs1156 matrixLinearDef_666 ArtinGaloisNs2824)
open MatrixLinearNs2160.MatrixLinearNs2412 (PolynomialRingsNs1660 CoreArithmeticNs2910 PolynomialRingsNs6)
open DynamicalSetting (ArtinGaloisStruct462)
def IsCardAbsLePred10 : Prop := IsPolynomialRingsPropPred24 fun p _ Ω R _ κ _ _ _ _ _ _ _ _ _ _ _ y D C => ∀ M (x : Fin M → R) θ e N U a j, SubmoduleCardStruct Ω y (D <| .inr ·) x θ e N U → a = Fintype.card κ + 2 →
  p = (e * a + 1) * j + 1 → N ≤ e * a * j + 1 → CombinatoricsGraphNs888 p y C (IsMultiplicativeSpectrumPoint Ω (D <| .inr ·) x θ a 1 ^ (e * a * j + 1) * U ^ (a * j)) (IsMultiplicativeSpectrumPoint Ω (D <| .inr ·) x θ a 1)
def IsMatrixEventuallyPred2 : Prop := IsPolynomialRingsPropPred24 fun p k Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y _ C => ∀ Θ E : Submodule Ω R, CombinatoricsGraphNs888 p y C Θ E → ∀ (L I : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L]
  [Fintype I] [DecidableEq I] (ι : I → R →ₐ[Ω] L) C', MatrixLinearNs240 p (Z t y ι) C' → ∀ G : Submodule k L, ∏ i, Θ.map (ι i).toLinearMap ≤ span Ω G →
    ∏ i, E.map (ι i).toLinearMap ≤ span Ω (C' '' (span k (insert 1 (range (algebraMap Ω L ∘ t))) ^ (Fintype.card τ * (p - 1)) * G :))
def IsArtinGaloisEqPred1740 : Prop := IsMatrixLinearEventuallyPred32 → IsArtinGaloisExistsPred568 → IsMatrixLinearExistsPred368 → IsCardNePred → IsCardAbsLePred10 → IsMatrixEventuallyPred2 → IsMatrixLinearExistsPred348
def IsFinrankSubmoduleAbsExistsPred2 : Prop := IsPolynomialRingsPropPred24 fun p _ Ω R _ κ _ _ _ _ _ _ _ _ _ _ _ y D C => (∀ η ≠ (0 : R), ∃ (c : Ω) (α : κ → Fin p), C (c • (η * ∏ i, y i ^ (α i).1)) ≠ 0) ∧
  ∀ (W V : Submodule Ω R) K n J, V.FG → Module.finrank Ω V < n → n ≤ J → Chain2 (D <| .inl ·) W K n → (∀ i ≤ n, ∀ g ∈ W ^ (J - i) * K i, C g ∈ V) →
    ∃ i ≤ n, ∃ F ≤ V, CoreArithmeticEvalNs p y C (W ^ (J - i) * K i) F
def IsSubmoduleProdEventuallyPred4 : Prop := IsPolynomialRingsEqPred1400 ArtinGaloisStruct462 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ s w a b V, ConvexMeasureNs1494 Ω y D s w a b V → ∀ W : CoreArithmeticNs2910 ArtinGaloisStruct462, PolynomialRingsNs6 W → ∃ m > 1, ∃ (b₀ : Finset Ω) (F : ℕ → Set R),
  (∀ p, ∀ g ∈ F p, g ∈ V ∧ g ∈ W R p) ∧ (∀ᶠ p in CombinatoricsGraphNs812, p % m = 1 → ∃ h ∈ F p, matrixLinearDef_666 (W R p) h ≠ 0 ∧ ∀ i, ∃ g ∈ F p, matrixLinearDef_666 (W R p) g = matrixLinearDef_666 _ h * matrixLinearDef_666 _ (y i)) ∧
  ∀ (I : Type) [Fintype I] [DecidableEq I], IsMatrixLinearPropPred30 ArtinGaloisStruct462 Ω R I fun L _ _ _ _ ι => ∃ M : Submodule ArtinGaloisStruct462 L, M.FG ∧
    (∀ g ∈ M, IsSubmoduleCardProdLePred ArtinGaloisStruct462 t y ι s b₀ w a b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧ ∀ᶠ p in CombinatoricsGraphNs812, p % m = 1 → ∀ [ArtinGaloisNs2824 (W Ω p) (W L p)] (T : Submodule (PolynomialRingsNs1156 (W Ω p)) (PolynomialRingsNs1156 (W L p))),
      T = span _ {a | ∃ g : I → R, (∀ i, g i ∈ F p) ∧ a = matrixLinearDef_666 _ (∏ i, ι i (g i))} → T ≤ span _ {a | a ∈ T ∧ a ∈ matrixLinearDef_666 (W L p) '' M}
def IsArtinGaloisEqPred1788 : Prop := IsArtinGaloisExistsPred568 → IsValExistsPred110 → IsSubmoduleExistsPred102 → IsFinrankSubmoduleAbsExistsPred2 → IsSubmoduleProdEventuallyPred4
def IsArtinGaloisEqPred2174 : Prop := IsSubmoduleProdEventuallyPred4 → IsLinIndepExistsPred16
end MatrixLinearNs800
