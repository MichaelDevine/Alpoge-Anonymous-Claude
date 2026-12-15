import Proofs.PolynomialRings.UniformBoundsMatrixLinearNs556
import Proofs.ArtinGalois.UniformBoundsPolynomialRingsNs1928

set_option autoImplicit false
noncomputable section
namespace UniformBounds
open IntermediateField GT ArtinGaloisNs3042 Submodule Set Filter
open MatrixLinearNs2160.MatrixLinearNs718 (MatrixLinearNs718 MatrixLinearNs240 CombinatoricsGraphNs812 PolynomialRingsNs1156 matrixLinearDef_666 ArtinGaloisNs2824 IsPolynomialRingsExistsPred102)
open MatrixLinearNs2160.MatrixLinearNs2412 (PolynomialRingsNs1660 CoreArithmeticNs2910 PolynomialRingsNs6)
open DynamicalSetting (ArtinGaloisStruct462)
def IsArtinGaloisEqPred298 : Prop := IsPolynomialRingsPropPred24 fun p _ Ω R _ κ _ _ _ _ _ _ _ _ _ _ _ y D C => ∀ M n b l N (x : Fin M → R) (s : Fin n → R) (X : Fin b → R) (e : Fin b → Fin l → R) h (θ d : R) (m c a q j J : ℕ),
  IsMatrixDetProdExistsPred2 (k := Ω) y (D <| .inr ·) x m s X e h N → (∀ i, θ * x i ∈ coreArithmeticDef_62 Ω s ^ c) → d ≠ 0 → 0 < m → a = l + 2 + N → p = m * (c * a + 1) * j + 1 →
  J + m * c * q = (m * (c * a + 1) - 1) * j + 1 → m * q ≤ a * j → (∀ i, ∃ (P : MvPolynomial κ Ω) (γ : κ →₀ ℕ) (A B : ℕ), γ ∈ P.support ∧ P.totalDegree < p ∧ B ≤ j ∧
    A + m * (c * a + 1) * q ≤ p ∧ X i ^ A * (∏ j, e i j) ^ B * (X i ^ (m * (c * a + 1) * q) * MvPolynomial.aeval (h i) P / (d * ∏ a, h i a ^ γ a)) ∈ coreArithmeticDef_62 Ω x ^ A) →
  CombinatoricsGraphNs888 p y C ((span Ω {θ ^ a} * coreArithmeticDef_62 Ω s * coreArithmeticDef_62 Ω x ^ a) ^ J * span Ω {θ ^ (m * (c * a + 1) * q) * d}) (span Ω {θ ^ a} * coreArithmeticDef_62 Ω s * coreArithmeticDef_62 Ω x ^ a)
def IsSubmoduleExistsPred22 : Prop := IsPolynomialRingsPropPred60 ArtinGaloisStruct462 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D _ => ∀ W, PolynomialRingsNs6 W → ∀ m > 0, ∀ n (s : Fin n → R), s ≠ 0 → (∀ i, IsPolynomialRingsEqPred564 D m (s i)) → IsSubmoduleAbsExistsPred18 Ω (range s) →
  ∃ (M a c : ℕ) (x : Fin M → R) (θ : R), insert 1 (range y) ⊆ range x ∧ adjoin Ω (range x) = ⊤ ∧ θ ≠ 0 ∧ 0 < a ∧ 0 < c ∧ (∀ i, θ * x i ∈ coreArithmeticDef_62 Ω s ^ c) ∧
    ∀ q, ∀ d ≠ (0 : R), ∀ K : Submodule Ω R, θ ^ (m * (c * a + 1) * q) * d ∈ K → ArtinGaloisNs1516 W t y (m * (c * a + 1)) (m * c * q) (span Ω {θ ^ a} * coreArithmeticDef_62 Ω s * coreArithmeticDef_62 Ω x ^ a) K
def IsSubmoduleIffPred8 : Prop := IsPolynomialRingsPropPred60 ArtinGaloisStruct462 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D μ => ∀ W, PolynomialRingsNs6 W → ∀ m > 1, ∀ N ρ (V : Submodule Ω R) (K : ℕ → Submodule Ω R), V.FG → (∀ g, g ∈ V ↔ MatrixLinearNs556 D μ.mvpoly_poly_eq_lem m (fun _ => 1) g) →
  (∀ i ≤ ρ, (K i).FG ∧ ∀ g ∈ K i, MatrixLinearNs556 D μ.mvpoly_poly_eq_lem (m * (N + i)) (fun _ => 1) g) → ArtinGaloisNs1262 W t y m N ρ V K
def IsFinrankSubmoduleAbsExistsPred : Prop := IsPolynomialRingsPropPred60 ArtinGaloisStruct462 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ _ => ∀ W, PolynomialRingsNs6 W → ∀ m > 1, ∀ N ρ (E V : Submodule Ω R) K D', ArtinGaloisNs1316 (k := ArtinGaloisStruct462) (Sum.elim (algebraMap Ω R ∘ t) y) D' →
  V.FG → Module.finrank Ω V < ρ → E ≤ V → Chain2 (D' <| .inl ·) V K ρ → ArtinGaloisNs1262 W t y m N ρ V K → ArtinGaloisNs1516 W t y m N E (K 0) →
  PolynomialRingsNs1928 W t y m N fun p _ C J => ∃ (F : ℕ → Submodule (PolynomialRingsNs1156 (W Ω p)) (PolynomialRingsNs1156 (W R p))) (n : ℕ → ℕ), F 0 = IsPolynomialRingsExistsPred102 _ _ E ∧ ∀ a, n a ≤ ρ ∧ IsPolynomialRingsExistsPred102 _ _ E ≤ F a ∧ F a ≤ IsPolynomialRingsExistsPred102 _ _ V ∧
    CoreArithmeticEvalNs p (matrixLinearDef_666 _ ∘ y) C (F a ^ (J - n a) * IsPolynomialRingsExistsPred102 _ _ (K (n a))) (F (a + 1)) ∧ (ρ ≤ a → F a = F ρ)
def IsSubmoduleProdEventuallyPred : Prop := IsPolynomialRingsPropPred60 ArtinGaloisStruct462 fun Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y _ μ => ∀ W, PolynomialRingsNs6 W → ∀ (I : Type) [Fintype I] [DecidableEq I], IsMatrixLinearPropPred30 ArtinGaloisStruct462 Ω R I fun L _ _ _ _ ι =>
  ∀ (V : Submodule Ω R) (M : Submodule ArtinGaloisStruct462 L), V.FG → M.FG → (∀ E ≤ V, span Ω M = ∏ i, E.map (ι i).toLinearMap →
    ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W Ω p) (W R p)], MatrixLinearNs1724 W ι p (matrix_linear_eq_lem_78 W V p (IsPolynomialRingsExistsPred102 (W Ω p) (W R p) E)) M) ∧
  ∀ m > 1, ∀ N ρ c l (b : Fin l → Ω) K (𝒦 : ℕ → Submodule ArtinGaloisStruct462 L), range t ⊆ range b → ArtinGaloisNs1262 W t y m N ρ V K →
    (∀ i ≤ ρ, (K i).FG ∧ (𝒦 i).FG ∧ span Ω (𝒦 i) = ∏ j, (K i).map (ι j).toLinearMap ∧ ∃ c', ∀ g ∈ 𝒦 i, IsPolynomialRingsEqPred186 ArtinGaloisStruct462 μ t y ι (m * (N + i)) c' b g) →
    (∀ g ∈ M, IsPolynomialRingsEqPred186 ArtinGaloisStruct462 μ t y ι m c b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) → ∃ M' : Submodule ArtinGaloisStruct462 L, M'.FG ∧
      (∀ g ∈ M', IsPolynomialRingsEqPred186 ArtinGaloisStruct462 μ t y ι m (max (c - 1) ((Fintype.card τ + 1) * m)) b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧
      PolynomialRingsNs1928 W t y m N fun p _ C J => ∀ i ≤ ρ, ∀ F ≤ IsPolynomialRingsExistsPred102 (W Ω p) (W R p) V, ∀ F' ≤ IsPolynomialRingsExistsPred102 (W Ω p) (W R p) V, CoreArithmeticEvalNs p (matrixLinearDef_666 _ ∘ y) C (F ^ (J - i) * IsPolynomialRingsExistsPred102 _ _ (K i)) F' →
        MatrixLinearNs1724 W ι p (matrix_linear_eq_lem_78 W V p F) M → MatrixLinearNs1724 W ι p (matrix_linear_eq_lem_78 W V p F') M'
def IsSubmoduleProdEventuallyPred2 : Prop := IsPolynomialRingsPropPred60 ArtinGaloisStruct462 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D μ => ∀ W : CoreArithmeticNs2910 ArtinGaloisStruct462, PolynomialRingsNs6 W → ∃ m > 1, ∃ (c l : ℕ) (b : Fin l → Ω) (E V : Submodule Ω R) (F : ℕ → Set R),
  V.FG ∧ E ≠ ⊥ ∧ E ≤ V ∧ IsSubmoduleAbsExistsPred18 Ω (E : Set R) ∧ (∀ g ∈ V, MatrixLinearNs556 D μ.mvpoly_poly_eq_lem m (fun _ => 1) g) ∧ (∀ p g, (g ∈ E → g ∈ W R p → g ∈ F p) ∧ (g ∈ F p → g ∈ V ∧ g ∈ W R p)) ∧
  ∀ (I : Type) [Fintype I] [DecidableEq I], IsMatrixLinearPropPred30 ArtinGaloisStruct462 Ω R I fun L _ _ _ _ ι => ∃ M : Submodule ArtinGaloisStruct462 L, M.FG ∧
    (∀ g ∈ M, IsPolynomialRingsEqPred186 ArtinGaloisStruct462 μ t y ι m c b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧ ∀ᶠ p in CombinatoricsGraphNs812, p % m = 1 → MatrixLinearNs1724 W ι p (F p) M
def IsArtinGaloisEqPred834 : Prop := MvpolyPolyCoeffStruct60 → IsCardValIffPred → IsMvpolyPolyMatrixEventuallyPred → IsSubmoduleIffPred4 → IsSubmoduleExistsPred64 → IsSubmoduleExistsPred22 → IsSubmoduleIffPred8 → IsFinrankSubmoduleAbsExistsPred → IsSubmoduleProdEventuallyPred → IsSubmoduleProdEventuallyPred2
def IsArtinGaloisEqPred1716 : Prop := MvpolyPolyCoeffStruct60 → IsCardValIffPred → ArtinGaloisStruct596 → IsSubmoduleIffPred4 → PolynomialRingsStruct412 → IsSubmoduleProdEventuallyPred2 → IsPolynomialRingsExistsPred366 ∧ IsSumProdExistsPred12
end UniformBounds
