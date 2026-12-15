import Proofs.PolynomialRings.UniformBoundsCombinatoricsGraphNs888

set_option autoImplicit false
noncomputable section
namespace UniformBounds
open IntermediateField GT ArtinGaloisNs3042 Submodule Set Filter
open MatrixLinearNs2160.MatrixLinearNs718 (MatrixLinearNs718 MatrixLinearNs240 CombinatoricsGraphNs812 PolynomialRingsNs1156 matrixLinearDef_666 ArtinGaloisNs2824 IsPolynomialRingsExistsPred102)
open MatrixLinearNs2160.MatrixLinearNs2412 (PolynomialRingsNs1660 CoreArithmeticNs2910 PolynomialRingsNs6)
open DynamicalSetting (ArtinGaloisStruct462)
section
variable {Ω R L τ κ I : Type} [Field Ω] [Field R] [Field L] [Algebra ArtinGaloisStruct462 Ω] [Algebra Ω R] [Algebra ArtinGaloisStruct462 R] [Algebra Ω L] [Algebra ArtinGaloisStruct462 L] [Fintype τ] [Fintype κ] [Fintype I]
  [DecidableEq τ] [DecidableEq κ] (W : CoreArithmeticNs2910 ArtinGaloisStruct462)
def PolynomialRingsNs1928 (t : τ → Ω) (y : κ → R) (m N : ℕ) (P : ∀ p [ArtinGaloisNs2824 (W Ω p) (W R p)], (PolynomialRingsNs1156 (W R p) →+ PolynomialRingsNs1156 (W R p)) → ℕ → Prop) : Prop :=
  ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W Ω p) (W R p)] C j J, MatrixLinearNs240 p (matrixLinearDef_666 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C → p = m * j + 1 → J + N = (m - 1) * j + 1 → P p C J
def matrix_linear_eq_lem_78 (V : Submodule Ω R) (p : ℕ) (F : Set (PolynomialRingsNs1156 (W R p))) : Set R := {g | g ∈ V ∧ g ∈ W R p ∧ matrixLinearDef_666 _ g ∈ F}
def MatrixLinearNs1724 (ι : I → R →ₐ[Ω] L) (p : ℕ) (F : Set R) (M : Set L) : Prop := ∀ [ArtinGaloisNs2824 (W Ω p) (W L p)] (T : Submodule (PolynomialRingsNs1156 (W Ω p)) (PolynomialRingsNs1156 (W L p))),
  T = span _ {a | ∃ g : I → R, (∀ i, g i ∈ F) ∧ a = matrixLinearDef_666 _ (∏ i, ι i (g i))} → T ≤ span _ {a | a ∈ T ∧ a ∈ matrixLinearDef_666 (W L p) '' M}
def ArtinGaloisNs1262 (t : τ → Ω) (y : κ → R) (m N ρ : ℕ) (V : Submodule Ω R) (K : ℕ → Submodule Ω R) : Prop :=
  PolynomialRingsNs1928 W t y m N fun p _ C J => ∀ i ≤ ρ, ∀ g ∈ IsPolynomialRingsExistsPred102 (W Ω p) (W R p) V ^ (J - i) * IsPolynomialRingsExistsPred102 _ _ (K i), C g ∈ IsPolynomialRingsExistsPred102 (W Ω p) (W R p) V
def ArtinGaloisNs1516 (t : τ → Ω) (y : κ → R) (m N : ℕ) (E K : Submodule Ω R) : Prop :=
  PolynomialRingsNs1928 W t y m N fun p _ C J => CombinatoricsGraphNs888 p (matrixLinearDef_666 _ ∘ y) C (IsPolynomialRingsExistsPred102 (W Ω p) (W R p) E ^ J * IsPolynomialRingsExistsPred102 _ _ K) (IsPolynomialRingsExistsPred102 _ _ E)
end
def IsSubmoduleCardNeZeroPred : Prop := IsPolynomialRingsEqPred1150 ArtinGaloisStruct462 fun Ω R _ κ _ _ _ _ _ _ _ _ _ _ t y D => ∀ W, PolynomialRingsNs6 W → ∀ M (x : Fin M → R) θ e N l (K : Submodule Ω R), MatrixLinearNs1644 Ω y (D ·) x θ e N →
  ∀ m, m = e * (Fintype.card κ + 2) + 1 → ∀ d ∈ coreArithmeticDef_62 Ω x ^ (m * l), d ≠ 0 → θ ^ (m * l) * d ∈ K → ArtinGaloisNs1516 W t y m (e * l) (IsMultiplicativeSpectrumPoint Ω (D ·) x θ (Fintype.card κ + 2) 1) K
def IsSubmoduleIffPred6 : Prop := IsPolynomialRingsEqPred1150 ArtinGaloisStruct462 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ W, PolynomialRingsNs6 W → ∀ m > 1, ∀ N ρ (V : Submodule Ω R) (K : ℕ → Submodule Ω R), V.FG → (∀ g, g ∈ V ↔ ArtinGaloisNs636 D m (fun _ => 1) g) →
  (∀ i ≤ ρ, (K i).FG ∧ ∀ g ∈ K i, ArtinGaloisNs636 D (m * (N + i)) (fun _ => 1) g) → ArtinGaloisNs1262 W t y m N ρ V K
def IsFinrankSubmoduleAbsExistsPred6 : Prop := IsPolynomialRingsEqPred1150 ArtinGaloisStruct462 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∀ W, PolynomialRingsNs6 W → ∀ m > 1, ∀ N ρ (E V : Submodule Ω R) K D', ArtinGaloisNs1316 (k := ArtinGaloisStruct462) (Sum.elim (algebraMap Ω R ∘ t) y) D' →
  V.FG → Module.finrank Ω V < ρ → E ≤ V → Chain2 (D' <| .inl ·) V K ρ → ArtinGaloisNs1262 W t y m N ρ V K → ArtinGaloisNs1516 W t y m N E (K 0) →
  PolynomialRingsNs1928 W t y m N fun p _ C J => ∃ (F : ℕ → Submodule (PolynomialRingsNs1156 (W Ω p)) (PolynomialRingsNs1156 (W R p))) (n : ℕ → ℕ), F 0 = IsPolynomialRingsExistsPred102 _ _ E ∧ ∀ a, n a ≤ ρ ∧ IsPolynomialRingsExistsPred102 _ _ E ≤ F a ∧ F a ≤ IsPolynomialRingsExistsPred102 _ _ V ∧
    CoreArithmeticEvalNs p (matrixLinearDef_666 _ ∘ y) C (F a ^ (J - n a) * IsPolynomialRingsExistsPred102 _ _ (K (n a))) (F (a + 1)) ∧ (ρ ≤ a → F a = F ρ)
def IsSubmoduleProdEventuallyPred6 : Prop := IsPolynomialRingsEqPred1150 ArtinGaloisStruct462 fun Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∀ W, PolynomialRingsNs6 W → ∀ (I : Type) [Fintype I] [DecidableEq I], IsMatrixLinearPropPred30 ArtinGaloisStruct462 Ω R I fun L _ _ _ _ ι =>
  ∀ (V : Submodule Ω R) (M : Submodule ArtinGaloisStruct462 L), V.FG → M.FG → (∀ E ≤ V, span Ω M = ∏ i, E.map (ι i).toLinearMap →
    ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W Ω p) (W R p)], MatrixLinearNs1724 W ι p (matrix_linear_eq_lem_78 W V p (IsPolynomialRingsExistsPred102 (W Ω p) (W R p) E)) M) ∧
  ∀ m > 1, ∀ N ρ c l (b : Fin l → Ω) K (𝒦 : ℕ → Submodule ArtinGaloisStruct462 L), range t ⊆ range b → ArtinGaloisNs1262 W t y m N ρ V K →
    (∀ i ≤ ρ, (K i).FG ∧ (𝒦 i).FG ∧ span Ω (𝒦 i) = ∏ j, (K i).map (ι j).toLinearMap ∧ ∃ c', ∀ g ∈ 𝒦 i, CoreArithmeticNs3170 ArtinGaloisStruct462 t y ι (m * (N + i)) c' b g) →
    (∀ g ∈ M, CoreArithmeticNs3170 ArtinGaloisStruct462 t y ι m c b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) → ∃ M' : Submodule ArtinGaloisStruct462 L, M'.FG ∧
      (∀ g ∈ M', CoreArithmeticNs3170 ArtinGaloisStruct462 t y ι m (max (c - 1) ((Fintype.card τ + 1) * m)) b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧
      PolynomialRingsNs1928 W t y m N fun p _ C J => ∀ i ≤ ρ, ∀ F ≤ IsPolynomialRingsExistsPred102 (W Ω p) (W R p) V, ∀ F' ≤ IsPolynomialRingsExistsPred102 (W Ω p) (W R p) V, CoreArithmeticEvalNs p (matrixLinearDef_666 _ ∘ y) C (F ^ (J - i) * IsPolynomialRingsExistsPred102 _ _ (K i)) F' →
        MatrixLinearNs1724 W ι p (matrix_linear_eq_lem_78 W V p F) M → MatrixLinearNs1724 W ι p (matrix_linear_eq_lem_78 W V p F') M'
def IsArtinGaloisEqPred1798 : Prop := MvpolyPolyCoeffStruct60 → IsCardValIffPred → ArtinGaloisStruct596 → IsMatrixLinearExistsPred516 → IsCardLePred120 → IsCardProdExistsPred2 → IsMvpolyPolyMatrixEventuallyPred → FinrankSubmoduleStruct2 → IsSubmoduleCardNeZeroPred → IsSubmoduleIffPred6 → IsFinrankSubmoduleAbsExistsPred6 → IsSubmoduleProdEventuallyPred6 → IsSubmoduleAbsProdEventuallyPred
end UniformBounds
