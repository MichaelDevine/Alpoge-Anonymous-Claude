import Proofs.PolynomialRings.PolynomialRingsNs1080HomArtinGaloisNs1088
set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs1080.PolynomialRingsNs96
open MvPolynomial DynamicalSetting PolynomialRingsNs2250.A PolynomialRingsNs1080.MatrixLinearNs1998
def WittSubspaceNs1102 (Γ : CoreArithmeticNs2664) {N d : Γ.α → ℕ} (f : ∀ a, PolynomialRingsNs582 ℂ (N a) (d a)) : Prop := PolynomialRingsNs1072 Γ N ∧ PolynomialRingsNs1072 Γ d ∧ CoreArithmeticNs1462 (Γ.primeDef_258 fun a => Fin (N a + 1)) fun z => (f z.1).F z.2
def IsPolynomialRingsExistsPred184 : Prop := ArtinGaloisNs206 → IsPolynomialRingsEqPred1400 fun Γ ι _ _ => ∀ n, PolynomialRingsNs1072 Γ n →
  (∀ Φ : Γ.α → ℕ → Prop, (∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ m, PolynomialRingsNs1072 Δ m → PolynomialRingsNs1076 Δ fun b => Φ (σ b) (m b)) → PolynomialRingsNs1076 Γ fun a => ∃ m ≤ n a, Φ a m) ∧
  (∀ (κ : Γ.α → Type) [∀ a, InjTypeclass (κ a)] [∀ a, Fintype (κ a)] (Φ : ∀ a, (κ a → CoreArithmeticNs226 (ι a)) → Prop), SchemesCurvesNs588 Γ κ →
    (∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ P : ∀ b, κ (σ b) → CoreArithmeticNs226 (ι (σ b)), (CoreArithmeticNs1462 (Δ.primeDef_258 fun b => κ (σ b)) fun z => P z.1 z.2) → PolynomialRingsNs1076 Δ fun b => Φ (σ b) (P b)) →
      PolynomialRingsNs1076 Γ fun a => ∃ P : κ a → CoreArithmeticNs226 (ι a), (∀ k, (P k).totalDegree ≤ n a) ∧ Φ a P) ∧
  ∀ (U : ∀ a, Set (ι a → ℂ)) (Φ : ∀ a, Set (ι a → ℂ) → Prop), AbelianHeightsNs16 Γ U → (∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ S : ∀ b, Set (ι (σ b) → ℂ), AbelianHeightsNs16 Δ S → PolynomialRingsNs1076 Δ fun b => Φ (σ b) (S b)) →
    PolynomialRingsNs1076 Γ fun a => ∃ S, LinearRecurrenceNs138 (n a) (U a) S ∧ Φ a S
def IsAbsNeZeroPred26 : Prop := ArtinGaloisNs206 → (∀ Γ n F, PolynomialRingsNs1072 Γ n → WittSubspaceNs282 Γ F → PolynomialRingsNs1076 Γ fun a => PolynomialRingsNs10 (n a) (F a)) ∧ (IsPolynomialRingsEqPred1400 fun Γ ι _ _ => ∀ n (P : ∀ a, CoreArithmeticNs226 (ι a)), PolynomialRingsNs1072 Γ n → CoreArithmeticNs1462 Γ P →
    (PolynomialRingsNs1076 Γ fun a => P a = 0) ∧ (PolynomialRingsNs1076 Γ fun a => IsCoeffTotDegMvpolyLePred (n a) (P a)) ∧ PolynomialRingsNs1076 Γ fun a => (P a).IsHomogeneous (n a)) ∧
  (∀ Γ n N (Z : ∀ a, Set (ArtinGaloisNs1088 (N a))), PolynomialRingsNs1072 Γ n → PolynomialRingsNs1072 Γ N → AbelianHeightsNs16 Γ Z → (PolynomialRingsNs1076 Γ fun a => Sized2 (n a) (Z a)) ∧ AbelianHeightsNs16 Γ fun a => IsAbsExistsPred14 (n a) (Z a)) ∧
  ∀ k N (Y : Set (ArtinGaloisNs1088 N)), N ≤ k → Sized2 k Y → LinearRecurrenceNs138 ((k + 2) ^ (k + 1)) {x | x ≠ 0} Y
def IsPolynomialRingsExistsPred348 : Prop := ArtinGaloisNs206 → ∀ (Γ : CoreArithmeticNs2664) (N d : Γ.α → ℕ), (∀ Φ : ∀ a, PolynomialRingsNs582 ℂ (N a) (d a) → Prop, PolynomialRingsNs1072 Γ N → PolynomialRingsNs1072 Γ d →
    (∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ f : ∀ b, PolynomialRingsNs582 ℂ (N (σ b)) (d (σ b)), WittSubspaceNs1102 Δ f → PolynomialRingsNs1076 Δ fun b => Φ (σ b) (f b)) → PolynomialRingsNs1076 Γ fun a => ∃ f, Φ a f) ∧
  ∀ f : ∀ a, PolynomialRingsNs582 ℂ (N a) (d a), WittSubspaceNs1102 Γ f → (∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → WittSubspaceNs1102 Δ fun b => f (σ b)) ∧ ∀ n, PolynomialRingsNs1072 Γ n →
    (∀ x, IsPolynomialRingsEqPred490 Γ x → IsPolynomialRingsEqPred490 Γ fun a => (f a).matrix_linear_exists_lem_20^[n a] (x a)) ∧ (AbelianHeightsNs16 Γ fun a => IsAbsExistsPred80 (f a) (n a)) ∧ (PolynomialRingsNs1076 Γ fun a => IsPolynomialRingsLePred140 (n a) (f a)) ∧ PolynomialRingsNs1076 Γ fun a => CoreArithmeticNs1952 (n a) (f a)
def IsPolynomialRingsEqPred44 : Prop := ArtinGaloisNs206 → (IsPolynomialRingsEqPred1400 fun Γ ι _ _ => ∀ n (U Z : ∀ a, Set (ι a → ℂ)), PolynomialRingsNs1072 Γ n → AbelianHeightsNs16 Γ U → AbelianHeightsNs16 Γ Z → (PolynomialRingsNs1076 Γ fun a => LinearRecurrenceNs138 (n a) (U a) (Z a)) ∧ PolynomialRingsNs1076 Γ fun a => IsMvpolyPolyEqZeroPred22 (n a) (Z a)) ∧
  ∀ Γ n N M, PolynomialRingsNs1072 Γ n → PolynomialRingsNs1072 Γ N → PolynomialRingsNs1072 Γ M → (∀ Z : ∀ a, Set (ArtinGaloisNs1088 (N a)), AbelianHeightsNs16 Γ Z → PolynomialRingsNs1076 Γ fun a => MatrixLinearNs2262 (n a) (Z a)) ∧ (AbelianHeightsNs16 Γ fun a => absDef_100 ℂ (N a) (M a)) ∧
    ∀ Z : ∀ a, Set (CoreArithmeticNs3880 (N a) (M a)), AbelianHeightsNs16 Γ Z → PolynomialRingsNs1076 Γ fun a => IsPolynomialRingsNeZeroPred10 (n a) (Z a)
def IsPolynomialRingsEqPred1054 (Φ : ∀ (Γ : CoreArithmeticNs2664) {N d : Γ.α → ℕ}, (∀ a, PolynomialRingsNs582 ℂ (N a) (d a)) → (∀ a, Set (ArtinGaloisNs1088 (N a))) → (Γ.α → ℕ) → Prop) : Prop :=
  ArtinGaloisNs206 → ∀ (Γ : CoreArithmeticNs2664) (N d : Γ.α → ℕ) (f : ∀ a, PolynomialRingsNs582 ℂ (N a) (d a)) Z n, WittSubspaceNs1102 Γ f → AbelianHeightsNs16 Γ Z → PolynomialRingsNs1072 Γ n → Φ Γ f Z n
def IsPolynomialRingsEqPred1390 : Prop := IsPolynomialRingsEqPred1054 fun Γ _ _ f Z n => PolynomialRingsNs1076 Γ fun a => IsTotDegExistsPred12 (n a) (f a) (Z a)
def IsPolynomialRingsEqPred404 : Prop := IsPolynomialRingsEqPred1054 fun Γ _ _ f Z n => (PolynomialRingsNs1076 Γ fun a => CoreArithmeticNs3798 (n a) (f a) (Z a)) ∧ PolynomialRingsNs1076 Γ fun a => CoreArithmeticNs1252 (n a) (f a) (Z a)
def IsPolynomialRingsEqPred1050 : Prop := ArtinGaloisNs206 → IsPolynomialRingsEqPred1400 fun Γ ι _ _ => ∀ n Λ (y : ∀ a, ι a → ℂ), PolynomialRingsNs1072 Γ n → PolynomialRingsNs1072 Γ Λ → IsPolynomialRingsEqPred490 Γ y → PolynomialRingsNs1076 Γ fun a => CoreArithmeticNs2236 (n a) (Λ a) (y a)
def PolynomialRingsNs1462 : Prop := ArtinGaloisNs206 → CoreArithmeticNs3954 ∧ MatrixLinearNs68
end PolynomialRingsNs1080.PolynomialRingsNs96
