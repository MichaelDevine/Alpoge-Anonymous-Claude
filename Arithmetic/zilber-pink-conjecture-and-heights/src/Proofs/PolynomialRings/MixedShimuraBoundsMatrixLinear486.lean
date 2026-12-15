import Proofs.PolynomialRings.MixedShimuraBoundsArtinGaloisNs2926
import Proofs.PolynomialRings.MatrixLinearNs192MatrixLinear486

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds
open Matrix PureShimura MixedShimura MixedShimura.CoreArithmeticNs3622 MvPolynomial
open PureShimuraBounds (ContainsSpecialLinear A PolynomialRingsNs712 IsCombinatoricsGraphLePred60)
open ArtinGaloisNs298 (ArtinGaloisNs3186)
open CoreArithmeticNs1418 (PolynomialRingsNs2300 PolynomialRingsNs232)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)

section
variable {g r j : ℕ} {B : CoreArithmeticNs3622 g} {B' : CoreArithmeticNs3622 (g * j)} (e : Fin j × Fin B.D.n ≃ Fin B'.D.n) (M : ℕ)
def matrixLinearDef_486 (p : Fin j → B.P r) : B'.P (r * j) := (OptimalSubvarieties.MatrixLinearNs192.matrixLinearDef_486 j fun i => (p i).1, PureShimuraBounds.U.matrixLinearDef_486 e fun i => (p i).2)
def deriv_norm_integral_le_lem_2 (W : Set (B'.P (r * j))) : Set (Fin j → B.P r) := {q | ∃ p, (∀ i, p i ∈ B.X r ∧ q i ∈ abelian_heights_le_lem_94 M {p i}) ∧ matrixLinearDef_486 e p ∈ W}
def IsPolynomialRingsExistsPred414 (Z : Set (Fin j → B.P r)) : Prop := ∃ l p, ConvexMeasureNs1540 l (matrixLinearDef_486 e p) ∧ submoduleAbsDef l (matrixLinearDef_486 e p) ⊆ Set.range (matrixLinearDef_486 e) ∧ Z = deriv_norm_integral_le_lem_2 e M (submoduleAbsDef l (matrixLinearDef_486 e p))
def IsPolynomialRingsEqPred284 (p : Fin j → B.P r) : Set (Fin j → B.P r) := deriv_norm_integral_le_lem_2 e M (submoduleAbsDef (tensorLiouvilleDef_70 ⊥ (matrixLinearDef_486 e p)) (matrixLinearDef_486 e p))
end
def IsMatrixLinearEqPred334 (Q : ∀ (g r j : ℕ) (B : CoreArithmeticNs3622 g) (B' : CoreArithmeticNs3622 (g * j)), (Fin j × Fin B.D.n ≃ Fin B'.D.n) → Prop) : Prop :=
  ∀ g r j B B' e, PureShimuraBounds.U.PolynomialRingsNs922 e → Q g r j B B' e
structure MatrixLinearNs2280 {g : ℕ} (B : CoreArithmeticNs3622 g) (r M : ℕ) {κ : Type} [Fintype κ] (θ : IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ) : Prop where
  core_arithmetic_eq_of_matrix_lem_476 : 0 < M ∧ 3 ∣ M ∧ (∃ c 𝒯, OptimalSubvarieties.CoreArithmeticNs3170 g M c 𝒯) ∧ ∃ 𝒯, B.D.Base M θ 𝒯
  mod : ∃ 𝒯, MatrixLinearNs2372.F.ArtinGaloisNs80 (B.X r) (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ) 𝒯
  sep : ∀ x ∈ B.X r, ∀ z ∈ B.X r, MatrixLinearNs2372.ConvexMeasureNs1122 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ x) (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ z) ↔ z ∈ abelian_heights_le_lem_94 M {x}
  alg : ∀ (l : B.L r) x, ArtinGaloisNs1668 l x → MatrixLinearNs2372.F.Subvariety (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ)) (abelian_heights_le_lem_94 M (submoduleAbsDef l x)) ∧
    MatrixLinearNs2372.F.dim (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ)) (abelian_heights_le_lem_94 M (submoduleAbsDef l x)) = finrankDef_12 l x
def IsPolynomialRingsDvdPred4 : Prop := ∀ g, MatrixLinearNs2372.ConvexMeasureNs412 fun M => 3 ∣ M → ∀ r (B : CoreArithmeticNs3622 g) (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 → MatrixLinearNs2280 B r M θ
def IsPolynomialRingsEqPred1482 : Prop := ∀ g M, ArtinGaloisNs298.ConvexMeasureSitesNs 7 g M → ∀ r (B : CoreArithmeticNs3622 g) (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 → MatrixLinearNs2280 B r M θ
def MatrixLinearNs1632 : Prop := IsMatrixLinearEqPred334 fun g r j B B' e => Function.Injective (matrixLinearDef_486 (r := r) e) ∧ (∀ p, matrixLinearDef_486 e p ∈ B'.X (r * j) ↔ ∀ i, p i ∈ B.X r) ∧
  (∃ k, ∀ z, ConvexMeasureNs1540 k z ↔ z ∈ B'.X (r * j) ∧ z ∈ Set.range (matrixLinearDef_486 (r := r) e)) ∧
  (∀ l (p : Fin j → B.P r) i, ArtinGaloisNs1668 l (matrixLinearDef_486 e p) → ∃ k, ArtinGaloisNs1668 k (p i) ∧ submoduleAbsDef k (p i) = {z | matrixLinearDef_486 e (Function.update p i z) ∈ submoduleAbsDef l (matrixLinearDef_486 e p)}) ∧
  ∀ (l : B.L r) x (p : Fin j → B.P r), ArtinGaloisNs1668 l x → (∀ i, p i ∈ submoduleAbsDef l x) →
    finrankDef_12 (tensorLiouvilleDef_70 ⊥ (matrixLinearDef_486 e p)) (matrixLinearDef_486 e p) ≤ (g + r) ^ 2 + B.E.n + ∑ i, finrankDef_12 (l ⊓ tensorLiouvilleDef_70 ⊥ (p i)) (p i)
def IsPolynomialRingsDvdPred : Prop := IsMatrixLinearEqPred334 fun _ r j B B' e => ∀ M M' (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : _ → κ → ℂ) (θ' : _ → κ' → ℂ), M ∣ M' →
  MatrixLinearNs2280 B r M θ → MatrixLinearNs2280 B' (r * j) M' θ' → let X := Set.univ.pi fun _ : Fin j => B.X r
  let Θ := fun (p : Fin j → B.P r) (c : Fin j → _) => ∏ i, artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ (p i) (c i)
  (∀ Z, MatrixLinearNs2372.F.Closed2 X (polynomial_rings_iff_lem_218 Θ) Z → MatrixLinearNs2372.F.Closed2 (B'.X _) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M') θ')) (abelian_heights_le_lem_94 M' (matrixLinearDef_486 e '' Z))) ∧
  ∀ W ⊆ abelian_heights_le_lem_94 M' (matrixLinearDef_486 e '' X), MatrixLinearNs2372.F.Subvariety (B'.X _) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M') θ')) W → MatrixLinearNs2372.F.Subvariety X (polynomial_rings_iff_lem_218 Θ) (deriv_norm_integral_le_lem_2 e M W) ∧
    MatrixLinearNs2372.F.dim X (polynomial_rings_iff_lem_218 Θ) (deriv_norm_integral_le_lem_2 e M W) = MatrixLinearNs2372.F.dim (B'.X _) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M') θ')) W
def IsProdDvdPred : Prop := IsMatrixLinearEqPred334 fun g r j B B' e => ∀ M M' (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : _ → κ → ℂ) (θ' : _ → κ' → ℂ), M ∣ M' →
  MatrixLinearNs2280 B r M θ → MatrixLinearNs2280 B' (r * j) M' θ' → PolynomialRingsNs922 (B.X r) (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ) (PolynomialRingsNs272 M ⊥) (CoreArithmeticNs3754 M ⊥) j ((g + r) ^ 2 + B.E.n) (IsPolynomialRingsExistsPred414 e M) (IsPolynomialRingsEqPred284 e M) ∧
  ∀ Z W, MatrixLinearNs2372.F.Closed2 (Set.univ.pi fun _ => B.X r) (polynomial_rings_iff_lem_218 fun p (c : Fin j → _) => ∏ i, artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ (p i) (c i)) Z →
    MatrixLinearNs2372.F.Optimal (Set.univ.pi fun _ => B.X r) (polynomial_rings_iff_lem_218 fun p (c : Fin j → _) => ∏ i, artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ (p i) (c i)) (IsPolynomialRingsExistsPred414 e M) Z W →
      ∃ W', MatrixLinearNs2372.F.Optimal (B'.X _) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M') θ')) (PolynomialRingsNs272 M' ⊥) (abelian_heights_le_lem_94 M' (matrixLinearDef_486 e '' Z)) W' ∧ W = deriv_norm_integral_le_lem_2 e M W'
def IsPolynomialRingsEqPred1370 : Prop := IsComplexAnalyticExistsPred34 → IsFinrankIffPred4 → MatrixLinearNs1632 → IsPolynomialRingsDvdPred → IsProdDvdPred
def IsMonoExistsPred6 (S : WittSubspaceNs1120) : Prop := ∀ g r M (B : CoreArithmeticNs3622 g), MatrixLinearNs2280 B r M ((S.C B.D).θ M) →
  ∃ c, Monotone c ∧ IsPolynomialRingsEqPred334 (B.X r) (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) ((S.C B.D).θ M)) (PolynomialRingsNs272 M ⊥) c
def IsPolynomialRingsEqPred1084 : Prop := IsPolynomialRingsDvdPred4 → IsProdDvdPred → PolynomialRingsNs954 → ArtinGaloisNs3128 → ∀ S, IsArtinGaloisEqPred502 S → IsMonoExistsPred6 S

def IsConvexMeasureNeZeroPred (Q : ∀ (n : ℕ) (D : SchemesCurvesNs262 n) (μ₀ : IsPolynomialRingsEqPred490 n ℂ) (g r : ℕ) (B : CoreArithmeticNs3622 g) (𝔲 : OptimalSubvarieties.Sub r) (_ : CoreArithmeticNs40 D μ₀ r B 𝔲) (_M : ℕ) (κ : Type) [Fintype κ],
    (B.P r → κ → ℂ) → Subgroup (matrixLinearDef_768 n) → Prop) : Prop :=
  IsPolynomialRingsEqPred1054 fun n D μ₀ g r B 𝔲 e => ∀ M (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) Γ, MatrixLinearNs2280 B r M θ → e.IsComplexAnalyticIffPred M Γ → Q n D μ₀ g r B 𝔲 e M _ (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ) Γ
def IsMonoCardLePred2 : Prop := IsConvexMeasureNeZeroPred fun _ D μ₀ _ r B _ e M κ _ Θ Γ => ∀ b (c c' : ℕ → ℕ), ContainsSpecialLinear b → Fintype.card κ ≤ b → Monotone c → Monotone c' →
  (∀ x, x ≤ c x) → ConstantFamily e Θ M Γ c → IsPolynomialRingsEqPred334 (B.X r) Θ (PolynomialRingsNs272 M ⊥) c' → OptimalBound D μ₀ Γ fun δ => c (A 1 (c' (c δ) + b))
def IsMonoExistsPred2 : Prop := IsConvexMeasureNeZeroPred fun _ _ _ _ _ _ _ e M _ _ Θ Γ => ∃ c, Monotone c ∧ ConstantFamily e Θ M Γ c
def IsSubmoduleMemPred16 : Prop := IsConvexMeasureEqPred2 → IsComplexAnalyticExistsPred32 → IsMatrixLinearExistsPred648 → IsPolynomialRingsDvdPred4 → IsMonoCardLePred2 → IsMatrixLinearLtPred70 → IsMonoExistsPred2 → ∀ S, IsMonoExistsPred6 S → IsArtinGaloisExistsPred176
def IsPolynomialRingsLePred64 : Prop := IsPolynomialRingsEqPred1482 → IsMonoCardLePred2 → IsMatrixLinearLtPred70 → OptimalSubvarieties.MatrixLinearNs192.IsPolynomialRingsEqPred342 → ∀ F, PolynomialRingsNs712 F → (∀ R, ContainsSpecialLinear R → F R ≤ ack 10 R) → IsPolynomialRingsExistsPred410 F → IsPolynomialRingsExistsPred502 F → IsPolynomialRingsEqZeroPred6 F → IsMatrixLinearEqZeroPred18
end MixedShimuraBounds
