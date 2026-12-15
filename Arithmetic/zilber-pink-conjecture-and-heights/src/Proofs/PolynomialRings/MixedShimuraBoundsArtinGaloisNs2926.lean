import Proofs.MatrixLinear.MixedShimuraBoundsAbelianHeightsNs252
import Proofs.CoreArithmetic.MixedShimuraSchemesCurvesNs872
import Proofs.ArtinGalois.PureShimuraBoundsArtinGalois144
import Proofs.PolynomialRings.UMatrixLinear486
import Proofs.WittSubspace.ArtinGaloisNs298ConvexMeasureSites

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds
open Matrix PureShimura MixedShimura MixedShimura.CoreArithmeticNs3622 MvPolynomial
open PureShimuraBounds (ContainsSpecialLinear A PolynomialRingsNs712 ArtinGaloisStruct594 IsCombinatoricsGraphLePred60 artinGaloisDef PolynomialRingsNs410 IsArtinGaloisEqPred1018 IsArtinGaloisEqPred1512 ArtinGaloisNs818 MatrixLinearNs1734 ArtinGaloisNs452 ConvexMeasureNs1340)
open ArtinGaloisNs298 (ArtinGaloisNs1916 CoreArithmeticNs1386 TensorLiouvilleUltraNs ArtinGaloisNs3186 IsMvpolyPolyExistsPred66 IsMvpolyPolyNcardExistsPred)
open CoreArithmeticNs1418 (PolynomialRingsNs2300 PolynomialRingsNs232)
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218 CoreArithmeticNs78 ArtinGaloisNs4)
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 IsMvpolyPolyCoeffNeZeroPred ht discrFinrankLogDef_6 ConvexMeasureNs1494 IsAbelianHeightsExistsPred94)

section
variable (S : TensorLiouvilleNs24)
def ArtinGaloisNs2926 (b : ℕ) : Prop := Fintype.card S.κ ≤ b ∧ PolynomialRingsNs410 b S.ζ ∧ (∀ T ∈ S.𝒯, T.card ≤ b) ∧ IsArtinGaloisEqPred1512 b fun x : S.κ → ℂ => ∃ p ∈ S.X, ConvexMeasureNs1122 (S.θ p) x
def PolynomialRingsNs748 {S S' : TensorLiouvilleNs24} (R : S.MatrixLinearNs100 S') (b : ℕ) : Prop :=
  IsArtinGaloisEqPred1512 b fun z : (S.κ → ℂ) × (S'.κ → ℂ) => ∃ p p', R.R p p' ∧ ConvexMeasureNs1122 (S.θ p) z.1 ∧ ConvexMeasureNs1122 (S'.θ p') z.2
def IsMatrixLinearEqPred658 (R : ℕ) (Q : ∀ μ, (Fin μ → ℂ) → ℕ → ℝ → S.A → Prop) : Prop := ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ S.κ) ℤ), CoreArithmeticNs1386 R 𝒢 →
  ∀ a d (H t : ℝ), ∀ p ∈ TensorLiouvilleUltraNs S.X S.θ 𝒢 a, ArtinGaloisNs1916 a d H → ArtinGaloisNs1916 (Sum.elim a (IsMvpolyPolyCoeffNeZeroPred (S.θ p))) d t → ¬ CoreArithmeticNs78 S.X S.θ S.sp (TensorLiouvilleUltraNs S.X S.θ 𝒢 a) p → Q μ a d H p
def IsPolynomialRingsEqPred80 (R c : ℕ) : Prop := IsMatrixLinearEqPred658 S R fun _ a d H p => ArtinGaloisNs1916 (Sum.elim a (IsMvpolyPolyCoeffNeZeroPred (S.θ p))) d ((d + H + 2) ^ c)
def IsPolynomialRingsExistsPred442 (R c : ℕ) : Prop := IsMatrixLinearEqPred658 S R fun _ a d H p => ArtinGaloisNs1916 (Sum.elim a (IsMvpolyPolyCoeffNeZeroPred (S.θ p))) d ((d + H + 2) ^ c) ∨
  ∃ (σ : ℂ ≃+* ℂ) (p' : S.A), (∀ i, σ (a i) = a i) ∧ ArtinGaloisNs4 S.X S.θ σ p p' ∧ S.Id c p'
def IsWittSubspaceExistsPred162 (c : ℕ) : Prop := ∀ p ∈ S.X, ∀ d (t : ℝ), ArtinGaloisNs1916 (IsMvpolyPolyCoeffNeZeroPred (S.θ p)) d t → ∃ N : ℕ, (N : ℝ) ≤ (d + t + 2) ^ c ∧ S.CoreArithmeticNs2664 (S.sp p) N
def IsAbsExistsPred366 (R c : ℕ) : Prop := ∀ e V, 0 < e → e ≤ R → PolynomialRingsNs2300 S.X S.θ Set.univ R V → ∀ (k N : ℕ) (T : Finset S.A), 1 ≤ N →
  (∀ p ∈ T, p ∈ V ∧ S.sd p = k ∧ ∃ N' ≤ N, S.CoreArithmeticNs2664 (S.sp p) N') → (∀ p ∈ T, ∀ q ∈ T, ConvexMeasureNs1122 (S.θ p) (S.θ q) → p = q) →
  c * (N : ℝ) ^ (1 / (e : ℝ)) < T.card → ∃ p ∈ T, CoreArithmeticNs78 S.X S.θ S.sp V p
def IsArtinGaloisExistsPred578 (c : ℕ) : Prop := S.CoreArithmeticNs2664 S.X c ∧ ∀ N, {Z | S.PolynomialRingsNs272 Z ∧ S.CoreArithmeticNs2664 Z N}.ncard ≤ (N + 2) ^ c ∧
  ∀ Z, S.PolynomialRingsNs272 Z → S.CoreArithmeticNs2664 Z N → ArtinGaloisNs3186 S.θ (S.matrixLinearDef_510 Z) ((N + 2) ^ c) Z
def PolynomialRingsStruct440 (F : ℕ → ℕ) (R : ℕ) : Prop := ∃ (J : Type) (S' : J → TensorLiouvilleNs24) (PolynomialRingsNs756 : ∀ j, S.MatrixLinearNs100 (S' j)) (G : ∀ j, S.A → (S' j).A → Prop) (n z : J → ℕ),
  (∀ p ∈ S.X, ∃ j p', z j ≤ R ∧ G j p p') ∧ ∀ j, n j ≤ R ∧ ArtinGaloisNs2926 (S' j) (z j) ∧ PolynomialRingsNs748 (PolynomialRingsNs756 j) (z j) ∧ (∀ R' ≥ z j, IsPolynomialRingsExistsPred442 (S' j) R' (F R')) ∧
    (∀ p p', G j p p' → (PolynomialRingsNs756 j).R p p' ∧ (S' j).sd p' + (PolynomialRingsNs756 j).lam ≤ S.sd p) ∧
    (∀ σ : ℂ ≃+* ℂ, (∀ x, PolynomialRingsNs410 (z j) x → σ x = x) → ∀ p p' p₁ p₁', G j p p' → ArtinGaloisNs4 S.X S.θ σ p p₁ → ArtinGaloisNs4 (S' j).X (S' j).θ σ p' p₁' → G j p₁ p₁') ∧
    ∀ c ≥ z j, ∀ p p', G j p p' → (S' j).Id c p' → ∃ j' p'', n j < n j' ∧ z j' ≤ F c ∧ G j' p p''
end
def ArtinGaloisNs26 : Prop := ∀ F S R, PolynomialRingsNs712 F → ContainsSpecialLinear R → ArtinGaloisNs2926 S R → PolynomialRingsStruct440 S F R → IsPolynomialRingsEqPred80 S R (artinGaloisDef (IsCombinatoricsGraphLePred60 F) R)
def IsWittSubspaceEqPred1366 : Prop := ∀ F S R c, PolynomialRingsNs712 F → ContainsSpecialLinear R → R ≤ c → ArtinGaloisNs2926 S R → IsPolynomialRingsEqPred80 S R c → IsWittSubspaceExistsPred162 S c → (∀ R' ≥ R, IsAbsExistsPred366 S R' (F R')) →
  IsMvpolyPolyExistsPred66 S.X S.θ S.sp S.CoreArithmeticNs2664 R (IsCombinatoricsGraphLePred60 F c)

section
variable {P κ : Type} [Fintype κ] (X : Set P) (θ : P → κ → ℂ) (PolynomialRingsNs272 : Set P → Prop)
def IsNcardAbsLePred30 (ω : ℕ) (V : Set P) : Prop := {W | MatrixLinearNs2372.F.Optimal X (polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 V W}.Finite ∧ {W | MatrixLinearNs2372.F.Optimal X (polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 V W}.ncard ≤ ω ∧
  ∀ W, MatrixLinearNs2372.F.Optimal X (polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 V W → ArtinGaloisNs3186 θ (MatrixLinearNs2372.F.dim X (polynomial_rings_iff_lem_218 θ) W) ω W
def IsMvpolyPolyExistsPred126 (f : ℕ → ℕ) : Prop := ∀ d V, MatrixLinearNs2372.F.Subvariety X (polynomial_rings_iff_lem_218 θ) V → ArtinGaloisNs3186 θ (MatrixLinearNs2372.F.dim X (polynomial_rings_iff_lem_218 θ) V) d V → ∃ Θ : MvPolynomial κ ℂ,
  PolynomialRingsNs232 Set.univ (f d) Θ ∧ (∃ p ∈ V, eval (θ p) Θ ≠ 0) ∧ ∀ W, MatrixLinearNs2372.F.Subvariety X (polynomial_rings_iff_lem_218 θ) W → W ⊆ V →
    MatrixLinearNs2372.F.defect X (polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 W < MatrixLinearNs2372.F.defect X (polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 V → ∀ p ∈ W, eval (θ p) Θ = 0
def IsPolynomialRingsEqPred334 (c : ℕ → ℕ) : Prop := ∀ δ V, PolynomialRingsNs2300 X θ Set.univ δ V → IsNcardAbsLePred30 X θ PolynomialRingsNs272 (c δ) V
structure PolynomialRingsNs922 (CoreArithmeticNs3754 : Set P → Prop) (j s : ℕ) (h_step_hyp_12926 : Set (Fin j → P) → Prop) (h_exists_hyp_290 : (Fin j → P) → Set (Fin j → P)) : Prop where
  sub : ∀ Z, h_step_hyp_12926 Z → MatrixLinearNs2372.F.Subvariety (Set.univ.pi fun _ => X) (polynomial_rings_iff_lem_218 fun p (c : Fin j → κ) => ∏ i, θ (p i) (c i)) Z
  card_le_of_mvpoly_poly_lem_20 : {Z | h_step_hyp_12926 Z}.Countable ∧ ∀ p ∈ Set.univ.pi fun _ => X, IsLeast {Z | h_step_hyp_12926 Z ∧ p ∈ Z} (h_exists_hyp_290 p)
  up : ∀ Y (Z : Fin j → Set P) (p : Fin j → P), CoreArithmeticNs3754 Y → (∀ i, PolynomialRingsNs272 (Z i) ∧ p i ∈ Y ∩ Z i) → ∀ T, IsLeast {T | PolynomialRingsNs272 T ∧ Y ⊆ T} T →
    (∀ i, Z i ⊆ T) → ∃ p' : Fin j → P, (∀ i, p' i ∈ X ∧ ConvexMeasureNs1122 (θ (p i)) (θ (p' i))) ∧ (MatrixLinearNs2372.F.dim (Set.univ.pi fun _ => X)
      (polynomial_rings_iff_lem_218 fun p (c : Fin j → κ) => ∏ i, θ (p i) (c i)) (h_exists_hyp_290 p') : ℤ) ≤ s + ∑ i, ((MatrixLinearNs2372.F.dim X (polynomial_rings_iff_lem_218 θ) (Z i) : ℤ) +
        MatrixLinearNs2372.F.dim X (polynomial_rings_iff_lem_218 θ) Y - MatrixLinearNs2372.F.dim X (polynomial_rings_iff_lem_218 θ) T)
  low : ∀ V Y (p : Fin j → P), MatrixLinearNs2372.F.Subvariety X (polynomial_rings_iff_lem_218 θ) V → IsLeast {Y | CoreArithmeticNs3754 Y ∧ V ⊆ Y} Y → (∀ i, p i ∈ V) →
    (Set.univ.pi fun _ => V) ⊆ h_exists_hyp_290 p → j * MatrixLinearNs2372.F.dim X (polynomial_rings_iff_lem_218 θ) Y ≤ MatrixLinearNs2372.F.dim (Set.univ.pi fun _ => X)
      (polynomial_rings_iff_lem_218 fun p (c : Fin j → κ) => ∏ i, θ (p i) (c i)) (h_exists_hyp_290 p)
end
def ArtinGaloisNs3128 : Prop := ∀ (P κ : Type) [Fintype κ] X (θ : P → κ → ℂ) 𝒯 PolynomialRingsNs272 b f, MatrixLinearNs2372.F.ArtinGaloisNs80 X θ 𝒯 → MatrixLinearNs2372.F.IsAbsExistsPred300 X (polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 → ContainsSpecialLinear b →
  Fintype.card κ ≤ b → ArtinGaloisNs3186 θ (MatrixLinearNs2372.F.dim X (polynomial_rings_iff_lem_218 θ) X) b X → Monotone f → (∀ x, A 1 x ≤ f x) → IsMvpolyPolyExistsPred126 X θ PolynomialRingsNs272 f →
    IsPolynomialRingsEqPred334 X θ PolynomialRingsNs272 fun δ => f^[3 * b + 9] (δ + b)
def PolynomialRingsNs954 : Prop := ∀ (P κ : Type) [Fintype κ] X (θ : P → κ → ℂ) 𝒯 PolynomialRingsNs272 CoreArithmeticNs3754 b (c : ℕ → ℕ), MatrixLinearNs2372.F.ArtinGaloisNs80 X θ 𝒯 → MatrixLinearNs2372.F.IsAbsExistsPred300 X (polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 →
  MatrixLinearNs2372.F.IsAbsExistsPred300 X (polynomial_rings_iff_lem_218 θ) CoreArithmeticNs3754 → (∀ Z, PolynomialRingsNs272 Z → CoreArithmeticNs3754 Z) → ContainsSpecialLinear b → Fintype.card κ ≤ b → Monotone c → (∀ R j, j ≤ R → ∃ h_step_hyp_12926 h_exists_hyp_290, PolynomialRingsNs922 X θ PolynomialRingsNs272 CoreArithmeticNs3754 j b h_step_hyp_12926 h_exists_hyp_290 ∧
    ∀ 𝒢 : Set (MvPolynomial (Fin 0 ⊕ (Fin j → κ)) ℤ), CoreArithmeticNs1386 R 𝒢 → IsNcardAbsLePred30 (Set.univ.pi fun _ => X) (fun p (c : Fin j → κ) => ∏ i, θ (p i) (c i)) h_step_hyp_12926 (c R)
      (TensorLiouvilleUltraNs (Set.univ.pi fun _ => X) (fun p (c : Fin j → κ) => ∏ i, θ (p i) (c i)) 𝒢 0)) → IsMvpolyPolyExistsPred126 X θ PolynomialRingsNs272 fun d => A 3 (c (A 3 (d + b)) + d + b)

variable (F : ℕ → ℕ) (S : WittSubspaceNs1120)
def MatrixLinearNs2200 {g : ℕ} (B : CoreArithmeticNs3622 g) (R : ℕ) : Prop := ArtinGaloisNs818 B.D R ∧ ArtinGaloisNs818 B.CoreArithmeticNs3580 R ∧ ArtinGaloisNs818 B.E R ∧ ∀ i, MatrixLinearNs1734 R (B.ρ (Pi.single i 1))
def CombinatoricsGraphNs938 {g M : ℕ} (a : MatrixLinearNs1568 g M) (R : ℕ) : Prop := ArtinGaloisNs298.ArtinGaloisNs1154 a.𝒟 R ∧ MatrixLinearNs2200 a.B R
def ArtinGaloisNs2186 (k : ℕ) (Q : ∀ g M (a : MatrixLinearNs1568 g M), CoreArithmeticNs1898 S a → ℕ → Prop) : Prop := ∀ g M, ArtinGaloisNs298.ConvexMeasureSitesNs k g M → ∀ a f R, CombinatoricsGraphNs938 a R → Q g M a f R
def IsIdealPrimeExistsPred32 : Prop := ∀ g M, ArtinGaloisNs298.ConvexMeasureSitesNs 9 g M → ∀ a : MatrixLinearNs1568 g M, ∃ f : CoreArithmeticNs1898 S a, ∀ R, CombinatoricsGraphNs938 a R → ArtinGaloisNs2926 f.coreArithmeticDef_62 (F R)
def IsPolynomialRingsExistsPred346 : Prop := ∀ g (D : PolynomialRingsNs280) R, g ≤ R → ArtinGaloisNs818 D R → ∃ B : CoreArithmeticNs3622 g, B.D = D ∧ MatrixLinearNs2200 B (F R)
def IsNcardAbsExistsPred44 : Prop := ArtinGaloisNs2186 S 6 fun g M a _ R => ∀ (e : ℕ) (β : Type) (N : ℕ) (T : Finset (a.B.P a.r)) (l : a.B.P a.r → a.B.L a.r)
  (f : β → MvPolynomial (OptimalSubvarieties.tensorLiouvilleDef_74 g a.r M × Fin ((S.C a.B.D).r M)) ℂ), 0 < e → e ≤ R → 1 ≤ N → (∀ k, PolynomialRingsNs232 Set.univ R (f k)) →
  (∀ p ∈ T, ArtinGaloisNs298.IsAbsLePred72 p.1 ∧ ConvexMeasureNs1340 a.B.D R p.2 ∧ ConvexMeasureNs1540 (l p) p ∧ MatrixLinearNs466 (l p) N ∧ ∀ k, eval (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) ((S.C a.B.D).θ M) p) (f k) = 0) →
  F R * (N : ℝ) ^ (1 / (e : ℝ)) < T.card → ∃ p ∈ T, ∃ p' ∈ T, ∃ β' : ℂ → a.B.P a.r, ArtinGaloisNs2220 β' ∧ β' 0 = p ∧ p ∈ submoduleAbsDef (l p') p' ∧
    (∀ t ∈ Metric.ball (0 : ℂ) 1, ∀ k, eval (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) ((S.C a.B.D).θ M) (β' t)) (f k) = 0) ∧
    ∀ k, ArtinGaloisNs1668 k p → (∀ t ∈ Metric.ball (0 : ℂ) 1, β' t ∈ submoduleAbsDef k p) → MatrixLinearNs2372.IsMvpolyPolyMatrixExistsPred142 (1 + finrankDef_12 (k ⊓ l p') p) fun t => diff_deriv_eq_lem (β' t)
def IsWittSubspaceExistsPred30 : Prop := ArtinGaloisNs2186 S 7 fun _ _ a f R => IsAbsExistsPred366 f.coreArithmeticDef_62 R (F R) ∧ ∀ e V, 0 < e → e ≤ R → PolynomialRingsNs2300 f.coreArithmeticDef_62.X f.coreArithmeticDef_62.θ Set.univ R V → ∀ s ∈ a.B.X a.r,
  ∀ (k : ℕ) (N : ℝ) (T : Finset (a.B.P a.r)), 1 ≤ N →
    (∀ p ∈ T, p ∈ V ∧ f.coreArithmeticDef_62.sd p = k ∧ OptimalSubvarieties.MatrixLinearNs1842.IsCoreArithmeticExistsPred424 a.𝔲 N s.1 p.1 ∧ CoreArithmeticNs1070 a.B.E N (a.B.IsMatrixLinearLePred p) (a.B.IsMatrixLinearLePred s)) →
    (∀ p ∈ T, ∀ q ∈ T, ConvexMeasureNs1122 (a.θ S p) (a.θ S q) → p = q) → F R * N ^ (1 / (e : ℝ)) < T.card → ∃ p ∈ T, CoreArithmeticNs78 f.coreArithmeticDef_62.X f.coreArithmeticDef_62.θ f.coreArithmeticDef_62.sp V p
def IsArtinGaloisExistsPred248 : Prop := ArtinGaloisNs2186 S 7 fun _ _ _ f R => IsArtinGaloisExistsPred578 f.coreArithmeticDef_62 (F R)
def IsPolynomialRingsExistsPred490 : Prop := ArtinGaloisNs2186 S 8 fun g M a _ R => ∀ (l : a.B.L a.r) x, ConvexMeasureNs1540 l x → MatrixLinearNs466 l R →
  IsArtinGaloisEqPred1512 (F R) fun z : OptimalSubvarieties.tensorLiouvilleDef_74 g a.r M × Fin ((S.C a.B.D).r M) → ℂ => ∃ p ∈ abelian_heights_le_lem_94 M (submoduleAbsDef l x), ConvexMeasureNs1122 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) ((S.C a.B.D).θ M) p) z
def IsPolynomialRingsEqPred850 : Prop := ArtinGaloisNs2186 S 8 fun _ _ a f R => IsArtinGaloisEqPred1512 (F R) fun z : (f.coreArithmeticDef_62.κ → ℂ) × (Fin ((S.C a.B.E).r 3) → ℂ) => ∃ p ∈ a.B.X a.r, ConvexMeasureNs1122 (a.θ S p) z.1 ∧
  ConvexMeasureNs1122 ((S.C a.B.E).θ 3 (a.B.IsMatrixLinearLePred p)) z.2
def IsWittSubspaceExistsPred94 : Prop := ∀ D R, ArtinGaloisNs818 D R → ∀ A : ℝ, 2 ≤ A → ∀ y y' (k : AlgClosureLoc10) [NumberField k] ξ, IsArtinGaloisEqPred1890 (S.C D) y k ξ → (S.C D).ArtinGaloisNs846 k y' →
  H.ConvexMeasurePermNs D y (A ^ F R) ∨ ConvexMeasureNs1494 k (fun O => H.ArtinGaloisNs2700 (S.C D) y O ∨
    (IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred ((S.C D).θ 3 y)) (IsMvpolyPolyCoeffNeZeroPred ((S.C D).θ 3 y')) O ∧ y' ∉ PureShimura.abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) {y})) (ht ξ / A + A ^ F R)
def IsAbelianHeightsEqPred618 : Prop := ∀ D R, ArtinGaloisNs818 D R → ∀ y (k : AlgClosureLoc10) [NumberField k] ξ (t : ℝ), IsArtinGaloisEqPred1890 (S.C D) y k ξ →
  ConvexMeasureNs1494 k (H.ArtinGaloisNs2700 (S.C D) y) t → ht ξ ≤ F R * (discrFinrankLogDef_6 k + t + (Module.finrank ℚ k : ℝ) ^ 2)
def IsFinrankLePred74 : Prop := ∀ D R, ArtinGaloisNs818 D R → ∀ A : ℝ, 2 ≤ A → ∀ y y' (k₀ k : AlgClosureLoc10) [NumberField k₀] [NumberField k],
  (S.C D).ArtinGaloisNs846 k₀ y → k₀ ≤ k → (S.C D).ArtinGaloisNs846 k y' → CoreArithmeticNs1070 D (A ^ F R) y y' ∨
    ConvexMeasureNs1494 k (IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred ((S.C D).θ 3 y)) (IsMvpolyPolyCoeffNeZeroPred ((S.C D).θ 3 y'))) (discrFinrankLogDef_6 k₀ / A + (A + Module.finrank ℚ k) ^ F R)
def IsArtinGaloisEqPred492 : Prop := ∀ F S, ArtinGaloisStruct594 F → PureShimuraBounds.ExplicitInequalities F S → IsWittSubspaceExistsPred94 F S → IsAbelianHeightsEqPred618 F S → PureShimuraBounds.ComplexAnalyticNs108 (IsCombinatoricsGraphLePred60 F) S
def IsMvpolyPolyExistsPred232 : Prop := ArtinGaloisNs2186 S 8 fun _ _ _ f R => IsPolynomialRingsExistsPred442 f.coreArithmeticDef_62 R (F R)
def IsAbelianHeightsLePred10 : Prop := ArtinGaloisNs2186 S 8 fun _ _ _ f R => IsWittSubspaceExistsPred162 f.coreArithmeticDef_62 (F R)
def IsPolynomialRingsEqPred1100 : Prop := ArtinGaloisNs2186 S 9 fun _ _ _ f R => PolynomialRingsStruct440 f.coreArithmeticDef_62 F (F R)
def IsWittSubspaceEqPred242 : Prop := ArtinGaloisNs2186 S 9 fun _ _ _ f R => IsMvpolyPolyNcardExistsPred f.coreArithmeticDef_62.X f.coreArithmeticDef_62.θ f.coreArithmeticDef_62.PolynomialRingsNs272 f.coreArithmeticDef_62.CoreArithmeticNs2664 R (F R)
def IsPolynomialRingsEqPred342 : Prop := ArtinGaloisNs2186 S 9 fun _ _ a f R => a.𝔲 = ⊥ → IsPolynomialRingsEqPred334 f.coreArithmeticDef_62.X f.coreArithmeticDef_62.θ f.coreArithmeticDef_62.PolynomialRingsNs272 fun δ => F (δ + R)
def IsMonoExistsPred12 : Prop := IsArtinGaloisDvdPred2 S fun _ r M 𝔲 B _ _ θ => 𝔲 = ⊥ → ∃ c, Monotone c ∧ IsPolynomialRingsEqPred334 (B.X r) θ (PolynomialRingsNs272 M 𝔲) c

section
variable {n g r : ℕ} {D : SchemesCurvesNs262 n} {μ₀ : IsPolynomialRingsEqPred490 n ℂ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} (e : CoreArithmeticNs40 D μ₀ r B 𝔲)
def IsMatrixExistsPred86 (R : ℕ) : Prop := ConvexMeasurePermNs D R ∧ g + r ≤ R ∧ MatrixLinearNs2200 B R ∧ MatrixLinearNs1734 R e.α ∧ (∀ i, MatrixLinearNs1734 R (e.ρ (Pi.single i 1))) ∧ OptimalSubvarieties.MatrixLinearNs1724 𝔲 R
def ConstantFamily {κ : Type} (θ : B.P r → κ → ℂ) (M : ℕ) (Γ : Subgroup (matrixLinearDef_768 n)) (c : ℕ → ℕ) : Prop := ∀ δ,
  (∀ V, CutOutInWeight D.IsWittSubspaceLePred2 μ₀ Γ δ V → PolynomialRingsNs2300 (B.X r) θ Set.univ (c δ) (abelian_heights_le_lem_94 M (e.σ '' V))) ∧
  ∀ Z, PolynomialRingsNs2300 (B.X r) θ Set.univ δ Z → CutOutInWeight D.IsWittSubspaceLePred2 μ₀ Γ (c δ) {μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ | e.σ μ ∈ Z}
end
def IsCardSumExistsPred10 : Prop := ComplexAnalyticNs36 fun _ D μ₀ => ∀ R, ContainsSpecialLinear R → ConvexMeasurePermNs D R → ∃ (g r : ℕ) (B : CoreArithmeticNs3622 g) (𝔲 : OptimalSubvarieties.Sub r) (e : CoreArithmeticNs40 D μ₀ r B 𝔲), IsMatrixExistsPred86 e (F R)
def IsPolynomialRingsExistsPred502 : Prop := IsPolynomialRingsEqPred1054 fun _ D μ₀ _ _ _ _ e => ∀ R, IsMatrixExistsPred86 e R → ∀ M, 0 < M → (F R).factorial ∣ M → ∃ Γ, e.IsComplexAnalyticIffPred M Γ ∧ WittSubspaceNs16 D μ₀ Γ (F (R + M))
def IsPolynomialRingsLePred144 : Prop := IsPolynomialRingsEqPred1054 fun _ _ _ g _ B _ e => ∀ R M Γ, IsMatrixExistsPred86 e R → ArtinGaloisNs298.ConvexMeasureSitesNs 9 g M → M ≤ R → e.IsComplexAnalyticIffPred M Γ →
  ConstantFamily e (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) ((S.C B.D).θ M)) M Γ fun δ => F (δ + R)
def IsMonoExistsPred : Prop := IsPolynomialRingsEqPred1054 fun _ _ _ _ _ B _ e => MatrixLinearNs2372.ConvexMeasureNs412 fun M => 3 ∣ M → ∀ Γ, e.IsComplexAnalyticIffPred M Γ → ∃ c, Monotone c ∧
  ConstantFamily e (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) ((S.C B.D).θ M)) M Γ c
def IsMatrixLinearEventuallyPred20 : Prop := ComplexAnalyticNs36 fun _ D μ₀ => ∀ Γ C, MixedShimura.SchemesCurvesGaloisNs D μ₀ Γ → OptimalBound D.IsWittSubspaceLePred2 μ₀ Γ C → OptimalBound D μ₀ Γ C
def IsMatrixLinearLtPred70 : Prop := ComplexAnalyticNs36 fun _ D μ₀ => ∀ Λ Γ R (C : ℕ → ℕ), ContainsSpecialLinear R → ConvexMeasurePermNs D R → WittSubspaceNs16 D μ₀ Λ R → WittSubspaceNs16 D μ₀ Γ R → Monotone C →
  OptimalBound D μ₀ Λ C → OptimalBound D μ₀ Γ fun δ => A 1 (C (A 1 (δ + R)) + R)
def IsMatrixLinearEqPred862 : Prop := IsMatrixLinearEventuallyPred20 → IsMatrixLinearLtPred70 → ∀ F S, ArtinGaloisStruct594 F → (∀ R, ContainsSpecialLinear R → F R ≤ ack 21 R) → IsIdealPrimeExistsPred32 F S → IsCardSumExistsPred10 F → IsPolynomialRingsExistsPred502 F → IsPolynomialRingsLePred144 F S → IsPolynomialRingsEqPred342 F S → EffectiveBound
def IsPolynomialRingsExistsPred410 : Prop := ComplexAnalyticNs36 fun _ D μ₀ => ∀ R, ContainsSpecialLinear R → ConvexMeasurePermNs D R →
  (∀ x ∈ matrixLinearDef_1292 D.L D.w ℚ 0, (∀ v ∈ matrixLinearDef_1292 D.L D.w ℚ 1 ∪ matrixLinearDef_1292 D.L D.w ℚ 2, ad D.L ℚ x *ᵥ v = 0) → x = 0) →
    ∃ (g r : ℕ) (B : CoreArithmeticNs3622 g) (𝔲 : OptimalSubvarieties.Sub r) (e : CoreArithmeticNs40 D μ₀ r B 𝔲), B.D.n = 0 ∧ IsMatrixExistsPred86 e (F R)
def IsPolynomialRingsEqZeroPred6 : Prop := IsPolynomialRingsEqPred1054 fun _ _ _ g _ B _ e => B.D.n = 0 → ∀ R M Γ, IsMatrixExistsPred86 e R → ArtinGaloisNs298.ConvexMeasureSitesNs 9 g M → M ≤ R → e.IsComplexAnalyticIffPred M Γ →
  ConstantFamily e (fun x => OptimalSubvarieties.co M x.1) M Γ fun δ => F (δ + R)
def IsPolynomialRingsLePred150 : Prop := IsMatrixLinearEventuallyPred20 → IsMatrixLinearLtPred70 → ∀ F, PolynomialRingsNs712 F → (∀ R, ContainsSpecialLinear R → F R ≤ ack 10 R) → IsPolynomialRingsExistsPred410 F → IsPolynomialRingsExistsPred502 F → IsPolynomialRingsEqZeroPred6 F → IsMatrixLinearEqZeroPred18
def ArtinGaloisStruct82 : Prop := IsMatrixLinearEventuallyPred20 → IsMatrixLinearLtPred70 → ∀ S, IsMonoExistsPred S → IsMonoExistsPred12 S → IsArtinGaloisExistsPred176
end MixedShimuraBounds
