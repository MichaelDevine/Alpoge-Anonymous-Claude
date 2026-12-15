import Proofs.CoreArithmetic.CoreArithmeticNs1418InjCardAbs
import Proofs.PolynomialRings.CoreArithmeticNs1418SchemesCurvesNs450
import Proofs.MatrixLinear.OptimalSubvarietiesEuclideanPlaneR2
import Proofs.ArtinGalois.MatrixLinearNs1842ArtinGaloisNs1188

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298
open MatrixLinearNs2372 OptimalSubvarieties Matrix Complex MvPolynomial
open CoreArithmeticNs1418 (ContainsSpecialLinear E absDef_436)
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 ht discrFinrankLogDef_6 ConvexMeasureNs1494 IsAbelianHeightsExistsPred94 IsMvpolyPolyCoeffNeZeroPred PolynomialRingsNs1702 MatrixLinearNs1586 IsCoreArithmeticMemPred42 WittSubspaceNs24 IsCoreArithmeticExistsPred424 IsCoreArithmeticExistsPred482 PolynomialRingsNs2078 MatrixLinearSizeNs)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def ConvexMeasureSitesNs (k g M : ℕ) : Prop := 0 < M ∧ (E k (g + 65536)).factorial ∣ M
structure MvpolyPolyExpStruct6 (g M b : ℕ) : Prop where
  pure : CoreArithmeticNs1418.PolynomialRingsNs1342 g M b ∧ CoreArithmeticNs1418.PolynomialRingsNs1464 g M b
  good : OptimalSubvarieties.CoreArithmeticNs3170 g M (1 / N.zmodZmodDef g) (IsCoreArithmeticIffPred24 g M)
  low : ∀ τ : ArtinGaloisNs1088 g, CombinatoricsGraphNs10 (1 / N.zmodZmodDef g) τ → ∀ y, Real.exp (-(b * (1 + sumDef_590 τ))) ≤ ‖convex_measure_eq_lem_120 M τ y‖ ∧ ‖convex_measure_eq_lem_120 M τ y‖ ≤ b
  rel : ∀ (f : Option (MatrixLinearNs1428.complexAnalyticDef_106 g) → MatrixLinearNs1568 g M) (c : Fin (g + 2) → MatrixLinearNs1568 g M), ∃ P : MvPolynomial (Option (MatrixLinearNs1428.complexAnalyticDef_106 g) ⊕ Fin (g + 2)) ℤ,
    P ≠ 0 ∧ CurveReduction.MatrixLinearNs1270 P b (2 ^ b) ∧ ∀ τ ∈ absDef_314 g, ∀ (z : Fin g → ℂ) (s s' : ℂ),
      aeval (Sum.elim (fun i => s * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ (f i)) fun j => s' * MatrixLinearSizeNs M τ (c j) z) P = 0
def IsWittSubspaceEqPred1046 : Prop := ∀ g M, ConvexMeasureSitesNs 6 g M → MvpolyPolyExpStruct6 g M (E 95 M)
def CombinatoricsGraphNs938 (g r M R : ℕ) : Prop := E 95 M ≤ R ∧ g + r ≤ R
def ArtinGaloisNs1154 {M : ℕ} {𝔲 : Sub r} (D : TensorLiouvilleNs16 g r M 𝔲) (R : ℕ) : Prop :=
  CombinatoricsGraphNs938 g r M R ∧ D.n ≤ R ∧ (∀ i, (D.α i).degree ≤ R) ∧ MatrixLinearNs1724 𝔲 R
def IsWittSubspaceEqPred1076 (k : ℕ) (P : ∀ (g r M : ℕ) (𝔲 : Sub r), TensorLiouvilleNs16 g r M 𝔲 → ℕ → Prop) : Prop :=
  ∀ g M, ConvexMeasureSitesNs k g M → ∀ r 𝔲 D R, ArtinGaloisNs1154 D R → P g r M 𝔲 D R

def ArtinGaloisNs1916 {ι : Type} [Fintype ι] (x : ι → ℂ) (d : ℕ) (t : ℝ) : Prop := ∃ (k : AlgClosureLoc10) (_ : NumberField k) (y : ι → k),
  Module.finrank ℚ k ≤ d ∧ (∀ i, (y i : ℂ) = x i) ∧ ht y ≤ t
def CoreArithmeticNs1386 {μ κ : Type} (R : ℕ) (𝒢 : Set (MvPolynomial (μ ⊕ κ) ℤ)) : Prop :=
  ∀ F ∈ 𝒢, CurveReduction.MatrixLinearNs1270 F R (2 ^ R) ∧ ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k
def TensorLiouvilleUltraNs {A μ κ : Type} (X : Set A) (θ : A → κ → ℂ) (𝒢 : Set (MvPolynomial (μ ⊕ κ) ℤ)) (a : μ → ℂ) : Set A :=
  {p ∈ X | ∀ F ∈ 𝒢, aeval (Sum.elim a (θ p)) F = 0}
def ArtinGaloisNs3186 {A κ : Type} (θ : A → κ → ℂ) (w ω : ℕ) (W : Set A) : Prop := ∀ c : Fin (w + 2) → κ,
  ∃ P : MvPolynomial (Fin (w + 2)) ℂ, P ≠ 0 ∧ CoreArithmeticNs1418.PolynomialRingsNs232 Set.univ ω P ∧ ∀ p ∈ W, eval (θ p ∘ c) P = 0

def IsArtinGaloisPropPred116 {σ : Type} (R : ℕ) (S : σ → ℂ) (q : Ideal (MvPolynomial σ ℂ)) : Prop := q.IsPrime ∧ (∀ P ∈ q, eval S P = 0) ∧
  ∀ f : MvPolynomial σ ℤ, CurveReduction.MatrixLinearNs1270 f R (2 ^ R) → aeval S f = 0 → map (Int.castRingHom ℂ) f ∈ q
def CoreArithmeticNs2920 : Prop := ∀ (α β : Type) [Fintype α] [Fintype β] (R : ℕ), ContainsSpecialLinear R → Fintype.card α ≤ R → Fintype.card β ≤ R →
  ∀ (a : α → ℂ) (b : β → ℂ) q', IsArtinGaloisPropPred116 (E 2 R) a q' → ∃ q, IsArtinGaloisPropPred116 R (Sum.elim a b) q ∧ ∀ P, rename Sum.inl P ∈ q ↔ P ∈ q'
def CardStruct2 : Prop := ∀ (α β γ : Type) [Fintype α] [Fintype β] [Fintype γ] (R : ℕ), ContainsSpecialLinear R → Fintype.card α ≤ R →
  Fintype.card β ≤ R → Fintype.card γ ≤ R → ∀ (a : α → ℂ) (b : β → ℂ) (e : γ → β) d (H : ℝ), ArtinGaloisNs1916 a d H →
  (∀ q, IsArtinGaloisPropPred116 R (Sum.elim a b) q → (∀ i, X (.inl i) - C (a i) ∈ q) → ∀ j, X (.inr (e j)) - C (b (e j)) ∈ q) →
    ArtinGaloisNs1916 (Sum.elim a (b ∘ e)) (E 4 R * d) (E 4 R * (H + 1))
def IsMvpolyPolyExistsPred112 : Prop := ∀ g M, ConvexMeasureSitesNs 6 g M → ∀ r R, CombinatoricsGraphNs938 g r M R → ∀ c₀ : tensorLiouvilleDef_74 g r M, ∃ 𝓔 : Finset (MvPolynomial (Option (tensorLiouvilleDef_74 g r M)) ℤ),
  (∀ f ∈ 𝓔, CurveReduction.MatrixLinearNs1270 f (E 9 R) (2 ^ E 9 R) ∧ ∀ T ∈ absDef_574 g r, OptimalSubvarieties.co M T c₀ ≠ 0 →
    aeval (fun o : Option (tensorLiouvilleDef_74 g r M) => o.elim (MatrixLinearNs1842.hasDerivDef_8 M) (F.linear_recurrence_le_lem (OptimalSubvarieties.co M) c₀ T)) f = 0) ∧
  ∀ x : tensorLiouvilleDef_74 g r M → ℂ, (∀ f ∈ 𝓔, aeval (fun o : Option (tensorLiouvilleDef_74 g r M) => o.elim (MatrixLinearNs1842.hasDerivDef_8 M) x) f = 0) → MatrixLinearNs2764 (IsCoreArithmeticIffPred24 g M) x →
    ∃ T ∈ absDef_574 g r, OptimalSubvarieties.co M T c₀ ≠ 0 ∧ F.linear_recurrence_le_lem (OptimalSubvarieties.co M) c₀ T = x

def IsAbsLePred72 (T : ArtinGaloisNs1088 (g + r)) : Prop := T ∈ absDef_574 g r ∧ N.IsMatrixAbsExistsPred18 (tau_2 T) ∧ (∀ i j, |polynomial_rings_eq_lem_2610 T i j| ≤ 1) ∧ ∀ i j, |(matrixLinearDef_1370 T i j).re| ≤ 1
def MatrixLinearExpansionNs (b : ℕ) (T : ArtinGaloisNs1088 (g + r)) : Prop := T ∈ absDef_574 g r ∧ ∃ T₀, IsAbsLePred72 T₀ ∧ ∀ i j, ‖T i j - T₀ i j‖ ≤ 1 / b
def IsMvpolyPolyTotDegEqZeroPred : Prop := ∀ g M, ConvexMeasureSitesNs 6 g M → ∀ r R, CombinatoricsGraphNs938 g r M R → ∀ (δ e : ℕ) (ι L β : Type) [Fintype ι] (Y : ℝ)
  (S : Finset (ArtinGaloisNs1088 (g + r))) (v : ArtinGaloisNs1088 (g + r) → ι → ℤ) (f : β → MvPolynomial (tensorLiouvilleDef_74 g r M) ℂ)
  (Q : L → MvPolynomial (ι ⊕ EuclideanPlaneR2 (g + r)) ℂ), 0 < e → 1 ≤ Y → (∀ k, CoreArithmeticNs1418.PolynomialRingsNs232 Set.univ δ (f k)) →
  (∀ l, (Q l).totalDegree ≤ δ) → (∀ p ∈ S, MatrixLinearExpansionNs R p ∧ (∀ k, eval (OptimalSubvarieties.co M p) (f k) = 0) ∧
    (∀ l, eval (Sum.elim (fun i => (v p i : ℂ)) (matrix_linear_eq_lem_166 p)) (Q l) = 0) ∧ ∀ i, |(v p i : ℝ)| ≤ Y) →
  absDef_436 (Fintype.card ι + 40) (δ + e + Fintype.card ι + E 9 R) * Y ^ (1 / (e : ℝ)) < S.card →
  ∃ p ∈ S, ∃ p' ∈ S, ∃ (T : ℂ → ArtinGaloisNs1088 (g + r)) (d : ℂ → ι → ℂ), IsTensorLiouvilleMemPred8 T ∧ ComplexAnalyticNs154 d ∧ T 0 = p ∧
    (d 0 = fun i => (v p' i : ℂ)) ∧ IsMvpolyPolyMatrixExistsPred142 1 d ∧ (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ p) ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, (∀ k, eval (OptimalSubvarieties.co M (T t)) (f k) = 0) ∧ ∀ l, eval (Sum.elim (d t) (matrix_linear_eq_lem_166 (T t))) (Q l) = 0

def IsWittSubspaceExistsPred30 : Prop := IsWittSubspaceEqPred1076 7 fun g r _ _ D R => ∀ (g₁ r₁ e : ℕ) V, g₁ ≤ g → r₁ ≤ r → 0 < e → e ≤ R →
  CoreArithmeticNs1418.PolynomialRingsNs2300 (absDef_574 g r) D.θ Set.univ R V → ∀ s ∈ absDef_574 g₁ r₁, ∀ (k N : ℕ) (S : Finset (ArtinGaloisNs1088 (g + r))), 1 ≤ N →
    (∀ p ∈ S, p ∈ V ∧ F.dim (absDef_574 g r) D.polynomial_rings_iff_lem_218 (D.coreArithmeticDef_62 p) = k ∧ ∃ 𝔥, OptimalSubvarieties.ConvexMeasureNs1540 𝔥 (zmodDef_96 s p) ∧ MatrixLinearNs466 𝔥 N ∧
      ∀ T ∈ absDef_574 g r, OptimalSubvarieties.ConvexMeasureNs1540 𝔥 (zmodDef_96 s T) → T ∈ D.coreArithmeticDef_62 p) →
    (∀ p ∈ S, ∀ q ∈ S, ConvexMeasureNs1122 (D.θ p) (D.θ q) → p = q) → E 30 R * (N : ℝ) ^ (1 / (e : ℝ)) < S.card → ∃ p ∈ S, D.CoreArithmeticNs78 V p
def IsMvpolyPolyFinrankLePred4 : Prop := IsWittSubspaceEqPred1076 7 fun g r M 𝔲 D R => ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ), CoreArithmeticNs1386 R 𝒢 →
  ∀ (k k₁ : AlgClosureLoc10) [NumberField k] [NumberField k₁] (a : Fin μ → k), ∀ T ∈ TensorLiouvilleUltraNs (absDef_574 g r) D.θ 𝒢 fun i => (a i : ℂ),
    ∀ y (t : ℝ), MatrixLinearNs1842.hasDerivDef_8 M ∈ k → (∀ i, IsMvpolyPolyCoeffNeZeroPred (D.θ T) i ∈ k) → PolynomialRingsNs1702 M T k₁ y → MatrixLinearNs1586 M 𝔲 T →
      IsCoreArithmeticMemPred42 𝔲 (TensorLiouvilleUltraNs (absDef_574 g r) D.θ 𝒢 fun i => (a i : ℂ)) T → ConvexMeasureNs1494 k (WittSubspaceNs24 M 𝔲 T) t →
      ht y ≤ E 30 R * (discrFinrankLogDef_6 k + t + Module.finrank ℚ k + ht a)
def IsWittSubspaceExistsPred94 : Prop := ∀ g M, ConvexMeasureSitesNs 8 g M → ∀ r R, CombinatoricsGraphNs938 g r M R → ∃ c ≤ E 130 R, ∀ A : ℝ, 2 ≤ A → ∀ R' : ℕ, R ≤ R' → A ≤ R' →
  ∀ (𝔲 : Sub r) (T T' : ArtinGaloisNs1088 (g + r)) (k : AlgClosureLoc10) [NumberField k] y y', PolynomialRingsNs2078 𝔲 → PolynomialRingsNs1702 M T k y → PolynomialRingsNs1702 M T' k y' →
    (ConvexMeasureNs1494 k (IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T)) (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T'))) (ht y / A + A ^ c) ∨ IsCoreArithmeticExistsPred424 𝔲 (A ^ c) T T') ∧
    (ConvexMeasureNs1494 k (fun O => IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T)) (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T')) O ∧
      (T' ∉ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) T) ∨ WittSubspaceNs24 M 𝔲 T' O)) (ht y / A + A ^ c) ∨ IsCoreArithmeticExistsPred482 𝔲 (E 170 R') T')
def IsFinrankExistsPred20 : Prop := ∀ g M, ConvexMeasureSitesNs 7 g M → ∀ r R, CombinatoricsGraphNs938 g r M R → ∀ (T : ArtinGaloisNs1088 (g + r)) (k : AlgClosureLoc10) [NumberField k] y, PolynomialRingsNs1702 M T k y →
  ∃ (𝔥 : Lie (g + r)) (N : ℕ), OptimalSubvarieties.ConvexMeasureNs1540 𝔥 T ∧ (∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A * B - B * A ∈ OptimalSubvarieties.submoduleDef_14 T) ∧ MatrixLinearNs466 𝔥 N ∧
    (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ E 40 R
def IsWittSubspaceExistsPred162 : Prop := IsWittSubspaceEqPred1076 7 fun g r _ _ D R => ∀ p ∈ absDef_574 g r, ∀ d (t : ℝ), ArtinGaloisNs1916 (IsMvpolyPolyCoeffNeZeroPred (D.θ p)) d t →
  ∃ N : ℕ, (N : ℝ) ≤ (d + t + 2) ^ E 45 R ∧ D.CoreArithmeticNs2664 (D.coreArithmeticDef_62 p) N
def IsMvpolyPolyExistsPred232 : Prop := IsWittSubspaceEqPred1076 8 fun g r M 𝔲 D R => ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ), CoreArithmeticNs1386 R 𝒢 →
  ∀ a d (H t : ℝ), ∀ p ∈ TensorLiouvilleUltraNs (absDef_574 g r) D.θ 𝒢 a, ArtinGaloisNs1916 a d H → ArtinGaloisNs1916 (Sum.elim a (IsMvpolyPolyCoeffNeZeroPred (D.θ p))) d t →
    ¬ D.CoreArithmeticNs78 (TensorLiouvilleUltraNs (absDef_574 g r) D.θ 𝒢 a) p → ArtinGaloisNs1916 (Sum.elim a (IsMvpolyPolyCoeffNeZeroPred (D.θ p))) d ((d + H + 2) ^ E 350 R) ∨
      ∃ (σ : ℂ ≃+* ℂ) (p' : ArtinGaloisNs1088 (g + r)) (𝔫 : Lie (g + r)), (∀ i, σ (a i) = a i) ∧ σ (hasDerivDef_8 M) = hasDerivDef_8 M ∧
        F.ArtinGaloisNs4 (absDef_574 g r) D.θ σ p p' ∧ OptimalSubvarieties.ArtinGaloisNs1668 𝔫 p' ∧ subsetEqualIndicator g 𝔲 ≤ 𝔫 ∧ OptimalSubvarieties.submoduleAbsDef 𝔫 p' ⊆ OptimalSubvarieties.submoduleAbsDef (tensorLiouvilleDef_70 𝔲 p') p' ∧
        Module.finrank ℚ 𝔲 < OptimalSubvarieties.finrankDef_12 𝔫 p' ∧ MatrixLinearNs466 𝔫 (E 350 R)
def IsWittSubspaceEqPred1548 : Prop := IsWittSubspaceExistsPred30 → IsMvpolyPolyFinrankLePred4 → IsWittSubspaceExistsPred94 → IsMvpolyPolyExistsPred232
def IsSubmoduleExistsPred24 : Prop := ∀ g M, ConvexMeasureSitesNs 6 g M → ∀ r R, CombinatoricsGraphNs938 g r M R → ∀ (𝔲 : Sub r) (𝔫 : Lie (g + r)) T, OptimalSubvarieties.ArtinGaloisNs1668 𝔫 T → subsetEqualIndicator g 𝔲 ≤ 𝔫 → MatrixLinearNs466 𝔫 R →
  ∃ (𝔮 𝔟 val_fld_1926 : Lie (g + r)) (val_fld_1400 : Sub r) (D₁ : TensorLiouvilleNs16 g r M val_fld_1400) (γ : IsMultiplicativeSpectrumPoint (g + r)), OptimalSubvarieties.ConvexMeasureNs1540 𝔮 T ∧ subsetEqualIndicator g 𝔲 ≤ 𝔟 ∧
    OptimalSubvarieties.submoduleAbsDef 𝔟 T = OptimalSubvarieties.submoduleAbsDef 𝔫 T ∧ ConvexMeasureNs80 𝔮 𝔟 val_fld_1926 val_fld_1400 ∧ ArtinGaloisNs1154 D₁ (E 20 R) ∧ MatrixLinearNs1276 γ ∧
    ∀ 𝔩 ∈ ({𝔮, 𝔟, val_fld_1926} : Set (Lie (g + r))), ∃ h_step_hyp_27536, CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ.1) 𝔩 h_step_hyp_27536 ∧ MatrixLinearNs1724 h_step_hyp_27536.toSubmodule (E 20 R)

def IsNcardAbsLePred32 : Prop := IsWittSubspaceEqPred1076 7 fun g r _ _ D R => ∀ N, {S | D.PolynomialRingsNs272 S ∧ D.CoreArithmeticNs2664 S N}.ncard ≤ (N + 2) ^ E 30 R ∧
  ∀ S, D.PolynomialRingsNs272 S → D.CoreArithmeticNs2664 S N → ArtinGaloisNs3186 D.θ (F.dim (absDef_574 g r) D.polynomial_rings_iff_lem_218 S) ((N + 2) ^ E 30 R) S
def IsMvpolyPolyExistsPred220 : Prop := ∀ g M, ConvexMeasureSitesNs 8 g M → ∀ r R, CombinatoricsGraphNs938 g r M R → ∀ (𝔥 : Lie (g + r)) T, OptimalSubvarieties.ConvexMeasureNs1540 𝔥 T → MatrixLinearNs466 𝔥 R →
  ∃ μ ≤ E 180 R, ∃ (ρ : Fin μ → ℂ) (𝒢 : Set (MvPolynomial (Fin μ ⊕ tensorLiouvilleDef_74 g r M) ℤ)), CoreArithmeticNs1386 (E 180 R) 𝒢 ∧
    ArtinGaloisNs1916 ρ (E 180 R) (E 180 R) ∧ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (OptimalSubvarieties.submoduleAbsDef 𝔥 T) = TensorLiouvilleUltraNs (absDef_574 g r) (OptimalSubvarieties.co M) 𝒢 ρ
def IsMvpolyPolySubmoduleExistsPred8 : Prop := ∀ g M, ConvexMeasureSitesNs 9 g M → ∀ r R, CombinatoricsGraphNs938 g r M R → ∀ (𝔮 𝔟 val_fld_1926 : Lie (g + r)) val_fld_1400 (γ : IsMultiplicativeSpectrumPoint (g + r)) a,
  ConvexMeasureNs80 𝔮 𝔟 val_fld_1926 val_fld_1400 → OptimalSubvarieties.ConvexMeasureNs1540 𝔮 a → MatrixLinearNs1276 γ →
  (∀ 𝔩 ∈ ({𝔮, 𝔟, val_fld_1926} : Set (Lie (g + r))), ∃ h_step_hyp_27536, CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ.1) 𝔩 h_step_hyp_27536 ∧ MatrixLinearNs1724 h_step_hyp_27536.toSubmodule R) →
  ∃ μ ≤ E 190 R, ∃ (ρ : Fin μ → ℂ) (𝒢 : Set (MvPolynomial (Fin μ ⊕ tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M) ℤ)), CoreArithmeticNs1386 (E 190 R) 𝒢 ∧
    ArtinGaloisNs1916 ρ (E 190 R) (E 190 R) ∧ ∀ p ∈ absDef_574 g r, ∀ p' ∈ absDef_574 g r,
      (∀ F ∈ 𝒢, aeval (Sum.elim ρ fun k : tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M => OptimalSubvarieties.co M p k.1 * OptimalSubvarieties.co M p' k.2) F = 0) ↔ ∃ δ ∈ artin_galois_eq_lem_4852 g r M, ∃ δ' ∈ artin_galois_eq_lem_4852 g r M,
        OptimalSubvarieties.ConvexMeasureNs1540 𝔮 (arithmeticAction δ.1 p) ∧ OptimalSubvarieties.ConvexMeasureNs1540 val_fld_1926 (arithmeticAction δ'.1 p') ∧ arithmeticAction δ'.1 p' ∈ OptimalSubvarieties.submoduleAbsDef 𝔟 (arithmeticAction δ.1 p)

section
variable {A κ : Type} [Fintype κ] (X : Set A) (θ : A → κ → ℂ) (PolynomialRingsNs272 : Set A → Prop) (sp : A → Set A) (CoreArithmeticNs2664 : Set A → ℕ → Prop)
def IsMvpolyPolyExistsPred66 (R c : ℕ) : Prop := ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ κ) ℤ), CoreArithmeticNs1386 R 𝒢 → ∀ a d (H : ℝ), ArtinGaloisNs1916 a d H →
  ∀ p ∈ TensorLiouvilleUltraNs X θ 𝒢 a, (∀ i, IsAlgebraic ℚ (IsMvpolyPolyCoeffNeZeroPred (θ p) i)) → ¬ F.CoreArithmeticNs78 X θ sp (TensorLiouvilleUltraNs X θ 𝒢 a) p →
    ∃ N : ℕ, (N : ℝ) ≤ (d + H + 2) ^ c ∧ CoreArithmeticNs2664 (sp p) N
def IsMvpolyPolyNcardExistsPred (R c : ℕ) : Prop := ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ κ) ℤ), CoreArithmeticNs1386 R 𝒢 → ∀ a d (H : ℝ), ArtinGaloisNs1916 a d H →
  ∃ ω : ℕ, (ω : ℝ) ≤ (d + H + 2) ^ c ∧ {W | F.Optimal X (F.polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 (TensorLiouvilleUltraNs X θ 𝒢 a) W}.Finite ∧
    {W | F.Optimal X (F.polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 (TensorLiouvilleUltraNs X θ 𝒢 a) W}.ncard ≤ ω ∧ ∀ W, F.Optimal X (F.polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 (TensorLiouvilleUltraNs X θ 𝒢 a) W →
      ArtinGaloisNs3186 θ (F.dim X (F.polynomial_rings_iff_lem_218 θ) W) ω W ∧ ∃ S, IsLeast {S | PolynomialRingsNs272 S ∧ W ⊆ S} S ∧ CoreArithmeticNs2664 S ω
end
def IsWittSubspaceEqPred1366 : Prop := IsWittSubspaceEqPred1076 9 fun g r _ _ D R => IsMvpolyPolyExistsPred66 (absDef_574 g r) D.θ D.coreArithmeticDef_62 D.CoreArithmeticNs2664 R (E (600 * ((g + r) ^ 2 + 2)) R)
def IsWittSubspaceEqPred660 : Prop := CoreArithmeticNs2920 → CardStruct2 → IsMvpolyPolyExistsPred112 → IsWittSubspaceExistsPred30 → IsWittSubspaceExistsPred162 → IsMvpolyPolyExistsPred232 → IsSubmoduleExistsPred24 → IsMvpolyPolySubmoduleExistsPred8 → IsWittSubspaceEqPred1366
def CardNcardAbsStruct2 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ (R c : ℕ), F.ArtinGaloisNs80 X θ 𝒯 →
  F.Spec X θ PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ → ContainsSpecialLinear R → Fintype.card κ ≤ R → R ≤ c → CoreArithmeticNs2664 X c → (∀ S, PolynomialRingsNs272 S → ∃ N, CoreArithmeticNs2664 S N) →
  (∀ S N N', N ≤ N' → CoreArithmeticNs2664 S N → CoreArithmeticNs2664 S N') → (∀ N, {S | PolynomialRingsNs272 S ∧ CoreArithmeticNs2664 S N}.ncard ≤ (N + 2) ^ c ∧
    ∀ S, PolynomialRingsNs272 S → CoreArithmeticNs2664 S N → ArtinGaloisNs3186 θ (F.dim X (F.polynomial_rings_iff_lem_218 θ) S) ((N + 2) ^ c) S) →
  IsMvpolyPolyExistsPred66 X θ sp CoreArithmeticNs2664 (E 1 R) c → IsMvpolyPolyNcardExistsPred X θ PolynomialRingsNs272 CoreArithmeticNs2664 R (E 3 c)
def IsWittSubspaceEqPred242 : Prop := IsWittSubspaceEqPred1076 9 fun g r _ _ D R => IsMvpolyPolyNcardExistsPred (absDef_574 g r) D.θ D.PolynomialRingsNs272 D.CoreArithmeticNs2664 R (E (600 * ((g + r) ^ 2 + 3)) R)

end ArtinGaloisNs298
