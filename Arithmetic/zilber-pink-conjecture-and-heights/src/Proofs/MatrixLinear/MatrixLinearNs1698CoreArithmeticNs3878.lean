import Proofs.MatrixLinear.MatrixLinearNs748FinrankLePred22
import Proofs.AbelianHeights.MatrixLinearNs1842PrimeAbsStruct

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1698
open Matrix Complex MatrixLinearNs2372
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 absDef_560 WittSubspaceNs1056 IsMvpolyPolyCoeffNeZeroPred PolynomialRingsNs2078 IsCoreArithmeticExistsPred424 CoreArithmeticStruct472 IsFinrankExistsPred144 CardStruct submoduleAbsDef_24)
open OptimalSubvarieties.MatrixLinearNs748 (ArtinGaloisNs2632 IsMvpolyPolyCardExistsPred10 Ext AbelianHeightsNs24 IsMatrixMemPred2 MatrixLinearNs1506 IsFinrankExistsPred62 IsAbsExistsPred278)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

def CoreArithmeticNs3878 {m n : Type} (D : ℕ) (α : Matrix m n ℚ) : Prop := 0 < D ∧ ∃ A : Matrix m n ℤ, A.map (Int.cast : ℤ → ℚ) = (D : ℚ) • α
def CoreArithmeticNs3798 {m n : Type} (X : ℕ) (α : Matrix m n ℚ) : Prop := ∃ (D : ℕ) (A : Matrix m n ℤ), 0 < D ∧ D ≤ X ∧
  (∀ i j, |A i j| ≤ X) ∧ A.map (Int.cast : ℤ → ℚ) = (D : ℚ) • α
def matrix_linear_le_lem_12 (r : ℕ) : Matrix (Fin (r + r)) (Fin r) ℤ := (1 : Matrix (Fin r) (Fin r) ℤ).submatrix (Fin.addCases id id) id
def core_arithmetic_eq_lem_10620 (T₀ : ArtinGaloisNs1088 (g₀ + r)) (T₁ : ArtinGaloisNs1088 (g₁ + r)) : ArtinGaloisNs1088 ((g₀ + g₁) + r) := pull ((matrix_linear_le_lem_12 r).map Int.cast) (zmodDef_96 T₀ T₁)
def ih (r : ℕ) (f : Fin g₀ → Fin g) : Fin (g₀ + r) → Fin (g + r) :=
  Fin.addCases (fun i => Fin.castAdd r (f i)) (Fin.natAdd g)
def convexMeasureDef_4 (R : Type) [CommRing R] (f : Fin g₀ → Fin g) : Matrix (artinGaloisDef_1040 g) (artinGaloisDef_1040 g₀) R := (1 : AbelianHeightsNs14 g R).submatrix id (Sum.map f f)
def up {R : Type} [CommRing R] (f : Fin g₀ → Fin g) (A : AbelianHeightsNs14 g₀ R) : AbelianHeightsNs14 g R := convexMeasureDef_4 R f * A * (convexMeasureDef_4 R f)ᵀ
def matrixLinearDef_1424 (f : Fin g₀ → Fin g) (𝔩 : Lie g₀) : Lie g := LieSubalgebra.lieSpan ℚ _ (up f '' (𝔩 : Set (AbelianHeightsNs14 g₀ ℚ)))
def polynomialRingsDef_562 {R : Type} (w : OptimalSubvarieties.MatrixLinearNs2262 g r R) : artinGaloisDef_1040 g × Fin r → R := fun p => w p.1 p.2
def MatrixLinearNs26 (τ : ArtinGaloisNs1088 g) (D : ℕ) (P : Matrix (artinGaloisDef_1040 g × Fin r) (artinGaloisDef_1040 g × Fin r) ℤ) : Prop := 0 < D ∧ P * P = (D : ℤ) • P ∧
  Pᵀ * IsMvpolyPolyCardExistsPred10 (Fin r) (J (Fin g) ℤ) = IsMvpolyPolyCardExistsPred10 (Fin r) (J (Fin g) ℤ) * P ∧ MatrixLinearNs790.matrixMatrixDef_106 P ∈ MatrixLinearNs790.InjTypeclass (IsMvpolyPolyCardExistsPred10 (Fin r) (artinGaloisDef_132 τ))
def SchemesCurvesNs450 (D : ℕ) (P : Matrix (artinGaloisDef_1040 g × Fin r) (artinGaloisDef_1040 g × Fin r) ℤ) (w : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) : Prop := MatrixLinearNs790.matrixMatrixDef_106 P *ᵥ polynomialRingsDef_562 w = (D : ℚ) • polynomialRingsDef_562 w
def CoreArithmeticNs1482 (M : ℕ) (T : ArtinGaloisNs1088 (g + r)) (k : AlgClosureLoc10) : Prop := T ∈ absDef_574 g r ∧ FiniteDimensional ℚ k ∧ MatrixLinearNs1842.hasDerivDef_8 M ∈ k ∧ ArtinGaloisNs2632 k (co M T)
def IsSubmoduleSubmoduleEqPred (Y : ℕ) (𝔨 : Lie g) (B : Submodule ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)) (L : Sub r) : Prop :=
  CoreArithmeticNs1322 𝔨 B L ∧ MatrixLinearNs1724 𝔨.toSubmodule Y ∧ MatrixLinearNs1724 B Y ∧ MatrixLinearNs1724 L Y
def CoreArithmeticNs1380 (𝔨 : Lie g₁) (B : Submodule ℚ (OptimalSubvarieties.MatrixLinearNs2262 g₁ r ℚ)) (L : Sub r) (T : ArtinGaloisNs1088 ((g₀ + g₁) + r)) : Prop :=
  OptimalSubvarieties.submoduleAbsDef (matrixLinearDef_1424 (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L)) T ⊆ OptimalSubvarieties.submoduleAbsDef (OptimalSubvarieties.submoduleDef_14 T) T
def IsMatrixLinearExistsPred342 (Y : ℕ) (T : ArtinGaloisNs1088 ((g₀ + g₁) + r)) : Prop := ∃ (α : AbelianHeightsNs14 ((g₀ + g₁) + r) ℚ) (D : ℕ), ∃ T₀ ∈ absDef_574 g₀ r,
  ∃ T₁ ∈ absDef_574 g₁ r, ∃ 𝔨 B L, IsMatrixLinearMemPred2 α ∧ CoreArithmeticNs3878 D α ∧ D ≤ Y ∧ artinGaloisDef_1512 α T = core_arithmetic_eq_lem_10620 T₀ T₁ ∧ IsSubmoduleSubmoduleEqPred Y 𝔨 B L ∧ MatrixLinearNs2372.ConvexMeasureNs1540 𝔨 (tau_2 T₁) ∧
    polynomial_rings_eq_lem_2610 T₁ ∈ submoduleMatrixSubmoduleDef ℝ B ∧ CoreArithmeticNs1380 𝔨 B L (core_arithmetic_eq_lem_10620 T₀ T₁)

def IsMvpolyPolyExistsPred266 : Prop := ∀ g, ∃ c : ℕ, ∀ (X : ℕ) (ε : AbelianHeightsNs14 g ℚ), CoreArithmeticNs3798 X ε → ε * ε = ε → εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε →
  ∃ k ≤ g, ∃ α ∈ symplecticGroup (Fin g) ℚ, CoreArithmeticNs3798 ((X + 2) ^ c) α ∧
    α * ε = diagonal (fun i : artinGaloisDef_1040 g => if k ≤ ((Sum.elim id id i : Fin g) : ℕ) then 1 else 0) * α
def IsMatrixLinearExistsPred314 : Prop := ∀ g r, ∃ c : ℕ, ∀ (α : AbelianHeightsNs14 (g + r) ℚ) D, IsMatrixLinearMemPred2 α → CoreArithmeticNs3878 D α → ∃ γ, MatrixLinearNs1276 γ ∧ CoreArithmeticNs3798 ((D + 2) ^ c) (combinatoricsGraphDef_32 γ.1 * α)
def IsMatrixLinearExistsPred474 : Prop := ∀ g r, ∃ c : ℕ, ∀ (α α' : AbelianHeightsNs14 (g + r) ℚ) (D : ℕ) (𝔲 : Sub r) (Y : ℝ) T T', IsMatrixLinearMemPred2 α → IsMatrixLinearMemPred2 α' → CoreArithmeticNs3878 D α →
  CoreArithmeticNs3878 D α' → PolynomialRingsNs2078 𝔲 → IsCoreArithmeticExistsPred424 𝔲 Y T T' → IsCoreArithmeticExistsPred424 𝔲 ((D + Y + 2) ^ c) (artinGaloisDef_1512 α T) (artinGaloisDef_1512 α' T')
def IsAbsExistsPred112 : Prop := ∀ r, ∃ c : ℕ, ∀ (L : Sub r) (Y : ℕ), PolynomialRingsNs2078 L → MatrixLinearNs1724 L Y → ∃ (D : ℕ) (χ : Fin r → Fin r → MatrixLinearNs1734 r ℤ), 0 < D ∧
  D ≤ (Y + 2) ^ c ∧ (∀ i j, (χ i j).IsSymm ∧ χ i j = χ j i ∧ (∀ a b, |χ i j a b| ≤ (Y + 2) ^ c) ∧
    ∀ S ∈ L, ((χ i j).map (Int.cast : ℤ → ℚ) * S).trace = 0) ∧ ∀ (K : Type) [Field K] [CharZero K] (s : MatrixLinearNs1734 r K), s.IsSymm →
      (D : K) • s - (of fun i j => ((χ i j).map (Int.cast : ℤ → K) * s).trace) ∈ submoduleMatrixSubmoduleDef K L
def MatrixStruct20 : Prop := ∀ g r, ∃ c : ℕ, ∀ τ ∈ absDef_314 g, ∀ (B : Submodule ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)) (Y : ℕ), MatrixLinearNs1724 B Y →
  (∀ w ∈ B, artinGaloisDef_132 τ * submoduleMatrixMatrixDef_2 w ∈ submoduleMatrixSubmoduleDef ℝ B) → ∃ D P, D ≤ (Y + 2) ^ c ∧ MatrixLinearNs26 τ D P ∧ ∀ w, w ∈ B ↔ SchemesCurvesNs450 D P w
def MatrixLinearStruct122 : Prop := ∀ g r, ∃ c : ℕ, ∀ τ ∈ absDef_314 g, ∀ D (P : Matrix (artinGaloisDef_1040 g × Fin r) (artinGaloisDef_1040 g × Fin r) ℤ), MatrixLinearNs26 τ D P →
  ∃ (γ : IsMultiplicativeSpectrumPoint g) (𝔨 : Lie g) (B : Submodule ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)), MatrixLinearNs2372.ConvexMeasureNs1540 𝔨 (arithmeticAction γ.1 τ) ∧ (∀ a ∈ 𝔨, ∀ w ∈ B, a * w ∈ B) ∧
    MatrixLinearNs1724 𝔨.toSubmodule ((D + 2) ^ c) ∧ MatrixLinearNs1724 B ((D + 2) ^ c) ∧ ∀ w : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ, combinatoricsGraphDef_32 γ.1 * w ∈ B ↔ SchemesCurvesNs450 D P w
def IsMatrixExistsPred172 : Prop := ∀ g r σ (τ τ' : ArtinGaloisNs1088 g) u D (P : Matrix (artinGaloisDef_1040 g × Fin r) (artinGaloisDef_1040 g × Fin r) ℤ), SchemesCurvesNs244 σ τ τ' u → MatrixLinearNs26 τ D P →
  ∃ P', MatrixLinearNs26 τ' D P' ∧ ∀ N : ℕ, 0 < N → ComplexAnalyticNs108.CoreArithmeticNs1746 N (IsMvpolyPolyCardExistsPred10 (Fin r) (u N) * P - P' * IsMvpolyPolyCardExistsPred10 (Fin r) (u N))
def IsConvexMeasureEqPred220 : Prop := ∀ g r, ∃ c : ℕ, ∀ σ (T T' : ArtinGaloisNs1088 (g + r)) u (Y : ℕ) 𝔨 B L, TensorLiouvilleStruct16 σ T T' u → IsSubmoduleSubmoduleEqPred Y 𝔨 B L →
  OptimalSubvarieties.ConvexMeasureNs1540 (mk true 𝔨 B L) T → ∃ β D h_step_hyp_25170 B', IsMatrixLinearMemPred2 β ∧ CoreArithmeticNs3878 D β ∧ D ≤ (Y + 2) ^ c ∧ IsSubmoduleSubmoduleEqPred ((Y + 2) ^ c) h_step_hyp_25170 B' L ∧
    OptimalSubvarieties.ConvexMeasureNs1540 (mk true h_step_hyp_25170 B' L) (artinGaloisDef_1512 β T')
def IsArtinGaloisExistsPred568 : Prop := ∀ g₀ g₁, ∀ τ₀ ∈ absDef_314 g₀, ∀ τ₁ ∈ absDef_314 g₁, ∀ y : artinGaloisDef_1040 (g₀ + g₁) → ℝ,
  IsArtinGaloisLePred46 (reindex finSumFinEquiv finSumFinEquiv (fromBlocks τ₀ 0 0 τ₁)) y =
    IsArtinGaloisLePred46 τ₀ (y ∘ Sum.map (Fin.castAdd g₁) (Fin.castAdd g₁)) * IsArtinGaloisLePred46 τ₁ (y ∘ Sum.map (Fin.natAdd g₀) (Fin.natAdd g₀))
def TensorLiouvilleNs96 : Prop := ∀ g₀ g r (f : Fin g₀ → Fin g), Function.Injective f → Function.Injective (ih r f) ∧
  (∀ (R : Type) [CommRing R], (convexMeasureDef_4 R f)ᵀ * convexMeasureDef_4 R f = 1 ∧ J (Fin g) R * convexMeasureDef_4 R f = convexMeasureDef_4 R f * J (Fin g₀) R ∧
    ∀ j, convexMeasureDef_4 R (ih r f) *ᵥ low R g₀ j = low R g j) ∧
  (∀ (R : Type) [Field R] c a (v : OptimalSubvarieties.MatrixLinearNs2262 g₀ r R) S, up (ih r f) (linearRecurrenceDef c a v S) = linearRecurrenceDef c (up f a) (convexMeasureDef_4 R f * v) S) ∧
  ∀ 𝔩 : Lie g₀, (∀ A, A ∈ matrixLinearDef_1424 f 𝔩 ↔ ∃ A₀ ∈ 𝔩, A = up f A₀) ∧ ∀ Y, Y ∈ OptimalSubvarieties.core_arithmetic_le_lem (matrixLinearDef_1424 f 𝔩) ↔ ∃ Y₀ ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔩, Y = up f Y₀
def IsMvpolyPolyExistsPred176 : Prop := ∀ g₀ g₁ r, (∀ T₀ ∈ absDef_574 g₀ r, ∀ T₁ ∈ absDef_574 g₁ r, core_arithmetic_eq_lem_10620 T₀ T₁ ∈ absDef_574 (g₀ + g₁) r ∧
    artinGaloisDef_132 (tau_2 (core_arithmetic_eq_lem_10620 T₀ T₁)) = up (Fin.castAdd g₁) (artinGaloisDef_132 (tau_2 T₀)) + up (Fin.natAdd g₀) (artinGaloisDef_132 (tau_2 T₁)) ∧
    polynomial_rings_eq_lem_2610 (core_arithmetic_eq_lem_10620 T₀ T₁) = convexMeasureDef_4 ℝ (Fin.castAdd g₁) * polynomial_rings_eq_lem_2610 T₀ + convexMeasureDef_4 ℝ (Fin.natAdd g₀) * polynomial_rings_eq_lem_2610 T₁ ∧ matrixLinearDef_1370 (core_arithmetic_eq_lem_10620 T₀ T₁) = matrixLinearDef_1370 T₀ + matrixLinearDef_1370 T₁ ∧
    matrixLinearDef_1292 (core_arithmetic_eq_lem_10620 T₀ T₁) = up (ih r (Fin.castAdd g₁)) (matrixLinearDef_1292 T₀) + up (ih r (Fin.natAdd g₀)) (matrixLinearDef_1292 T₁) - I • OptimalSubvarieties.toC (IsConvexMeasureLtPred (g₀ + g₁) r) ∧
    (∀ S : ArtinGaloisNs1088 r, S.IsSymm → core_arithmetic_eq_lem_10620 (T₀ + IsMatrixCoeffMatrixEqZeroPred g₀ S) (T₁ + IsMatrixCoeffMatrixEqZeroPred g₁ (-S)) = core_arithmetic_eq_lem_10620 T₀ T₁) ∧
    (∀ M o (c : MatrixLinearNs1568 (g₀ + g₁) M), co M (core_arithmetic_eq_lem_10620 T₀ T₁) (o, c) = co M T₀ (o, c ∘ Sum.map (Fin.castAdd g₁) (Fin.castAdd g₁)) *
      co M T₁ (o, c ∘ Sum.map (Fin.natAdd g₀) (Fin.natAdd g₀))) ∧
    ∀ β D, IsMatrixLinearMemPred2 β → CoreArithmeticNs3878 D β → ∃ β', IsMatrixLinearMemPred2 β' ∧ CoreArithmeticNs3878 D β' ∧ artinGaloisDef_1512 β' (core_arithmetic_eq_lem_10620 T₀ T₁) = core_arithmetic_eq_lem_10620 T₀ (artinGaloisDef_1512 β T₁)) ∧
  ∀ T ∈ absDef_574 (g₀ + g₁) r, artinGaloisDef_132 (tau_2 T) * up (Fin.natAdd g₀) 1 = up (Fin.natAdd g₀) 1 * artinGaloisDef_132 (tau_2 T) →
    ∃ T₀ ∈ absDef_574 g₀ r, ∃ T₁ ∈ absDef_574 g₁ r, T = core_arithmetic_eq_lem_10620 T₀ T₁
def IsSubmoduleAbsExistsPred76 : Prop := ∀ g r (T : ArtinGaloisNs1088 (g + r)) 𝔨 B L, CoreArithmeticNs1322 𝔨 B L → OptimalSubvarieties.ArtinGaloisNs1668 (mk false 𝔨 B L) T →
  L ≤ Submodule.span ℚ {S | ∃ b ∈ B, ∃ b' ∈ B, S = matrixLinearDef_962 b b'} → (∀ b ∈ B, linearRecurrenceDef 0 0 b 0 ∈ tensorLiouvilleDef_70 (submoduleAbsDef_24 r) T) →
  MatrixLinearNs2372.submoduleAbsDef 𝔨 (tau_2 T) ⊆ MatrixLinearNs2372.submoduleAbsDef (MatrixLinearNs2372.submoduleDef_14 (tau_2 T)) (tau_2 T) → OptimalSubvarieties.submoduleAbsDef (mk false 𝔨 B L) T ⊆ OptimalSubvarieties.submoduleAbsDef (OptimalSubvarieties.submoduleDef_14 T) T
def WittSubspaceNs70 : Prop := ∀ g r, ∃ c : ℕ, ∀ X : ℝ, ∀ T ∈ absDef_574 g r, CoreArithmeticStruct472 X T → ∃ (g₀ g₁ Y : ℕ) (h : g = g₀ + g₁), 0 < g₁ ∧
  (Y : ℝ) ≤ (X + 2) ^ c ∧ IsMatrixLinearExistsPred342 Y (h ▸ T : ArtinGaloisNs1088 ((g₀ + g₁) + r))
def IsPolynomialRingsExistsPred54 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∀ r (T : ArtinGaloisNs1088 (g + r)) k σ, CoreArithmeticNs1482 M T k → MatrixLinearNs748.SchemesCurvesNs450 k σ → ∃ u, TensorLiouvilleStruct16 σ T T u
def PolynomialRingsStruct318 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∀ r, ∃ c : ℕ, ∀ (T : ArtinGaloisNs1088 (g + r)) k α D, CoreArithmeticNs1482 M T k → IsMatrixLinearMemPred2 α → CoreArithmeticNs3878 D α → ∃ k', k ≤ k' ∧
  Module.finrank ℚ k' ≤ Module.finrank ℚ k * (D + 2) ^ c ∧ CoreArithmeticNs1482 M (artinGaloisDef_1512 α T) k' ∧
    absDef_560 (co M (artinGaloisDef_1512 α T)) ≤ (D + 2) ^ c * (absDef_560 (co M T) + 1)
def CoeffSumStruct2 : Prop := ∀ g₁, ConvexMeasureNs412 fun M => ∀ g₀ r, ∃ c : ℕ, ∀ T₀ ∈ absDef_574 g₀ r, ∀ T₁ ∈ absDef_574 g₁ r, ∀ k (Y : ℕ) 𝔨 B L,
  CoreArithmeticNs1482 M (core_arithmetic_eq_lem_10620 T₀ T₁) k → IsSubmoduleSubmoduleEqPred Y 𝔨 B L → MatrixLinearNs2372.ConvexMeasureNs1540 𝔨 (tau_2 T₁) → polynomial_rings_eq_lem_2610 T₁ ∈ submoduleMatrixSubmoduleDef ℝ B → ∃ (S : ArtinGaloisNs1088 r) (k' : AlgClosureLoc10), S.IsSymm ∧
    matrixLinearDef_1370 T₁ - S ∈ submoduleMatrixSubmoduleDef ℂ L ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (Y + 2) ^ c ∧ CoreArithmeticNs1482 M (T₀ + IsMatrixCoeffMatrixEqZeroPred g₀ S) k' ∧
    absDef_560 (co M (T₀ + IsMatrixCoeffMatrixEqZeroPred g₀ S)) ≤ (Y + 2) ^ c * (absDef_560 (co M (core_arithmetic_eq_lem_10620 T₀ T₁)) + 1)
def IsMatrixLinearEqPred224 : Prop := ∀ g₀ g₁ r (T₀ h_step_hyp_18052 : ArtinGaloisNs1088 (g₀ + r)) (T₁ T₁' : ArtinGaloisNs1088 (g₁ + r)) (N : ℕ) (Y : ℝ) 𝔨 B h_step_hyp_25170 B' (L 𝔲 : Sub r),
  IsSubmoduleSubmoduleEqPred N 𝔨 B L → IsSubmoduleSubmoduleEqPred N h_step_hyp_25170 B' L → OptimalSubvarieties.ConvexMeasureNs1540 (mk true 𝔨 B L) T₁ → OptimalSubvarieties.ConvexMeasureNs1540 (mk true h_step_hyp_25170 B' L) T₁' → PolynomialRingsNs2078 𝔲 →
  CoreArithmeticNs1380 𝔨 B L (core_arithmetic_eq_lem_10620 T₀ T₁) → IsCoreArithmeticExistsPred424 (𝔲 ⊔ L) Y h_step_hyp_18052 T₀ → IsCoreArithmeticExistsPred424 𝔲 (N + Y) (core_arithmetic_eq_lem_10620 h_step_hyp_18052 T₁') (core_arithmetic_eq_lem_10620 T₀ T₁)

def IsMatrixLinearEqPred1528 : Prop := Ext → IsMatrixLinearExistsPred314
def IsMatrixLinearEqPred1948 : Prop := Ext → IsMatrixLinearIffPred48 → IsMatrixLinearExistsPred314 → IsMatrixLinearExistsPred474
def IsMatrixLinearEqPred1046 : Prop := Ext → IsAbsExistsPred112
def IsMatrixLinearEqPred1766 : Prop := Ext → MatrixStruct20
def IsMatrixLinearEqPred704 : Prop := Ext → MatrixLinearStruct122
def IsMatrixLinearEqPred1758 : Prop := Ext → IsMatrixExistsPred172
def IsMatrixLinearEqPred482 : Prop := Ext → IsAbsExistsPred112 → MatrixStruct20 → MatrixLinearStruct122 → IsMatrixExistsPred172 → IsConvexMeasureEqPred220
def IsMatrixLinearEqPred1058 : Prop := Ext → TensorLiouvilleNs96
def IsMatrixLinearEqPred308 : Prop := Ext → IsMatrixLinearIffPred48 → IsArtinGaloisExistsPred568 → TensorLiouvilleNs96 → IsMvpolyPolyExistsPred176
def IsMatrixLinearEqPred1504 : Prop := Ext → IsSubmoduleAbsExistsPred76
def IsMatrixLinearEqPred1156 : Prop := Ext → IsMvpolyPolyExistsPred266 → TensorLiouvilleNs96 → IsMvpolyPolyExistsPred176 → IsSubmoduleAbsExistsPred76 → WittSubspaceNs70
def IsPolynomialRingsEqPred1098 : Prop := Ext → IsPolynomialRingsExistsPred54
def IsMatrixLinearEqPred588 : Prop := Ext → CardStruct → AbelianHeightsNs24 → IsMatrixMemPred2 → MatrixLinearNs1506 → IsPolynomialRingsExistsPred54 → IsFinrankExistsPred62 → PolynomialRingsStruct318
def IsMatrixLinearEqPred192 : Prop := Ext → CardStruct → AbelianHeightsNs24 → IsMatrixMemPred2 → MatrixStruct20 → MatrixLinearNs1506 → IsPolynomialRingsExistsPred54 → IsFinrankExistsPred62 → IsAbsExistsPred278
def IsMatrixLinearEqPred2000 : Prop := Ext → CardStruct → AbelianHeightsNs24 → IsAbsExistsPred112 → IsMvpolyPolyExistsPred176 → IsAbsExistsPred278 → CoeffSumStruct2
def IsMatrixLinearEqPred312 : Prop := Ext → IsMatrixLinearIffPred28 → IsMatrixLinearIffPred48 → TensorLiouvilleNs96 → IsMvpolyPolyExistsPred176 → IsMatrixLinearEqPred224
def IsMatrixLinearEqPred1232 : Prop := Ext → IsComplexAnalyticExistsPred44 → CardStruct → IsMatrixLinearExistsPred474 → IsConvexMeasureEqPred220 → IsMvpolyPolyExistsPred176 → WittSubspaceNs70 → PolynomialRingsStruct318 → CoeffSumStruct2 → IsMatrixLinearEqPred224 → IsFinrankExistsPred144
end OptimalSubvarieties.MatrixLinearNs1698
