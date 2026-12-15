import Proofs.PolynomialRings.PolynomialRingsNs606NormNeZero

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs606
open Matrix Complex Filter Topology Classical
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878 Eqv ConvexMeasureSitesNs CoreArithmeticNs24)
open W (coreArithmeticDef_224 IsMatrixPrimeNormExistsPred4 IsPolynomialRingsNeZeroPred)
open CoreArithmeticNs3740 (ArtinGaloisNs72 polynomial_rings_eq_of_matrix_lem_166)
open E (AlgClosureLoc10 CoreArithmeticNs92 CoreArithmeticNs1252 ArtinGaloisNs2082 core_arithmetic_eq_lem_218 MatrixLinearNs2246 IsMvpolyPolyExistsPred54)
open PureShimura.Lie (MatrixLinearNs34 matrix_linear_le_of_matrix_lem_2)
open PureShimura.Top (IsMvpolyPolyMvpolyExistsPred18 ArtinGaloisNs1640)
variable (S : WittSubspaceNs1120)

section
variable {n : ℕ} (L : MatrixMatrixSumStruct n) {K : Type} [Field K]
abbrev CoreArithmeticNs2466 (n : ℕ) (K : Type) [Field K] := Submodule K (IsPolynomialRingsEqPred490 n K)
def wt (h : IsPolynomialRingsEqPred490 n K) (i : ℤ) : CoreArithmeticNs2466 n K := Module.End.eigenspace (ad L K h).mulVecLin i
def abs_exists_lem (h : IsPolynomialRingsEqPred490 n K) : CoreArithmeticNs2466 n K := ⨆ i, wt L h i
def matrix_linear_prop_lem_2132 (V : CoreArithmeticNs2466 n K) : CoreArithmeticNs2466 n K := ⨅ b ∈ V, V.comap (ad L K b).mulVecLin
def PolynomialRingsNs1070 (I : CoreArithmeticNs2466 n K) : Prop := Minimal (fun V => V ≠ ⊥ ∧ matrix_linear_prop_lem_2132 L V = ⊤) I
def matrix_linear_eq_lem_3254 (I : CoreArithmeticNs2466 n K) (a : IsPolynomialRingsEqPred490 n K) : Set (IsPolynomialRingsEqPred490 n K) := {s ∈ I | ad L K s ∈ Algebra.adjoin K {ad L K a}}
structure WittSubspaceNs20 (I h_step_hyp_13098 : CoreArithmeticNs2466 n K) (a h : IsPolynomialRingsEqPred490 n K) (h_step_hyp_41076 : CoreArithmeticNs2466 n K) : Prop where
  matrixLinearDef_1292 : h ∈ I ∧ abs_exists_lem L h = ⊤ ∧ h_step_hyp_41076 ≤ I ⊓ wt L h 0 ∧ h_step_hyp_41076 ≠ I ∧ Lie.Sub L h_step_hyp_41076
  le : h_step_hyp_13098 ≤ h_step_hyp_41076 ⊔ ⨆ i > 0, wt L h i ∧ h_step_hyp_41076 ≤ h_step_hyp_13098 ⊔ Submodule.span K (matrix_linear_eq_lem_3254 L I a) ⊔ ⨆ i > 0, wt L h i
  red : ∀ b ∈ h_step_hyp_41076, (∀ b' ∈ h_step_hyp_41076, b ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ b' = 0) → b = 0
  tor : (minpoly K (ad L K a)).Separable ∧ (∀ b, b ∈ matrix_linear_eq_lem_3254 L I a ↔ b ∈ h_step_hyp_41076 ∧ matrix_linear_le_of_matrix_lem_2 L K a b = 0) ∧
    matrix_linear_eq_lem_3254 L I a ⊆ Submodule.span K {s ∈ matrix_linear_eq_lem_3254 L I a | abs_exists_lem L s = ⊤}
def Pair (I : CoreArithmeticNs2466 n K) (a : IsPolynomialRingsEqPred490 n K) (h_step_hyp_41076 : CoreArithmeticNs2466 n K) : Prop := ∃ x ∈ matrix_linear_eq_lem_3254 L I a, ¬ I ≤ abs_exists_lem L x ∧ ∃ 𝔰 ≤ I ⊓ abs_exists_lem L x, h_step_hyp_41076 ≤ matrix_linear_prop_lem_2132 L 𝔰 ∧
  ∃ Z ∈ 𝔰, Z ≠ 0 ∧ IsNilpotent (ad L K Z)
end
def MatrixLinearStruct36 (P : ∀ {n : ℕ} (_ : MatrixMatrixSumStruct n) (K : Type) [Field K], CoreArithmeticNs2466 n K → Prop) : Prop := ∀ n (L : MatrixMatrixSumStruct n) (K : Type) [Field K]
  [CharZero K] [IsAlgClosed K] I, (matrix_linear_nonempty_lem_12 L).Nonempty → PolynomialRingsNs1070 L I → P L K I
def IsSeparableNcardExistsPred : Prop := MatrixLinearStruct36 fun L K _ I => ∀ h_step_hyp_13098 < I, ∀ a ∈ h_step_hyp_13098, Lie.Sub L h_step_hyp_13098 → h_step_hyp_13098 ≠ ⊥ → (minpoly K (ad L K a)).Separable →
  (∀ b ∈ h_step_hyp_13098, (spectrum K (ad L K b)).ncard ≤ (spectrum K (ad L K a)).ncard) → ∃ h h_step_hyp_41076, WittSubspaceNs20 L I h_step_hyp_13098 a h h_step_hyp_41076
def IsLinearRecurrenceExistsPred58 : Prop := MatrixLinearStruct36 fun {n} L K _ I => ∀ h_step_hyp_13098 a h h_step_hyp_41076, WittSubspaceNs20 L I h_step_hyp_13098 a h h_step_hyp_41076 → ∀ b ∈ h_step_hyp_13098, ∃ x ∈ matrix_linear_eq_lem_3254 L I a, ∀ (m : ℕ)
  (ρ : IsPolynomialRingsEqPred490 n K →ₗ[K] CoreArithmeticNs1920 m K), (∀ u v, ρ (matrix_linear_le_of_matrix_lem_2 L K u v) = ρ u * ρ v - ρ v * ρ u) → (ρ b).charpoly = (ρ x).charpoly
def IsLinearRecurrenceExistsPred56 (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ) {K : Type} [Field K] (ε : CoreArithmeticNs1920 D.n K) (h_step_hyp_13098 : CoreArithmeticNs2466 D.n K) : Prop := ∀ σ : ℂ ≃+* K,
  ∃ (s : ℕ) (Z : Fin s → IsPolynomialRingsEqPred490 D.n ℂ), (∀ i, ad D.L ℂ (Z i) ^ 3 = 0) ∧
    ε *ᵥ (σ ∘ ((List.ofFn fun i => D.e2 (Z i)).prod *ᵥ (-I • mvpoly_poly_eq_lem_10 y))) ∈ h_step_hyp_13098
def MatrixLinearNs120 (D : PolynomialRingsNs280) {K : Type} [Field K] (ε : CoreArithmeticNs1920 D.n K) : Prop := ε * ε = ε ∧ (∀ a, ε * ad D.L K a = ad D.L K a * ε) ∧
  PolynomialRingsNs1070 D.L (LinearMap.range ε.mulVecLin)
abbrev IsAbsIffPred30 (l : ℕ) [Fact l.Prime] := PadicAlgCl l
def IsPrimeExistsPred54 : Prop := ∀ (D : PolynomialRingsNs280) (l : ℕ) [Fact l.Prime] (ε : CoreArithmeticNs1920 D.n (IsAbsIffPred30 l)) h_step_hyp_13098 a h h_step_hyp_41076, ∀ y ∈ D.X, IsPolynomialRingsNeZeroPred D →
  (¬ ∃ g m, Nonempty (MatrixLinearNs642.CombinatoricsGraphNs30 D.L D.y₀ g m)) → MatrixLinearNs120 D ε → WittSubspaceNs20 D.L (LinearMap.range ε.mulVecLin) h_step_hyp_13098 a h h_step_hyp_41076 → IsLinearRecurrenceExistsPred56 D y ε h_step_hyp_13098 →
  Pair D.L (LinearMap.range ε.mulVecLin) a h_step_hyp_41076

section
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
def matrix_linear_eq_lem_11738 (x : IsPolynomialRingsEqPred490 n ℚ) : IsPolynomialRingsEqPred490 n ℚ_[l] := fun i => x i
def injDef_100 {m : ℕ} (α : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) ℚ_[l] := α.map Rat.cast
def coreArithmeticDef_26 (ε : CoreArithmeticNs1920 n (IsAbsIffPred30 l)) (V : Set (IsPolynomialRingsEqPred490 n ℚ_[l])) : CoreArithmeticNs2466 n (IsAbsIffPred30 l) :=
  Submodule.span (IsAbsIffPred30 l) {b | ∃ a ∈ V, b = ε *ᵥ (algebraMap ℚ_[l] (IsAbsIffPred30 l) ∘ a)}
def matrixDef_514 (L : MatrixMatrixSumStruct n) (g : CoreArithmeticNs1920 n ℚ_[l]) : Prop := MatrixLinearNs34 L g ∧ ArtinGaloisNs2372 1 g ∧ ArtinGaloisNs2372 1 g⁻¹
def MatrixLinearNs16 (𝔥 : CoreArithmeticNs2466 n ℚ_[l]) (m : ℕ) (g : CoreArithmeticNs1920 n ℚ_[l]) : Prop := ∀ a ∈ 𝔥, ‖a‖ ≤ 1 → ∃ b ∈ 𝔥, ‖g *ᵥ a - b‖ ≤ (l : ℝ) ^ (-m : ℤ)
variable (D : PolynomialRingsNs280) (M : ℕ) (ε : CoreArithmeticNs1920 D.n ℚ_[l])
def absDef_370 : Set (CoreArithmeticNs1920 D.n ℚ) := {α ∈ CoreArithmeticNs1252 D l M | ArtinGaloisNs2372 1 (ε + (1 - ε) * core_arithmetic_eq_lem_218 α) ∧ ArtinGaloisNs2372 1 (ε + (1 - ε) * core_arithmetic_eq_lem_218 α⁻¹)}
def ConvexMeasureCalculusNs (A : Set (CoreArithmeticNs1920 n ℚ)) : Prop := ∃ j, ∀ α ∈ A, CoreArithmeticNs3878 (l ^ j) α
def GeneralPosition (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := y ∈ D.X ∧ ConvexMeasureCalculusNs (l := l) {α ∈ absDef_370 D M ε | coreArithmeticDef_224 α y = y} ∧
  ∀ U, D.CoreArithmeticNs236 U y → U ≠ ⊥ → U ≠ ⊤ → ConvexMeasureCalculusNs (l := l) {α ∈ absDef_370 D M ε | U.map α.mulVecLin = U}
def PolynomialRingsChainNs4 (g : CoreArithmeticNs1920 D.n ℚ_[l]) : Prop := ∀ ω ∈ W.IsMvpolyPolyExistsPred54 D, g * core_arithmetic_eq_lem_218 ω = core_arithmetic_eq_lem_218 ω * g
def CoreArithmeticNs226 : Prop := MatrixLinearNs120 D ε ∧ ArtinGaloisNs2372 1 ε
def FinrankStruct108 : Prop := ∃ c : ℝ, ∀ 𝒞 : Subgroup (GL (Fin D.n) ℚ_[l]), (∃ R, ∀ g ∈ 𝒞, ArtinGaloisNs2372 R g.1) →
  (∀ g ∈ 𝒞, MatrixLinearNs34 D.L g.1 ∧ PolynomialRingsChainNs4 D g.1 ∧ ArtinGaloisNs2372 1 ((1 - ε) * g.1)) → ∃ β ∈ absDef_370 D M ε, ∀ g ∈ 𝒞, ArtinGaloisNs2372 c (core_arithmetic_eq_lem_218 β * g.1 * core_arithmetic_eq_lem_218 β⁻¹)
def ConvexMeasureNs1308 : Prop := ∃ h, ε *ᵥ h = h ∧ abs_exists_lem D.L h = ⊤ ∧ ∀ b, ε *ᵥ b = b → matrix_linear_le_of_matrix_lem_2 D.L ℚ_[l] h b = 0 → b ∈ Submodule.span ℚ_[l]
  {v | ∃ ω ∈ W.IsMvpolyPolyExistsPred54 D, ∃ s, abs_exists_lem D.L s = ⊤ ∧ matrix_linear_le_of_matrix_lem_2 D.L ℚ_[l] h s = 0 ∧ (∀ b', matrix_linear_le_of_matrix_lem_2 D.L ℚ_[l] h b' = 0 → matrix_linear_le_of_matrix_lem_2 D.L ℚ_[l] s b' = 0) ∧ v = core_arithmetic_eq_lem_218 ω *ᵥ s}
end
def LinearRecurrenceNs128 (D : PolynomialRingsNs280) (M : ℕ) (W : Set (IsPolynomialRingsEqPred490 D.n ℝ)) : Prop := MatrixLinearNs2372.F.Subvariety D.X {f | ∃ k, D.ArtinGaloisNs1316 M k f} W
def IsConvexMeasureNeZeroPred (P : ∀ (D : PolynomialRingsNs280) (l : ℕ) [Fact l.Prime], ℕ → CoreArithmeticNs1920 D.n ℚ_[l] → Prop) : Prop := ∀ (D : PolynomialRingsNs280) (l : ℕ) [Fact l.Prime] M ε,
  IsPolynomialRingsNeZeroPred D → 3 ≤ M → M.Coprime l → 3 ∣ M * l → CoreArithmeticNs226 D ε → P D l M ε
def IsPolynomialRingsEqPred1598 : Prop := ∀ n (L : MatrixMatrixSumStruct n) (l : ℕ) [Fact l.Prime] (g : CoreArithmeticNs1920 n ℚ_[l]), (matrix_linear_nonempty_lem_12 L).Nonempty → matrixDef_514 L g → (∃ a, MatrixLinearNs1324 L g a) ∧
  ∀ a, MatrixLinearNs1324 L g a → ad L ℚ_[l] a ∈ Algebra.adjoin ℚ_[l] {g} ∧ (∀ a', MatrixLinearNs1324 L g a' → ∃ q : ℚ, 0 < q ∧ a' = (q : ℚ_[l]) • a) ∧
    (ArtinGaloisNs2082 (l : ℝ)⁻¹ g 1 → g ∈ Algebra.adjoin ℚ_[l] {ad L ℚ_[l] a})
def TensorLiouvilleNs22 : Prop := ∀ n (L : MatrixMatrixSumStruct n) (l : ℕ) [Fact l.Prime] (𝔥 : CoreArithmeticNs2466 n ℚ_[l]) (T : CoreArithmeticNs1920 n ℚ_[l]), (matrix_linear_nonempty_lem_12 L).Nonempty → MatrixLinearNs34 L T →
  IsOfFinOrder T → 𝔥.map T.mulVecLin = 𝔥 → (∃ a, T *ᵥ a - a ∉ matrix_linear_prop_lem_2132 L 𝔥) → ∀ r > 0, ∃ d c : ℕ, ∀ m,
    (∃ s : Finset (CoreArithmeticNs1920 n ℚ_[l]), l ^ (m * (d + 1)) ≤ c * s.card ∧ ∀ g ∈ s, matrixDef_514 L g ∧ ArtinGaloisNs2082 r g 1 ∧ ∀ g' ∈ s, MatrixLinearNs16 𝔥 m (g⁻¹ * g') → g = g') ∧
    ∃ s : Finset (CoreArithmeticNs1920 n ℚ_[l]), s.card ≤ c * l ^ (m * d) ∧ ∀ g, matrixDef_514 L g → g * T = T * g → ∃ g' ∈ s, matrixDef_514 L g' ∧ MatrixLinearNs16 𝔥 m (g'⁻¹ * g)
def IsLinearRecurrenceExistsPred52 : Prop := MatrixLinearNs1452.CoreArithmeticNs186 fun H _ _ => ∀ (K : Type) [NormedField K] [IsUltrametricDist K] [CharZero K], ∃ c : ℝ, ∀ g, MatrixLinearNs34 H.L g →
  ∃ a b, ∃ t ∈ MatrixLinearNs1452.T H (⊤ : Subring K), MatrixLinearNs34 H.L a ∧ MatrixLinearNs34 H.L b ∧ g = a * t * b ∧ ArtinGaloisNs2372 c a ∧ ArtinGaloisNs2372 c b
def IsLinearRecurrenceExistsPred6 : Prop := IsConvexMeasureNeZeroPred fun D _ _ M ε => IsMvpolyPolyMvpolyExistsPred18 D ∨ (∃ D₀ ι X, IsMvpolyPolyMvpolyExistsPred18 D₀ ∧ IsMatrixPrimeNormExistsPred4 D₀ D ι 1 X) → ConvexMeasureNs1308 D ε → FinrankStruct108 D M ε
def CardStruct106 : Prop := ∀ (D : PolynomialRingsNs280) M 𝒲 τ, IsPolynomialRingsNeZeroPred D → 0 < M → 3 ∣ M → MatrixLinearNs806.ConvexMeasureGenNs D M 𝒲 → 𝒲.Nonempty → D.MatrixLinearNs62 D τ → (∃ x ∈ D.X, coreArithmeticDef_224 τ x = x) →
  ¬ IsOfFinOrder τ → coreArithmeticDef_224 τ '' 𝒲 ⊆ 𝒲 → 𝒲 = D.X
def IsLinearRecurrenceNePred : Prop := IsConvexMeasureNeZeroPred fun D l _ M ε => ∀ j 𝒲, MatrixLinearNs806.ConvexMeasureGenNs D (M * l ^ (j + 1)) 𝒲 → 𝒲.Nonempty → 𝒲 ≠ D.X →
  ConvexMeasureCalculusNs (l := l) {α ∈ absDef_370 D M ε | coreArithmeticDef_224 α '' 𝒲 ⊆ 𝒲}
def IsPolynomialRingsExistsPred34 : Prop := IsConvexMeasureNeZeroPred fun D l _ M ε => ∀ y j W, GeneralPosition D M ε y → LinearRecurrenceNs128 D (M * l ^ (j + 1)) W → y ∈ W → W ≠ D.X →
  ConvexMeasureCalculusNs (l := l) {α ∈ absDef_370 D M ε | ∃ j' W', LinearRecurrenceNs128 D (M * l ^ (j + 1 + j')) W' ∧ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 (M * l ^ (j + 1))) W' = W ∧ coreArithmeticDef_224 α '' W' ⊆ W}
def IsMatrixLinearLtPred70 : Prop := IsConvexMeasureNeZeroPred fun D l _ M ε => FinrankStruct108 D M ε → ∃ c : ℕ, ∀ y j j' W W' (A : Finset (CoreArithmeticNs1920 D.n ℚ)), GeneralPosition D M ε y →
  LinearRecurrenceNs128 D (M * l ^ (j + 1)) W → LinearRecurrenceNs128 D (M * l ^ (j + 1 + j')) W' → abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 (M * l ^ (j + 1))) W' = W → y ∈ W → W ≠ D.X →
  (∀ α ∈ A, α ∈ absDef_370 D M ε ∧ coreArithmeticDef_224 α '' W' ⊆ W ∧ ∀ β ∈ A, CoreArithmeticNs3878 1 (α * β⁻¹) → α = β) → ∃ k₀ > 0, ∃ C, ∀ k C',
    ∃ m, A.card * k ^ MatrixLinearNs2372.F.dim D.X {f | ∃ k, D.ArtinGaloisNs1316 (M * l ^ (j + 1)) k f} W ≤ c * m ∧
      (k₀ ∣ k + C' → C ≤ C' → IsSumExistsPred28 (norm_ne_zero_of_deriv_inj_lem D (D.core_arithmetic_eq_of_matrix_lem_476 (M * l ^ (j + 1))) (k + C')) W m)
def IsMvpolyPolyAbsEqZeroPred14 : Prop := IsConvexMeasureNeZeroPred fun D l _ M ε => ∀ (Z : IsPolynomialRingsEqPred490 D.n ℚ_[l]) w₀ r (z : _ → Fin r → ℂ) Δ, W.CoreArithmeticNs40 D 3 w₀ z Δ → FinrankStruct108 D M ε → ε *ᵥ Z = Z →
  Z ≠ 0 → IsNilpotent (ad D.L ℚ_[l] Z) → ∃ c : ℕ, ∀ y w f (B : ℕ), GeneralPosition D M ε y → D.ArtinGaloisNs1316 3 w f → (∃ b ∈ D.X, f b ≠ 0) →
    (∀ (s : ℚ_[l]), ∀ α ∈ CoreArithmeticNs1252 D l M, ‖s‖ ≤ l ^ B → ArtinGaloisNs2082 1 (core_arithmetic_eq_lem_218 α * IsNilpotent.exp (s • ad D.L ℚ_[l] Z)) 1 → f (coreArithmeticDef_224 α y) = 0) →
    l ^ B ≤ (w + 2) ^ c

structure ConvexMeasureNs860 {D₀ : PolynomialRingsNs280} (U₀ : MatrixLinearNs1520 D₀.n) (y : IsPolynomialRingsEqPred490 D₀.n ℝ) (k : AlgClosureLoc10) {l : ℕ} [Fact l.Prime] {p : ℕ} (v : ArtinGaloisNs2550 p) (E : ℕ) (x : IsPolynomialRingsEqPred490 D₀.n ℝ)
    (w : ℕ → matrixLinearDef_768 D₀.n) (𝔱 : MatrixLinearNs1520 D₀.n) (W : CoreArithmeticNs1920 D₀.n ℚ_[l]) : Prop where
  matrix_linear_eq_lem_14106 : ArtinGaloisNs1640 D₀ U₀ ∧ ArtinGaloisNs72 D₀ ∧ D₀.submoduleDef_14 y = U₀ ∧ Minimal (fun V => D₀.CoreArithmeticNs236 V y ∧ V ≠ ⊥) U₀ ∧ p.Coprime (15 * l)
  pt : (S.C D₀).ArtinGaloisNs846 k y ∧ (S.C D₀).ArtinGaloisNs846 k x ∧ D₀.ConvexMeasureNs1540 𝔱 x ∧ D₀.cen 𝔱 = 𝔱
  abs_exists_lem_148 : ∀ j, w j ∈ D₀.core_arithmetic_eq_of_matrix_lem_476 3 ∧ MatrixLinearNs774 (l ^ j) (w j).1 (w (j + 1)).1 ∧ CoreArithmeticNs24 (S.C D₀) v E ((15 * l ^ j) ^ 3) (arithmeticAction (w (3 * j)) x) y
  lim : Tendsto (fun j => core_arithmetic_eq_lem_218 (matrixMatrixDef_106 (w j).1)) atTop (𝓝 W)
def IsConvexMeasureExistsPred102 : Prop := ∀ (D₀ : PolynomialRingsNs280) U₀ y k (l : ℕ) [Fact l.Prime] (ε : CoreArithmeticNs1920 D₀.n (IsAbsIffPred30 l)), ArtinGaloisNs1640 D₀ U₀ → ArtinGaloisNs72 D₀ → D₀.submoduleDef_14 y = U₀ →
  Minimal (fun V => D₀.CoreArithmeticNs236 V y ∧ V ≠ ⊥) U₀ → (S.C D₀).ArtinGaloisNs846 k y → MatrixLinearNs120 D₀ ε → let h_eq_hyp_2018 := coreArithmeticDef_26 ε (sum_eq_lem_6 l (S.C D₀) k y)
  ∃ k' p, ∃ v : ArtinGaloisNs2550 p, ∃ E x w, ∃ (𝔱 : MatrixLinearNs1520 D₀.n) (W : CoreArithmeticNs1920 D₀.n ℚ_[l]) (h_step_hyp_13098 : _), ∃ a ∈ h_eq_hyp_2018 ⊓ coreArithmeticDef_26 ε (W.mulVec '' (matrix_linear_eq_lem_11738 '' (𝔱 : Set _))), ConvexMeasureNs860 S U₀ y k' v E x w 𝔱 W ∧
    sum_eq_lem_6 l (S.C D₀) k' y = sum_eq_lem_6 l (S.C D₀) k y ∧ h_eq_hyp_2018 ≠ ⊥ ∧ h_eq_hyp_2018 ≤ h_step_hyp_13098 ∧ h_step_hyp_13098 ≤ LinearMap.range ε.mulVecLin ⊓ matrix_linear_prop_lem_2132 D₀.L h_eq_hyp_2018 ∧
    Lie.Sub D₀.L h_step_hyp_13098 ∧ IsLinearRecurrenceExistsPred56 D₀ y ε h_step_hyp_13098 ∧ ∀ b ∈ h_step_hyp_13098, (spectrum (IsAbsIffPred30 l) (ad D₀.L _ b)).ncard ≤ (spectrum (IsAbsIffPred30 l) (ad D₀.L _ a)).ncard
structure CoreArithmeticNs1968 {D₀ D : PolynomialRingsNs280} (ι : MatrixLinearNs898 D₀ D) {l : ℕ} [Fact l.Prime] (𝔩 : CoreArithmeticNs2466 D₀.n ℚ_[l]) (𝔱 : MatrixLinearNs1520 D₀.n) (W : CoreArithmeticNs1920 D₀.n ℚ_[l])
    (ε : CoreArithmeticNs1920 D.n ℚ_[l]) (t : CoreArithmeticNs1920 D.n ℚ) (W' : CoreArithmeticNs1920 D.n ℚ_[l]) (𝔥 𝔰 : CoreArithmeticNs2466 D.n ℚ_[l]) (h Z : IsPolynomialRingsEqPred490 D.n ℚ_[l]) : Prop where
  complexAnalyticDef_134 : IsPolynomialRingsNeZeroPred D ∧ (∃ X, IsMatrixPrimeNormExistsPred4 D₀ D ι 1 X) ∧ CoreArithmeticNs226 D ε ∧ ∀ a, submoduleDef_248 a ∈ Submodule.span ℤ {v | ∃ z x, IsMvpolyPolyExistsPred54 D ⊤ z ∧ v = matrixMatrixDef_106 z *ᵥ ι *ᵥ submoduleDef_248 x}
  tor : D.Hom D t ∧ IsOfFinOrder t ∧ PolynomialRingsChainNs4 (l := l) D (core_arithmetic_eq_lem_218 t) ∧ (∀ a ∈ 𝔱, t *ᵥ ι *ᵥ a = ι *ᵥ a) ∧ matrixDef_514 D.L W' ∧ PolynomialRingsChainNs4 D W' ∧ W' * injDef_100 ι = injDef_100 ι * W
  polynomial_rings_iff_lem_290 : (∃ ε', CoreArithmeticNs226 D ε' ∧ ε * ε' = 0 ∧ 𝔥 = Submodule.span ℚ_[l] {b | ∃ ω ∈ PureShimura.W.IsMvpolyPolyExistsPred54 D, ∃ a ∈ 𝔩, b = ε' *ᵥ core_arithmetic_eq_lem_218 ω *ᵥ injDef_100 ι *ᵥ a}) ∧
    𝔥.map (W' * core_arithmetic_eq_lem_218 t * W'⁻¹).mulVecLin = 𝔥 ∧ ∃ a, (W' * core_arithmetic_eq_lem_218 t * W'⁻¹) *ᵥ a - a ∉ matrix_linear_prop_lem_2132 D.L 𝔥
  core_arithmetic_eq_lem_6820 : abs_exists_lem D.L h = ⊤ ∧ (∀ a ∈ insert h (𝔰 : Set _), ε *ᵥ a = a ∧ (W' * core_arithmetic_eq_lem_218 t * W'⁻¹) *ᵥ a = a) ∧ Z ∈ 𝔰 ∧ Z ≠ 0 ∧
    IsNilpotent (ad D.L ℚ_[l] Z) ∧ ∀ a ∈ 𝔩, ε *ᵥ injDef_100 ι *ᵥ a ∈ wt D.L h 0 ⊓ matrix_linear_prop_lem_2132 D.L 𝔰 ⊔ ⨆ i > 0, wt D.L h i
def IsSubmoduleAbsSumExistsPred : Prop := ∀ (D : PolynomialRingsNs280) U₀ U y, IsPolynomialRingsNeZeroPred D → Top.PolynomialRingsNs232 D U₀ → Minimal (fun V => D.CoreArithmeticNs236 V y ∧ V ≠ ⊥) U₀ → D.submoduleDef_14 y = U₀ →
  D.CoreArithmeticNs236 U y → U ≠ ⊥ → ∃ F₄ : Subalgebra ℚ (CoreArithmeticNs1920 D.n ℚ), ↑F₄ ⊆ W.IsMvpolyPolyExistsPred54 D ∧
    U = Submodule.span ℚ {b | ∃ ω ∈ F₄, ∃ a ∈ U₀, b = ω *ᵥ a} ∧ ∃ (m : ℕ) (e : Fin m → IsPolynomialRingsEqPred490 D.n ℚ), (∀ i, e i ∈ U₀) ∧
      (∀ a ∈ U, ∃ ω : Fin m → _, (∀ i, ω i ∈ F₄) ∧ a = ∑ i, ω i *ᵥ e i) ∧
        ∀ ω : Fin m → _, (∀ i, ω i ∈ W.IsMvpolyPolyExistsPred54 D) → ∑ i, ω i *ᵥ e i = 0 → ω = 0
def IsMatrixLinearEqPred320 (P : ∀ {D₀ : PolynomialRingsNs280}, IsPolynomialRingsEqPred490 D₀.n ℝ → AlgClosureLoc10 → ∀ (l : ℕ) [Fact l.Prime], ℕ → IsPolynomialRingsEqPred490 D₀.n ℝ → (ℕ → matrixLinearDef_768 D₀.n) → MatrixLinearNs1520 D₀.n → CoreArithmeticNs1920 D₀.n ℚ_[l] → Prop) :
    Prop := ∀ (D₀ : PolynomialRingsNs280) U₀ y k (l : ℕ) [Fact l.Prime] p (v : ArtinGaloisNs2550 p) E x w 𝔱 W, ConvexMeasureNs860 S (D₀ := D₀) U₀ y k v E x w 𝔱 W → P y k l p x w 𝔱 W
def IsCompactNormExistsPred : Prop := IsMatrixLinearEqPred320 S fun {D₀} y k l _ _ _ _ 𝔱 W => ∀ (ε₀ : CoreArithmeticNs1920 D₀.n (IsAbsIffPred30 l)) h_step_hyp_13098 a h₀ h_step_hyp_41076, MatrixLinearNs120 D₀ ε₀ → let h_eq_hyp_2018 := coreArithmeticDef_26 ε₀ (sum_eq_lem_6 l (S.C D₀) k y)
  let I := LinearMap.range ε₀.mulVecLin
  a ∈ h_eq_hyp_2018 ⊓ coreArithmeticDef_26 ε₀ (W.mulVec '' (matrix_linear_eq_lem_11738 '' (𝔱 : Set _))) → h_eq_hyp_2018 ≠ ⊥ → h_eq_hyp_2018 ≠ I → h_eq_hyp_2018 ≤ h_step_hyp_13098 → h_eq_hyp_2018 ≤ matrix_linear_prop_lem_2132 D₀.L h_eq_hyp_2018 → WittSubspaceNs20 D₀.L I h_step_hyp_13098 a h₀ h_step_hyp_41076 → Pair D₀.L I a h_step_hyp_41076 →
  ∃ D ι ε t W' 𝔥 𝔰 h Z, CoreArithmeticNs1968 (D := D) ι (sum_eq_lem_6 l (S.C D₀) k y) 𝔱 W ε t W' 𝔥 𝔰 h Z ∧ ConvexMeasureNs1308 D ε ∧
    ∀ M, 3 ≤ M → M.Coprime l → ∀ α ∈ absDef_370 D M ε, GeneralPosition D M ε (coreArithmeticDef_224 (α * ι) y)
section
variable {D₀ D : PolynomialRingsNs280} (ι : MatrixLinearNs898 D₀ D) (k : AlgClosureLoc10) (y x : IsPolynomialRingsEqPred490 D₀.n ℝ) (Γ : Subgroup (matrixLinearDef_768 D.n)) (N M : ℕ) (A : Finset (MatrixLinearNs898 D₀ D))
def ArtinGaloisNs2462 : Prop := ∀ u, CoreArithmeticNs92 (S.C D) k (coreArithmeticDef_224 ι y) u → ∀ γ ∈ Γ, ∃ γ' ∈ Γ, MatrixLinearNs774 N (u N * γ.1) (γ'.1 * u N)
def CoreArithmeticNs2664 : Set (IsPolynomialRingsEqPred490 D.n ℝ) := {b | ∃ α ∈ A, ∃ γ₀ ∈ D₀.core_arithmetic_eq_of_matrix_lem_476 3, ∃ u u₀, CoreArithmeticNs92 (S.C D₀) k y u ∧ CoreArithmeticNs92 (S.C D₀) k x u₀ ∧
  MatrixLinearNs774 (M ^ 3) (u (M ^ 3) * γ₀.1) (u₀ (M ^ 3)) ∧ b = coreArithmeticDef_224 α (arithmeticAction γ₀ x)}
end
def IsFinrankCoprimeExistsPred2 : Prop := ∀ D₀ D (ι : MatrixLinearNs898 D₀ D), IsMvpolyPolyMvpolyExistsPred18 D₀ → ArtinGaloisNs72 D₀ → ∃ c : ℕ, ∀ (X : ℝ) Γ N M A k x y p (v : ArtinGaloisNs2550 p) (E d : ℕ),
  IsSubmoduleLogCardExistsPred Γ M (insert ι A) D.n X → ConvexMeasureCellNs8 D Γ N → N ∣ M → (∀ b ∈ ({x, y} : Set _), (S.C D₀).ArtinGaloisNs846 k b ∧ (S.C D₀).PolynomialRingsNs56 k b X) →
  (S.C D).ArtinGaloisNs846 k (coreArithmeticDef_224 ι y) → (Module.finrank ℚ k + E + p : ℝ) ≤ X → M.Coprime p → CoreArithmeticNs24 (S.C D₀) v E (M ^ 3) x y →
  ArtinGaloisNs2462 S ι k y Γ N → IsSumExistsPred4 D Γ (CoreArithmeticNs2664 S k y x M A) d → d * X ^ c < Γ.relIndex (D.core_arithmetic_eq_of_matrix_lem_476 3) →
  ∃ (w : ℕ) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ), (w : ℝ) ≤ (N + X) ^ c ∧ D.ArtinGaloisNs1316 3 w f ∧ (∃ b ∈ D.X, f b ≠ 0) ∧ ∀ α ∈ A, f (coreArithmeticDef_224 α y) = 0
def IsLinearRecurrenceEqPred172 : Prop := IsMatrixLinearEqPred320 S fun {D₀} y k l _ _ x w 𝔱 W => ∀ D ι ε t W' 𝔥 𝔰 h Z M₀,
  CoreArithmeticNs1968 (D := D) ι (sum_eq_lem_6 l (S.C D₀) k y) 𝔱 W ε t W' 𝔥 𝔰 h Z → M₀ ∣ 15 → 3 ≤ M₀ → M₀.Coprime l → 3 ∣ M₀ * l →
  ∃ k', k ≤ k' ∧ (S.C D).ArtinGaloisNs846 k' (coreArithmeticDef_224 ι y) ∧ ∀ (c : ℕ) (X₀ : ℝ), ∃ X ≥ X₀, ∃ Γ N j A B d, ∃ α₀ ∈ absDef_370 D M₀ ε,
    IsSubmoduleLogCardExistsPred Γ (15 * l ^ j) (insert ι A) D.n X ∧ ConvexMeasureCellNs8 D Γ N ∧ N ∣ 15 * l ^ j ∧ ArtinGaloisNs2462 S ι k' y Γ N ∧
    IsSumExistsPred4 D Γ (CoreArithmeticNs2664 S k' y (arithmeticAction (w (3 * j)) x) (15 * l ^ j) A) d ∧ d * X ^ c < Γ.relIndex (D.core_arithmetic_eq_of_matrix_lem_476 3) ∧ (N + X + 2) ^ c < (l : ℝ) ^ (B : ℕ) ∧
    ∀ s : ℚ_[l], ∀ α ∈ CoreArithmeticNs1252 D l M₀, ‖s‖ ≤ l ^ B → ArtinGaloisNs2082 1 (core_arithmetic_eq_lem_218 α * IsNilpotent.exp (s • ad D.L ℚ_[l] Z)) 1 →
      ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ β ∈ A, α * α₀ * ι = matrixMatrixDef_106 γ.1 * β
def IsPrimeNePred6 : Prop := ∀ (D₀ : PolynomialRingsNs280) U₀ y k (l : ℕ) [Fact l.Prime] (ε : CoreArithmeticNs1920 D₀.n (IsAbsIffPred30 l)), ArtinGaloisNs1640 D₀ U₀ → ArtinGaloisNs72 D₀ → D₀.submoduleDef_14 y = U₀ →
  Minimal (fun V => D₀.CoreArithmeticNs236 V y ∧ V ≠ ⊥) U₀ → (S.C D₀).ArtinGaloisNs846 k y → MatrixLinearNs120 D₀ ε → let h_eq_hyp_2018 := coreArithmeticDef_26 ε (sum_eq_lem_6 l (S.C D₀) k y)
  let I := LinearMap.range ε.mulVecLin
  h_eq_hyp_2018 = I ∨ ∃ h_step_hyp_13098 a h h_step_hyp_41076, h_eq_hyp_2018 ≤ h_step_hyp_13098 ∧ h_step_hyp_13098 ≤ matrix_linear_prop_lem_2132 D₀.L h_eq_hyp_2018 ∧ a ∈ h_eq_hyp_2018 ∧ IsLinearRecurrenceExistsPred56 D₀ y ε h_step_hyp_13098 ∧ WittSubspaceNs20 D₀.L I h_step_hyp_13098 a h h_step_hyp_41076 ∧ ¬ Pair D₀.L I a h_step_hyp_41076
def IsLinearRecurrenceEqPred160 : Prop := CoreArithmeticNs3740.IsLogCardExistsPred10 S → IsConvexMeasureExistsPred102 S → IsSeparableNcardExistsPred → IsCompactNormExistsPred S → IsLinearRecurrenceExistsPred6 → IsLinearRecurrenceEqPred172 S → IsFinrankCoprimeExistsPred2 S → IsMvpolyPolyAbsEqZeroPred14 → IsPrimeNePred6 S
def IsLinearRecurrenceEqPred204 : Prop := Ext S → IsLinearRecurrenceLePred2 → IsPolynomialRingsEqPred1598 → IsPrimeExistsPred54 → IsPrimeNePred6 S → IsPrimeMemPred6 S
end PureShimura.PolynomialRingsNs606
