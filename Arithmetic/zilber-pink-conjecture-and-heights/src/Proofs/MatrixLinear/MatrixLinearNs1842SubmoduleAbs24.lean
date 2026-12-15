import Proofs.PolynomialRings.ComplexAnalyticNs108PolynomialRingsStruct336
import Proofs.CoreArithmetic.MatrixLinearNs1842CombinatoricsGraphNs978
import Proofs.ComplexAnalytic.OptimalSubvarietiesComplexAnalytic96

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842
open Matrix Complex MatrixLinearNs2372 NumberField Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct MatrixLinearNs4 IsAbsEqPred26)
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated)
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisFramesNs coreArithmeticDef_62 coreArithmeticDef_2886 IsCardExistsPred94 CoreArithmeticNs1746 AbelianHeightsNs314 PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 mvpolyPolyMvpolyDef_4 mvpolyPolyDef_574 IsCardExistsPred20 MatrixLinearNs118 convex_measure_eq_lem_4730 IsExpAbsExistsPred ArtinGaloisClosureNs tensor_liouville_le_lem_2 mvpoly_poly_coeff_ne_zero_lem ConvexMeasureNs1988)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M m : ℕ}

def submoduleAbsDef_24 (r : ℕ) : Sub r := Submodule.span ℚ {S | S.IsSymm}
def combinatorics_graph_mem_lem_360 (𝔲 : Sub r) (T : ArtinGaloisNs1088 (g + r)) : Lie (g + r) := (tensorLiouvilleDef_70 𝔲 T).normalizer ⊓ LieSubalgebra.lieSpan ℚ _ {A | IsTensorLiouvilleExistsPred10 A}
def IsFinrankExistsPred108 (g M : ℕ) : Prop := ∀ r, ∃ c : ℕ, ∀ (T : ArtinGaloisNs1088 (g + r)) (k : AlgClosureLoc10) [NumberField k] y, PolynomialRingsNs1702 M T k y →
  ∃ N : ℕ, MatrixLinearNs466 (combinatorics_graph_mem_lem_360 ⊥ T) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ c
def IsFinrankExistsPred20 : Prop := ∀ g, ConvexMeasureNs412 (IsFinrankExistsPred108 g)
def Lw (g M : ℕ) : Prop := 64 ∣ M ∧ (∀ G, G = g ∨ G = g + g → ∃ c 𝒯, CoreArithmeticNs3170 G M c 𝒯 ∧ ∀ U, U ∈ 𝒯 ↔ IsCardExistsPred94 U) ∧ IsFinrankExistsPred108 (g + g) M
def CombinatoricsGraphAlgNs {G : ℕ} (L : ℕ) (𝔥 h_step_hyp_41076 : Lie G) (u : AbelianHeightsNs14 G ℤ) : Prop :=
  ∀ A, combinatoricsGraphDef_32 A ∈ 𝔥 → ∃ B, combinatoricsGraphDef_32 B ∈ h_step_hyp_41076 ∧ TensorLiouvilleNs68 L (u * A) (B * u)
def ArtinGaloisNs2462 {G : ℕ} (L : ℕ) (𝔥 : Lie G) (N : AbelianHeightsNs14 G ℤ) : Prop := ∀ A, combinatoricsGraphDef_32 A ∈ 𝔥 → ∃ B, combinatoricsGraphDef_32 B ∈ 𝔥 ∧ TensorLiouvilleNs68 L (N * A - A * N) B
def IsFinrankLtPred2 : Prop := ∀ g r σ (T T' : ArtinGaloisNs1088 (g + r)) u (𝔲 : Sub r), TensorLiouvilleStruct16 σ T T' u → PolynomialRingsNs2078 𝔲 →
  Module.finrank ℚ (combinatorics_graph_mem_lem_360 𝔲 T) = Module.finrank ℚ (combinatorics_graph_mem_lem_360 𝔲 T') ∧ ∀ L, 0 < L → CombinatoricsGraphAlgNs L (combinatorics_graph_mem_lem_360 𝔲 T) (combinatorics_graph_mem_lem_360 𝔲 T') (u L)
def CutOutInWeight (N : ℕ) (T : ArtinGaloisNs1088 (g + r)) : Prop := ∃ (e : AbelianHeightsNs14 g ℤ) (𝔨 : Lie g) (B : Submodule ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)) (v₀ : OptimalSubvarieties.MatrixLinearNs2262 g r ℤ),
  0 < N ∧ e * e = N • e ∧ eᵀ * J (Fin g) ℤ = J (Fin g) ℤ * e ∧ AbelianHeightsNs314 (N ^ 2) e ∧ AbelianHeightsNs314 (N ^ 2) v₀ ∧ IsMatrixMatrixEqZeroPred2 𝔨 ∧
  MatrixLinearNs1724 𝔨.toSubmodule N ∧ MatrixLinearNs1724 B N ∧ (∀ A ∈ 𝔨, combinatoricsGraphDef_32 e * A = N • A ∧ ∀ b ∈ B, A * b ∈ B) ∧
  (∀ b ∈ B, combinatoricsGraphDef_32 e * b = N • b ∧ linearRecurrenceDef 0 0 b 0 ∈ tensorLiouvilleDef_70 (submoduleAbsDef_24 r) T) ∧ toR (combinatoricsGraphDef_32 e) * artinGaloisDef_132 (tau_2 T) ∈ matrixLinearDef_666 𝔨 ∧
  toR (combinatoricsGraphDef_32 e) * polynomial_rings_eq_lem_2610 T - v₀.map Int.cast ∈ submoduleMatrixSubmoduleDef ℝ B ∧ MatrixLinearNs2372.submoduleAbsDef 𝔨 (tau_2 T) ⊆ MatrixLinearNs2372.submoduleAbsDef (MatrixLinearNs2372.submoduleDef_14 (tau_2 T)) (tau_2 T) ∧
  ∃ τ' ∈ MatrixLinearNs2372.submoduleAbsDef 𝔨 (tau_2 T), τ' ≠ tau_2 T
def CoreArithmeticStruct472 (X : ℝ) (T : ArtinGaloisNs1088 (g + r)) : Prop := ∃ (γ : IsMultiplicativeSpectrumPoint (g + r)) (N : ℕ), MatrixLinearNs1276 γ ∧ (N : ℝ) ≤ X ∧ CutOutInWeight N (arithmeticAction γ.1 T)
def IsMatrixLinearExistsPred192 : Prop := ∀ g M, Lw g M → ∀ r, ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∀ (T : ArtinGaloisNs1088 (g + r)) (k : AlgClosureLoc10) [NumberField k] y,
  PolynomialRingsNs1702 M T k y → ConvexMeasureNs1494 k (fun O => ¬ IsValExistsPred86 M T O) (ht y / A + A ^ c) ∨ CoreArithmeticStruct472 (A ^ c) T

def matrix_linear_le_lem_562 (L : ℕ) (c₀ : MatrixLinearNs1568 g M) (T : ArtinGaloisNs1088 (g + r)) (y : ArtinGaloisFramesNs (g + r)) : ℂ :=
  matrix_linear_ne_zero_lem_22 T (fun i => (y i : ℚ) / (4 * L)) / OptimalSubvarieties.co M T (none, c₀)
def CoreArithmeticNs1946 (L : ℕ) (y : ArtinGaloisFramesNs (g + r)) : Prop := ∃ (o : complexAnalyticDef_96 r) (μ : ℤ), |μ| ≤ L ∧ ∀ j, (y (.inr (Fin.natAdd g j)) : ℚ) = μ * suppCoeffDef o j
def MatrixLinearNs2108 (L : ℕ) (y : ArtinGaloisFramesNs (g + r)) : Prop := ∃ a, CoreArithmeticNs1946 L a ∧ ∀ j, y (.inr (Fin.natAdd g j)) = 4 * a (.inr (Fin.natAdd g j))
def matrix_det_eq_lem (η : ArtinGaloisFramesNs g) : ArtinGaloisFramesNs (g + r) := Sum.elim η 0 ∘ (matrix_linear_eq_lem_9940 g r).symm
structure MatrixLinearNs1768 (g r M m : ℕ) where
  (z ζ χ χ' : Fin m)
  (u u' ρ ρ' : tensorLiouvilleDef_74 g r M → Fin m)
abbrev MatrixLinearSizeNs2 (g r M : ℕ) := (Finset (tensorLiouvilleDef_74 g r M) × tensorLiouvilleDef_74 g r M) ⊕ (Finset (tensorLiouvilleDef_74 g r M) × (tensorLiouvilleDef_74 g r M → ℕ) × MatrixLinearNs1568 g M)
def IsAbsProdExistsPred (U : Finset (tensorLiouvilleDef_74 g r M)) : Prop := (∃ U₀, IsCardExistsPred94 U₀ ∧ ∀ c ∈ U₀, (none, c) ∈ U) ∧ ∀ o, ∃ c, (o, c) ∈ U
def Is {F : Type} [CommRing F] (I : MatrixLinearNs1768 g r M m) (C X : ℕ) (ξ : Fin m → F) : MatrixLinearSizeNs2 g r M → Prop
  | .inl (U, c₁) => IsAbsProdExistsPred U ∧ ξ I.χ * ∏ c ∈ U, ξ (I.u c) = 1 ∧ ξ I.χ' * ∏ c ∈ U, ξ (I.u' c) = 1 ∧
      ξ I.z = ξ (I.u c₁) - ξ (I.u' c₁) ∧ ∀ c, ξ (I.u c) - ξ (I.u' c) = ξ I.z * ξ (I.ρ c)
  | .inr (Z, a, c₁) => (none, c₁) ∉ Z ∧ 0 < a (none, c₁) ∧ (∀ c, a c ≤ X) ∧ ξ I.z = ξ (I.u (none, c₁)) ∧
      (∀ c, ξ (I.u' c) = ξ (I.u c)) ∧ (∀ c ∈ Z, ξ (I.u c) = 0) ∧
      (∀ c ∉ Z, ξ (I.u c) ^ a (none, c₁) = ξ I.z ^ a c * ξ (I.ρ c) ∧ ξ (I.ρ c) * ξ (I.ρ' c) = 1) ∧
      (∃ U, IsAbsProdExistsPred U ∧ Disjoint U Z) ∧ (∃ b : ArtinGaloisFramesNs g, ∀ c, MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs950 b c → (none, c) ∈ Z ∨ 0 < a (none, c)) ∧
      ∃ N₀ : ℕ, ∀ c ∉ Z, C * |(a c : ℚ) - N₀ * a (none, c₁) * (suppCoeffDef c.1 ⬝ᵥ suppCoeffDef c.1)| ≤ N₀
def ArtinGaloisNs1958 (I : MatrixLinearNs1768 g r M m) (c₀ : MatrixLinearNs1568 g M) (T T' : ArtinGaloisNs1088 (g + r)) (ξ : Fin m → ℂ) : Prop :=
  T ∈ absDef_574 g r ∧ T' ∈ absDef_574 g r ∧ OptimalSubvarieties.co M T (none, c₀) ≠ 0 ∧ OptimalSubvarieties.co M T' (none, c₀) ≠ 0 ∧ ξ I.ζ = MatrixLinearNs1842.hasDerivDef_8 M ∧
    ∀ c, ξ (I.u c) = F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) T c ∧ ξ (I.u' c) = F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) T' c
section
variable {F : Type} [Field F] (L : ℕ) (𝓗 : AbelianHeightsNs14 (g + r) ℤ → Prop) (ω z : F) (U U' : ArtinGaloisFramesNs (g + r) → F) (O : ValuationSubring F)
def MatrixLinearNs100 (a : AbelianHeightsNs14 (g + r) ℤ) : Prop := ∃ k : ℕ, ∀ x, MatrixLinearNs2108 L x → O.valuation (U x - ω ^ k * U' (a *ᵥ x)) < 1
def AbelianHeightsNs16 (M : ℕ) (γ : IsMultiplicativeSpectrumPoint (g + r)) : Prop := γ ∈ artin_galois_eq_lem_4852 g r M ∧ TensorLiouvilleNs68 32 (artin_galois_mem_lem_1100 γ.1) 1
def IsArtinGaloisExistsPred496 (M : ℕ) : Prop := ∃ γ, AbelianHeightsNs16 M γ ∧ MatrixLinearNs100 L ω U U' O γ.1
def ArtinGaloisNs2240 (N : AbelianHeightsNs14 (g + r) ℤ) : Prop :=
  CoreArithmeticNs1746 L (Nᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * N) ∧ ∀ j i, (L : ℤ) ∣ (N *ᵥ low ℤ g j) i
def IsValLtPred2 (a : ArtinGaloisFramesNs (g + r)) (η : ArtinGaloisFramesNs g) (D : ℕ) (k : ℤ) : Prop :=
  0 < D ∧ O.valuation (U ((4 : ℤ) • a + (2 * L : ℤ) • matrix_det_eq_lem η)) ^ D = O.valuation z ^ k
def IsAbsExistsPred382 (N : AbelianHeightsNs14 (g + r) ℤ) (s : ℤ) (a : ArtinGaloisFramesNs (g + r)) (D : ℕ) (k : ℤ) : Prop :=
  ∃ b t : ℤ, IsCoprime t L ∧ t * (s * L ^ 2 * k - D * coreArithmeticDef_62 (N *ᵥ a) a) = D * L * b
def CoreArithmeticNs170 : MatrixLinearSizeNs2 g r M → Prop
  | .inl _ => ∃ γ, AbelianHeightsNs16 M γ ∧ MatrixLinearNs100 L ω U U' O γ.1 ∧ 𝓗 γ.1
  | .inr _ => ∃ N, ∃ s : ℤ, IsCoprime s L ∧ ArtinGaloisNs2240 L N ∧ 𝓗 N ∧ ∀ a, CoreArithmeticNs1946 L a → ∃ η D k, IsValLtPred2 L z U' O a η D k ∧ IsAbsExistsPred382 L N s a D k
def CoreArithmeticNs3660 : MatrixLinearSizeNs2 g r M → Prop
  | .inl _ => ∀ γ, AbelianHeightsNs16 M γ → MatrixLinearNs100 L ω U U' O γ.1 → 𝓗 γ.1
  | .inr _ => ∃ N, ∃ s : ℤ, IsCoprime s L ∧ ArtinGaloisNs2240 L N ∧ 𝓗 N ∧ ∀ a η D k, CoreArithmeticNs1946 L a → IsValLtPred2 L z U' O a η D k → IsAbsExistsPred382 L N s a D k
end
def submoduleMatrixDef (L : ℕ) (𝔲 : Sub r) (T T' : ArtinGaloisNs1088 (g + r)) : MatrixLinearSizeNs2 g r M → AbelianHeightsNs14 (g + r) ℤ → Prop
  | .inl _ => CombinatoricsGraphAlgNs L (combinatorics_graph_mem_lem_360 𝔲 T) (combinatorics_graph_mem_lem_360 𝔲 T')
  | .inr _ => ArtinGaloisNs2462 L (combinatorics_graph_mem_lem_360 (submoduleAbsDef_24 r) T')
def CoreArithmeticNs96 (𝔲 : Sub r) (Y : ℝ) (B : ℕ) (T T' : ArtinGaloisNs1088 (g + r)) : MatrixLinearSizeNs2 g r M → Prop
  | .inl _ => IsCoreArithmeticExistsPred424 𝔲 Y T T' ∧ ∃ 𝔫, OptimalSubvarieties.ArtinGaloisNs1668 𝔫 T' ∧ (∀ A ∈ 𝔫, ∀ j, A *ᵥ low ℚ g j = 0) ∧ MatrixLinearNs466 𝔫 B ∧
      OptimalSubvarieties.submoduleAbsDef 𝔫 T' ⊆ OptimalSubvarieties.submoduleAbsDef (tensorLiouvilleDef_70 𝔲 T') T' ∧ T ∈ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (OptimalSubvarieties.submoduleAbsDef 𝔫 T')
  | .inr _ => CoreArithmeticStruct472 Y T'
def IsFinrankValExistsPred2 : Prop := ∀ g r M m, Lw g M → ∃ C c : ℕ, ∀ P : ℕ, 2 ≤ P → ∃ B : ℕ, ∀ (I : MatrixLinearNs1768 g r M m) (c₀ : MatrixLinearNs1568 g M) t
  (T T' : ArtinGaloisNs1088 (g + r)) (𝔲 : Sub r) (k : AlgClosureLoc10) [NumberField k] (y : Fin m → k), ArtinGaloisNs1958 I c₀ T T' (fun i => y i) → Is I C P y t →
  y I.z ≠ 0 → PolynomialRingsNs2078 𝔲 → Module.finrank ℚ (combinatorics_graph_mem_lem_360 𝔲 T) = Module.finrank ℚ (combinatorics_graph_mem_lem_360 𝔲 T') → CoreArithmeticNs96 𝔲 (P ^ c) B T T' t ∨
    ConvexMeasureNs1494 k (fun O => (∀ i, (y i : ℂ) ∈ O) ∧ O.valuation (y I.z : ℂ) < 1 ∧ ∀ O' : ValuationSubring ℂ,
      O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) → ∀ l n : ℕ, l.Prime → P + M + 2 * (g + r) < l → 0 < n →
        O'.valuation (l : ℂ) = 1 → CoreArithmeticNs3660 (l ^ n) (submoduleMatrixDef (l ^ n) 𝔲 T T' t) (y I.ζ : ℂ) (y I.z : ℂ) (matrix_linear_le_lem_562 (l ^ n) c₀ T)
          (matrix_linear_le_lem_562 (l ^ n) c₀ T') O' t) (ht y / P + P ^ c)

abbrev SchemesCurvesNs400 (g r : ℕ) := (g + g) + (r + r)
def primeDef_258 (j : Bool) (i : Fin (g + r)) : Fin (SchemesCurvesNs400 g r) := convex_measure_eq_lem_4402 g r g r (cond j (.inr i) (.inl i))
def norm_abs_exists_lem_4 (j : Bool) (v : complexAnalyticDef_90 (SchemesCurvesNs400 g r)) : ArtinGaloisNs1088 (g + r) := (sym v).submatrix (primeDef_258 j) (primeDef_258 j)
structure ConvexMeasureNs1758 {d e : Type} [Fintype d] [Fintype e] (c₀ : ℕ) (X : ℝ) (h : MvPolynomial d ℤ) (S : Set (WittSubspaceNs134 (SchemesCurvesNs400 g r) d e))
    (Γ : Subgroup (IsMultiplicativeSpectrumPoint (SchemesCurvesNs400 g r))) (ρ : Bool → Γ →* IsMultiplicativeSpectrumPoint (g + r)) : Prop where
  size : PolynomialRingsNs10 X h
  polynomial_rings_iff_lem_290 : AnalyticMvpolyPolyStruct (mvpolyPolyMvpolyDef_446 h) S Γ
  conn : IsConnected S
  core_arithmetic_eq_lem_17920 : ∀ p ∈ S, sym p.2.1 ∈ absDef_574 (g + g) (r + r) ∧ sym p.2.1 = zmodDef_96 (norm_abs_exists_lem_4 false p.2.1) (norm_abs_exists_lem_4 true p.2.1)
  grp : ∀ γ : Γ, γ.1.1 = matrixLinearDef_806 (ρ false γ).1 (ρ true γ).1 ∧ TensorLiouvilleNs68 4 γ.1.1 1 ∧ ∀ j, MatrixLinearNs1276 (ρ j γ)
  val_fld_2222 : IsCardExistsPred20 X S Γ
  low : ∀ p ∈ S, ∀ R : ℝ, 1 ≤ R → ‖p.1‖ ≤ Real.exp R → ∀ j,
    ((matrixLinearDef_1370 (norm_abs_exists_lem_4 j p.2.1)).map im + (X * R) • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef
  two : ∃ C : ℝ, ∀ p ∈ S, ∀ R : ℝ, 1 ≤ R → ‖p.1‖ ≤ Real.exp R → Real.exp (-R) ≤ ‖MvPolynomial.eval p.1 (mvpolyPolyMvpolyDef_446 h)‖ →
    ∀ j i i', |(matrixLinearDef_1370 (norm_abs_exists_lem_4 j p.2.1) i i').im| ≤ C * R
  artin_galois_eq_lem_3910 : ∀ Z : ℝ, 0 ≤ Z → ∀ p ∈ S, IsExpAbsExistsPred Z p.1 → (∃ N : ℕ, MatrixLinearNs466 (combinatorics_graph_mem_lem_360 ⊥ (sym p.2.1 : ArtinGaloisNs1088 (SchemesCurvesNs400 g r))) N ∧ (N : ℝ) ≤ (X + Z) ^ c₀) ∧
    ∀ j, ∃ α : IsMultiplicativeSpectrumPoint (g + r), MatrixLinearNs1276 α ∧ AbelianHeightsNs314 (Real.exp ((X + Z) ^ c₀)) (matrixLinearDef_1292 (arithmeticAction α.1 (norm_abs_exists_lem_4 j p.2.1)))
def IsTendstoMemPred (β : ℂ → ArtinGaloisNs1088 (g + r)) (b : ArtinGaloisNs1088 (g + r)) : Prop := b ∈ absDef_574 g r ∧ Tendsto (fun y : ℝ => β (y * I)) atTop (𝓝 b)
def IsMvpolyPolyFrequentlyPred2 (β : ℂ → ArtinGaloisNs1088 (g + r)) : Prop :=
  ∃ B : ℝ, ∃ᶠ y : ℝ in atTop, ∃ γ : IsMultiplicativeSpectrumPoint (g + r), MatrixLinearNs1276 γ ∧ AbelianHeightsNs314 B (matrixLinearDef_1292 (arithmeticAction γ.1 (β (y * I))))
structure MatrixLinearNs1132 {d e : Type} [Fintype e] (h : MvPolynomial (Option d) ℂ) (S : Set (WittSubspaceNs134 (SchemesCurvesNs400 g r) (Option d) e))
    (Γ : Subgroup (IsMultiplicativeSpectrumPoint (SchemesCurvesNs400 g r))) (ρ : Bool → Γ →* IsMultiplicativeSpectrumPoint (g + r)) (X s : ℝ) (y : d → ℂ) (n : ℕ)
    (β : Fin n → ℂ → TensorLiouvilleUltraNs (SchemesCurvesNs400 g r) e) (convex_measure_exists_lem_240 : Fin n → ℕ) (T : Fin n → Γ) : Prop where
  ind : AlgebraicIndependent ℚ y
  pos : 0 < s
  ne : ∀ u ∈ MatrixLinearNs4, MvPolynomial.eval (convex_measure_eq_lem_4730 s y u) h ≠ 0
  card : (n : ℝ) ≤ X
  matrix_linear_le_of_matrix_lem_2 : ∀ i, MatrixLinearNs118 S s y (β i)
  all : ∀ β', MatrixLinearNs118 S s y β' → ∃ i, ∃ γ ∈ Γ, ∀ u ∈ MatrixLinearNs4, β' u = IsAbsEqPred26 γ (β i u)
  monoAbsDef : ∀ u ∈ MatrixLinearNs4, ∀ q, (convex_measure_eq_lem_4730 s y u, q) ∈ S → ∃ β', MatrixLinearNs118 S s y β' ∧ β' u = q
  convex_measure_exists_lem_240 : ∀ i, 0 < convex_measure_exists_lem_240 i ∧ (convex_measure_exists_lem_240 i : ℝ) ≤ X ∧ ∀ u ∈ MatrixLinearNs4, β i (u + convex_measure_exists_lem_240 i) = IsAbsEqPred26 (T i).1 (β i u)
  threeSiteGhzOrWittVar : ∀ i j, ((ρ j (T i)).1 - 1) * ((ρ j (T i)).1 - 1) = 0 ∧ PolynomialRingsNs660 ((ρ j (T i)).1 - 1)
  lim : ∀ i j, (IsMvpolyPolyFrequentlyPred2 (fun u => norm_abs_exists_lem_4 j (β i u).1) → ∃ b, IsTendstoMemPred (fun u => norm_abs_exists_lem_4 j (β i u).1) b) ∧
    (artin_galois_mem_lem_1100 (ρ j (T i)).1 = 1 → ∃ b ∈ absDef_314 g, Tendsto (fun y : ℝ => tau_2 (norm_abs_exists_lem_4 j (β i (y * I)).1)) atTop (𝓝 b))
def IsIntegralExistsPred {Γ : Type} [Group Γ] (ρ : Bool → Γ →* IsMultiplicativeSpectrumPoint (g + r)) (κ : IsMultiplicativeSpectrumPoint (g + r)) (R γ : Γ) : MatrixLinearSizeNs2 g r M → AbelianHeightsNs14 (g + r) ℤ
  | .inl _ => (ρ true γ * κ * (ρ false γ)⁻¹).1
  | .inr _ => (ρ true (γ * R * γ⁻¹)).1 - 1
def CoreArithmeticNs1194 {G : ℕ} (l : ℕ) (b : Bool) (x y : AbelianHeightsNs14 G ℤ) : Prop := ∃ s : ℤ, IsCoprime s l ∧ (b = true → s = 1) ∧ TensorLiouvilleNs68 l x (s • y)
def CoreArithmeticNs3758 {Γ : Type} [Group Γ] (ρ : Bool → Γ →* IsMultiplicativeSpectrumPoint (g + r)) (β : ℂ → complexAnalyticDef_90 (SchemesCurvesNs400 g r)) (κ : IsMultiplicativeSpectrumPoint (g + r)) (R : Γ) : MatrixLinearSizeNs2 g r M → Prop
  | .inl _ => AbelianHeightsNs16 M κ ∧ ∃ b, IsTendstoMemPred (fun u => norm_abs_exists_lem_4 false (β u)) b ∧ IsTendstoMemPred (fun u => norm_abs_exists_lem_4 true (β u)) (arithmeticAction κ.1 b)
  | .inr _ => artin_galois_mem_lem_1100 (ρ true R).1 ≠ 1
def IsMvpolyPolyFinrankExistsPred64 : Prop := ∀ (g r M c₀ : ℕ) (d : Type) [Fintype d], ∃ c : ℕ, ∀ X : ℕ, 2 ≤ X → ∃ B : ℕ, ∀ (e : Type) [Fintype e]
  (h : MvPolynomial (Option d) ℤ) (S : Set (WittSubspaceNs134 (SchemesCurvesNs400 g r) (Option d) e)) Γ ρ, MvPolynomial.X none ∣ h → ConvexMeasureNs1758 c₀ X h S Γ ρ →
  ∃ s y n β convex_measure_exists_lem_240 T, MatrixLinearNs1132 (mvpolyPolyMvpolyDef_446 h) S Γ ρ X s y n β convex_measure_exists_lem_240 T ∧ ∀ (K : ℕ) (κ : Fin n → IsMultiplicativeSpectrumPoint (g + r)) (t : MatrixLinearSizeNs2 g r M), ∃ CoreArithmeticNs1070 : ℕ, 0 < CoreArithmeticNs1070 ∧
    (CoreArithmeticNs1070 : ℝ) ≤ Real.exp ((X + K) ^ c) ∧ ∀ p ∈ S, ∀ 𝔲 : Sub r, PolynomialRingsNs2078 𝔲 →
      Module.finrank ℚ (combinatorics_graph_mem_lem_360 𝔲 (norm_abs_exists_lem_4 false p.2.1)) = Module.finrank ℚ (combinatorics_graph_mem_lem_360 𝔲 (norm_abs_exists_lem_4 true p.2.1)) →
      CoreArithmeticNs96 𝔲 (X ^ c) B (norm_abs_exists_lem_4 false p.2.1) (norm_abs_exists_lem_4 true p.2.1) t ∨ ∀ l : ℕ, l.Prime → ¬ l ∣ CoreArithmeticNs1070 → ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ i,
        CoreArithmeticNs3758 ρ (fun u => (β i u).1) (κ i) (T i) t → ArtinGaloisClosureNs K c fun γ : Γ => ∃ γ', CoreArithmeticNs1194 l t.isLeft (IsIntegralExistsPred ρ (κ i) (T i) γ t)
          (IsIntegralExistsPred ρ (κ i) (T i) γ' t) ∧ submoduleMatrixDef (l ^ n₀) 𝔲 (norm_abs_exists_lem_4 false p.2.1) (norm_abs_exists_lem_4 true p.2.1) t (IsIntegralExistsPred ρ (κ i) (T i) γ' t)
end OptimalSubvarieties.MatrixLinearNs1842
