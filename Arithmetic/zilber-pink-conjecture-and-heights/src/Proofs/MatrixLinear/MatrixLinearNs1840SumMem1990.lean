import Proofs.PolynomialRings.ComplexAnalyticNs108DiffOnDiff
import Proofs.AbelianHeights.MatrixLinearNs1842PrimeAbsStruct
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 MatrixLinearNs2678 CoreArithmeticNs908 MatrixLinearNs42 ConvexMeasureNs1988 ConvexMeasureNs104 Eqv complexAnalyticDef_72)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def sum_mem_lem_1990 (lam : ℝ) (w : complexAnalyticDef_90 (g + r)) : ArtinGaloisNs1088 (g + r) := sym w + IsMatrixCoeffMatrixEqZeroPred g (-((lam : ℂ) * I) • (1 : ArtinGaloisNs1088 r))
structure MatrixLinearStruct178 {Γ : Type} [Group Γ] (c₀ : ℕ) (ρ : Γ →* IsMultiplicativeSpectrumPoint (g + r)) (π : Γ →* IsMultiplicativeSpectrumPoint g) (𝒯 : Set (ArtinGaloisNs1088 (g + r))) (A : Set Γ)
    (a : MatrixLinearNs2678 (g + r)) (lam Y : ℝ) : Prop where
  two : 2 ≤ Y
  sz : |lam| ≤ Real.exp Y
  mem : 𝒯 ⊆ absDef_574 g r
  prop_fld_1120 : ∀ γ, MatrixLinearNs1276 (ρ γ) ∧ (π γ).1 = artin_galois_mem_lem_1100 (ρ γ).1
  artin_galois_exists_of_submodule_lem : ∀ γ, ∀ T ∈ 𝒯, arithmeticAction (ρ γ).1 T ∈ 𝒯
  pure : ConvexMeasureNs1988 (fun _ => π) ((fun T _ => tau_2 T) '' 𝒯)
  mon : ∀ U : Submodule ℚ (AbelianHeightsNs14 (g + r) ℚ), (∀ x ∈ U, IsTensorLiouvilleExistsPred10 x ∧ ∀ γ, combinatoricsGraphDef_32 (ρ γ).1 * x * combinatoricsGraphDef_32 (ρ γ)⁻¹.1 ∈ U) →
    ∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, ∀ x ∈ U, (matrixLinearDef_1292 T - matrixLinearDef_1292 T') * toC x - toC x * (matrixLinearDef_1292 T - matrixLinearDef_1292 T') ∈ submoduleMatrixSubmoduleDef ℂ U
  gen : Submonoid.closure A = ⊤
  base : a.IsAnalyticLtPred ∧ a.c = 0 ∧ Real.exp (-Y) ≤ a.R
  ch : ∃ k : ℕ, (k : ℝ) ≤ Y ∧ ∀ γ ∈ A, CoreArithmeticNs908 MatrixLinearNs42 k a (a.map (complexAnalyticDef_36 (ρ γ)))
  norm_le_lem_740 : ∀ m Q : ℕ, 0 < Q → m ≤ Q → (m : ℝ) / Q < a.R → sum_mem_lem_1990 lam (a.β (m / Q)) ∈ 𝒯 ∧
    ∃ N : ℕ, MatrixLinearNs466 (combinatorics_graph_mem_lem_360 ⊥ (sum_mem_lem_1990 lam (a.β (m / Q)))) N ∧ (N : ℝ) ≤ (Y + Real.log Q) ^ c₀
def ZmodStruct6 : Prop := ∀ g r c₀, ∃ c : ℕ, ∀ (Γ : Type) [Group Γ] (ρ : Γ →* IsMultiplicativeSpectrumPoint (g + r)) π 𝒯 A a (lam Y : ℝ) (δ : IsMultiplicativeSpectrumPoint (g + r)),
  MatrixLinearStruct178 c₀ ρ π 𝒯 A a lam Y → MatrixLinearNs1276 δ → AbelianHeightsNs314 (Real.exp Y) (IsAbsExistsPred380 (complexAnalyticDef_36 δ (a.β 0))) → ∃ T ∈ 𝒯, ∃ N N' : ℕ, (N : ℝ) ≤ Y ^ c ∧
    (N' : ℝ) ≤ Real.exp (Y ^ c) ∧ MatrixLinearNs466 (combinatorics_graph_mem_lem_360 ⊥ T) N ∧ MatrixLinearNs1724 (combinatorics_graph_mem_lem_360 ⊥ (arithmeticAction δ.1 T)).toSubmodule N' ∧ ∀ P ∈ 𝒯, OptimalSubvarieties.ConvexMeasureNs1540 (combinatorics_graph_mem_lem_360 ⊥ T) P

def IsMatrixLinearMemPred68 : Prop := ∀ g r, ∀ T ∈ absDef_574 g r, OptimalSubvarieties.ConvexMeasureNs1540 (combinatorics_graph_mem_lem_360 ⊥ T) T ∧ OptimalSubvarieties.submoduleAbsDef (combinatorics_graph_mem_lem_360 ⊥ T) T ⊆ OptimalSubvarieties.submoduleAbsDef (tensorLiouvilleDef_70 ⊥ T) T ∧
  (∀ A, IsTensorLiouvilleExistsPred10 A → A ∈ (combinatorics_graph_mem_lem_360 ⊥ T).normalizer → A ∈ combinatorics_graph_mem_lem_360 ⊥ T) ∧
  ∀ γ : IsMultiplicativeSpectrumPoint (g + r), MatrixLinearNs1276 γ → MatrixLinearNs2372.CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ.1) (combinatorics_graph_mem_lem_360 ⊥ T) (combinatorics_graph_mem_lem_360 ⊥ (arithmeticAction γ.1 T))
def CoreArithmeticNs626 (B : ℝ) (T : ArtinGaloisNs1088 (g + r)) : Prop := AbelianHeightsNs314 B (artinGaloisDef_132 (tau_2 T)) ∧ AbelianHeightsNs314 B (polynomial_rings_eq_lem_2610 T) ∧ AbelianHeightsNs314 B (matrixLinearDef_1370 T)
def MvpolyPolyTotDegStruct32 : Prop := ∀ g r, ∃ c : ℕ, ∀ (lam : ℝ), ∀ w ∈ ArtinGaloisNs2080 (g + r), sum_mem_lem_1990 lam w ∈ absDef_574 g r ∧
  (∀ γ : IsMultiplicativeSpectrumPoint (g + r), MatrixLinearNs1276 γ → sum_mem_lem_1990 lam (complexAnalyticDef_36 γ w) = arithmeticAction γ.1 (sum_mem_lem_1990 lam w)) ∧
  ∀ B : ℝ, 2 ≤ B → |lam| ≤ B → AbelianHeightsNs314 B (IsAbsExistsPred380 w) → AbelianHeightsNs314 (B ^ c) (sum_mem_lem_1990 lam w) ∧ CoreArithmeticNs626 (B ^ c) (sum_mem_lem_1990 lam w)
def IsMatrixExistsPred128 : Prop := ∀ g r (c : ℝ), 0 < c → ∃ e : ℕ, ∀ T ∈ absDef_574 g r, ∀ (γ : IsMultiplicativeSpectrumPoint (g + r)) (B : ℝ), 2 ≤ B → CoreArithmeticNs626 B T → MatrixLinearNs1276 γ →
  IsSubmoduleMatrixAbsLePred c (arithmeticAction γ.1 T) → AbelianHeightsNs314 (B ^ e) γ.1 ∧ AbelianHeightsNs314 (B ^ e) γ⁻¹.1
def matrixMatrixDef_222 {m n : Type} (q : ℕ) (z : Matrix m n ℤ) : Matrix m n ℚ := (q : ℚ)⁻¹ • z.map Int.cast
def MatrixLinearNs1280 (N q : ℕ) (v₀ : OptimalSubvarieties.MatrixLinearNs2262 g r ℤ) (s₀ : MatrixLinearNs1734 r ℤ) (𝔥 : Lie g) (B : Submodule ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)) (L : Sub r)
    (𝔮 : Lie (g + r)) : Prop := 0 < q ∧ q ≤ N ∧ s₀.IsSymm ∧ (∀ i j, |v₀ i j| ≤ N) ∧ (∀ i j, |s₀ i j| ≤ N) ∧ CoreArithmeticNs1322 𝔥 B L ∧
  MatrixLinearNs2372.CoreArithmeticNs3204 (combinatorics_graph_eq_lem_20 1 (matrixMatrixDef_222 q v₀) (matrixMatrixDef_222 q s₀)) (mk true 𝔥 B L) 𝔮 ∧ MatrixLinearNs1724 𝔥.toSubmodule N ∧ MatrixLinearNs1724 B N ∧ MatrixLinearNs1724 L N
def IsSubmoduleProdEventuallyPred2 : Prop := ∀ g r, ∃ e : ℕ, (∀ N q v₀ s₀ 𝔥 B L (𝔮 : Lie (g + r)), MatrixLinearNs1280 N q v₀ s₀ 𝔥 B L 𝔮 →
    MatrixLinearNs1724 𝔮.toSubmodule ((N + 2) ^ e)) ∧ ∀ (N : ℕ) (γ : IsMultiplicativeSpectrumPoint (g + r)) (𝔮 val_fld_1926 : Lie (g + r)), AbelianHeightsNs314 N γ.1 → AbelianHeightsNs314 N γ⁻¹.1 →
    MatrixLinearNs2372.CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ.1) 𝔮 val_fld_1926 → MatrixLinearNs1724 val_fld_1926.toSubmodule N → MatrixLinearNs1724 𝔮.toSubmodule ((N + 2) ^ e)
def card_abs_prod_le_lem {m n R : Type} [Fintype m] [Fintype n] [Ring R] (l : Matrix m n ℤ) (x : Matrix m n R) : R := ∑ i, ∑ j, l i j * x i j
def TensorLiouvilleNs22 : Prop := ∀ (m n : Type) [Fintype m] [Fintype n], ∃ e : ℕ, ∀ N : ℕ,
  (∃ 𝒰 : Finset (Submodule ℚ (Matrix m n ℚ)), 𝒰.card ≤ (N + 2) ^ e ∧ ∀ U, MatrixLinearNs1724 U N → U ∈ 𝒰) ∧
  ∀ (U : Submodule ℚ (Matrix m n ℚ)) x, MatrixLinearNs1724 U N → x ∉ U → ∃ l : Matrix m n ℤ, AbelianHeightsNs314 ((N + 2) ^ e) l ∧ card_abs_prod_le_lem l x ≠ 0 ∧
    ∀ y ∈ U, card_abs_prod_le_lem l y = 0
def MatrixLinearNs98 {R : Type} [CommRing R] (P : Fin r → Fin r → AbelianHeightsNs14 g R) (x : OptimalSubvarieties.MatrixLinearNs2262 g r R) : OptimalSubvarieties.MatrixLinearNs2262 g r R :=
  ∑ j, ∑ k, P j k * x * single k j (1 : R)
def IsSubmoduleExistsPred94 : Prop := ∀ g r, ∃ e : ℕ, ∀ (𝔥 : Lie g) (B : Submodule ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)) τ (X : ℝ), 2 ≤ X → MatrixLinearNs2372.ConvexMeasureNs1540 𝔥 τ →
  AbelianHeightsNs314 X (artinGaloisDef_132 τ) → (∀ A ∈ 𝔥, ∀ v ∈ B, A * v ∈ B) → ∃ P : Fin r → Fin r → AbelianHeightsNs14 g ℚ, (∀ x, MatrixLinearNs98 P x ∈ B) ∧ (∀ x ∈ B, MatrixLinearNs98 P x = x) ∧
    ∀ j k, AbelianHeightsNs314 (X ^ e) (P j k) ∧ ∀ A ∈ 𝔥, A * P j k = P j k * A
def ArtinGaloisStruct484 : Prop := ∀ g (𝒯 : Set (ArtinGaloisNs1088 g)) (γ : IsMultiplicativeSpectrumPoint g) (x : AbelianHeightsNs14 g ℚ), 𝒯.Nonempty → 𝒯 ⊆ absDef_314 g → TensorLiouvilleNs68 4 γ.1 1 →
  (∀ τ ∈ 𝒯, arithmeticAction γ⁻¹.1 τ ∈ 𝒯) → (∀ τ ∈ 𝒯, artinGaloisDef_132 τ * toR x = toR x * artinGaloisDef_132 τ) → combinatoricsGraphDef_32 γ.1 * x = x * combinatoricsGraphDef_32 γ.1

def ArtinGaloisNs1758 (B : ℝ) (T : ArtinGaloisNs1088 (g + r)) : Prop := T ∈ absDef_574 g r ∧ AbelianHeightsNs314 B T ∧ CoreArithmeticNs626 B T
def ComplexAnalyticNs196 (F : ArtinGaloisNs1088 (g + r) → ℂ) : Prop := ∀ T : complexAnalyticDef_90 (g + r) → ArtinGaloisNs1088 (g + r), (∀ i j, Differentiable ℂ fun w => T w i j) →
  Differentiable ℂ fun w => F (T w)
def PolynomialRingsNs2168 (𝔮 : Lie (g + r)) (B ε : ℝ) (T₁ : ArtinGaloisNs1088 (g + r)) : Prop := ArtinGaloisNs1758 B T₁ ∧ ∀ (F : ArtinGaloisNs1088 (g + r) → ℂ) (M : ℝ), ComplexAnalyticNs196 F →
  (∀ T, ArtinGaloisNs1758 B T → ‖F T‖ ≤ M) → (∀ T, OptimalSubvarieties.ConvexMeasureNs1540 𝔮 T → F T = 0) → ‖F T₁‖ ≤ M * ε
def IsMatrixLinearIffPred118 : Prop := ∀ g r (b : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) (c : MatrixLinearNs1734 r ℚ) 𝔥 B L 𝔮, c.IsSymm → CoreArithmeticNs1322 𝔥 B L → MatrixLinearNs2372.CoreArithmeticNs3204 (combinatorics_graph_eq_lem_20 1 b c) (mk true 𝔥 B L) 𝔮 →
  ∀ T ∈ absDef_574 g r, OptimalSubvarieties.ConvexMeasureNs1540 𝔮 T ↔ MatrixLinearNs2372.ConvexMeasureNs1540 𝔥 (tau_2 T) ∧ polynomial_rings_eq_lem_2610 T - submoduleMatrixMatrixDef_2 b ∈ submoduleMatrixSubmoduleDef ℝ B ∧
    matrixLinearDef_1370 T - matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 c + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) (polynomial_rings_eq_lem_2610 T)) ∈ submoduleMatrixSubmoduleDef ℂ L
def SchemesCurvesNs34 : Prop := ∀ g r, ∃ c : ℕ, ∀ (Γ : Type) [Group Γ] (ρ : Γ →* IsMultiplicativeSpectrumPoint (g + r)) (π : Γ →* IsMultiplicativeSpectrumPoint g) (𝒯 : Set (Bool → ArtinGaloisNs1088 g))
  (A : Set Γ) (B ε : ℝ) (N : ℕ) (𝔥 : Lie g) 𝔮 T₀, ConvexMeasureNs1988 (fun _ => π) 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → (N : ℝ) ≤ B →
  MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsNs1658 π A B → MatrixLinearNs1724 𝔥.toSubmodule N → (∀ T, OptimalSubvarieties.ConvexMeasureNs1540 𝔮 T → MatrixLinearNs2372.ConvexMeasureNs1540 𝔥 (tau_2 T)) → OptimalSubvarieties.ConvexMeasureNs1540 𝔮 T₀ → (fun _ => tau_2 T₀) ∈ 𝒯 →
  ArtinGaloisNs1758 B T₀ → (∀ γ, tau_2 (arithmeticAction (ρ γ).1 T₀) = arithmeticAction (π γ).1 (tau_2 T₀)) → (∀ γ, ConvexMeasureNs104 A c γ → PolynomialRingsNs2168 𝔮 B ε (arithmeticAction (ρ γ).1 T₀)) → 0 ≤ ε →
  ε * B ^ c ≤ 1 → ∀ τ ∈ 𝒯, MatrixLinearNs2372.ConvexMeasureNs1540 𝔥 (τ false)
def ArtinGaloisNs674 : Prop := ∀ g r, ∃ c : ℕ, ∀ (B ε : ℝ) (N q : ℕ) v₀ s₀ 𝔥 U L (𝔮 : Lie (g + r)) T₀ (γ : IsMultiplicativeSpectrumPoint (g + r)), 2 ≤ B → (N : ℝ) ≤ B →
  MatrixLinearNs1280 N q v₀ s₀ 𝔥 U L 𝔮 → OptimalSubvarieties.ConvexMeasureNs1540 𝔮 T₀ → MatrixLinearNs1276 γ → PolynomialRingsNs2168 𝔮 B ε (arithmeticAction γ.1 T₀) → MatrixLinearNs2372.ConvexMeasureNs1540 𝔥 (tau_2 (arithmeticAction γ.1 T₀)) →
  (∀ x : AbelianHeightsNs14 g ℚ, (∀ A ∈ 𝔥, A * x = x * A) → combinatoricsGraphDef_32 (artin_galois_mem_lem_1100 γ.1) * x = x * combinatoricsGraphDef_32 (artin_galois_mem_lem_1100 γ.1)) → 0 ≤ ε → ε * B ^ c ≤ 1 →
    OptimalSubvarieties.ConvexMeasureNs1540 𝔮 (arithmeticAction γ.1 T₀)
def IsSubmoduleAbsExistsPred46 : Prop := ∀ g r c₀, ∃ c : ℕ, ∀ (Γ : Type) [Group Γ] (ρ : Γ →* IsMultiplicativeSpectrumPoint (g + r)) π 𝒯 A a (lam Y Z : ℝ) (δ : IsMultiplicativeSpectrumPoint (g + r)),
  MatrixLinearStruct178 c₀ ρ π 𝒯 A a lam Y → MatrixLinearNs1276 δ → AbelianHeightsNs314 (Real.exp Y) (IsAbsExistsPred380 (complexAnalyticDef_36 δ (a.β 0))) → Y ≤ Z → ∃ (𝔮 : Lie (g + r)) (P : Finset ℂ),
    Real.exp Z ≤ P.card ∧ ∀ t ∈ P, t ∈ closedBall a.c (a.R / 18) ∧ sum_mem_lem_1990 lam (a.β t) ∈ 𝒯 ∧
      combinatorics_graph_mem_lem_360 ⊥ (arithmeticAction δ.1 (sum_mem_lem_1990 lam (a.β t))) = 𝔮 ∧ ∃ (N N' : ℕ) (γ : IsMultiplicativeSpectrumPoint (g + r)), (N : ℝ) ≤ Z ^ c ∧ (N' : ℝ) ≤ Real.exp (Z ^ c) ∧
        MatrixLinearNs466 (combinatorics_graph_mem_lem_360 ⊥ (sum_mem_lem_1990 lam (a.β t))) N ∧ MatrixLinearNs1724 𝔮.toSubmodule N' ∧ MatrixLinearNs1276 γ ∧ AbelianHeightsNs314 N' γ.1 ∧ AbelianHeightsNs314 N' γ⁻¹.1 ∧
        ∃ q v₀ s₀ 𝔥 U L, MatrixLinearNs1280 N' q v₀ s₀ 𝔥 U L (combinatorics_graph_mem_lem_360 ⊥ (arithmeticAction γ.1 (arithmeticAction δ.1 (sum_mem_lem_1990 lam (a.β t)))))
def coreArithmeticDef_2390 : Prop := ∀ g r c₀ (Γ : Type) [Group Γ] (ρ : Γ →* IsMultiplicativeSpectrumPoint (g + r)) π 𝒯 A a (lam Y : ℝ), MatrixLinearStruct178 c₀ ρ π 𝒯 A a lam Y →
  ∀ T ∈ 𝒯, (∀ γ ∈ A, OptimalSubvarieties.ConvexMeasureNs1540 (combinatorics_graph_mem_lem_360 ⊥ T) (arithmeticAction (ρ γ).1 T)) → ∀ P ∈ 𝒯, OptimalSubvarieties.ConvexMeasureNs1540 (combinatorics_graph_mem_lem_360 ⊥ T) P
end OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840
