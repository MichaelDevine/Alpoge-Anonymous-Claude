import Proofs.MatrixLinear.ComplexAnalyticNs108MatrixLinearExists
import Proofs.MatrixLinear.MatrixLinearNs1842SubmoduleAbs24

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842
open Matrix Complex MatrixLinearNs2372 NumberField Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct MatrixLinearNs4 IsAbsEqPred26)
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated CoreArithmeticNs1650 MatrixLinearNs1270)
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisFramesNs coreArithmeticDef_62 sumDef_8 coreArithmeticDef_20 coreArithmeticDef_2886 IsCardExistsPred94 CoreArithmeticNs1746 AbelianHeightsNs314 PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 mvpolyPolyMvpolyDef_4 mvpolyPolyDef_574 IsCardExistsPred20 MatrixLinearNs118 convex_measure_eq_lem_4730 IsExpAbsExistsPred ArtinGaloisClosureNs tensor_liouville_le_lem_2 mvpoly_poly_coeff_ne_zero_lem ConvexMeasureNs1988 ConvexMeasureNs104 IsArtinGaloisPropPred116 IsMvpolyPolyAnalyticExistsPred4 IsTendstoExistsPred4 CoreArithmeticNs28)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M m : ℕ}

def PrimeAbsStruct : Prop := ∀ (p : Type) [Fintype p], ∃ c : ℕ, ∀ (G : Type) [Group G] (y : G → p → ℤ) (A : Set G) (K : ℕ) (B : ℝ),
  Submonoid.closure A = ⊤ → MatrixLinearNs2372.ComplexAnalyticNs108.IsMatrixLinearExistsPred384 y → 2 ≤ B → (∀ k γ, ConvexMeasureNs104 A k γ → ∀ i, |(y γ i : ℝ)| ≤ B ^ (k + 1)) →
  ∃ CoreArithmeticNs1070 : ℕ, 0 < CoreArithmeticNs1070 ∧ (CoreArithmeticNs1070 : ℝ) ≤ B ^ (K + 2) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ CoreArithmeticNs1070 → ∀ φ : (p → ℤ) →+ ℤ, (∀ γ, φ (y γ) = 0) ∨
    ∃ j : ℕ, ArtinGaloisClosureNs K c fun γ => ∃ γ', ∃ s : ℤ, (∀ i, (l : ℤ) ∣ y γ i - s * y γ' i) ∧ (l : ℤ) ^ (j + 1) ∣ φ (y γ')
structure AbelianHeightsStruct12 {G : Type} [Group G] (ρ : Bool → G →* IsMultiplicativeSpectrumPoint (g + r)) (π : Bool → G →* IsMultiplicativeSpectrumPoint g) (𝒯 : Set (Bool → ArtinGaloisNs1088 (g + r))) : Prop where
  mem : ∀ T ∈ 𝒯, ∀ j, T j ∈ absDef_574 g r
  prop_fld_1120 : ∀ j γ, MatrixLinearNs1276 (ρ j γ) ∧ (π j γ).1 = artin_galois_mem_lem_1100 (ρ j γ).1
  artin_galois_exists_of_submodule_lem : ∀ γ, ∀ T ∈ 𝒯, (fun j => arithmeticAction (ρ j γ).1 (T j)) ∈ 𝒯
  pure : ConvexMeasureNs1988 π ((fun T j => tau_2 (T j)) '' 𝒯)
  mon : ∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, ∃ (n : ℕ) (c : Fin n → ℂ) (γ : Fin n → G), ∀ Y : AbelianHeightsNs14 (SchemesCurvesNs400 g r) ℚ, IsTensorLiouvilleExistsPred10 Y →
    let D := matrixLinearDef_1292 (zmodDef_96 (T false) (T true)) - matrixLinearDef_1292 (zmodDef_96 (T' false) (T' true))
    D * toC Y - toC Y * D = ∑ i, c i • toC (combinatoricsGraphDef_32 (matrixLinearDef_806 (ρ false (γ i)).1 (ρ true (γ i)).1) * Y *
      combinatoricsGraphDef_32 (matrixLinearDef_806 (ρ false (γ i))⁻¹.1 (ρ true (γ i))⁻¹.1) - Y)
def AbelianHeightsStruct196 : Prop := ∀ g r (G : Type) [Group G] (ρ : Bool → G →* IsMultiplicativeSpectrumPoint (g + r)) π 𝒯 (𝔲 : Sub r), AbelianHeightsStruct12 ρ π 𝒯 → PolynomialRingsNs2078 𝔲 → ∀ s ∈ 𝒯,
  ∃ 𝔞 : Lie (g + r), (∀ A, A ∈ 𝔞 ↔ ∀ γ, combinatoricsGraphDef_32 (ρ true γ).1 * A * combinatoricsGraphDef_32 (ρ true γ)⁻¹.1 ∈ combinatorics_graph_mem_lem_360 𝔲 (s true)) ∧
    (∀ T ∈ 𝒯, OptimalSubvarieties.ArtinGaloisNs1668 𝔞 (T true)) ∧ OptimalSubvarieties.submoduleAbsDef 𝔞 (s true) ⊆ OptimalSubvarieties.submoduleAbsDef (tensorLiouvilleDef_70 𝔲 (s true)) (s true) ∧
    ∀ A, IsTensorLiouvilleExistsPred10 A → A ∈ (combinatorics_graph_mem_lem_360 𝔲 (s true)).normalizer → A ∈ combinatorics_graph_mem_lem_360 𝔲 (s true)
def IsFinrankLePred58 : Prop := ∀ g r (G : Type) [Group G] (ρ : Bool → G →* IsMultiplicativeSpectrumPoint (g + r)) π 𝒯 (𝔲 : Sub r) b, AbelianHeightsStruct12 ρ π 𝒯 → PolynomialRingsNs2078 𝔲 →
  b ∈ absDef_574 g r → (fun _ => b) ∈ closure 𝒯 → ∀ s ∈ 𝒯,
  (∀ γ, MatrixLinearNs2372.CoreArithmeticNs3204 (combinatoricsGraphDef_32 (ρ true γ * (ρ false γ)⁻¹).1) (combinatorics_graph_mem_lem_360 𝔲 (s true)) (combinatorics_graph_mem_lem_360 𝔲 (s true))) →
    ∀ T ∈ 𝒯, matrixLinearDef_1292 (T true) - matrixLinearDef_1292 (T false) ∈ core_arithmetic_le_lem (combinatorics_graph_mem_lem_360 𝔲 (s true))
def IsSubmoduleExistsPred52 : Prop := ∀ g r M (Y : ℕ), ∃ B : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* IsMultiplicativeSpectrumPoint (g + r)) π 𝒯 (𝔲 : Sub r) b
  (κ : IsMultiplicativeSpectrumPoint (g + r)) (N : ℕ) t, AbelianHeightsStruct12 ρ π 𝒯 → PolynomialRingsNs2078 𝔲 → MatrixLinearNs1276 κ → AbelianHeightsNs314 Y κ.1 → b ∈ absDef_574 g r →
  (fun j => cond j (arithmeticAction κ.1 b) b) ∈ closure 𝒯 → ∀ a ∈ 𝒯, MatrixLinearNs466 (combinatorics_graph_mem_lem_360 ⊥ (zmodDef_96 (a false) (a true))) N →
  MatrixLinearNs1724 (combinatorics_graph_mem_lem_360 ⊥ (zmodDef_96 (a false) (a true))).toSubmodule Y → (∀ T ∈ 𝒯, OptimalSubvarieties.ConvexMeasureNs1540 (combinatorics_graph_mem_lem_360 ⊥ (zmodDef_96 (a false) (a true))) (zmodDef_96 (T false) (T true))) →
  ∀ s ∈ 𝒯, (∀ γ, MatrixLinearNs2372.CoreArithmeticNs3204 (combinatoricsGraphDef_32 (ρ true γ * κ * (ρ false γ)⁻¹).1) (combinatorics_graph_mem_lem_360 𝔲 (s false)) (combinatorics_graph_mem_lem_360 𝔲 (s true))) →
    ∀ α : Bool → IsMultiplicativeSpectrumPoint (g + r), (∀ j, MatrixLinearNs1276 (α j)) → (α true)⁻¹ * κ * α false ∈ artin_galois_eq_lem_4852 g r M →
      CoreArithmeticNs96 (M := M) 𝔲 N B (arithmeticAction (α false)⁻¹.1 (s false)) (arithmeticAction (α true)⁻¹.1 (s true)) (.inl t)
def IsMvpolyPolyMemPred14 : Prop := ∀ g (𝔥 : Lie g) (τ : ArtinGaloisNs1088 g) (ν : AbelianHeightsNs14 g ℚ), MatrixLinearNs2372.ConvexMeasureNs1540 𝔥 τ → ν ∈ 𝔥.normalizer → PolynomialRingsNs660 ν → IsNilpotent ν → ν ≠ 0 →
  ∃ (𝔰 : Lie g) (ε : AbelianHeightsNs14 g ℚ), (∀ 𝔞 : Lie g, ν ∈ 𝔞 → MatrixLinearNs2372.submoduleDef_14 τ ≤ 𝔞.normalizer → MatrixLinearNs2372.finrankDef_12 𝔥 τ = MatrixLinearNs2372.sd τ → 𝔰 ≤ 𝔞) ∧ 𝔰 ≤ 𝔥 ∧
    ε * ε = ε ∧ εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε ∧ ε ∈ Algebra.adjoin ℚ (𝔰 : Set (AbelianHeightsNs14 g ℚ)) ∧
    (∀ A ∈ 𝔥, A * ε = ε * A) ∧ (∀ A ∈ 𝔰, ε * A = A) ∧
    (∀ (κ : Type) (U : Submodule ℚ (Matrix (artinGaloisDef_1040 g) κ ℚ)), (∀ A ∈ 𝔰, ∀ v ∈ U, A * v ∈ U) → ∀ v ∈ U,
      ε * v ∈ Submodule.span ℚ {x | ∃ A ∈ 𝔰, ∃ w ∈ U, x = A * w}) ∧
    ∀ τ', MatrixLinearNs2372.ConvexMeasureNs1540 𝔥 τ' → 0 < MatrixLinearNs2372.finrankDef_12 𝔰 τ' ∧ ∀ Y ∈ matrixLinearDef_666 𝔥 ⊓ norm_sum_le_lem τ', toR ε * Y ∈ matrixLinearDef_666 𝔰
def IsAbelianHeightsExistsPred166 : Prop := ∀ g r, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* IsMultiplicativeSpectrumPoint (g + r)) π 𝒯 (R : G) (N : ℕ), AbelianHeightsStruct12 ρ π 𝒯 →
  ((ρ true R).1 - 1) * ((ρ true R).1 - 1) = 0 → PolynomialRingsNs660 ((ρ true R).1 - 1) → artin_galois_mem_lem_1100 (ρ true R).1 ≠ 1 →
  ∀ a ∈ 𝒯, MatrixLinearNs466 (combinatorics_graph_mem_lem_360 ⊥ (zmodDef_96 (a false) (a true))) N → (∀ T ∈ 𝒯, OptimalSubvarieties.ConvexMeasureNs1540 (combinatorics_graph_mem_lem_360 ⊥ (zmodDef_96 (a false) (a true))) (zmodDef_96 (T false) (T true))) →
  ∀ s ∈ 𝒯, (∀ γ, combinatoricsGraphDef_32 ((ρ true (γ * R * γ⁻¹)).1 - 1) ∈ (combinatorics_graph_mem_lem_360 (submoduleAbsDef_24 r) (s true)).normalizer) → CoreArithmeticStruct472 ((N + 2) ^ c) (s true)
def mvpoly_poly_ideal_eq_zero_lem_18 {d e : Type} (S : Set (WittSubspaceNs134 (SchemesCurvesNs400 g r) d e)) : Set (Bool → ArtinGaloisNs1088 (g + r)) := (fun p j => norm_abs_exists_lem_4 j p.2.1) '' S
def IsMvpolyPolyExistsPred156 : Prop := ∀ (g r c₀ : ℕ) (d : Type) [Fintype d], ∃ c : ℕ, ∀ (X : ℕ) (e : Type) [Fintype e]
  (h : MvPolynomial (Option d) ℤ) (S : Set (WittSubspaceNs134 (SchemesCurvesNs400 g r) (Option d) e)) Γ ρ, 2 ≤ X → MvPolynomial.X none ∣ h →
  ConvexMeasureNs1758 c₀ X h S Γ ρ → ∃ s y n β convex_measure_exists_lem_240 T π, ∃ (A : Set Γ) (α : Bool → IsMultiplicativeSpectrumPoint (g + r)), MatrixLinearNs1132 (mvpolyPolyMvpolyDef_446 h) S Γ ρ X s y n β convex_measure_exists_lem_240 T ∧
    AbelianHeightsStruct12 ρ π (mvpoly_poly_ideal_eq_zero_lem_18 S) ∧ Submonoid.closure A = ⊤ ∧ (∀ j, MatrixLinearNs1276 (α j) ∧ ∀ γ ∈ A ∪ Set.range T,
      AbelianHeightsNs314 (2 ^ X ^ c) (α j * ρ j γ * (α j)⁻¹).1 ∧ AbelianHeightsNs314 (2 ^ X ^ c) (α j * (ρ j γ)⁻¹ * (α j)⁻¹).1) ∧
    (∀ i (κ : IsMultiplicativeSpectrumPoint (g + r)) b, MatrixLinearNs1276 κ → IsTendstoMemPred (fun u => norm_abs_exists_lem_4 false (β i u).1) b → IsTendstoMemPred (fun u => norm_abs_exists_lem_4 true (β i u).1) (arithmeticAction κ.1 b) →
      AbelianHeightsNs314 (2 ^ X ^ c) (α true * κ * (α false)⁻¹).1) ∧ ∃ a ∈ mvpoly_poly_ideal_eq_zero_lem_18 S, MatrixLinearNs466 (combinatorics_graph_mem_lem_360 ⊥ (zmodDef_96 (a false) (a true))) (X ^ c) ∧
      MatrixLinearNs1724 (combinatorics_graph_mem_lem_360 ⊥ (zmodDef_96 (arithmeticAction (α false).1 (a false)) (arithmeticAction (α true).1 (a true)))).toSubmodule (2 ^ X ^ c) ∧
      ∀ P ∈ mvpoly_poly_ideal_eq_zero_lem_18 S, OptimalSubvarieties.ConvexMeasureNs1540 (combinatorics_graph_mem_lem_360 ⊥ (zmodDef_96 (a false) (a true))) (zmodDef_96 (P false) (P true))
def IsAbelianHeightsEqPred392 : Prop := MatrixLinearNs2372.ComplexAnalyticNs108.IsMatrixLinearEqPred1402 → MatrixLinearNs2372.ComplexAnalyticNs108.IsLinIndepExistsPred20 → IsMatrixLinearMemPred62 → IsMatrixLinearIffPred48 → PrimeAbsStruct → IsSubmoduleExistsPred52 → IsAbelianHeightsExistsPred166 → IsMvpolyPolyExistsPred156 → IsMvpolyPolyFinrankExistsPred64

def CoreArithmeticNs3752 : Prop := ∀ (k : AlgClosureLoc10) [NumberField k], (∀ (ι : Type) (s : Finset ι) (P : ι → ValuationSubring ℂ → Prop) (t : ι → ℝ) Q,
    (∀ i ∈ s, ConvexMeasureNs1494 k (P i) (t i)) → (∀ O, (∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) → Q O → ∃ i ∈ s, P i O) →
      ConvexMeasureNs1494 k Q (∑ i ∈ s, t i)) ∧
  (∀ N : ℕ, 0 < N → ConvexMeasureNs1494 k (fun O => O.valuation (N : ℂ) < 1) (Real.log N)) ∧
  (∀ (x : k) (A : ℕ), x ≠ 0 → 0 < A → ConvexMeasureNs1494 k (fun O => ∃ π : k, O.valuation (π : ℂ) < 1 ∧
    O.valuation (x : ℂ) ≤ O.valuation (π : ℂ) ^ A) (Height.logHeight₁ x / Module.finrank ℚ k / A)) ∧
  ∀ (k' : AlgClosureLoc10) [NumberField k'] P t (e : ℕ), k ≤ k' → (ConvexMeasureNs1494 k P t → ConvexMeasureNs1494 k' P t) ∧
    (Module.finrank ℚ k' ≤ e * Module.finrank ℚ k → ConvexMeasureNs1494 k' P t → ConvexMeasureNs1494 k P (e * t))
def IsValNormNeZeroPred : Prop := ∀ (k : AlgClosureLoc10) [NumberField k] (κ : Type) [Fintype κ] (y : κ → k) (z : k) (x : ℂ) (D M₀ : ℕ) (B : ℝ),
  x ≠ 0 → IsAlgebraic ℚ x → 1 ≤ B → 0 < M₀ →
  (∀ (O : ValuationSubring ℂ) (γ : O.ValueGroup), 1 ≤ γ → (∀ i, O.valuation (y i : ℂ) ≤ γ) → O.valuation x ≤ γ ^ D) →
  (∀ (σ : ℂ ≃+* ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖σ (y i)‖ ≤ ρ) → ‖σ x‖ ≤ B * ρ ^ D) →
  ConvexMeasureNs1494 k (fun O => O.valuation (z : ℂ) < 1 ∧ ∀ O' : ValuationSubring ℂ, O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) →
    O'.valuation x ≤ O'.valuation (z : ℂ) ^ M₀) ((Real.log B + D * ht y) / M₀)
def IsValNeZeroPred12 : Prop := ∀ g M, Lw g M → ∀ r (T : ArtinGaloisNs1088 (g + r)) (k : AlgClosureLoc10) [NumberField k] y (O : ValuationSubring ℂ) (π : k)
  (c : complexAnalyticDef_96 r → MatrixLinearNs1568 g M) (κ : MatrixLinearNs1734 r ℚ) (a : CombinatoricsGraphNs978 r → ℤ), PolynomialRingsNs1702 M T k y → O.valuation (M : ℂ) = 1 → IsValExistsPred86 M T O →
  O.valuation (π : ℂ) < 1 → π ≠ 0 → κ.IsSymm → (∀ o c', O.valuation (OptimalSubvarieties.co M T (o, c')) ≤ O.valuation (OptimalSubvarieties.co M T (o, c o))) →
  (∀ o, injDef_100 κ o = a o ∧ O.valuation (OptimalSubvarieties.co M T (some o, c (some o)) / OptimalSubvarieties.co M T (none, c none)) = O.valuation (π : ℂ) ^ a o) →
    linearRecurrenceDef 0 0 0 κ ∈ OptimalSubvarieties.submoduleDef_14 T
def IsAbelianHeightsExistsPred290 : Prop := ∀ g r, ∃ c : ℕ, ∀ (X : ℝ) (𝔲 : Sub r), PolynomialRingsNs2078 𝔲 → ∀ T ∈ absDef_574 g r, CoreArithmeticStruct472 X T → IsCoreArithmeticExistsPred482 𝔲 (⌊(X + 2) ^ c⌋₊) T
def IsFinrankExistsPred144 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∀ r, ∃ c : ℕ, ∀ (X : ℝ) (T : ArtinGaloisNs1088 (g + r)) (k : AlgClosureLoc10) [NumberField k] y, 2 ≤ X →
  PolynomialRingsNs1702 M T k y → CoreArithmeticStruct472 X T → ∃ g₀ < g, ∃ (T₀ : ArtinGaloisNs1088 (g₀ + r)) (val_fld_1400 : Sub r) (k₀ : AlgClosureLoc10) (_ : NumberField k₀) (y₀ : _ → k₀), k ≤ k₀ ∧
    (Module.finrank ℚ k₀ : ℝ) ≤ X ^ c * Module.finrank ℚ k ∧ PolynomialRingsNs1702 M T₀ k₀ y₀ ∧ ht y₀ ≤ X ^ c * (ht y + 1) ∧ PolynomialRingsNs2078 val_fld_1400 ∧
    ∀ (σ : ℂ ≃+* ℂ) T' h_step_hyp_18052 𝔲 (Y : ℝ), PolynomialRingsNs2078 𝔲 → σ (MatrixLinearNs1842.hasDerivDef_8 M) = MatrixLinearNs1842.hasDerivDef_8 M → F.ArtinGaloisNs4 (absDef_574 g r) (OptimalSubvarieties.co M) σ T T' →
      F.ArtinGaloisNs4 (absDef_574 g₀ r) (OptimalSubvarieties.co M) σ T₀ h_step_hyp_18052 → IsCoreArithmeticExistsPred424 (𝔲 ⊔ val_fld_1400) Y h_step_hyp_18052 T₀ → IsCoreArithmeticExistsPred424 𝔲 ((X + Y) ^ c) T' T
def CoreArithmeticNs1734 : Prop := ∀ g, ConvexMeasureNs412 (Lw g)
def IsAbelianHeightsEqPred866 : Prop := CoreArithmeticNs1734 → CoreArithmeticNs3752 → IsValNeZeroPred12 → WittSubspaceNs1172 → ConvexMeasureNs1604 → IsMatrixLinearIffPred138 → IsMatrixLinearIffPred6 → IsMatrixLinearIffPred74 → IsMatrixLinearIffPred48 → SubmoduleAbsSumStruct → IsCoreArithmeticEqPred2966 → IsCoreArithmeticEqPred2464
def IsAbelianHeightsEqPred232 : Prop := CoreArithmeticNs1734 → CoreArithmeticNs3752 → IsComplexAnalyticExistsPred40 → IsAbelianHeightsLtPred4 → IsAbelianHeightsExistsPred290 → IsFinrankExistsPred144 → IsCoreArithmeticEqPred2464 → IsMatrixLinearExistsPred192 → IsCoreArithmeticEqPred714
end OptimalSubvarieties.MatrixLinearNs1842
