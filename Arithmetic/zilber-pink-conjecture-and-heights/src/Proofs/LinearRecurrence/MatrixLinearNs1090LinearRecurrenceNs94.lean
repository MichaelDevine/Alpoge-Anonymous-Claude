import Proofs.MatrixLinear.PureShimuraMatrixLinearNs2860
import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinearNs1490

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1090
open Matrix

section
variable {n : ℕ} (L : MatrixMatrixSumStruct n) {K : Type} [Field K]
def LinearRecurrenceNs94 (g : CoreArithmeticNs1920 n K) : Prop := IsUnit g ∧ ∀ x, g * ad L K x = ad L K (g *ᵥ x) * g
def PolynomialRingsNs448 (d : CoreArithmeticNs1920 n K) : Prop := ∀ x, d * ad L K x - ad L K x * d = ad L K (d *ᵥ x)
structure MatrixLinearNs1280 (T : Finset ℤ) (P : ℤ → CoreArithmeticNs1920 n K) : Prop where
  sum : ∑ k ∈ T, P k = 1
  off : ∀ k ∉ T, P k = 0
  matrix_linear_eq_lem_5210 : ∀ k l, k ≠ l → P k * P l = 0
  matrix_linear_le_of_matrix_lem_2 : ∀ k l m x, m ≠ k + l → P m * ad L K (P k *ᵥ x) * P l = 0
def FilteredRingGrading (P : ℤ → CoreArithmeticNs1920 n K) (g : CoreArithmeticNs1920 n K) : Prop := ∀ k l, l < k → P l * g * P k = 0
def MatrixLinearProductsNs (P : ℤ → CoreArithmeticNs1920 n K) (U : MatrixLinearNs1520 n) : Prop := ∀ a ∈ U, ∀ k < 0, (P k *ᵥ fun i => (a i : K)) = 0
def PolynomialRingsStruct214 (g : CoreArithmeticNs1920 n ℂ) : Prop := ∀ z ∈ Subgroup.closure {u : ℂˣ | g.charpoly.IsRoot u}, IsOfFinOrder z → z = 1
variable (ℓ : ℕ) [Fact ℓ.Prime]
def CoreArithmeticNs1746 {m : ℕ} (c : ℤ) (g : Matrix (Fin m) (Fin n) ℚ_[ℓ]) : Prop := ∀ i k, ‖g i k‖ ≤ (ℓ : ℝ) ^ (-c)
def CoreArithmeticNs40 (j : ℚ_[ℓ] →+* ℂ) : Prop := ∀ z : ℂ, ∃ p : Polynomial ℚ_[ℓ], p ≠ 0 ∧ p.eval₂ j z = 0
end
def IsMatrixLinearEqPred658 (P : ∀ (D : PolynomialRingsNs280) (_ : D.LinearRecurrenceNs6) (ℓ : ℕ) [Fact ℓ.Prime], IsPolynomialRingsEqPred490 D.n ℝ → Prop) (S : WittSubspaceNs1120) : Prop :=
  ∀ (D : PolynomialRingsNs280) (ℓ : ℕ) [Fact ℓ.Prime], ∀ y ∈ D.X, P D (S.C D) ℓ y

def ArtinGaloisStruct224 : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ j, CoreArithmeticNs40 ℓ j
def IsPrimeDvdPred16 : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j : ℚ_[ℓ] →+* ℂ) n (g : CoreArithmeticNs1920 n ℚ_[ℓ]), CoreArithmeticNs1746 ℓ 2 (g - 1) → PolynomialRingsStruct214 (g.map j)
def IsSubmoduleExistsPred72 : Prop := ∀ n (L : MatrixMatrixSumStruct n) (g : CoreArithmeticNs1920 n ℂ), LinearRecurrenceNs94 L g → PolynomialRingsStruct214 g → ∃ 𝔥 : Set (CoreArithmeticNs1920 n ℂ),
  (∀ x ∈ 𝔥, PolynomialRingsNs448 L x ∧ ∀ v, g *ᵥ v = v → x *ᵥ v = 0) ∧ ∀ W, CoreArithmeticNs50 𝔥 W ↔ CoreArithmeticNs50 {g} W
def IsContNormAbsExistsPred : Prop := ∀ n (L : MatrixMatrixSumStruct n) (p : CoreArithmeticNs1920 n ℂ), PolynomialRingsNs448 L p → ⨆ t : ℝ, Module.End.eigenspace p.mulVecLin t = ⊤ →
  ∃ (T : Finset ℤ) (P : ℤ → CoreArithmeticNs1920 n ℂ) (t : ℤ → ℝ), MatrixLinearNs1280 L T P ∧ StrictMonoOn t (insert 0 T) ∧ t 0 = 0 ∧ ∀ k, p * P k = (t k : ℂ) • P k
def CoreArithmeticNs3962 : Prop := ∀ D : PolynomialRingsNs280, ∀ y ∈ D.X, ∀ 𝔥 : Set (CoreArithmeticNs1920 D.n ℂ), (∀ x ∈ 𝔥, PolynomialRingsNs448 D.L x ∧ ∀ c ∈ core_arithmetic_le_lem (D.cen (D.submoduleDef_14 y)), x *ᵥ c = 0) →
  (∀ T P, MatrixLinearNs1280 D.L T P → (∀ x ∈ 𝔥, FilteredRingGrading P x) → MatrixLinearProductsNs P (D.submoduleDef_14 y)) →
    (∀ a, (∀ x ∈ 𝔥, x *ᵥ a = 0) → a ∈ core_arithmetic_le_lem (D.cen (D.submoduleDef_14 y))) ∧ ∀ W, CoreArithmeticNs50 𝔥 W → ∃ W', IsCompl W W' ∧ CoreArithmeticNs50 𝔥 W'
def IsLinearRecurrenceEqPred142 : Prop := IsContNormAbsExistsPred → CoreArithmeticNs3962
def SurjCardStruct : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j : ℚ_[ℓ] →+* ℂ) n (H : Submonoid (CoreArithmeticNs1920 n ℚ_[ℓ])), (∀ g ∈ H, CoreArithmeticNs1746 ℓ 0 g ∧ ∃ g' ∈ H, g' * g = 1) →
  (∀ W, CoreArithmeticNs50 ((·.map j) '' {g ∈ H | CoreArithmeticNs1746 ℓ 2 (g - 1)}) W → ∃ W', IsCompl W W' ∧ CoreArithmeticNs50 ((·.map j) '' {g ∈ H | CoreArithmeticNs1746 ℓ 2 (g - 1)}) W') →
    ∀ W, CoreArithmeticNs50 (H : Set (CoreArithmeticNs1920 n ℚ_[ℓ])) W → ∃ W', IsCompl W W' ∧ CoreArithmeticNs50 (H : Set (CoreArithmeticNs1920 n ℚ_[ℓ])) W'
def IsPolyLogSuppNeZeroPred : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] j, CoreArithmeticNs40 ℓ j → ∀ Z : Finset ℂ, ∃ (f : Polynomial ℤ) (θ : ℂ), f.Monic ∧
  (f.aroots ℝ).toFinset.card = f.natDegree ∧ Polynomial.aeval θ f = 0 ∧ Irreducible (f.map (Int.castRingHom ℚ_[ℓ])) ∧
    ∀ z ∈ Z, ∃ q : Polynomial ℚ_[ℓ], q.eval₂ j θ = z
structure MatrixLinearNs2072 (D D₁ : PolynomialRingsNs280) (f : Polynomial ℤ) (ι : Matrix (Fin D₁.n) (Fin D.n) ℤ) (Ω : CoreArithmeticNs1920 D₁.n ℤ) : Prop where
  hom : D.Hom D₁ (ι.map (Int.cast : ℤ → ℚ))
  cen : ∀ x, Ω * ad D₁.L ℤ x = ad D₁.L ℤ x * Ω
  rel : f.Monic ∧ Polynomial.aeval Ω f = 0
  bas : Function.Bijective fun a : Fin f.natDegree → IsPolynomialRingsEqPred490 D.n ℤ => ∑ k : Fin f.natDegree, Ω ^ (k : ℕ) *ᵥ ι *ᵥ a k
def WittSubspaceStruct140 : Prop := ∀ (D : PolynomialRingsNs280) (f : Polynomial ℤ), f.Monic → 0 < f.natDegree → (f.aroots ℝ).toFinset.card = f.natDegree →
  ∃ D₁ ι Ω, MatrixLinearNs2072 D D₁ f ι Ω
def CoreArithmeticNs1856 : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j : ℚ_[ℓ] →+* ℂ) (D D₁ : PolynomialRingsNs280) f ι Ω (θ : ℂ) T P, MatrixLinearNs2072 D D₁ f ι Ω →
  Polynomial.aeval θ f = 0 → Irreducible (f.map (Int.castRingHom ℚ_[ℓ])) → MatrixLinearNs1280 D.L T P →
  (∀ k a b, ∃ q : Polynomial ℚ_[ℓ], q.eval₂ j θ = P k a b) → ∃ P₁ : ℤ → CoreArithmeticNs1920 D₁.n ℚ_[ℓ], MatrixLinearNs1280 D₁.L T P₁ ∧
    (∀ U, MatrixLinearProductsNs P₁ (U.map (ι.map (Int.cast : ℤ → ℚ)).mulVecLin) → MatrixLinearProductsNs P U) ∧ ∀ (g : CoreArithmeticNs1920 D.n ℚ_[ℓ]) (g₁ : CoreArithmeticNs1920 D₁.n ℚ_[ℓ]),
      g₁ * ι.map Int.cast = ι.map Int.cast * g → g₁ * Ω.map Int.cast = Ω.map Int.cast * g₁ → FilteredRingGrading P (g.map j) → FilteredRingGrading P₁ g₁
def CoreArithmeticNs1770 : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (D : PolynomialRingsNs280) (g : CoreArithmeticNs1920 D.n ℚ_[ℓ]), LinearRecurrenceNs94 D.L g → ∃ (L' : MatrixMatrixSumStruct D.n) (J : IsPolynomialRingsEqPred490 D.n ℝ) (h : J ∈ matrix_linear_nonempty_lem_12 L')
  (e : ℕ) (A A' : CoreArithmeticNs1920 D.n ℤ) (α : CoreArithmeticNs1920 D.n ℚ), D.MatrixLinearNs62 ⟨_, L', J, h⟩ α ∧ (matrix_linear_mem_lem_2370 L' ℤ).det = (matrix_linear_mem_lem_2370 D.L ℤ).det ∧
    A.map (Int.cast : ℤ → ℚ) = (ℓ ^ e : ℚ) • α ∧ A'.map (Int.cast : ℤ → ℚ) = (ℓ ^ e : ℚ) • α⁻¹ ∧
    CoreArithmeticNs1746 ℓ 0 (α.map Rat.cast * g⁻¹) ∧ CoreArithmeticNs1746 ℓ 0 (g * α⁻¹.map Rat.cast)
def IsFinrankPrimeValExistsPred : Prop := ∀ (n : ℕ) (Δ : ℤ), ∃ 𝒟 : Set (MatrixMatrixSumStruct n × IsPolynomialRingsEqPred490 n ℝ), 𝒟.Finite ∧ ∀ (L : MatrixMatrixSumStruct n) J (h : J ∈ matrix_linear_nonempty_lem_12 L), (matrix_linear_mem_lem_2370 L ℤ).det = Δ →
  ∃ p ∈ 𝒟, ∃ (h' : p.2 ∈ matrix_linear_nonempty_lem_12 p.1) (κ : matrixLinearDef_768 n), PolynomialRingsNs280.MatrixLinearNs62 ⟨n, L, J, h⟩ ⟨n, p.1, p.2, h'⟩ (submoduleDef_162 κ)

def IsLinearRecurrenceExistsPred40 : Prop := ∀ D : PolynomialRingsNs280, (∀ g : CoreArithmeticNs1920 D.n ℤ, LinearRecurrenceNs94 D.L (g.map (Int.cast : ℤ → ℚ)) → ∀ y ∈ D.X, submoduleMatrixMatrixDef_2 (g.map Int.cast) *ᵥ y ∈ D.X →
  ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 1, γ.1 = g) ∧ ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ y ∈ D.X, arithmeticAction γ y = y → γ = 1
def IsMatrixLinearExistsPred648 (S : WittSubspaceNs1120) : Prop := IsMatrixLinearEqPred658 (S := S) fun D C ℓ _ y => (∀ σ u, C.SchemesCurvesNs244 σ y y u → (∃! g, MatrixLinearNs2860 ℓ u g) ∧
    ∀ u', C.SchemesCurvesNs244 σ y y u' → ∀ N, 0 < N → MatrixLinearNs774 N (u N) (u' N)) ∧
  (∀ M, 0 < M → ∃ s : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ s, σ z = z) → ∃ u, C.SchemesCurvesNs244 σ y y u ∧ MatrixLinearNs774 M (u M) 1) ∧
  ∀ s, ∃ H : Submonoid (CoreArithmeticNs1920 D.n ℚ_[ℓ]), C.rho ℓ s y = H ∧ ∀ g ∈ H, LinearRecurrenceNs94 D.L g ∧ CoreArithmeticNs1746 ℓ 0 g ∧ (∃ g' ∈ H, g' * g = 1) ∧
    ∀ b, MatrixLinearNs806.CoreArithmeticNs3214 D y b → (g *ᵥ fun i => (b i : ℚ_[ℓ])) = fun i => (b i : ℚ_[ℓ])
def IsLinearRecurrenceLtPred4 : Prop := ∀ (D D₁ : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) (C₁ : D₁.LinearRecurrenceNs6) f ι Ω σ y u v, MatrixLinearNs2072 D D₁ f ι Ω → C.SchemesCurvesNs244 σ y y u →
  C₁.SchemesCurvesNs244 σ (submoduleMatrixMatrixDef_2 (ι.map Int.cast) *ᵥ y) (submoduleMatrixMatrixDef_2 (ι.map Int.cast) *ᵥ y) v → ∀ N, 0 < N → MatrixLinearNs774 N (v N * ι) (ι * u N) ∧ MatrixLinearNs774 N (v N * Ω) (Ω * v N)
def IsArtinGaloisExistsPred476 (S : WittSubspaceNs1120) : Prop := ∀ D : PolynomialRingsNs280, ∀ y ∈ D.X, ∀ (s : Finset ℂ) (L' : MatrixMatrixSumStruct D.n) J (h : J ∈ matrix_linear_nonempty_lem_12 L'), ∃ N : ℕ, 0 < N ∧
  ∀ (d : ℕ) (A A' : CoreArithmeticNs1920 D.n ℤ) (α : CoreArithmeticNs1920 D.n ℚ), 0 < d → D.MatrixLinearNs62 ⟨_, L', J, h⟩ α → A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α →
    A'.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α⁻¹ →
    (∀ σ : ℂ ≃+* ℂ, (∀ z ∈ s, σ z = z) → ∃ u, (S.C D).SchemesCurvesNs244 σ y y u ∧ MatrixLinearNs774 (d ^ 2) (A * u (d ^ 2) * A') 0) →
      ∀ a, submoduleDef_248 a ∈ D.submoduleDef_14 y → ∃ b, (N : ℚ) • α *ᵥ submoduleDef_248 a = submoduleDef_248 b
def MvpolyPolyTotDegStruct32 (S : WittSubspaceNs1120) : Prop := IsMatrixLinearEqPred658 (S := S) fun D C ℓ _ y => ∀ s (c : ℕ), ∃ B : ℝ, ∀ g, LinearRecurrenceNs94 D.L g →
  (∀ h ∈ C.rho ℓ s y, CoreArithmeticNs1746 ℓ c (h - 1) → CoreArithmeticNs1746 ℓ 0 (g * h * g⁻¹)) → ∀ a, submoduleDef_248 a ∈ D.submoduleDef_14 y → ‖g *ᵥ fun i => (a i : ℚ_[ℓ])‖ ≤ B
def IsPolynomialRingsEqPred232 : Prop := CoreArithmeticNs1770 → IsFinrankPrimeValExistsPred → ∀ S, IsMatrixLinearExistsPred648 S → IsArtinGaloisExistsPred476 S → MvpolyPolyTotDegStruct32 S
def IsLinearRecurrenceMemPred6 (S : WittSubspaceNs1120) : Prop := IsMatrixLinearEqPred658 (S := S) fun D C ℓ _ y => ∀ s T (P : ℤ → CoreArithmeticNs1920 D.n ℚ_[ℓ]), MatrixLinearNs1280 D.L T P →
  (∀ g ∈ C.rho ℓ s y, FilteredRingGrading P g) → MatrixLinearProductsNs P (D.submoduleDef_14 y)
def IsLinearRecurrenceEqPred140 : Prop := ∀ S, MvpolyPolyTotDegStruct32 S → IsLinearRecurrenceMemPred6 S
def MatrixLinearNs922 (S : WittSubspaceNs1120) : Prop := IsMatrixLinearEqPred658 (S := S) fun D C ℓ _ y => ∀ j, CoreArithmeticNs40 ℓ j → ∀ s T (P : ℤ → CoreArithmeticNs1920 D.n ℂ), MatrixLinearNs1280 D.L T P →
  (∀ g ∈ C.rho ℓ s y, CoreArithmeticNs1746 ℓ 2 (g - 1) → FilteredRingGrading P (g.map j)) → MatrixLinearProductsNs P (D.submoduleDef_14 y)
def IsLinearRecurrenceEqPred88 : Prop := IsPolyLogSuppNeZeroPred → WittSubspaceStruct140 → CoreArithmeticNs1856 → IsLinearRecurrenceLtPred4 → ∀ S, IsMatrixLinearExistsPred648 S → IsLinearRecurrenceMemPred6 S → MatrixLinearNs922 S
def IsMatrixLinearEqPred862 : Prop := ArtinGaloisStruct224 → IsPrimeDvdPred16 → IsSubmoduleExistsPred72 → CoreArithmeticNs3962 → SurjCardStruct → Nonempty WittSubspaceNs1120 → (∀ S, IsMatrixLinearExistsPred648 S ∧ MatrixLinearNs922 S) → CoreArithmeticNs3080

end PureShimura.MatrixLinearNs1090
