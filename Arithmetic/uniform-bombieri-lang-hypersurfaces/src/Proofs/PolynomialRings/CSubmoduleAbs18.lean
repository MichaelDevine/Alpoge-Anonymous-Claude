import Proofs.ArtinGalois.PArtinGaloisNs3170
import Proofs.PolynomialRings.PolynomialRingsNs2042MatrixLinearNs24

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.C
open IntermediateField Set GT Module Submodule Filter
open UniformBounds (MatrixLinearStruct36 IsMatrixLinearEqPred320 IsMatrixLinearEqPred1128 IsMatrixLinearEqPred334 IsSubmoduleEqPred34 IsArtinGaloisIffPred72 PolynomialRingsNs2322 ArtinGaloisNs1316 ArtinGaloisNs ArtinGaloisNs1958 MatrixLinearNs556 IsPolynomialRingsEqPred564 MatrixLinearRingNs4 IsMvpolyPolyValNeZeroPred MatrixLinearNs1134 Box PolynomialRingsNs2332 MatrixLinearNs1050 IsSubmoduleAbsExistsPred18 CoreArithmeticNs184 WittSubspaceNs64 ht artinGaloisDef_56 coreArithmeticDef_62 tensor_liouville_le_lem_2)
open UniformPoints2.P (MatrixLinearNs298 CombinatoricsGraphNs172)
open ArtinGaloisNs3042 (Over)
open MatrixLinearNs2160.MatrixLinearNs718.J (IsDerivExistsPred14)
open Fintype (card)
open DynamicalSetting (ArtinGaloisStruct462)
open scoped Classical
section IsCombinatoricsGraphIffPred16
variable {k K M σ ι κ : Type} [Field k] [Field K] [Field M] [Algebra k K] [Fintype σ] [DecidableEq σ] (D : σ → Derivation k K K) (μ : ValuationSubring K → ℕ)
def submoduleAbsDef_18 (m : ℕ) : Submodule k K := span k {g | MatrixLinearNs556 D μ m (fun _ => 1) g}
def Lw (m : ℕ) : Prop := 0 < m ∧ ∃ (y : σ → K) (g : K), IsTranscendenceBasis k y ∧ g ≠ 0 ∧ ∀ a ∈ insert 1 (range y), g * a ∈ submoduleAbsDef_18 D μ m
def coreArithmeticDef_2492 (w : ℕ) (b : ι → K) (O : ValuationSubring K) : ℕ := max 1 (sInf {r | 0 < r ∧ ∀ i, MatrixLinearNs298 D (fun _ => r) O w (b i) 1})
def CoreArithmeticAttributeNs [Algebra K M] [Algebra k M] (y : M) (c : ℕ) : Submodule k M := span k {f | ∃ a ≤ c, ∃ g ∈ submoduleAbsDef_18 D μ a, f = algebraMap K M g * y ^ a}
def IsValLePred12 (Θ : K) (O : ValuationSubring K) : Prop := MatrixLinearRingNs4 k O ∧ ∀ g, ArtinGaloisNs1958 D O 1 g 1 → O.valuation g ≤ O.valuation Θ
def MatrixLinearNs1188 (F : Type) [Field F] [Algebra F K] (Θ : K) (b : ι → K) (m : ℕ) (f : κ → K) : Prop := ∀ O, MatrixLinearRingNs4 F O → ∀ j, 1 ≤ O.valuation (f j) →
  MatrixLinearNs298 D 0 O m (f j * Θ ^ m) 1 ∧ ((∀ i, b i ∈ O) → ArtinGaloisNs1958 D O m (f j * Θ ^ m) 1)
def matrix_det_prod_eq_lem_42 (h : σ → K) : K := IsDerivExistsPred14 D h / ∏ i, h i
def CoreArithmeticNs966 (Θ : K) (b : ι → K) (m : ℕ) (f : κ → K) (A : Set K) : Prop := range f ⊆ A ∨ ∃ (ε l : K) (h : σ → K) (B : ℕ), IsDerivExistsPred14 D h ≠ 0 ∧ l ≠ 0 ∧ l ∈ A ∧ (ε = l ∨ ε = 1 ∧ l⁻¹ ∈ range b) ∧
  (∀ i, l ^ B * h i ∈ A ∧ l ^ B / h i ∈ A) ∧ ∀ a ∈ insert 1 (range f), a / (ε * matrix_det_prod_eq_lem_42 D h / Θ) ^ m ∈ A
def IsSubmoduleExistsPred82 (Θ : K) (b : ι → K) (m : ℕ) (f : κ → K) {N : ℕ} (x : Fin N → K) : Prop := 1 ∈ range x ∧ adjoin k (range x) = ⊤ ∧ ∃ (q : ℕ) (X : Fin q → K),
  (∀ i, X i ≠ 0 ∧ X i ∈ range x ∧ CoreArithmeticNs966 D Θ b m f ((· / X i) '' range x)) ∧ ∀ c, ∃ e, coreArithmeticDef_62 k x ^ (c + e) ≤ coreArithmeticDef_62 k (X ^ c) * coreArithmeticDef_62 k x ^ e
structure MatrixLinearNs2194 {F : Type} [Field F] [Algebra F K] (Θ : K) (x : ι → K) (Ψ : ℕ → ℕ → Submodule F K) : Prop where
  one : 1 ∈ Ψ 0 0 ∧ 1 ∈ Ψ 1 0 ∧ ∀ i, x i ∈ Ψ 0 1
  mul : ∀ c d c' d', Ψ c d * Ψ c' d' ≤ Ψ (c + c') (d + d')
  ext : ∀ (v : σ → K) (P : MvPolynomial σ k) g n r c c' d, IsDerivExistsPred14 D v ≠ 0 → 0 < n → r % n = 1 % n → ∀ γ ∈ P.support, g ^ n ∈ Ψ (n * c) (n * d) →
    g ^ r * MvPolynomial.aeval v P / (∏ i, v i ^ γ i) * matrix_det_prod_eq_lem_42 D v / Θ ∈ Ψ c' (r * d) → g * matrix_det_prod_eq_lem_42 D v / Θ ∈ Ψ (c + 1) d
def pull (j : K →+* M) (O : ValuationSubring M) : ℕ := if ∀ a, j a ∈ O then 1 else μ (O.comap j)
variable (k)
def IsNcardAbsEqZeroPred : Prop := ∃ T : Finset K, ∀ O, MatrixLinearRingNs4 k O → (∀ t ∈ T, t ∈ O) → μ O = 1
def CoreArithmeticNs1070 (A : Finset K) (u : σ → K) (i : σ) (O : ValuationSubring K) : Prop := IsMvpolyPolyValNeZeroPred k O u i ∧ MatrixLinearNs1134 O (u i) ∧ CombinatoricsGraphNs172 k A u ∧ (∀ a ∈ A, a ∈ O) ∧ ∀ O', (∀ a ∈ A, a ∈ O') → IsMvpolyPolyValNeZeroPred k O' u i → O' = O
end IsCombinatoricsGraphIffPred16
def IsSubmodulePropPred4 (p : ∀ (k K M σ : Type) [Field k] [Field K] [Field M] [Algebra k K] [Algebra K M] [Algebra k M] [Fintype σ] [DecidableEq σ], (σ → Derivation k K K) → M →
    (Option σ → Derivation k M M) → Prop) : Prop := PolynomialRingsNs2322 fun k K M _ _ _ _ _ _ => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D (y : M) E, ArtinGaloisNs1316 (k := k) z D →
  adjoin K {y} = ⊤ → ArtinGaloisNs1316 (k := k) (Option.elim · y (algebraMap K M ∘ z)) E → p k K M σ D y E
def IsPolynomialRingsPropPred24 (k : Type) [Field k] (p : ∀ (L S σ τ : Type) [Field L] [Field S] [Algebra k L] [Algebra k S] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (O : ValuationSubring L), (O →+* S) →
    (σ → L) → σ → (σ → Derivation k L L) → (τ → Derivation k S S) → Prop) : Prop := ∀ (L S σ τ : Type) [Field L] [Field S] [Algebra k L] [Algebra k S] [Fintype σ] [DecidableEq σ] [Fintype τ]
  [DecidableEq τ] (O : ValuationSubring L) (φ : O →+* S) u i E (ε : {j // j ≠ i} ≃ τ) (w : τ → S) Δ, Function.Surjective φ → IsLocalHom φ →
    (∀ c : k, ∃ h, φ ⟨algebraMap k L c, h⟩ = algebraMap k S c) → ArtinGaloisNs1316 (k := k) u E → IsMvpolyPolyValNeZeroPred k O u i → MatrixLinearNs1134 O (u i) → (∀ j, ∃ h, φ ⟨u j.1, h⟩ = w (ε j)) → ArtinGaloisNs1316 (k := k) w Δ → p L S σ τ O φ u i E Δ
def CoreArithmeticNs86 (v : Prop) (n B : ℕ) : Prop := IsMatrixLinearEqPred1128 fun k K σ _ _ _ _ _ _ D => ∀ [Algebra ArtinGaloisStruct462 k] μ l, ArtinGaloisNs ArtinGaloisStruct462 k → (v → CoreArithmeticNs184 k K) → card σ = n → (∀ O, 0 < μ O) → IsNcardAbsEqZeroPred k μ → Lw D μ l → ∃ m ≤ B, Lw D μ m

def IsAbsIffPred34 : Prop := IsMatrixLinearEqPred1128 fun k K _ _ _ _ _ _ _ D => (∀ μ m, (∀ g, g ∈ submoduleAbsDef_18 D μ m ↔ MatrixLinearNs556 D μ m (fun _ => 1) g) ∧ (IsNcardAbsEqZeroPred k μ → (submoduleAbsDef_18 D μ m).FG) ∧ ((∀ O, 0 < μ O) → ∀ g ∈ submoduleAbsDef_18 D μ m, IsPolynomialRingsEqPred564 D m g) ∧
    (0 < m → submoduleAbsDef_18 D μ m ≠ ⊥ → Algebra.IsAlgebraic (adjoin k {a | ∃ g ∈ submoduleAbsDef_18 D μ m, ∃ g' ∈ submoduleAbsDef_18 D μ m, a = g / g'}) K → Lw D μ m)) ∧
  (∀ (ι : Type) [Finite ι] (b : ι → K), ∀ w > 0, IsNcardAbsEqZeroPred k (coreArithmeticDef_2492 D w b) ∧ ((∀ i, IsPolynomialRingsEqPred564 D w (b i)) → ∀ i, b i ∈ submoduleAbsDef_18 D (coreArithmeticDef_2492 D w b) w)) ∧
  ∀ (F τ : Type) [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K] [Fintype τ] [DecidableEq τ] (y : τ → K) D', ArtinGaloisNs1316 (k := F) y D' →
    ∃ c ≠ (0 : K), ∀ O, MatrixLinearRingNs4 F O → ∀ m g γ, ArtinGaloisNs1958 D' O m (g * c ^ m) γ ↔ ArtinGaloisNs1958 D O m g γ
def IsPolynomialRingsEqPred820 : Prop := ∀ n B, CoreArithmeticNs86 True n B → CoreArithmeticNs86 False n B
def IsLogHeightFinrankLogExistsPred : Prop := IsMatrixLinearEqPred334 fun k F _ K _ _ _ _ _ _ _ _ j => CoreArithmeticNs184 k K → WittSubspaceNs64 F j → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D D', ArtinGaloisNs1316 (k := k) z D → ArtinGaloisNs1316 (k := F) (j ∘ z) D' →
  (∀ μ m, IsNcardAbsEqZeroPred k μ → submoduleAbsDef_18 D' (pull μ j.toRingHom) m = span F (j '' submoduleAbsDef_18 D μ m)) ∧ ∀ (ι : Type) [Finite ι] (b : ι → K) μ', ∀ w > 0, (∀ O, 0 < μ' O) → (∀ i, j (b i) ∈ submoduleAbsDef_18 D' μ' w) →
    (∀ i, IsPolynomialRingsEqPred564 D w (b i)) ∧ ∀ m, ∀ g ∈ submoduleAbsDef_18 D (coreArithmeticDef_2492 D w b) m, j g ∈ submoduleAbsDef_18 D' μ' m
def IsValIffPred24 : Prop := IsSubmodulePropPred4 fun _ _ M _ _ _ _ _ _ _ _ _ D y E => ∀ μ, ∃ (𝒱 : Set (ValuationSubring M)) (I : ValuationSubring M), (∀ O ∈ insert I 𝒱, IsValLePred12 E (y ^ 2)⁻¹ O) ∧ MatrixLinearNs1134 I y⁻¹ ∧
  ∀ c f, f ∈ CoreArithmeticAttributeNs D μ y c ↔ (∀ O ∈ 𝒱, f ∈ O) ∧ I.valuation f ≤ I.valuation y ^ c
def IsPolynomialRingsExistsPred36 : Prop := IsSubmodulePropPred4 fun k K M _ _ _ _ _ _ _ _ _ D y E => ∀ w > 0, (∀ g, IsPolynomialRingsEqPred564 D w g → ∀ O, MatrixLinearRingNs4 k O → (∃ a, algebraMap K M a ∉ O) → MatrixLinearNs298 E (fun _ => w) O w (algebraMap K M g * y ^ w * (y ^ 2)⁻¹ ^ w) 1) ∧
  ∀ (ι κ : Type) [Finite ι] (b : ι → K) (g : κ → K), ∀ m > 0, b ≠ 0 → (∀ i, IsPolynomialRingsEqPred564 D w (b i)) → (∀ j, g j ∈ submoduleAbsDef_18 D (coreArithmeticDef_2492 D w b) m) →
    MatrixLinearNs1188 E k (y ^ 2)⁻¹ (fun i => algebraMap K M (b i) * y ^ w) m fun j => algebraMap K M (g j) * y ^ m

def IsSubmoduleValAbsExistsPred : Prop := IsPolynomialRingsPropPred24 ArtinGaloisStruct462 fun L S _ _ _ _ _ _ _ _ _ _ O φ u i E Δ => ∀ (𝒱 : Set (ValuationSubring L)) (I : ValuationSubring L) (Θ y : L) (h : u i * Θ ∈ O) (F ι : Type) [Field F] [Algebra F S]
  [Fintype ι] (x : ι → O), (∀ U ∈ insert I 𝒱, IsValLePred12 E Θ U) → MatrixLinearNs1134 I y⁻¹ → φ ⟨u i * Θ, h⟩ ≠ 0 → range (algebraMap F S) ⊆ tensor_liouville_le_lem_2 φ {a | ∀ U ∈ insert I 𝒱, a ∈ U} → ∃ Ψ : ℕ → ℕ → Submodule F S,
    MatrixLinearNs2194 Δ (φ ⟨_, h⟩) (φ ∘ x) Ψ ∧ ∀ c d, (Ψ c d : Set S) = tensor_liouville_le_lem_2 φ {f | (∀ U ∈ 𝒱, U.valuation f ≤ ht (fun i => (x i : L)) U ^ d) ∧ I.valuation f ≤ I.valuation y ^ c * ht (fun i => (x i : L)) I ^ d}
def IsSubmoduleExistsPred114 : Prop := IsArtinGaloisIffPred72 fun F K S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ξ _ D Δ => ∀ N (x : Fin N → K) (Ψ : ℕ → ℕ → Submodule F S) (ι κ : Type) (Θ a : K) (b : ι → K) (f : κ → K) m w lam W,
  MatrixLinearNs2194 Δ (algebraMap K S Θ) (algebraMap K S ∘ x) Ψ → Θ ≠ 0 → IsSubmoduleExistsPred82 D Θ b m f x → (∀ i, algebraMap K S (b i) ∈ Ψ w 0) → MatrixLinearNs1050 (Ψ (lam * W) 0) (algebraMap K S a) ξ W →
    ∃ d, ∀ J, ∀ g ∈ span F (insert 1 (range f)) ^ (W * J), algebraMap K S (a ^ (m * J) * g) ∈ Ψ ((lam + 1) * m * W * J) d
def IsPolynomialRingsNeZeroPred40 : Prop := IsMatrixLinearEqPred1128 fun F K _ _ _ _ _ _ _ D => ∀ (ι κ : Type) [Finite ι] [Finite κ] (Θ : K) (b : ι → K) (f : κ → K), ∀ m > 0, Θ ≠ 0 → MatrixLinearNs1188 D F Θ b m f → ∀ O : ValuationSubring K, Over F O → CoreArithmeticNs966 D Θ b m f O
def IsPolynomialRingsExistsPred360 : Prop := IsMatrixLinearEqPred1128 fun F K _ _ _ _ _ _ _ D => ∀ (ι κ : Type) [Finite κ] (Θ : K) (b : ι → K) (f : κ → K) m, (∀ O : ValuationSubring K, Over F O → CoreArithmeticNs966 D Θ b m f O) → ∃ (N : ℕ) (x : Fin N → K), IsSubmoduleExistsPred82 D Θ b m f x
def IsMatrixLinearEqPred658 (p : ∀ (k K M σ F : Type) [Field k] [Field K] [Field M] [Field F] [Algebra k K] [Algebra K M] [Algebra k M] [Algebra k F] [Algebra F M] [Fintype σ] [DecidableEq σ],
    (σ → Derivation k K K) → (ValuationSubring K → ℕ) → M → (Option σ → Derivation k M M) → Prop) : Prop := IsSubmodulePropPred4 fun k K M σ _ _ _ _ _ _ _ _ D y E => ∀ [Algebra ArtinGaloisStruct462 k] μ l (F : Type) [Field F]
  [Algebra k F] [Algebra F M] [IsScalarTower k F M], ArtinGaloisNs ArtinGaloisStruct462 k → CoreArithmeticNs184 k K → (∀ O, 0 < μ O) → IsNcardAbsEqZeroPred k μ → Lw D μ l → p k K M σ F D μ y E
def IsConvexMeasureExistsPred56 : Prop := IsSubmodulePropPred4 fun k _ M σ _ _ _ _ _ _ _ _ D y _ => ∀ μ l, IsNcardAbsEqZeroPred k μ → Lw D μ l → (∀ c c', (CoreArithmeticAttributeNs D μ y c).FG ∧ CoreArithmeticAttributeNs D μ y c * CoreArithmeticAttributeNs D μ y c' ≤ CoreArithmeticAttributeNs D μ y (c + c')) ∧ ∃ J > 0,
  IsSubmoduleAbsExistsPred18 k (CoreArithmeticAttributeNs D μ y (2 * l * J) : Set M) ∧ ∀ i > 0, l * (i * J) ^ (card σ + 1) ≤ (card σ + 1).factorial * finrank k (CoreArithmeticAttributeNs D μ y (2 * l * J) ^ i :)
def IsSurjExistsPred4 : Prop := IsMatrixLinearEqPred658 fun k _ M _ F _ _ _ _ _ _ _ _ _ _ _ D μ y E => ∀ lam, ∀ W > 0, Box k F (CoreArithmeticAttributeNs D μ y (lam * W) : Set M) (2 * W) →
  (Function.Surjective (algebraMap F M) → Algebra.IsAlgebraic (adjoin k (CoreArithmeticAttributeNs D μ y (lam + 1) : Set M)) M) ∧ ∀ (ι κ : Type) [Finite ι] [Finite κ] (b : ι → M) (f : κ → M) w, ∀ m > 0,
    (∀ i, b i ∈ CoreArithmeticAttributeNs D μ y w) → MatrixLinearNs1188 E F (y ^ 2)⁻¹ b m f → ∃ w', ∀ J, ∃ θ ≠ (0 : M), ∀ g ∈ span F (insert 1 (range f)) ^ (W * J), θ * g ∈ span F (CoreArithmeticAttributeNs D μ y ((lam + 1) * m * W * J + w') : Set M)

def IsAbsExistsPred184 : Prop := IsMatrixLinearEqPred1128 fun k K σ _ _ _ _ _ _ D => ∀ (ι : Type) [Finite ι] (b : ι → K) μ (w : ℕ), IsNcardAbsEqZeroPred k μ → (∀ O : ValuationSubring K, if ∀ i, b i ∈ O then 0 < μ O ∧ μ O ≤ w else μ O = 0) → ∃ (N : ℕ) (x : Fin N → K)
  (𝒢 : Set (ValuationSubring K)), (∀ O ∈ 𝒢, ∃ c, MatrixLinearNs1610 k x σ O c) ∧ {O ∈ 𝒢 | μ O = 0}.Finite ∧ ∀ m g, (∀ O ∈ 𝒢, MatrixLinearNs298 D μ O m g 1) → g ∈ submoduleAbsDef_18 D μ m
def IsValAbsExistsPred : Prop := IsMatrixLinearEqPred320 fun k K σ _ _ _ _ _ => (∀ O (u : σ → K) i (T : Finset K), IsMvpolyPolyValNeZeroPred k O u i → MatrixLinearNs1134 O (u i) → (∀ t ∈ T, t ∈ O) → ∃ A ⊇ T, CoreArithmeticNs1070 k A u i O) ∧
  ∀ N (x : Fin N → K), ∀ a ≠ (0 : K), {O : ValuationSubring K | O.valuation a < 1 ∧ ∃ c, MatrixLinearNs1610 k x σ O c}.Finite
def IsValExistsPred30 : Prop := IsMatrixLinearEqPred1128 fun k K σ _ _ _ _ _ _ D => ∀ (ι : Type) [Finite ι] (b : ι → K) μ (w l e : ℕ) (T : ValuationSubring K → Finset K), IsNcardAbsEqZeroPred k μ → (∀ O : ValuationSubring K, if ∀ i, b i ∈ O then 0 < μ O ∧ μ O ≤ w else μ O = 0) →
  Lw D μ l → (∃ i, Transcendental k (b i)) → (∀ O, ∀ t ∈ T O, t ∈ O) → ∃ (O : ValuationSubring K) (u : σ → K) (i : σ) (A : Finset K) (m : ℕ) (t : K), 0 < m ∧ μ O = 0 ∧ CoreArithmeticNs1070 k A u i O ∧ T O ⊆ A ∧
    (∀ U, MatrixLinearRingNs4 k U → (∀ a ∈ A, a ∈ U) → U.valuation (u i) = 1 → μ U = 1) ∧ MatrixLinearNs556 D μ m (fun U => (ht (Subtype.val : A → K) U)⁻¹ ^ e) t ∧ O.valuation (t * u i ^ m) = O.valuation (IsDerivExistsPred14 D u) ^ m
def ValStruct58 : Prop := ∀ (k : Type) [Field k] [CharZero k], IsPolynomialRingsPropPred24 k fun L _ _ _ _ _ _ _ _ _ _ _ O φ u i E Δ => ∀ (A : Finset L) μ g, ∀ m > 0, CoreArithmeticNs1070 k A u i O → IsNcardAbsEqZeroPred k μ → (∀ U, MatrixLinearRingNs4 k U → (∀ a ∈ A, a ∈ U) → U.valuation (u i) = 1 → μ U = 1) →
  MatrixLinearNs556 E μ m (fun U => (ht (Subtype.val : A → L) U)⁻¹) g → (∀ U ≠ O, MatrixLinearRingNs4 k U → MatrixLinearNs298 E (fun _ => m) U m g 1 ∧ ((∀ a ∈ A, a ∈ U) → ArtinGaloisNs1958 E U 1 (u i)⁻¹ 1)) ∧ ∃ h, IsPolynomialRingsEqPred564 Δ m (φ ⟨u i ^ m * g, h⟩)
def matrixLinearDef_666 {k L S σ : Type} [Field k] [Field L] [Field S] [Algebra k L] [Fintype σ] [DecidableEq σ] {O : ValuationSubring L} (φ : O →+* S) (π : L) (E : σ → Derivation k L L)
    (μ : ValuationSubring L → ℕ) (m : ℕ) : Set S := tensor_liouville_le_lem_2 φ ((π ^ m * ·) '' submoduleAbsDef_18 E μ m)
def SurjStruct14 : Prop := ∀ (L S : Type) [Field L] [Field S] (O : ValuationSubring L) (φ : O →+* S), Function.Surjective φ → IsLocalHom φ → ∃ (O' : ValuationSubring (RatFunc L)) (φ' : O' →+* RatFunc S),
  Function.Surjective φ' ∧ IsLocalHom φ' ∧ O'.comap (algebraMap L (RatFunc L)) = O ∧ (∀ π, MatrixLinearNs1134 O π → MatrixLinearNs1134 O' (algebraMap L (RatFunc L) π)) ∧ (∃ h, φ' ⟨RatFunc.X, h⟩ = RatFunc.X) ∧
    ∀ a : O, ∃ h, φ' ⟨algebraMap L (RatFunc L) (a : L), h⟩ = algebraMap S (RatFunc S) (φ a)
def IsMatrixExistsPred210 : Prop := ∀ (k : Type) [Field k] [Algebra ArtinGaloisStruct462 k], IsPolynomialRingsPropPred24 k fun _ S _ _ _ _ _ _ _ _ _ _ O φ u i E Δ => ∀ μ (ι κ : Type) [Finite ι] [Finite κ] (b : ι → S) (g : κ → S), ∀ w > 0, ∀ m > 0, ArtinGaloisNs ArtinGaloisStruct462 k → μ O = 0 → b ≠ 0 →
  (∀ j, b j ∈ matrixLinearDef_666 φ (u i) E μ w ∧ IsPolynomialRingsEqPred564 Δ w (b j)) → IsSubmoduleAbsExistsPred18 k (range b) → (∃ c ≠ 0, c ∈ matrixLinearDef_666 φ (u i) E μ (w + 1)) → (∀ j, g j ∈ submoduleAbsDef_18 Δ (coreArithmeticDef_2492 Δ w b) m) →
    ∃ c ≠ 0, ∃ a, ∀ J, ∀ p ∈ coreArithmeticDef_62 k g ^ J, c * p ∈ matrixLinearDef_666 φ (u i) E μ (a + m * J)
def CoreArithmeticNs2176 : Prop := ∀ (k : Type) [Field k] [Algebra ArtinGaloisStruct462 k], IsPolynomialRingsPropPred24 k fun _ S _ τ _ _ _ _ _ _ _ _ O φ u i E _ => ∀ μ (z : τ → S) (g c : S) a w, ∀ m > 0, ArtinGaloisNs ArtinGaloisStruct462 k → μ O = 0 → (∀ U ≠ O, 0 < μ U) → IsTranscendenceBasis k z → g ≠ 0 → c ≠ 0 →
  (∀ j ≤ 1, ∃ c' ≠ 0, c' ∈ matrixLinearDef_666 φ (u i) E μ (w + j)) → (∀ J, ∀ p ∈ span k (insert 1 (range z)) ^ J, c * (g ^ J * p) ∈ matrixLinearDef_666 φ (u i) E μ (a + m * J)) →
    ∃ h ≠ 0, ∀ p ∈ insert 1 (range z), h * p ∈ matrixLinearDef_666 φ (u i) E μ ((card τ + 3) * m + 1)
def IsPolynomialRingsExistsPred : Prop := ∀ d B, CoreArithmeticNs86 False d B → IsMatrixLinearEqPred1128 fun k K σ _ _ _ _ _ _ D => ∀ [Algebra ArtinGaloisStruct462 k] (Θ : K) (b : Option σ → K), ∀ w > 0, ArtinGaloisNs ArtinGaloisStruct462 k → card σ = d + 1 → Θ ≠ 0 → (∀ o, IsPolynomialRingsEqPred564 D w (b o * Θ ^ w)) →
  (IsTranscendenceBasis k fun i => b (some i) / b none) → ∃ m > 0, m ≤ (d + 4) * B ∧ ∃ f : σ → K, IsTranscendenceBasis k f ∧ MatrixLinearNs1188 D k Θ b m f

def MvpolyPolyIdealStruct148 : Prop := IsMatrixLinearEqPred658 fun _ _ M σ F _ _ _ _ _ _ _ _ _ _ _ D μ y E => ∀ d B : ℕ, CoreArithmeticNs86 False d B → d < card σ → Algebra.trdeg F M = (d + 1 : ℕ) → ∃ (w q : ℕ) (b : Fin q → M) (f : Fin (d + 1) → M),
  ∃ m > 0, m ≤ (d + 4) * B ∧ (∀ i, b i ∈ CoreArithmeticAttributeNs D μ y w) ∧ IsTranscendenceBasis F f ∧ MatrixLinearNs1188 E F (y ^ 2)⁻¹ b m f
def IsSumExistsPred42 : Prop := IsMatrixLinearEqPred1128 fun k K σ _ _ _ _ _ ξ D => ∀ J ≠ (0 : K), ∀ i₀, let γ := fun i => ξ i * D i J / J; 2 ≤ Algebra.trdeg (adjoin k (range γ)) K →
  ∃ a ≠ (0 : σ → ℤ), ∃ c : ℤ, a i₀ = 0 ∧ ∑ i, (a i : K) * γ i = c
def MvpolyPolyStruct196 : Prop := IsSubmodulePropPred4 fun k _ M σ _ _ _ _ _ _ _ _ D y _ => ∀ μ c, (∀ O, 0 < μ O) → Algebra.IsAlgebraic (adjoin k (CoreArithmeticAttributeNs D μ y c : Set M)) M → ∃ m ≤ 2 * (1 + (card σ + 1) * c), Lw D μ m
def CoeffSumStruct2 : Prop := IsMatrixLinearEqPred1128 fun k K σ _ _ _ _ _ f _ => ∀ N (V : Set K), ∀ θ ≠ (0 : K), (∀ g ∈ span k (insert 1 (range f)) ^ (card σ * N), θ * g ∈ V) → Box k K V N
def IsMatrixLinearNeZeroPred4 : Prop := IsMatrixLinearEqPred658 fun k _ M σ F _ _ _ _ _ _ _ _ _ _ _ D μ y _ => ∀ d B t w N : ℕ, CoreArithmeticNs184 F M → Algebra.trdeg F M = d → d ≤ card σ → 0 < B → (∀ d', d = d' + 1 → CoreArithmeticNs86 False d' B) → 0 < w → w ≤ t * N →
  Box k F (CoreArithmeticAttributeNs D μ y w : Set M) N → ∃ m ≤ 32 * (card σ + 3) ^ 3 * B * t, Lw D μ m
def ArtinGaloisNs2926 {k K : Type} [Field k] [Field K] [Algebra k K] (U : Submodule k K) (T : ℕ) : Prop := ∀ (E : IntermediateField k K) (q : ℕ), Algebra.trdeg k E = q → ∀ i > 0,
  finrank k (U ^ i :) ≤ (T * i + 1) ^ q * artinGaloisDef_56 E ((U ^ i :) : Set K)
def IsPolynomialRingsEqPred944 : Prop := IsSubmoduleEqPred34 fun _ _ _ _ _ _ τ U => ∀ T, PolynomialRingsNs2332 τ U T → ArtinGaloisNs2926 U T
def IsSubmoduleExistsPred46 : Prop := MatrixLinearStruct36 fun k K _ _ _ => ArtinGaloisNs k K → CoreArithmeticNs184 k K → ∀ n : ℕ, Algebra.trdeg k K = n → 0 < n → ∀ U : Submodule k K, U.FG → IsSubmoduleAbsExistsPred18 k (U : Set K) → ∃ F : IntermediateField k K, F ≠ ⊥ ∧
  CoreArithmeticNs184 F K ∧ ∃ j > 0, ∃ T > 0, ∃ j' > 0, ∃ N, ArtinGaloisNs2926 (U ^ j) T ∧ Box k F ((U ^ (j * j') :) : Set K) N ∧ T * j' ≤ 2 ^ (2 * (n + 2) ^ 2) * N
def FinrankSubmoduleStruct2 : Prop := MatrixLinearStruct36 fun k K _ _ _ => ArtinGaloisNs k K → CoreArithmeticNs184 k K → ∀ n : ℕ, Algebra.trdeg k K = n → ∀ (U : Submodule k K) (τ : ℕ → ℝ), U.FG → U ≠ ⊥ → IsSubmoduleAbsExistsPred18 k (U : Set K) → (∀ d, 0 < τ d) → Antitone τ →
  (∀ (F : IntermediateField k K) (d j N : ℕ), CoreArithmeticNs184 F K → Algebra.trdeg F K = d → d < n → 0 < j → Box k F ((U ^ j :) : Set K) N → τ d * N ≤ j) →
    ∃ᶠ i : ℕ in atTop, (finrank k (U ^ i :) : ℝ) ≤ ∏ d ∈ Finset.range n, (n * 2 ^ (2 * (n + 2) ^ 2) * i / τ d + 1)
def IsMonoProdLtPred : Prop := ∀ (n : ℕ) (b : ℕ → ℕ), Monotone b → 0 < b 0 → (∀ d < n, CoreArithmeticNs86 False d (b d)) → CoreArithmeticNs86 True n (2 ^ (4 * (n + 3) ^ 3) * ∏ d ∈ Finset.range n, b d)
def CardNcardAbsStruct2 : Prop := ∀ n, CoreArithmeticNs86 False n (2 ^ 2 ^ (n + 10))
def IsPolynomialRingsLtPred4 : Prop := IsMatrixLinearEqPred1128 fun k K σ _ _ _ _ _ _ D => ∀ [Algebra ArtinGaloisStruct462 k] μ l, ArtinGaloisNs ArtinGaloisStruct462 k → (∀ O, 0 < μ O) → Lw D μ l → ∀ m ≥ (card σ + 2) * (l + 1) ^ 2, IsSubmoduleAbsExistsPred18 k (submoduleAbsDef_18 D μ m : Set K)
def ArtinGaloisNs1886 : Prop := PolynomialRingsNs2042.ConvexMeasureNs564
def IsPolynomialRingsEqPred1002 : Prop := PolynomialRingsNs2042.ConvexMeasureNs564 → PolynomialRingsNs2042.IsAbsExistsPred164
def combinatoricsGraphDef_604 : Prop := UniformBounds.PolynomialRingsNs4 → PolynomialRingsNs2042.ConvexMeasureNs564 → PolynomialRingsNs2042.IsArtinGaloisExistsPred110
end UniformPoints2.C
