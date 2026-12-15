import Proofs.ArtinGalois.UniformBoundsSurjExistsPred12
import Proofs.PolynomialRings.GeneralPositionBounded2
import Proofs.ArtinGalois.UniformBoundsSubmodule248

set_option autoImplicit false
noncomputable section
namespace UniformBounds
open IntermediateField GT ArtinGaloisNs3042 MatrixLinearNs2160.MatrixLinearNs718.J Submodule Set Filter Module MvPowerSeries
section IsCombinatoricsGraphIffPred16
variable {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] [Fintype σ] [DecidableEq σ]
structure CoeffStruct6 (t : σ → F) (D : σ → Derivation k F F) (τ : F →ₐ[k] MvPowerSeries σ F) : Prop extends ArtinGaloisNs1316 t D where
  const : ∀ f, constantCoeff (τ f) = f
  deriv_sum_eq_of_coeff_lem : ∀ f i α, coeff α (τ (D i f)) = (α i + 1) * coeff (α + Finsupp.single i 1) (τ f)
variable (τ : F →ₐ[k] MvPowerSeries σ F)
def coeffSumDef_2 {ι : Type} [Fintype ι] (u : ι → K) (c : ι → F) : MvPowerSeries σ K := ∑ i, C (u i) * map (algebraMap F K) (τ (c i))
def CoreArithmeticStepNs2 (U : Set K) : Set (MvPowerSeries σ K) := {s | ∃ (n : ℕ) (u : Fin n → K) (c : Fin n → F), range u ⊆ U ∧ s = coeffSumDef_2 τ u c}
variable (k F) in
def Box (U : Set K) (N : ℕ) : Prop := ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (t : σ → F) (D : _) (τ : _) (ω : σ → ℕ) (γ : σ →₀ ℕ), CoeffStruct6 (k := k) t D τ ∧ (∀ i, 0 < ω i ∧ γ i = N) ∧
  ∃ s ∈ CoreArithmeticStepNs2 τ U, coeff γ s ≠ 0 ∧ ∀ γ' ≠ γ, coeff γ' s ≠ 0 → Finsupp.weight ω γ < Finsupp.weight ω γ'
def SubmoduleSumSubmoduleStruct (U : Submodule k K) (a : ℕ) : Prop := ∀ (L : Type) [Field L] [Algebra k L] (x : K →ₐ[k] L) (f : F →ₐ[k] L), (∀ j > 0, ∀ n (u : Fin n → K) c, range u ⊆ (U ^ j :) →
  (a * j : ℕ) ≤ (coeffSumDef_2 τ u c).order → ∑ i, x (u i) * f (c i) = 0) → ∀ c, IsAlgebraic x.fieldRange (f c)
def PolynomialRingsNs2332 (U : Submodule k K) (T : ℕ) : Prop := ∀ j > 0, ∀ s ∈ CoreArithmeticStepNs2 τ ((U ^ j :) : Set K), s ≠ 0 → s.order ≤ (T * j : ℕ)
def IsCoeffAbsExistsPred [LinearOrder σ] (U : Set K) : Set (σ →₀ ℕ) := {γ | ∃ s ∈ CoreArithmeticStepNs2 τ U, coeff γ s ≠ 0 ∧ ∀ γ', coeff γ' s ≠ 0 → toDegLex γ ≤ toDegLex γ'}
variable (F) in
def artinGaloisDef_56 (U : Set K) : ℕ := finrank F (span F U)
variable (k) in
def IsSubmoduleAbsExistsPred18 (U : Set K) : Prop := adjoin k {a | ∃ g ∈ U, ∃ g' ∈ U, a = g / g'} = ⊤
def CombinatoricsGraphNs470 (D : σ → Derivation k K K) (m : ℕ) : Submodule k K := IsSubmoduleIffPred18 D m fun _ => 1
variable (k K) in
def ConvexMeasureSitesNs (m : ℕ) : Prop := ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (z : σ → K) (D : _), ArtinGaloisNs1316 (k := k) z D ∧ ∃ g ≠ 0, ArtinGaloisNs636 D m (fun O => (ht z O)⁻¹) g
end IsCombinatoricsGraphIffPred16
def IsPolynomialRingsEqPred1400 (p : ∀ (k F K : Type) [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] (q : ℕ), (F →ₐ[k] MvPowerSeries (Fin q) F) → Submodule k K → Prop) : Prop :=
  PolynomialRingsNs2322 fun k F K _ _ _ _ _ _ => ArtinGaloisNs k K → CoreArithmeticNs184 k K → ∀ q t D τ U, CoeffStruct6 t D τ → U.FG → p k F K q τ U
def IsSubmoduleEqPred34 (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ), (K →ₐ[k] MvPowerSeries (Fin n) K) → Submodule k K → Prop) : Prop :=
  MatrixLinearStruct36 fun k K _ _ _ => CoreArithmeticNs184 k K → ∀ n t D τ U, CoeffStruct6 t D τ → U.FG → p k K n τ U
def IsSumIffPred26 : Prop := (IsMatrixLinearEqPred1128 fun _ _ _ _ _ _ _ _ t D => (∃ τ, CoeffStruct6 t D τ) ∧ ∀ τ, CoeffStruct6 t D τ → ∀ i, τ (t i) = C (t i) + X i) ∧
  IsPolynomialRingsEqPred1400 fun k F K _ _ _ _ _ _ _ τ _ => ∀ n (u : Fin n → K) (c : Fin n → F), coeffSumDef_2 τ u c = 0 ↔ ∑ i, u i ⊗ₜ[k] c i = 0
def IsArtinGaloisEqPred1990 : Prop := MatrixLinearStruct36 fun k L _ _ _ => ∀ (A B σ σ' ι : Type) [Field A] [Field B] [Algebra k A] [Algebra k B] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype ι]
  (t : σ → A) D τ (t' : σ' → B) D' τ' (a : A →ₐ[k] L) (b : B →ₐ[k] L) (u : ι → A) (c : ι → B) (n : ℕ), CoeffStruct6 (k := k) t D τ → CoeffStruct6 (k := k) t' D' τ' →
    (∀ α, α.degree < n → ∑ i, a (u i) * b (coeff α (τ' (c i))) = 0) → ∀ α, α.degree < n → ∑ i, a (coeff α (τ (u i))) * b (c i) = 0
def IsFinrankSubmoduleFrequentlyPred : Prop := MatrixLinearStruct36 fun F K _ _ _ => ∀ (U : Submodule F K) (d : ℕ), U.FG → Algebra.trdeg F K ≤ d → (∃ C, ∀ j, finrank F (U ^ j :) ≤ C * (j + 1) ^ d) ∧
  (U ≠ ⊥ → ∃ᶠ j in atTop, finrank F (U ^ (3 * j) :) ≤ 2 * 3 ^ d * finrank F (U ^ j :))
def ArtinDedekindLSeries : Prop := IsPolynomialRingsEqPred1400 fun k F K _ _ _ _ _ _ q τ U => IsLowerSet (IsCoeffAbsExistsPred τ (U : Set K)) ∧ (∀ s ∈ CoreArithmeticStepNs2 τ (U : Set K), s ≠ 0 → ∃ γ ∈ IsCoeffAbsExistsPred τ (U : Set K), s.order = γ.degree) ∧
  ∀ B N, (∀ γ ∈ IsCoeffAbsExistsPred τ (U : Set K), γ.degree ≤ B) → N * (B + 1) ^ (q - 1) < (IsCoeffAbsExistsPred τ (U : Set K)).ncard → Box k F ((U ^ q :) : Set K) N
def IsContNormAbsExistsPred : Prop := IsSubmoduleEqPred34 fun k K _ _ _ n τ U => (∀ b, b ^ n < finrank k U → ∃ s ∈ CoreArithmeticStepNs2 τ (U : Set K), s ≠ 0 ∧ (b : ℕ) ≤ s.order) ∧ (∃ T, PolynomialRingsNs2332 τ U T) ∧
  ∀ b > 0, ∀ c > 0, (∃ s ∈ CoreArithmeticStepNs2 τ (U : Set K), s ≠ 0 ∧ (b : ℕ) ≤ s.order) → ∃ j > 0, ∃ a, b * j ≤ c * a ∧ PolynomialRingsNs2332 τ (U ^ j) (2 * c * a) ∧
    ∃ s ∈ CoreArithmeticStepNs2 τ ((U ^ j :) : Set K), s ≠ 0 ∧ (c * a : ℕ) ≤ s.order
def MvpolyPolyIdealStruct148 : Prop := MatrixLinearStruct36 fun k K _ _ _ => ArtinGaloisNs k K → ∀ (ρ ρ' : ∀ (L : Type) [Field L] [Algebra k L], (K →ₐ[k] L) → (K →ₐ[k] L) → Prop) (d : ℕ),
  (∀ (L L' : Type) [Field L] [Algebra k L] [Field L'] [Algebra k L'] (α : L →ₐ[k] L') x x', ρ L' (α.comp x) (α.comp x') ↔ ρ L x x') →
  (∀ (L : Type) [Field L] [Algebra k L] x x', (∀ x'', ρ L x x' → ρ L x' x'' → ρ' L x x'') ∧ (ρ' L x x' → Algebra.trdeg x.fieldRange (adjoin x.fieldRange (range x')) ≤ d)) →
  ∀ (L : Type) [Field L] [Algebra k L] x x', ρ L x x' → Algebra.trdeg x.fieldRange (adjoin x.fieldRange (range x')) = d →
    ∃ F : IntermediateField k K, CoreArithmeticNs184 F K ∧ Algebra.trdeg F K = d ∧ ∀ a ∈ F, IsAlgebraic x.fieldRange (x' a)
def IsArtinGaloisExistsPred130 : Prop := IsSubmoduleEqPred34 fun k K _ _ _ n τ U => ∀ a > 0, (∃ s ∈ CoreArithmeticStepNs2 τ (U : Set K), s ≠ 0 ∧ (2 ^ n * a : ℕ) ≤ s.order) → ∃ F : IntermediateField k K, F ≠ ⊥ ∧ CoreArithmeticNs184 F K ∧
  ∀ q (t : Fin q → F) D τ', CoeffStruct6 (k := k) t D τ' → SubmoduleSumSubmoduleStruct τ' U a ∧ ∀ T, PolynomialRingsNs2332 τ U T → PolynomialRingsNs2332 τ' U T
def MatrixZmodStruct14 : Prop := IsPolynomialRingsEqPred1400 fun _ _ K _ _ _ _ _ _ q τ U => ∀ a, SubmoduleSumSubmoduleStruct τ U a → ∃ j > 0, ∃ (S : Finset (MvPowerSeries (Fin q) K)) (N : ℕ),
  (∀ s ∈ S, s ∈ CoreArithmeticStepNs2 τ ((U ^ j :) : Set K) ∧ (a * j : ℕ) ≤ s.order) ∧ ∀ i, X i ^ N ∈ Ideal.span (S : Set (MvPowerSeries (Fin q) K))
def IsIdealNcardEventuallyPred : Prop := IsPolynomialRingsEqPred1400 fun k F K _ _ _ _ _ _ q τ U => U ≠ ⊥ → IsSubmoduleAbsExistsPred18 k (U : Set K) → 0 < q → ∀ (a N : ℕ) (S : Finset (MvPowerSeries (Fin q) K)), (∀ s ∈ S, s ∈ CoreArithmeticStepNs2 τ (U : Set K) ∧ a ≤ s.order) →
  (∀ i, X i ^ N ∈ Ideal.span (S : Set (MvPowerSeries (Fin q) K))) → ∀ᶠ j in atTop, (IsCoeffAbsExistsPred τ ((U ^ (3 * j) :) : Set K)).Finite →
    artinGaloisDef_56 F ((U ^ j :) : Set K) * (a * j + q - 1).choose q ≤ (IsCoeffAbsExistsPred τ ((U ^ (3 * j) :) : Set K)).ncard * artinGaloisDef_56 F ((U ^ (3 * j) :) : Set K)
def IsFinrankSubmoduleExistsPred8 : Prop := ∀ n₀, ∃ c, MatrixLinearStruct36 fun k K _ _ _ => ArtinGaloisNs k K → CoreArithmeticNs184 k K → ∀ n ≤ n₀, Algebra.trdeg k K = (n : ℕ) → ∀ (U B : Submodule k K) b i, U.FG → B.FG → B ≠ ⊥ → IsSubmoduleAbsExistsPred18 k (B : Set K) →
  0 < b → 0 < i → b ^ n < finrank k U → ∃ F : IntermediateField k K, F ≠ ⊥ ∧ CoreArithmeticNs184 F K ∧ ∃ j > 0, ∃ N, Box k F (((U ^ i * B) ^ j :) : Set K) N ∧ b * i * j ≤ c * N
def IsArtinGaloisEqPred518 : Prop := MvpolyPolyCoeffStruct60 → IsSumIffPred26 → IsFinrankSubmoduleFrequentlyPred → ArtinDedekindLSeries → IsContNormAbsExistsPred → IsArtinGaloisExistsPred130 → MatrixZmodStruct14 → IsIdealNcardEventuallyPred → IsFinrankSubmoduleExistsPred8
def IsSumExistsPred40 : Prop := PolynomialRingsNs2322 fun k F K _ _ _ _ _ _ => ∀ (U : Submodule k K) N, (U ≠ ⊥ → Box k k (U : Set K) N) ∧ (Box k F (U : Set K) N →
  (∀ j, ∀ N' ≤ j * N, Box k F ((U ^ j :) : Set K) N') ∧ (∀ c ≠ 0, ∀ U' : Set K, (∀ u ∈ U, c * u ∈ U') → Box k F U' N) ∧
  ∀ (F' : Type) [Field F'] [Algebra k F'] [Algebra F F'] [Algebra F' K] [IsScalarTower k F F'] [IsScalarTower F F' K] (U' : Submodule k K),
    Box F F' (span F (U' : Set K) : Set K) N → Box k F' ((U * U' :) : Set K) N)
def IsArtinGaloisEqPred2246 : Prop := IsMatrixLinearEqPred334 fun k F L K _ _ _ _ _ _ _ _ j => CoreArithmeticNs184 k K → WittSubspaceNs64 F j → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D D' m,
  ArtinGaloisNs1316 (k := k) z D → ArtinGaloisNs1316 (k := F) (j ∘ z) D' → CombinatoricsGraphNs470 D' m = span F (j '' CombinatoricsGraphNs470 D m)
def IsCardAbsIffPred8 : Prop := IsMatrixLinearEqPred1128 fun k K σ _ _ _ _ _ _ D => ∀ m, (CombinatoricsGraphNs470 D m).FG ∧ (∀ m', CombinatoricsGraphNs470 D m * CombinatoricsGraphNs470 D m' ≤ CombinatoricsGraphNs470 D (m + m')) ∧ (∀ σ' [Fintype σ'] [DecidableEq σ'] (z' : σ' → K) D', ArtinGaloisNs1316 (k := k) z' D' →
    ∃ c ≠ 0, ∀ m g, g ∈ CombinatoricsGraphNs470 D m ↔ c ^ m * g ∈ CombinatoricsGraphNs470 D' m) ∧ (ConvexMeasureSitesNs k K m ↔ CombinatoricsGraphNs470 D m ≠ ⊥ ∧ Algebra.IsAlgebraic (adjoin k {a | ∃ g ∈ CombinatoricsGraphNs470 D m, ∃ g' ∈ CombinatoricsGraphNs470 D m, a = g / g'}) K) ∧
  (ConvexMeasureSitesNs k K m → (∀ j > 0, ConvexMeasureSitesNs k K (j * m)) ∧ Box k K (CombinatoricsGraphNs470 D (Fintype.card σ * m) : Set K) 1) ∧ (GeneralType k K → ∃ m > 0, CombinatoricsGraphNs470 D m ≠ ⊥ ∧ IsSubmoduleAbsExistsPred18 k (CombinatoricsGraphNs470 D m : Set K))
end UniformBounds
