import Proofs.IntermediateField.IntermediateFieldSubmoduleRingHom2
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly46
import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017
open IntermediateField GT aux_sym_10583 AuxNs5267.aux_sym_2504.J Submodule Set Filter Module MvPowerSeries
section aux_sym_4681
variable {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] [Fintype σ] [DecidableEq σ]
structure aux_decl_553 (t : σ → F) (D : σ → Derivation k F F) (τ : F →ₐ[k] MvPowerSeries σ F) : Prop extends AuxStruct153 t D where
  const : ∀ f, constantCoeff (τ f) = f
  aux_sym_1508 : ∀ f i α, coeff α (τ (D i f)) = (α i + 1) * coeff (α + Finsupp.single i 1) (τ f)
variable (τ : F →ₐ[k] MvPowerSeries σ F)
def aux_decl_349 {ι : Type} [Fintype ι] (u : ι → K) (c : ι → F) : MvPowerSeries σ K := ∑ i, C (u i) * map (algebraMap F K) (τ (c i))
def aux_sym_4509 (U : Set K) : Set (MvPowerSeries σ K) := {s | ∃ (n : ℕ) (u : Fin n → K) (c : Fin n → F), range u ⊆ U ∧ s = aux_decl_349 τ u c}
variable (k F) in
def Box (U : Set K) (N : ℕ) : Prop := ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (t : σ → F) (D : _) (τ : _) (ω : σ → ℕ) (γ : σ →₀ ℕ), aux_decl_553 (k := k) t D τ ∧ (∀ i, 0 < ω i ∧ γ i = N) ∧
  ∃ s ∈ aux_sym_4509 τ U, coeff γ s ≠ 0 ∧ ∀ γ' ≠ γ, coeff γ' s ≠ 0 → Finsupp.weight ω γ < Finsupp.weight ω γ'
def submoduleAlgHomSumDef (U : Submodule k K) (a : ℕ) : Prop := ∀ (L : Type) [Field L] [Algebra k L] (x : K →ₐ[k] L) (f : F →ₐ[k] L), (∀ j > 0, ∀ n (u : Fin n → K) c, range u ⊆ (U ^ j :) →
  (a * j : ℕ) ≤ (aux_decl_349 τ u c).order → ∑ i, x (u i) * f (c i) = 0) → ∀ c, IsAlgebraic x.fieldRange (f c)
def AuxNs6869 (U : Submodule k K) (T : ℕ) : Prop := ∀ j > 0, ∀ s ∈ aux_sym_4509 τ ((U ^ j :) : Set K), s ≠ 0 → s.order ≤ (T * j : ℕ)
def coeffDef_5 [LinearOrder σ] (U : Set K) : Set (σ →₀ ℕ) := {γ | ∃ s ∈ aux_sym_4509 τ U, coeff γ s ≠ 0 ∧ ∀ γ', coeff γ' s ≠ 0 → toDegLex γ ≤ toDegLex γ'}
variable (F) in
def aux_sym_332 (U : Set K) : ℕ := finrank F (span F U)
variable (k) in
def auxDef_3098 (U : Set K) : Prop := adjoin k {a | ∃ g ∈ U, ∃ g' ∈ U, a = g / g'} = ⊤
def aux_sym_4644 (D : σ → Derivation k K K) (m : ℕ) : Submodule k K := submoduleIInfDef_3 D m fun _ => 1
variable (k K) in
def AuxNs34 (m : ℕ) : Prop := ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (z : σ → K) (D : _), AuxStruct153 (k := k) z D ∧ ∃ g ≠ 0, AuxStruct77 D m (fun O => (ht z O)⁻¹) g
end aux_sym_4681
def auxDef_11751 (p : ∀ (k F K : Type) [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] (q : ℕ), (F →ₐ[k] MvPowerSeries (Fin q) F) → Submodule k K → Prop) : Prop :=
  AuxNs6835 fun k F K _ _ _ _ _ _ => AuxNs15 k K → AuxNs360 k K → ∀ q t D τ U, aux_decl_553 t D τ → U.FG → p k F K q τ U
def submoduleAlgHomDef_10 (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ), (K →ₐ[k] MvPowerSeries (Fin n) K) → Submodule k K → Prop) : Prop :=
  auxDef_959 fun k K _ _ _ => AuxNs360 k K → ∀ n t D τ U, aux_decl_553 t D τ → U.FG → p k K n τ U
def auxDef_11301 : Prop := (auxDef_8161 fun _ _ _ _ _ _ _ _ t D => (∃ τ, aux_decl_553 t D τ) ∧ ∀ τ, aux_decl_553 t D τ → ∀ i, τ (t i) = C (t i) + X i) ∧
  auxDef_11751 fun k F K _ _ _ _ _ _ _ τ _ => ∀ n (u : Fin n → K) (c : Fin n → F), aux_decl_349 τ u c = 0 ↔ ∑ i, u i ⊗ₜ[k] c i = 0
def algHomCoeffSumDef : Prop := auxDef_959 fun k L _ _ _ => ∀ (A B σ σ' ι : Type) [Field A] [Field B] [Algebra k A] [Algebra k B] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype ι]
  (t : σ → A) D τ (t' : σ' → B) D' τ' (a : A →ₐ[k] L) (b : B →ₐ[k] L) (u : ι → A) (c : ι → B) (n : ℕ), aux_decl_553 (k := k) t D τ → aux_decl_553 (k := k) t' D' τ' →
    (∀ α, α.degree < n → ∑ i, a (u i) * b (coeff α (τ' (c i))) = 0) → ∀ α, α.degree < n → ∑ i, a (coeff α (τ (u i))) * b (c i) = 0
def finrankSubmoduleFrequentlyDef : Prop := auxDef_959 fun F K _ _ _ => ∀ (U : Submodule F K) (d : ℕ), U.FG → Algebra.trdeg F K ≤ d → (∃ C, ∀ j, finrank F (U ^ j :) ≤ C * (j + 1) ^ d) ∧
  (U ≠ ⊥ → ∃ᶠ j in atTop, finrank F (U ^ (3 * j) :) ≤ 2 * 3 ^ d * finrank F (U ^ j :))
def aux_sym_10207 : Prop := auxDef_11751 fun k F K _ _ _ _ _ _ q τ U => IsLowerSet (coeffDef_5 τ (U : Set K)) ∧ (∀ s ∈ aux_sym_4509 τ (U : Set K), s ≠ 0 → ∃ γ ∈ coeffDef_5 τ (U : Set K), s.order = γ.degree) ∧
  ∀ B N, (∀ γ ∈ coeffDef_5 τ (U : Set K), γ.degree ≤ B) → N * (B + 1) ^ (q - 1) < (coeffDef_5 τ (U : Set K)).ncard → Box k F ((U ^ q :) : Set K) N
def auxDef_6686 : Prop := submoduleAlgHomDef_10 fun k K _ _ _ n τ U => (∀ b, b ^ n < finrank k U → ∃ s ∈ aux_sym_4509 τ (U : Set K), s ≠ 0 ∧ (b : ℕ) ≤ s.order) ∧ (∃ T, AuxNs6869 τ U T) ∧
  ∀ b > 0, ∀ c > 0, (∃ s ∈ aux_sym_4509 τ (U : Set K), s ≠ 0 ∧ (b : ℕ) ≤ s.order) → ∃ j > 0, ∃ a, b * j ≤ c * a ∧ AuxNs6869 τ (U ^ j) (2 * c * a) ∧
    ∃ s ∈ aux_sym_4509 τ ((U ^ j :) : Set K), s ≠ 0 ∧ (c * a : ℕ) ≤ s.order
def auxDef_11671 : Prop := auxDef_959 fun k K _ _ _ => AuxNs15 k K → ∀ (ρ ρ' : ∀ (L : Type) [Field L] [Algebra k L], (K →ₐ[k] L) → (K →ₐ[k] L) → Prop) (d : ℕ),
  (∀ (L L' : Type) [Field L] [Algebra k L] [Field L'] [Algebra k L'] (α : L →ₐ[k] L') x x', ρ L' (α.comp x) (α.comp x') ↔ ρ L x x') →
  (∀ (L : Type) [Field L] [Algebra k L] x x', (∀ x'', ρ L x x' → ρ L x' x'' → ρ' L x x'') ∧ (ρ' L x x' → Algebra.trdeg x.fieldRange (adjoin x.fieldRange (range x')) ≤ d)) →
  ∀ (L : Type) [Field L] [Algebra k L] x x', ρ L x x' → Algebra.trdeg x.fieldRange (adjoin x.fieldRange (range x')) = d →
    ∃ F : IntermediateField k K, AuxNs360 F K ∧ Algebra.trdeg F K = d ∧ ∀ a ∈ F, IsAlgebraic x.fieldRange (x' a)
def auxDef_3883 : Prop := submoduleAlgHomDef_10 fun k K _ _ _ n τ U => ∀ a > 0, (∃ s ∈ aux_sym_4509 τ (U : Set K), s ≠ 0 ∧ (2 ^ n * a : ℕ) ≤ s.order) → ∃ F : IntermediateField k K, F ≠ ⊥ ∧ AuxNs360 F K ∧
  ∀ q (t : Fin q → F) D τ', aux_decl_553 (k := k) t D τ' → submoduleAlgHomSumDef τ' U a ∧ ∀ T, AuxNs6869 τ U T → AuxNs6869 τ' U T
def auxDef_11856 : Prop := auxDef_11751 fun _ _ K _ _ _ _ _ _ q τ U => ∀ a, submoduleAlgHomSumDef τ U a → ∃ j > 0, ∃ (S : Finset (MvPowerSeries (Fin q) K)) (N : ℕ),
  (∀ s ∈ S, s ∈ aux_sym_4509 τ ((U ^ j :) : Set K) ∧ (a * j : ℕ) ≤ s.order) ∧ ∀ i, X i ^ N ∈ Ideal.span (S : Set (MvPowerSeries (Fin q) K))
def eventuallyDef_6 : Prop := auxDef_11751 fun k F K _ _ _ _ _ _ q τ U => U ≠ ⊥ → auxDef_3098 k (U : Set K) → 0 < q → ∀ (a N : ℕ) (S : Finset (MvPowerSeries (Fin q) K)), (∀ s ∈ S, s ∈ aux_sym_4509 τ (U : Set K) ∧ a ≤ s.order) →
  (∀ i, X i ^ N ∈ Ideal.span (S : Set (MvPowerSeries (Fin q) K))) → ∀ᶠ j in atTop, (coeffDef_5 τ ((U ^ (3 * j) :) : Set K)).Finite →
    aux_sym_332 F ((U ^ j :) : Set K) * (a * j + q - 1).choose q ≤ (coeffDef_5 τ ((U ^ (3 * j) :) : Set K)).ncard * aux_sym_332 F ((U ^ (3 * j) :) : Set K)
def intermediateFieldFinrankSubmoduleDef_2 : Prop := ∀ n₀, ∃ c, auxDef_959 fun k K _ _ _ => AuxNs15 k K → AuxNs360 k K → ∀ n ≤ n₀, Algebra.trdeg k K = (n : ℕ) → ∀ (U B : Submodule k K) b i, U.FG → B.FG → B ≠ ⊥ → auxDef_3098 k (B : Set K) →
  0 < b → 0 < i → b ^ n < finrank k U → ∃ F : IntermediateField k K, F ≠ ⊥ ∧ AuxNs360 F K ∧ ∃ j > 0, ∃ N, Box k F (((U ^ i * B) ^ j :) : Set K) N ∧ b * i * j ≤ c * N
def auxDef_3231 : Prop := auxDef_12162 → auxDef_11301 → finrankSubmoduleFrequentlyDef → aux_sym_10207 → auxDef_6686 → auxDef_3883 → auxDef_11856 → eventuallyDef_6 → intermediateFieldFinrankSubmoduleDef_2
def auxDef_3595 : Prop := AuxNs6835 fun k F K _ _ _ _ _ _ => ∀ (U : Submodule k K) N, (U ≠ ⊥ → Box k k (U : Set K) N) ∧ (Box k F (U : Set K) N →
  (∀ j, ∀ N' ≤ j * N, Box k F ((U ^ j :) : Set K) N') ∧ (∀ c ≠ 0, ∀ U' : Set K, (∀ u ∈ U, c * u ∈ U') → Box k F U' N) ∧
  ∀ (F' : Type) [Field F'] [Algebra k F'] [Algebra F F'] [Algebra F' K] [IsScalarTower k F F'] [IsScalarTower F F' K] (U' : Submodule k K),
    Box F F' (span F (U' : Set K) : Set K) N → Box k F' ((U * U' :) : Set K) N)
def auxDef_14185 : Prop := auxDef_2714 fun k F L K _ _ _ _ _ _ _ _ j => AuxNs360 k K → aux_sym_311 F j → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D D' m,
  AuxStruct153 (k := k) z D → AuxStruct153 (k := F) (j ∘ z) D' → aux_sym_4644 D' m = span F (j '' aux_sym_4644 D m)
def auxDef_13503 : Prop := auxDef_8161 fun k K σ _ _ _ _ _ _ D => ∀ m, (aux_sym_4644 D m).FG ∧ (∀ m', aux_sym_4644 D m * aux_sym_4644 D m' ≤ aux_sym_4644 D (m + m')) ∧ (∀ σ' [Fintype σ'] [DecidableEq σ'] (z' : σ' → K) D', AuxStruct153 (k := k) z' D' →
    ∃ c ≠ 0, ∀ m g, g ∈ aux_sym_4644 D m ↔ c ^ m * g ∈ aux_sym_4644 D' m) ∧ (AuxNs34 k K m ↔ aux_sym_4644 D m ≠ ⊥ ∧ Algebra.IsAlgebraic (adjoin k {a | ∃ g ∈ aux_sym_4644 D m, ∃ g' ∈ aux_sym_4644 D m, a = g / g'}) K) ∧
  (AuxNs34 k K m → (∀ j > 0, AuxNs34 k K (j * m)) ∧ Box k K (aux_sym_4644 D (Fintype.card σ * m) : Set K) 1) ∧ (auxDef_13048 k K → ∃ m > 0, aux_sym_4644 D m ≠ ⊥ ∧ auxDef_3098 k (aux_sym_4644 D m : Set K))
end aux_sym_9017
