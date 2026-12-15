import Proofs.PolynomialRings.MatrixLinearNs826Iff160
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826
open Matrix Complex Filter Topology
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open CombinatoricsGraphNs1064 (IsAbsPropPred2)

def IsAnalyticTendstoNormEventuallyPred : Prop := ∀ (N : ℕ) (ι : Type) (𝓕 : Filter ι) (S : Set (Fin N → ℂ)) (F : ι → (Fin N → ℂ) → ℂ) f (C : ℝ), IsOpen S →
  IsPreconnected S → AnalyticOnNhd ℂ f S → (∀ᶠ i in 𝓕, AnalyticOnNhd ℂ (F i) S ∧ ∀ v ∈ S, ‖F i v‖ ≤ C) →
  ∀ p ∈ S, ∀ O ∈ 𝓝 p, TendstoUniformlyOn F f 𝓕 O → TendstoLocallyUniformlyOn F f 𝓕 S
def ConvexMeasureNs1758 {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (𝓕 : Filter ι) (O : Set E)
    (Φ' : ι → E → F) (Φ : E → F) : Prop := AnalyticOnNhd ℂ Φ O ∧ (∀ᶠ i in 𝓕, AnalyticOnNhd ℂ (Φ' i) O) ∧ TendstoUniformlyOn Φ' Φ 𝓕 O
def MvpolyPolyFinrankStruct22 : Prop := ∀ (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (n : ℕ) (𝓕 : Filter ι) (a : E),
  ∀ O ∈ 𝓝 a, ∀ (Φ : E → Fin n → ℂ) Φ', Module.finrank ℂ E = n → Function.Injective (fderiv ℂ Φ a) → ConvexMeasureNs1758 𝓕 O Φ' Φ →
  (∃ O' ∈ 𝓝 a, ∀ᶠ i in 𝓕, Set.InjOn (Φ' i) O') ∧ ∀ h_step_hyp_3940, ConvexMeasureNs1758 𝓕 O h_step_hyp_3940 Φ → ∃ x : ι → E, Tendsto x 𝓕 (𝓝 a) ∧
    (∀ᶠ i in 𝓕, Φ' i (x i) = h_step_hyp_3940 i a) ∧ ∀ (r : E → ℂ) r' r'' (P : MvPolynomial (Option (Fin n)) ℂ) (P' : ι → MvPolynomial (Option (Fin n)) ℂ),
      ConvexMeasureNs1758 𝓕 O r' r → ConvexMeasureNs1758 𝓕 O r'' r → (∀ i, (P' i).support ⊆ P.support) → (∀ m, Tendsto (fun i => (P' i).coeff m) 𝓕 (𝓝 (P.coeff m))) →
      (∀ᶠ i in 𝓕, ∀ p ∈ O, MvPolynomial.eval (fun b => b.elim (r' i p) (Φ' i p)) (P' i) = 0 ∧
        MvPolynomial.eval (fun b => b.elim (r'' i p) (h_step_hyp_3940 i p)) (P' i) = 0) →
      (∃ᶠ p in 𝓝 a, MvPolynomial.eval (fun b => b.elim (r p) (Φ p)) (MvPolynomial.pderiv none P) ≠ 0) → ∀ᶠ i in 𝓕, r' i (x i) = r'' i a
def IsPolyTendstoEventuallyPred : Prop := ∀ f : Polynomial ℚ, f ≠ 0 → ∃ (d : ℕ) (P : ℕ → Polynomial ℚ), 0 < d ∧ ∀ a ∈ f.rootSet ℂ,
  Tendsto (fun n : ℕ => (n : ℂ) * (Polynomial.aeval a (P n) - 1)) atTop (𝓝 (d * a)) ∧ ∀ᶠ n in atTop, ∀ b ∈ f.rootSet ℂ,
    a + b ∈ f.rootSet ℂ → Polynomial.aeval (a + b) (P n) = Polynomial.aeval a (P n) * Polynomial.aeval b (P n)
def IsAbsExistsPred82 : Prop := ∀ D : PolynomialRingsNs280, (∀ y, D.CombinatoricsGraphNs366 y → (∀ i, IsAlgebraic ℚ (y i)) ∧ (∀ x ∈ D.submoduleDef_14 y, ∀ O ∈ 𝓝 (1 : CoreArithmeticNs1920 D.n ℝ), ∃ α, MatrixLinearNs2678 D α y x ∧ submoduleMatrixMatrixDef_2 α ∈ O) ∧
    ∀ t : ℝ, NormedSpace.exp (ad D.L ℝ (t • y)) ∈ closure (submoduleMatrixMatrixDef_2 '' {α | ∃ x ∈ D.submoduleDef_14 y, EuclideanPlaneR2 D α y x})) ∧
  (∀ g, PolynomialRingsNs2040 D g → PolynomialRingsNs2040 D g⁻¹ ∧ CombinatoricsGraphNs1064.CoreArithmeticNs1730 D (submoduleMatrixMatrixDef_2 g) ∧ (∀ g', PolynomialRingsNs2040 D g' → PolynomialRingsNs2040 D (g * g')) ∧
    ∀ α y x, MatrixLinearNs2678 D α y x → MatrixLinearNs2678 D (g * α * g⁻¹) (submoduleMatrixMatrixDef_2 g *ᵥ y) (g *ᵥ x)) ∧ (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, PolynomialRingsNs2040 D (submoduleDef_162 γ)) ∧
  (∀ c ∈ D.X, ∀ Z ∈ D.pp c, NormedSpace.exp (ad D.L ℝ Z) ∈ closure (submoduleMatrixMatrixDef_2 '' {g | PolynomialRingsNs2040 D g})) ∧ ∀ U, D.CoreArithmeticNs236 U D.y₀ → D.submoduleAbsDef U D.y₀ = D.X →
    ∀ c ∈ D.X, D.submoduleDef_14 c ≤ U ∧ ∀ S ∈ 𝓝[D.X] c, ∀ V, D.Sub V → (∀ y ∈ S, D.CombinatoricsGraphNs366 y → D.submoduleDef_14 y ≤ V) → U ≤ V
def IsMatrixLinearLePred110 : Prop := ∀ (F K ι Λ : Type) [Field F] [CommRing K] [Algebra F K] (n : ℕ) (a : ι → CoreArithmeticNs1920 n F) (a' : ι → CoreArithmeticNs1920 n K)
  (l : Λ → CoreArithmeticNs1920 n F) (l' : Λ → CoreArithmeticNs1920 n K), let B := Submodule.span F (Set.range a)
  let matrixDef_876 := Submodule.span K (Set.range fun i => (a i).map (algebraMap F K))
  (∀ i j, a i * a j ∈ B) → (∀ b ∈ B, (∀ m, (l m * b).trace = 0) → b = 0) → (∀ i, a' i ∈ matrixDef_876) →
  (∀ m i j, (l' m * a' i).trace = algebraMap F K (l m * a i).trace ∧
    (l' m * (a' i * a' j)).trace = algebraMap F K (l m * (a i * a j)).trace) → ∃ ψ : CoreArithmeticNs1920 n K ≃ₗ[K] CoreArithmeticNs1920 n K,
    (∀ i, ψ ((a i).map (algebraMap F K)) = a' i) ∧ ∀ b ∈ matrixDef_876, ∀ b' ∈ matrixDef_876, ψ (b * b') = ψ b * ψ b'
def IsFinrankInjEqZeroPred : Prop := ∀ (D : PolynomialRingsNs280) U (F K : Type) [Field F] [CommRing K] [Algebra ℚ F] [Algebra F K] [Algebra ℚ K] (π : CoreArithmeticNs1920 D.n F),
  D.CoreArithmeticNs236 U D.y₀ → D.submoduleAbsDef U D.y₀ = D.X → π * π = π → (∀ x, π * ad D.L F x = ad D.L F (π *ᵥ x) ∧ ad D.L F x * π = ad D.L F (π *ᵥ x) ∧
    π *ᵥ x ∈ Submodule.span F ((algebraMap ℚ F ∘ ·) '' (U : Set (IsPolynomialRingsEqPred490 D.n ℚ)))) →
  ∀ c ∈ D.X, ∀ S ∈ 𝓝[D.X] c, ∀ O ∈ 𝓝 (1 : CoreArithmeticNs1920 D.n ℝ), let p := π.map (algebraMap F K)
  let 𝒜 := {α | (∃ y ∈ S, ∃ x, MatrixLinearNs2678 D α y x) ∧ submoduleMatrixMatrixDef_2 α ∈ O}
  let B := Algebra.adjoin F (Set.range fun x => ad D.L F (π *ᵥ x))
  (∀ z, N.MatrixLinearNs34 D z → (∀ α ∈ 𝒜, z * (p * α.map (algebraMap ℚ K)) = p * α.map (algebraMap ℚ K) * z) → z * p = p * z → z * p = p) ∧
  ∀ (ℰ : Set (CoreArithmeticNs1920 D.n F)) (δ : CoreArithmeticNs1920 D.n ℚ) (δ' : CoreArithmeticNs1920 D.n K) (ρ : CoreArithmeticNs1920 D.n ℚ → CoreArithmeticNs1920 D.n K), IsUnit δ →
    δ ∈ Algebra.adjoin ℚ (ad D.L ℚ '' U) → (∀ b ∈ B, (∀ ε ∈ ℰ, ∀ b' ∈ B, (ε * π * b' * b).trace = 0) → π * b = 0) →
    (∀ α ∈ 𝒜, ∀ y ∈ S, ∀ x, MatrixLinearNs2678 D α y x → ∃ x', ∀ P : Polynomial ℚ, (α = Polynomial.aeval (ad D.L ℚ x) P →
      ρ α = p * Polynomial.aeval (ad D.L K x') P) ∧ (ad D.L ℚ x = Polynomial.aeval α P → p * ad D.L K x' = p * Polynomial.aeval (ρ α) P)) →
    (∀ ε ∈ ℰ, ∀ w : List (CoreArithmeticNs1920 D.n ℚ), (∀ α ∈ w, α ∈ 𝒜) → w.length ≤ 3 * D.n ^ 2 → (ε.map (algebraMap F K) * δ' * p * (w.map ρ).prod).trace =
      algebraMap F K (ε * π * (δ * w.prod).map (algebraMap ℚ F)).trace) →
    ∃ u, N.MatrixLinearNs34 D u ∧ u * p = p * u ∧ u * (1 - p) = 1 - p ∧ ∀ α ∈ 𝒜, ρ α * u = u * p * α.map (algebraMap ℚ K)
def IsTendstoEventuallyPred6 : Prop := ∀ (D : PolynomialRingsNs280) e (ι : Type) (𝓕 : Filter ι) (h : IsPolynomialRingsEqPred490 D.n ℝ → ι → CoreArithmeticNs1920 D.n ℂ) c, IsSubmoduleEqZeroPred6 D e → D.CombinatoricsGraphNs366 c → ∀ U ∈ 𝓝[D.X] c, U ⊆ D.X →
  (∀ q ∈ U, Tendsto (h q) 𝓕 (𝓝 1) ∧ ∀ᶠ i in 𝓕, N.MatrixLinearNs34 D (h q i) ∧ h q i * e.map ofReal = e.map ofReal * h q i) →
  (∀ g, PolynomialRingsNs2040 D g → ∀ q ∈ U, submoduleMatrixMatrixDef_2 g *ᵥ q ∈ U → submoduleMatrixMatrixDef_2 g *ᵥ c ∈ U → ∀ᶠ i in 𝓕,
    h (submoduleMatrixMatrixDef_2 g *ᵥ q) i * coeff_deg_sum_mem_lem D g * (h q i)⁻¹ * e.map ofReal = h (submoduleMatrixMatrixDef_2 g *ᵥ c) i * coeff_deg_sum_mem_lem D g * (h c i)⁻¹ * e.map ofReal) →
  ∃ u : ι → CoreArithmeticNs1920 D.n ℂ, Tendsto u 𝓕 (𝓝 1) ∧ (∀ᶠ i in 𝓕, N.MatrixLinearNs34 D (u i) ∧ u i * e.map ofReal = e.map ofReal * u i) ∧ ∀ g, PolynomialRingsNs2040 D g →
    U ∈ 𝓝[D.X] (submoduleMatrixMatrixDef_2 g *ᵥ c) → ∀ᶠ i in 𝓕, h (submoduleMatrixMatrixDef_2 g *ᵥ c) i * coeff_deg_sum_mem_lem D g * (h c i)⁻¹ * u i * e.map ofReal = u i * coeff_deg_sum_mem_lem D g * e.map ofReal
section
variable {D : PolynomialRingsNs280} (K : CoreArithmeticNs812 D) (k : ℕ) {r : ℕ} (θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ)
structure MatrixLinearNs1262 (p : IsPolynomialRingsEqPred490 D.n ℝ) (U : Set (IsPolynomialRingsEqPred490 D.n ℝ)) (S : (ℂ ≃+* ℂ) → ℕ → IsMatrixDetPrimeExistsPred2 D → IsMatrixDetPrimeExistsPred2 D) (d : IsPolynomialRingsEqPred490 D.n ℝ → (ℂ ≃+* ℂ) → CoreArithmeticNs3204 D) : Prop where
  sum_exists_of_lin_indep_lem : ∀ q ∈ U, (∀ᶠ σ in norm_sum_eq_lem_28, (d q σ).σ = σ ∧ (d q σ).y = q ∧ K.lam (d q σ) ^ k = K.lam (d p σ) ^ k) ∧
    Tendsto (fun σ => (d q σ).y') norm_sum_eq_lem_28 (𝓝 q) ∧ Tendsto (fun σ => (d q σ).h) norm_sum_eq_lem_28 (𝓝 1) ∧
    (∀ w f, k ∣ w → PolynomialRingsNs2058 D w f → ∀ᶠ σ in norm_sum_eq_lem_28, K.J (d q σ) w f (S σ w f)) ∧
    ∃ O ∈ 𝓝[D.X] q, ∀ᶠ σ in norm_sum_eq_lem_28, ∀ x ∈ O, ∀ x' ∈ O, ConvexMeasureNs1122 (fun i => S σ k (θ · i) x) (fun i => S σ k (θ · i) x') → x = x'
  all : ∀ (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → IsMatrixDetPrimeExistsPred2 D), (∀ i, PolynomialRingsNs2058 D (k * j i) (f i)) → ∀ᶠ σ in norm_sum_eq_lem_28, ∀ x ∈ U,
    ∃ c, ArtinGaloisNs1958 K k θ (fun y i => S σ k (θ · i) y) σ x c ∧ ∀ i, K.J c (k * j i) (f i) (S σ (k * j i) (f i))
def Eqv (d : CoreArithmeticNs3204 D) (θ' : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) {ι : Type} (j : ι → ℕ) (f f' : ι → IsMatrixDetPrimeExistsPred2 D) (g : CoreArithmeticNs1920 D.n ℚ) : Prop :=
  K.CombinatoricsGraphNs80 d k (polynomialRingsDef_184 D g k θ) (polynomialRingsDef_184 D g k θ') ∧ ∀ i, K.J d (k * j i) (idealIdealDef D (submoduleMatrixMatrixDef_2 g) (k * j i) (f i)) (idealIdealDef D (submoduleMatrixMatrixDef_2 g) (k * j i) (f' i))
end
def IsComplexAnalyticExistsPred34 : Prop := IsArtinGaloisEqPred2076 fun {D} K k {_} θ => ∀ p, D.CombinatoricsGraphNs366 p → ∃ ρ S d, (D.n : ℝ) < ρ ∧ MatrixLinearNs1262 K k θ p (matrixLinearDef_486 D p ρ) S d
def IsCompactNormIffPred : Prop := ∀ D : PolynomialRingsNs280, ∀ c ∈ D.X, ∀ ρ, CoreArithmeticNs112 D (matrixLinearDef_486 D c ρ) ∧ ((D.n : ℝ) < ρ → c ∈ matrixLinearDef_486 D c ρ ∧ ContractibleSpace (matrixLinearDef_486 D c ρ)) ∧ (∀ g, CombinatoricsGraphNs1064.CoreArithmeticNs1730 D g → g.mulVec '' matrixLinearDef_486 D c ρ = matrixLinearDef_486 D (g *ᵥ c) ρ) ∧
  (∀ ρ' > ρ, ∃ T, IsCompact T ∧ matrixLinearDef_486 D c ρ ⊆ T ∧ T ⊆ matrixLinearDef_486 D c ρ') ∧ (∀ y ∈ D.X, y ∈ matrixLinearDef_486 D c ρ ↔ c ∈ matrixLinearDef_486 D y ρ) ∧
  ∃ C : ℝ, ∀ y ∈ D.X, y ∈ matrixLinearDef_486 D c (C * (1 + ‖y‖) ^ 2) ∧ ∀ t, y ∈ matrixLinearDef_486 D c t → ‖y‖ ≤ C * t
def IsComplexAnalyticEventuallyPred4 : Prop := IsArtinGaloisEqPred2076 fun {D} K k {_} θ => ∀ p, D.CombinatoricsGraphNs366 p → ∃ U ∈ 𝓝[D.X] p, ∀ (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → IsMatrixDetPrimeExistsPred2 D)
  (𝒢 : Set (CoreArithmeticNs1920 D.n ℚ)), (∀ i, PolynomialRingsNs2058 D (k * j i) (f i)) → 𝒢.Finite → (∀ g ∈ 𝒢, PolynomialRingsNs2040 D g ∧ submoduleMatrixMatrixDef_2 g *ᵥ p ∈ U) → ∀ Q ⊆ U, Q.Finite →
  (∀ q ∈ Q, D.CombinatoricsGraphNs366 q) → ∀ᶠ σ in norm_sum_eq_lem_28, ∃ θ' f', ∀ x ∈ U, ∃ d, ArtinGaloisNs1958 K k θ θ' σ x d ∧ (x ∈ Q → d.y = x) ∧
    (∀ i, K.J d (k * j i) (f i) (f' i)) ∧ (x = p → ∀ g ∈ 𝒢, Eqv K k θ d θ' j f f' g)
def IsComplexAnalyticExistsPred4 : Prop := IsArtinGaloisEqPred2076 fun {D} K k {_} θ => ∀ (c : CoreArithmeticNs3204 D) θ' (r₀ l : ℝ) (𝒜 : Set (CoreArithmeticNs1920 D.n ℚ)), D.n < r₀ → 1 < l → 𝒜.Finite → 1 ∈ 𝒜 →
  K.CombinatoricsGraphNs80 c k θ θ' → (∀ a ∈ 𝒜, PolynomialRingsNs2040 D a ∧ submoduleMatrixMatrixDef_2 a *ᵥ c.y' ∈ matrixLinearDef_486 D c.y' r₀ ∧ K.CombinatoricsGraphNs80 c k (polynomialRingsDef_184 D a k θ) (polynomialRingsDef_184 D a k θ')) →
  (∀ r ≥ r₀, matrixLinearDef_486 D c.y' (l * r) ⊆ ⋃ a ∈ 𝒜, (submoduleMatrixMatrixDef_2 a).mulVec '' matrixLinearDef_486 D c.y' r) → (∀ x ∈ matrixLinearDef_486 D c.y' r₀, ∃ d, ArtinGaloisNs1958 K k θ θ' c.σ x d) →
  ∃ h_step_hyp_31820, Set.EqOn h_step_hyp_31820 θ' (matrixLinearDef_486 D c.y' r₀) ∧ (∀ i, (h_step_hyp_31820 · i) ∈ D.IsNormAbsExistsPred8) ∧ ∀ x ∈ D.X, ∃ d, ArtinGaloisNs1958 K k θ h_step_hyp_31820 c.σ x d
def IsComplexAnalyticEventuallyPred8 : Prop := IsArtinGaloisEqPred2076 fun {D} K k {_} θ => ∀ (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → IsMatrixDetPrimeExistsPred2 D) (𝒢 : Set (CoreArithmeticNs1920 D.n ℚ))
  (Q : Set (IsPolynomialRingsEqPred490 D.n ℝ)), (∀ i, PolynomialRingsNs2058 D (k * j i) (f i)) → 𝒢.Finite → (∀ g ∈ 𝒢, PolynomialRingsNs2040 D g) → Q.Finite → (∀ q ∈ Q, D.CombinatoricsGraphNs366 q) →
  ∀ᶠ σ in norm_sum_eq_lem_28, ∃ θ' f', (∀ i, (θ' · i) ∈ D.IsNormAbsExistsPred8) ∧ (∀ i, f' i ∈ D.IsNormAbsExistsPred8) ∧ ∀ x ∈ D.X, (∃ d, ArtinGaloisNs1958 K k θ θ' σ x d ∧ (x ∈ Q → d.y = x) ∧
    ∀ i, K.J d (k * j i) (f i) (f' i)) ∧ ∃ d, ArtinGaloisNs1958 K k θ θ' σ x d ∧ (∀ i, K.J d (k * j i) (f i) (f' i)) ∧ ∀ g ∈ 𝒢, Eqv K k θ d θ' j f f' g

def IsMvpolyPolyMatrixIffPred6 {D : PolynomialRingsNs280} {r : ℕ} (η : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) : Prop := ∃ Q : Set (IsPolynomialRingsEqPred490 D.n ℝ), Q.Finite ∧ (∀ q ∈ Q, D.CombinatoricsGraphNs366 q) ∧
  ∀ (σ : ℂ ≃+* ℂ) (A : Matrix (Fin r) (Fin r) ℂ), (∀ x ∈ D.X, ∃ y ∈ D.X, ConvexMeasureNs1122 (A *ᵥ η x) (σ ∘ η y) ∧ (x ∈ Q → y = x)) →
    (∀ j (P : MvPolynomial (Fin r) ℂ), P.IsHomogeneous j → ((∀ x ∈ D.X, MvPolynomial.eval (η x) P = 0) ↔
      ∀ x ∈ D.X, MvPolynomial.eval (A *ᵥ η x) (P.map (σ : ℂ →+* ℂ)) = 0)) → ∃ t : ℂ, t ≠ 0 ∧ A = t • 1
structure PolynomialRingsNs2078 (D : PolynomialRingsNs280) where
  w : ℕ → ℕ
  r : ℕ → ℕ
  η : ∀ M, IsPolynomialRingsEqPred490 D.n ℝ → Fin (r M) → ℂ
  bs : ∀ M, 0 < M → 3 ∣ M → w 3 ∣ w M ∧ ComplexAnalyticNs18 M (w M) (η M) ∧ IsMvpolyPolyMatrixIffPred6 (η M)
def MatrixLinearNs2598 : Prop := ∀ D : PolynomialRingsNs280, Nonempty (PolynomialRingsNs2078 D)
def ArtinGaloisNs636 {D : PolynomialRingsNs280} (K : CoreArithmeticNs812 D) (Y : PolynomialRingsNs2078 D) (N : ℕ) (c : CoreArithmeticNs3204 D) : Prop := K.CombinatoricsGraphNs80 c (Y.w 3) (Y.η 3) (Y.η 3) ∧ ∀ M, 3 ∣ M → M ∣ N → ∃ t : ℂ, t ≠ 0 ∧
  ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ i, K.J c (Y.w M) (CombinatoricsGraphNs1064.idealIdealDef D γ (Y.w M) (Y.η M · i)) (t • CombinatoricsGraphNs1064.idealIdealDef D γ (Y.w M) (Y.η M · i))
def IsComplexAnalyticEventuallyPred2 : Prop := ∀ (D : PolynomialRingsNs280) (K : CoreArithmeticNs812 D) Y N, 0 < N → ∀ᶠ σ in norm_sum_eq_lem_28, ∀ x ∈ D.X, ∃ c : CoreArithmeticNs3204 D, c.σ = σ ∧ c.y' = x ∧ ArtinGaloisNs636 K Y N c
def IsMatrixLinearExistsPred648 : Prop := ∀ (H : Subgroup (RingAut ℂ)) (b : Finset ℂ), (∀ σ : ℂ ≃+* ℂ, (∀ z ∈ b, σ z = z) → σ ∈ H) → (∀ᶠ σ in norm_sum_eq_lem_28, σ ∈ H) →
  ∃ ζ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → σ ∈ H
def WittSubspaceNs134 {D : PolynomialRingsNs280} (σ : ℂ ≃+* ℂ) (P : CoreArithmeticNs3204 D → Prop) : Prop :=
  ∀ y ∈ D.X, (∃ c : CoreArithmeticNs3204 D, c.σ = σ ∧ c.y = y ∧ P c) ∧ ∃ c : CoreArithmeticNs3204 D, c.σ = σ ∧ c.y' = y ∧ P c
def IsComplexAnalyticExistsPred68 : Prop := ∀ (D : PolynomialRingsNs280) (K : CoreArithmeticNs812 D) Y N, 0 < N → ∃ ζ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → WittSubspaceNs134 σ (ArtinGaloisNs636 K Y N)

def IsSchemesCurvesExistsPred116 : Prop := IsArtinGaloisEqPred2076 fun {D} K k {_} θ => ∀ e (c : CoreArithmeticNs3204 D), IsSubmoduleEqZeroPred6 D e → (∀ i j, c.σ (e i j) = e i j) → K.CombinatoricsGraphNs80 c k θ θ →
  WittSubspaceNs134 c.σ (K.CombinatoricsGraphNs80 · k θ θ) → (∀ j f, PolynomialRingsNs2058 D (k * j) f → (∃ f', PolynomialRingsNs2058 D (k * j) f' ∧ K.J c (k * j) f f') ∧ ∃ f', PolynomialRingsNs2058 D (k * j) f' ∧ K.J c (k * j) f' f) ∧
  ∀ g (d : CoreArithmeticNs3204 D), PolynomialRingsNs2040 D g → d.σ = c.σ → d.y = submoduleMatrixMatrixDef_2 g *ᵥ c.y → K.CombinatoricsGraphNs80 d k θ θ → ∃ a, PolynomialRingsNs2040 D a ∧ submoduleMatrixMatrixDef_2 a *ᵥ c.y' = d.y' ∧
    coeff_deg_sum_mem_lem D a * c.h * e.map ofReal = d.h * coeff_deg_sum_mem_lem D g * e.map ofReal ∧
    ∀ j f f', K.J d (k * j) f f' → K.J c (k * j) (idealIdealDef D (submoduleMatrixMatrixDef_2 g) (k * j) f) (idealIdealDef D (submoduleMatrixMatrixDef_2 a) (k * j) f')
def IsPolynomialRingsIffPred40 : Prop := IsArtinGaloisEqPred2076 fun {D} K k {_} θ => ∀ e (c : CoreArithmeticNs3204 D), IsSubmoduleEqZeroPred6 D e → (∀ i j, c.σ (e i j) = e i j) → K.CombinatoricsGraphNs80 c k θ θ →
  WittSubspaceNs134 c.σ (K.CombinatoricsGraphNs80 · k θ θ) → ∃ ν, CombinatoricsGraphNs618 D e ν ∧ ∀ N j f f' g, 0 < N → 3 ∣ N → PolynomialRingsNs2040 D g → PolynomialRingsNs2058 D (k * j) f → D.ArtinGaloisNs1316 N (k * j) f' →
    K.J c (k * j) f f' → K.J c (k * j) (idealIdealDef D (submoduleMatrixMatrixDef_2 g) (k * j) f) (idealIdealDef D (submoduleMatrixMatrixDef_2 (ν N g)) (k * j) f')
def IsComplexAnalyticEqPred288 : Prop := ∀ D : PolynomialRingsNs280, Nonempty D.LinearRecurrenceNs6

end PureShimura.MatrixLinearNs826
