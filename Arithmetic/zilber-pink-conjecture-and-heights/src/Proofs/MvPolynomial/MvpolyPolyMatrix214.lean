import Proofs.MvPolynomial.MvpolyPolyMatrix216
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962
open Matrix Complex Filter Topology
open aux_sym_9078 (aux_sym_5591)
open aux_sym_10665 (aux_sym_364)

def complexEventuallyNhdsDef_30 : Prop := ∀ (N : ℕ) (ι : Type) (𝓕 : Filter ι) (S : Set (Fin N → ℂ)) (F : ι → (Fin N → ℂ) → ℂ) f (C : ℝ), IsOpen S →
  IsPreconnected S → AnalyticOnNhd ℂ f S → (∀ᶠ i in 𝓕, AnalyticOnNhd ℂ (F i) S ∧ ∀ v ∈ S, ‖F i v‖ ≤ C) →
  ∀ p ∈ S, ∀ O ∈ 𝓝 p, TendstoUniformlyOn F f 𝓕 O → TendstoLocallyUniformlyOn F f 𝓕 S
def aux_sym_8690 {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (𝓕 : Filter ι) (O : Set E)
    (Φ' : ι → E → F) (Φ : E → F) : Prop := AnalyticOnNhd ℂ Φ O ∧ (∀ᶠ i in 𝓕, AnalyticOnNhd ℂ (Φ' i) O) ∧ TendstoUniformlyOn Φ' Φ 𝓕 O
def mvpolyFinrankComplexDef : Prop := ∀ (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (n : ℕ) (𝓕 : Filter ι) (a : E),
  ∀ O ∈ 𝓝 a, ∀ (Φ : E → Fin n → ℂ) Φ', Module.finrank ℂ E = n → Function.Injective (fderiv ℂ Φ a) → aux_sym_8690 𝓕 O Φ' Φ →
  (∃ O' ∈ 𝓝 a, ∀ᶠ i in 𝓕, Set.InjOn (Φ' i) O') ∧ ∀ h_step_3463, aux_sym_8690 𝓕 O h_step_3463 Φ → ∃ x : ι → E, Tendsto x 𝓕 (𝓝 a) ∧
    (∀ᶠ i in 𝓕, Φ' i (x i) = h_step_3463 i a) ∧ ∀ (r : E → ℂ) r' r'' (P : MvPolynomial (Option (Fin n)) ℂ) (P' : ι → MvPolynomial (Option (Fin n)) ℂ),
      aux_sym_8690 𝓕 O r' r → aux_sym_8690 𝓕 O r'' r → (∀ i, (P' i).support ⊆ P.support) → (∀ m, Tendsto (fun i => (P' i).coeff m) 𝓕 (𝓝 (P.coeff m))) →
      (∀ᶠ i in 𝓕, ∀ p ∈ O, MvPolynomial.eval (fun b => b.elim (r' i p) (Φ' i p)) (P' i) = 0 ∧
        MvPolynomial.eval (fun b => b.elim (r'' i p) (h_step_3463 i p)) (P' i) = 0) →
      (∃ᶠ p in 𝓝 a, MvPolynomial.eval (fun b => b.elim (r p) (Φ p)) (MvPolynomial.pderiv none P) ≠ 0) → ∀ᶠ i in 𝓕, r' i (x i) = r'' i a
def polyComplexTendstoDef : Prop := ∀ f : Polynomial ℚ, f ≠ 0 → ∃ (d : ℕ) (P : ℕ → Polynomial ℚ), 0 < d ∧ ∀ a ∈ f.rootSet ℂ,
  Tendsto (fun n : ℕ => (n : ℂ) * (Polynomial.aeval a (P n) - 1)) atTop (𝓝 (d * a)) ∧ ∀ᶠ n in atTop, ∀ b ∈ f.rootSet ℂ,
    a + b ∈ f.rootSet ℂ → Polynomial.aeval (a + b) (P n) = Polynomial.aeval a (P n) * Polynomial.aeval b (P n)
def nhdsNormExpDef : Prop := ∀ D : AuxStruct54, (∀ y, D.aux_sym_3590 y → (∀ i, IsAlgebraic ℚ (y i)) ∧ (∀ x ∈ D.aux_decl_364 y, ∀ O ∈ 𝓝 (1 : aux_sym_5046 D.n ℝ), ∃ α, aux_sym_10005 D α y x ∧ aux_sym_4062 α ∈ O) ∧
    ∀ t : ℝ, NormedSpace.exp (ad D.L ℝ (t • y)) ∈ closure (aux_sym_4062 '' {α | ∃ x ∈ D.aux_decl_364 y, AuxNs119 D α y x})) ∧
  (∀ g, aux_sym_9710 D g → aux_sym_9710 D g⁻¹ ∧ aux_sym_10665.aux_sym_4497 D (aux_sym_4062 g) ∧ (∀ g', aux_sym_9710 D g' → aux_sym_9710 D (g * g')) ∧
    ∀ α y x, aux_sym_10005 D α y x → aux_sym_10005 D (g * α * g⁻¹) (aux_sym_4062 g *ᵥ y) (g *ᵥ x)) ∧ (∀ γ ∈ D.aux_sym_5807 3, aux_sym_9710 D (aux_sym_5088 γ)) ∧
  (∀ c ∈ D.X, ∀ Z ∈ D.pp c, NormedSpace.exp (ad D.L ℝ Z) ∈ closure (aux_sym_4062 '' {g | aux_sym_9710 D g})) ∧ ∀ U, D.AuxNs458 U D.y₀ → D.aux_sym_179 U D.y₀ = D.X →
    ∀ c ∈ D.X, D.aux_decl_364 c ≤ U ∧ ∀ S ∈ 𝓝[D.X] c, ∀ V, D.Sub V → (∀ y ∈ S, D.aux_sym_3590 y → D.aux_decl_364 y ≤ V) → U ≤ V
def auxDef_9921 : Prop := ∀ (F K ι Λ : Type) [Field F] [CommRing K] [Algebra F K] (n : ℕ) (a : ι → aux_sym_5046 n F) (a' : ι → aux_sym_5046 n K)
  (l : Λ → aux_sym_5046 n F) (l' : Λ → aux_sym_5046 n K), let B := Submodule.span F (Set.range a)
  let aux_sym_10372 := Submodule.span K (Set.range fun i => (a i).map (algebraMap F K))
  (∀ i j, a i * a j ∈ B) → (∀ b ∈ B, (∀ m, (l m * b).trace = 0) → b = 0) → (∀ i, a' i ∈ aux_sym_10372) →
  (∀ m i j, (l' m * a' i).trace = algebraMap F K (l m * a i).trace ∧
    (l' m * (a' i * a' j)).trace = algebraMap F K (l m * (a i * a j)).trace) → ∃ ψ : aux_sym_5046 n K ≃ₗ[K] aux_sym_5046 n K,
    (∀ i, ψ ((a i).map (algebraMap F K)) = a' i) ∧ ∀ b ∈ aux_sym_10372, ∀ b' ∈ aux_sym_10372, ψ (b * b') = ψ b * ψ b'
def algHomDef_153 : Prop := ∀ (D : AuxStruct54) U (F K : Type) [Field F] [CommRing K] [Algebra ℚ F] [Algebra F K] [Algebra ℚ K] (π : aux_sym_5046 D.n F),
  D.AuxNs458 U D.y₀ → D.aux_sym_179 U D.y₀ = D.X → π * π = π → (∀ x, π * ad D.L F x = ad D.L F (π *ᵥ x) ∧ ad D.L F x * π = ad D.L F (π *ᵥ x) ∧
    π *ᵥ x ∈ Submodule.span F ((algebraMap ℚ F ∘ ·) '' (U : Set (aux_sym_3583 D.n ℚ)))) →
  ∀ c ∈ D.X, ∀ S ∈ 𝓝[D.X] c, ∀ O ∈ 𝓝 (1 : aux_sym_5046 D.n ℝ), let p := π.map (algebraMap F K)
  let 𝒜 := {α | (∃ y ∈ S, ∃ x, aux_sym_10005 D α y x) ∧ aux_sym_4062 α ∈ O}
  let B := Algebra.adjoin F (Set.range fun x => ad D.L F (π *ᵥ x))
  (∀ z, N.AuxNs120 D z → (∀ α ∈ 𝒜, z * (p * α.map (algebraMap ℚ K)) = p * α.map (algebraMap ℚ K) * z) → z * p = p * z → z * p = p) ∧
  ∀ (ℰ : Set (aux_sym_5046 D.n F)) (δ : aux_sym_5046 D.n ℚ) (δ' : aux_sym_5046 D.n K) (ρ : aux_sym_5046 D.n ℚ → aux_sym_5046 D.n K), IsUnit δ →
    δ ∈ Algebra.adjoin ℚ (ad D.L ℚ '' U) → (∀ b ∈ B, (∀ ε ∈ ℰ, ∀ b' ∈ B, (ε * π * b' * b).trace = 0) → π * b = 0) →
    (∀ α ∈ 𝒜, ∀ y ∈ S, ∀ x, aux_sym_10005 D α y x → ∃ x', ∀ P : Polynomial ℚ, (α = Polynomial.aeval (ad D.L ℚ x) P →
      ρ α = p * Polynomial.aeval (ad D.L K x') P) ∧ (ad D.L ℚ x = Polynomial.aeval α P → p * ad D.L K x' = p * Polynomial.aeval (ρ α) P)) →
    (∀ ε ∈ ℰ, ∀ w : List (aux_sym_5046 D.n ℚ), (∀ α ∈ w, α ∈ 𝒜) → w.length ≤ 3 * D.n ^ 2 → (ε.map (algebraMap F K) * δ' * p * (w.map ρ).prod).trace =
      algebraMap F K (ε * π * (δ * w.prod).map (algebraMap ℚ F)).trace) →
    ∃ u, N.AuxNs120 D u ∧ u * p = p * u ∧ u * (1 - p) = 1 - p ∧ ∀ α ∈ 𝒜, ρ α * u = u * p * α.map (algebraMap ℚ K)
def complexTendstoEventuallyDef : Prop := ∀ (D : AuxStruct54) e (ι : Type) (𝓕 : Filter ι) (h : aux_sym_3583 D.n ℝ → ι → aux_sym_5046 D.n ℂ) c, submoduleDef_111 D e → D.aux_sym_3590 c → ∀ U ∈ 𝓝[D.X] c, U ⊆ D.X →
  (∀ q ∈ U, Tendsto (h q) 𝓕 (𝓝 1) ∧ ∀ᶠ i in 𝓕, N.AuxNs120 D (h q i) ∧ h q i * e.map ofReal = e.map ofReal * h q i) →
  (∀ g, aux_sym_9710 D g → ∀ q ∈ U, aux_sym_4062 g *ᵥ q ∈ U → aux_sym_4062 g *ᵥ c ∈ U → ∀ᶠ i in 𝓕,
    h (aux_sym_4062 g *ᵥ q) i * aux_decl_38 D g * (h q i)⁻¹ * e.map ofReal = h (aux_sym_4062 g *ᵥ c) i * aux_decl_38 D g * (h c i)⁻¹ * e.map ofReal) →
  ∃ u : ι → aux_sym_5046 D.n ℂ, Tendsto u 𝓕 (𝓝 1) ∧ (∀ᶠ i in 𝓕, N.AuxNs120 D (u i) ∧ u i * e.map ofReal = e.map ofReal * u i) ∧ ∀ g, aux_sym_9710 D g →
    U ∈ 𝓝[D.X] (aux_sym_4062 g *ᵥ c) → ∀ᶠ i in 𝓕, h (aux_sym_4062 g *ᵥ c) i * aux_decl_38 D g * (h c i)⁻¹ * u i * e.map ofReal = u i * aux_decl_38 D g * e.map ofReal
section
variable {D : AuxStruct54} (K : AuxStruct76 D) (k : ℕ) {r : ℕ} (θ : aux_sym_3583 D.n ℝ → Fin r → ℂ)
structure aux_sym_4952 (p : aux_sym_3583 D.n ℝ) (U : Set (aux_sym_3583 D.n ℝ)) (S : (ℂ ≃+* ℂ) → ℕ → aux_sym_6710 D → aux_sym_6710 D) (d : aux_sym_3583 D.n ℝ → (ℂ ≃+* ℂ) → aux_sym_8668 D) : Prop where
  aux_sym_1319 : ∀ q ∈ U, (∀ᶠ σ in aux_sym_10648, (d q σ).σ = σ ∧ (d q σ).y = q ∧ K.lam (d q σ) ^ k = K.lam (d p σ) ^ k) ∧
    Tendsto (fun σ => (d q σ).y') aux_sym_10648 (𝓝 q) ∧ Tendsto (fun σ => (d q σ).h) aux_sym_10648 (𝓝 1) ∧
    (∀ w f, k ∣ w → aux_sym_9784 D w f → ∀ᶠ σ in aux_sym_10648, K.J (d q σ) w f (S σ w f)) ∧
    ∃ O ∈ 𝓝[D.X] q, ∀ᶠ σ in aux_sym_10648, ∀ x ∈ O, ∀ x' ∈ O, aux_sym_5591 (fun i => S σ k (θ · i) x) (fun i => S σ k (θ · i) x') → x = x'
  all : ∀ (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → aux_sym_6710 D), (∀ i, aux_sym_9784 D (k * j i) (f i)) → ∀ᶠ σ in aux_sym_10648, ∀ x ∈ U,
    ∃ c, aux_sym_6738 K k θ (fun y i => S σ k (θ · i) y) σ x c ∧ ∀ i, K.J c (k * j i) (f i) (S σ (k * j i) (f i))
def Eqv (d : aux_sym_8668 D) (θ' : aux_sym_3583 D.n ℝ → Fin r → ℂ) {ι : Type} (j : ι → ℕ) (f f' : ι → aux_sym_6710 D) (g : aux_sym_5046 D.n ℚ) : Prop :=
  K.aux_sym_733 d k (complexDef_94 D g k θ) (complexDef_94 D g k θ') ∧ ∀ i, K.J d (k * j i) (aux_sym_120 D (aux_sym_4062 g) (k * j i) (f i)) (aux_sym_120 D (aux_sym_4062 g) (k * j i) (f' i))
end
def auxDef_6380 : Prop := auxDef_13107 fun {D} K k {_} θ => ∀ p, D.aux_sym_3590 p → ∃ ρ S d, (D.n : ℝ) < ρ ∧ aux_sym_4952 K k θ p (aux_sym_3452 D p ρ) S d
def matrixCompactNormDef : Prop := ∀ D : AuxStruct54, ∀ c ∈ D.X, ∀ ρ, AuxNs231 D (aux_sym_3452 D c ρ) ∧ ((D.n : ℝ) < ρ → c ∈ aux_sym_3452 D c ρ ∧ ContractibleSpace (aux_sym_3452 D c ρ)) ∧ (∀ g, aux_sym_10665.aux_sym_4497 D g → g.mulVec '' aux_sym_3452 D c ρ = aux_sym_3452 D (g *ᵥ c) ρ) ∧
  (∀ ρ' > ρ, ∃ T, IsCompact T ∧ aux_sym_3452 D c ρ ⊆ T ∧ T ⊆ aux_sym_3452 D c ρ') ∧ (∀ y ∈ D.X, y ∈ aux_sym_3452 D c ρ ↔ c ∈ aux_sym_3452 D y ρ) ∧
  ∃ C : ℝ, ∀ y ∈ D.X, y ∈ aux_sym_3452 D c (C * (1 + ‖y‖) ^ 2) ∧ ∀ t, y ∈ aux_sym_3452 D c t → ‖y‖ ≤ C * t
def eventuallyNhdsDef_8 : Prop := auxDef_13107 fun {D} K k {_} θ => ∀ p, D.aux_sym_3590 p → ∃ U ∈ 𝓝[D.X] p, ∀ (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → aux_sym_6710 D)
  (𝒢 : Set (aux_sym_5046 D.n ℚ)), (∀ i, aux_sym_9784 D (k * j i) (f i)) → 𝒢.Finite → (∀ g ∈ 𝒢, aux_sym_9710 D g ∧ aux_sym_4062 g *ᵥ p ∈ U) → ∀ Q ⊆ U, Q.Finite →
  (∀ q ∈ Q, D.aux_sym_3590 q) → ∀ᶠ σ in aux_sym_10648, ∃ θ' f', ∀ x ∈ U, ∃ d, aux_sym_6738 K k θ θ' σ x d ∧ (x ∈ Q → d.y = x) ∧
    (∀ i, K.J d (k * j i) (f i) (f' i)) ∧ (x = p → ∀ g ∈ 𝒢, Eqv K k θ d θ' j f f' g)
def matrixIUnionDef : Prop := auxDef_13107 fun {D} K k {_} θ => ∀ (c : aux_sym_8668 D) θ' (r₀ l : ℝ) (𝒜 : Set (aux_sym_5046 D.n ℚ)), D.n < r₀ → 1 < l → 𝒜.Finite → 1 ∈ 𝒜 →
  K.aux_sym_733 c k θ θ' → (∀ a ∈ 𝒜, aux_sym_9710 D a ∧ aux_sym_4062 a *ᵥ c.y' ∈ aux_sym_3452 D c.y' r₀ ∧ K.aux_sym_733 c k (complexDef_94 D a k θ) (complexDef_94 D a k θ')) →
  (∀ r ≥ r₀, aux_sym_3452 D c.y' (l * r) ⊆ ⋃ a ∈ 𝒜, (aux_sym_4062 a).mulVec '' aux_sym_3452 D c.y' r) → (∀ x ∈ aux_sym_3452 D c.y' r₀, ∃ d, aux_sym_6738 K k θ θ' c.σ x d) →
  ∃ h_step_28066, Set.EqOn h_step_28066 θ' (aux_sym_3452 D c.y' r₀) ∧ (∀ i, (h_step_28066 · i) ∈ D.aux_sym_4913) ∧ ∀ x ∈ D.X, ∃ d, aux_sym_6738 K k θ h_step_28066 c.σ x d
def eventuallyDef_22 : Prop := auxDef_13107 fun {D} K k {_} θ => ∀ (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → aux_sym_6710 D) (𝒢 : Set (aux_sym_5046 D.n ℚ))
  (Q : Set (aux_sym_3583 D.n ℝ)), (∀ i, aux_sym_9784 D (k * j i) (f i)) → 𝒢.Finite → (∀ g ∈ 𝒢, aux_sym_9710 D g) → Q.Finite → (∀ q ∈ Q, D.aux_sym_3590 q) →
  ∀ᶠ σ in aux_sym_10648, ∃ θ' f', (∀ i, (θ' · i) ∈ D.aux_sym_4913) ∧ (∀ i, f' i ∈ D.aux_sym_4913) ∧ ∀ x ∈ D.X, (∃ d, aux_sym_6738 K k θ θ' σ x d ∧ (x ∈ Q → d.y = x) ∧
    ∀ i, K.J d (k * j i) (f i) (f' i)) ∧ ∃ d, aux_sym_6738 K k θ θ' σ x d ∧ (∀ i, K.J d (k * j i) (f i) (f' i)) ∧ ∀ g ∈ 𝒢, Eqv K k θ d θ' j f f' g

def mvpolyMatrixRingHomDef_13 {D : AuxStruct54} {r : ℕ} (η : aux_sym_3583 D.n ℝ → Fin r → ℂ) : Prop := ∃ Q : Set (aux_sym_3583 D.n ℝ), Q.Finite ∧ (∀ q ∈ Q, D.aux_sym_3590 q) ∧
  ∀ (σ : ℂ ≃+* ℂ) (A : Matrix (Fin r) (Fin r) ℂ), (∀ x ∈ D.X, ∃ y ∈ D.X, aux_sym_5591 (A *ᵥ η x) (σ ∘ η y) ∧ (x ∈ Q → y = x)) →
    (∀ j (P : MvPolynomial (Fin r) ℂ), P.IsHomogeneous j → ((∀ x ∈ D.X, MvPolynomial.eval (η x) P = 0) ↔
      ∀ x ∈ D.X, MvPolynomial.eval (A *ᵥ η x) (P.map (σ : ℂ →+* ℂ)) = 0)) → ∃ t : ℂ, t ≠ 0 ∧ A = t • 1
structure aux_sym_9860 (D : AuxStruct54) where
  w : ℕ → ℕ
  r : ℕ → ℕ
  η : ∀ M, aux_sym_3583 D.n ℝ → Fin (r M) → ℂ
  bs : ∀ M, 0 < M → 3 ∣ M → w 3 ∣ w M ∧ AuxStruct50 M (w M) (η M) ∧ mvpolyMatrixRingHomDef_13 (η M)
def AuxNs6120 : Prop := ∀ D : AuxStruct54, Nonempty (aux_sym_9860 D)
def AuxStruct77 {D : AuxStruct54} (K : AuxStruct76 D) (Y : aux_sym_9860 D) (N : ℕ) (c : aux_sym_8668 D) : Prop := K.aux_sym_733 c (Y.w 3) (Y.η 3) (Y.η 3) ∧ ∀ M, 3 ∣ M → M ∣ N → ∃ t : ℂ, t ≠ 0 ∧
  ∀ γ ∈ D.aux_sym_5807 3, ∀ i, K.J c (Y.w M) (aux_sym_10665.aux_sym_120 D γ (Y.w M) (Y.η M · i)) (t • aux_sym_10665.aux_sym_120 D γ (Y.w M) (Y.η M · i))
def auxDef_8347 : Prop := ∀ (D : AuxStruct54) (K : AuxStruct76 D) Y N, 0 < N → ∀ᶠ σ in aux_sym_10648, ∀ x ∈ D.X, ∃ c : aux_sym_8668 D, c.σ = σ ∧ c.y' = x ∧ AuxStruct77 K Y N c
def auxDef_14198 : Prop := ∀ (H : Subgroup (RingAut ℂ)) (b : Finset ℂ), (∀ σ : ℂ ≃+* ℂ, (∀ z ∈ b, σ z = z) → σ ∈ H) → (∀ᶠ σ in aux_sym_10648, σ ∈ H) →
  ∃ ζ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → σ ∈ H
def aux_sym_953 {D : AuxStruct54} (σ : ℂ ≃+* ℂ) (P : aux_sym_8668 D → Prop) : Prop :=
  ∀ y ∈ D.X, (∃ c : aux_sym_8668 D, c.σ = σ ∧ c.y = y ∧ P c) ∧ ∃ c : aux_sym_8668 D, c.σ = σ ∧ c.y' = y ∧ P c
def ringHomComplexDef_53 : Prop := ∀ (D : AuxStruct54) (K : AuxStruct76 D) Y N, 0 < N → ∃ ζ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → aux_sym_953 σ (AuxStruct77 K Y N)

def auxDef_9343 : Prop := auxDef_13107 fun {D} K k {_} θ => ∀ e (c : aux_sym_8668 D), submoduleDef_111 D e → (∀ i j, c.σ (e i j) = e i j) → K.aux_sym_733 c k θ θ →
  aux_sym_953 c.σ (K.aux_sym_733 · k θ θ) → (∀ j f, aux_sym_9784 D (k * j) f → (∃ f', aux_sym_9784 D (k * j) f' ∧ K.J c (k * j) f f') ∧ ∃ f', aux_sym_9784 D (k * j) f' ∧ K.J c (k * j) f' f) ∧
  ∀ g (d : aux_sym_8668 D), aux_sym_9710 D g → d.σ = c.σ → d.y = aux_sym_4062 g *ᵥ c.y → K.aux_sym_733 d k θ θ → ∃ a, aux_sym_9710 D a ∧ aux_sym_4062 a *ᵥ c.y' = d.y' ∧
    aux_decl_38 D a * c.h * e.map ofReal = d.h * aux_decl_38 D g * e.map ofReal ∧
    ∀ j f f', K.J d (k * j) f f' → K.J c (k * j) (aux_sym_120 D (aux_sym_4062 g) (k * j) f) (aux_sym_120 D (aux_sym_4062 a) (k * j) f')
def auxDef_11297 : Prop := auxDef_13107 fun {D} K k {_} θ => ∀ e (c : aux_sym_8668 D), submoduleDef_111 D e → (∀ i j, c.σ (e i j) = e i j) → K.aux_sym_733 c k θ θ →
  aux_sym_953 c.σ (K.aux_sym_733 · k θ θ) → ∃ ν, aux_sym_6157 D e ν ∧ ∀ N j f f' g, 0 < N → 3 ∣ N → aux_sym_9710 D g → aux_sym_9784 D (k * j) f → D.AuxStruct153 N (k * j) f' →
    K.J c (k * j) f f' → K.J c (k * j) (aux_sym_120 D (aux_sym_4062 g) (k * j) f) (aux_sym_120 D (aux_sym_4062 (ν N g)) (k * j) f')
def auxDef_12067 : Prop := ∀ D : AuxStruct54, Nonempty D.AuxNs171

end aux_sym_6671.aux_sym_2962
