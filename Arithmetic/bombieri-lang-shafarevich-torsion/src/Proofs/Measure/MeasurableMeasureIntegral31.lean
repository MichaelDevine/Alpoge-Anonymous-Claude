import Proofs.Measure.MeasurableMeasureIntegral26

set_option autoImplicit false
noncomputable section
def aux_sym_10601.aux_decl_83 {I : Type} (i : I) (α : ℕ → I) : ℕ → I := fun n => Nat.casesOn n i α
namespace aux_sym_10601.G
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Y : Type} [MeasurableSpace Y]
def measurableMeasureSubmoduleDef : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y Z I : Type) [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Z]
  [StandardBorelSpace Z] [Countable I] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y) (x : Y → Z) (a : Z → I) (S : Z → Z) (p : I → ℝ)
  (A : Z → AuxNs196 ι) (v : Y → Submodule ℝ (ι → ℝ)), MeasurePreserving T P P → Measurable x → Measurable S → (∀ i, MeasurableSet {z | a z = i}) →
    Function.Injective (fun z => (a z, S z)) → (∀ᵐ y ∂P, x (T y) = S (x y)) →
    (∀ i D, MeasurableSet D → P.real {y | a (x y) = i ∧ x (T y) ∈ D} = p i * P.real (x ⁻¹' D)) → Summable (fun i => p i * Real.log (p i)) →
    Measurable A → AuxNs296 P T 0 (A ∘ x) → auxDef_14007 P (A ∘ x) → measurableSubmoduleNormDef v → (∀ᵐ y ∂P, (v y).map (A (x y)).mulVecLin = v (T y)) →
    ∀ i (c : ℕ → ι → ℝ) (D : Set (Z × (ℕ → ℝ))), MeasurableSet D →
      P.real {y | a (x y) = i ∧ (x (T y), fun k => infDist (c k) (v (T y) : Set (ι → ℝ))) ∈ D} =
        p i * P.real {y | (x y, fun k => infDist (c k) (v y : Set (ι → ℝ))) ∈ D}

structure AuxNs3273 (w : ι → ℝ) where
  Ξ : Type
  I : Type
  [h_step_5585 : MeasurableSpace Ξ] [h_step_34182 : StandardBorelSpace Ξ] [aux_sym_6346 : MeasurableSpace I] [aux_sym_2016 : Countable I] [aux_sym_2286 : DiscreteMeasurableSpace I]
  τ : Measure Ξ
  p : Measure I
  [h_step_14369 : IsProbabilityMeasure τ] [pp : IsProbabilityMeasure p]
  S : Ξ × I ≃ᵐ Ξ
  inv : MeasurePreserving S (τ.prod p) τ
  A : Ξ × I → AuxNs196 ι
  u : Ξ × I → AuxNs196 ι
  s : Ξ × (ℕ → I) → AuxNs196 ι
  aux_sym_8596 : Measurable A ∧ Measurable u ∧ Measurable s
  lo : (∀ z, aux_sym_235 w (A z) ∧ aux_sym_9554 w (u z - 1)) ∧ ∀ y, aux_sym_9554 w (s y - 1)
attribute [instance] AuxNs3273.h_step_5585 AuxNs3273.h_step_34182 AuxNs3273.aux_sym_6346 AuxNs3273.aux_sym_2016 AuxNs3273.aux_sym_2286 AuxNs3273.h_step_14369 AuxNs3273.pp
variable {w : ι → ℝ} (L : AuxNs3273 w)
abbrev AuxNs3273.aux_sym_3628 := L.Ξ × (ℕ → L.I)
def AuxNs3273.μ : Measure (ℕ → L.I) := Measure.infinitePi fun _ => L.p
def AuxNs3273.P : Measure L.aux_sym_3628 := L.τ.prod L.μ
def AuxNs3273.T (y : L.aux_sym_3628) : L.aux_sym_3628 := (L.S (y.1, y.2 0), fun n => y.2 (n + 1))
def AuxNs3273.a (y : L.aux_sym_3628) : AuxNs196 ι := L.A (y.1, y.2 0)
def AuxNs3273.Φ (z : L.Ξ × L.I) (g : AuxNs196 ι) : AuxNs196 ι := L.u z * L.A z * g * (L.A z)⁻¹
def AuxNs3273.aux_sym_7050 : Prop := AuxNs296 L.P L.T w L.a ∧ (∀ᵐ y ∂L.P, L.s (L.T y) = L.Φ (y.1, y.2 0) (L.s y)) ∧
  ∃ G, (∀ᵐ y ∂L.P, y ∈ G) ∧ InjOn (fun y : L.aux_sym_3628 => (y.1, L.s y)) G
def AuxNs3273.aux_sym_6093 (v : L.aux_sym_3628 → Submodule ℝ (AuxNs196 ι)) : Prop := measurableSubmoduleNormDef v ∧ ∀ᵐ y ∂L.P, aux_sym_9507 w (v y) ∧ v (L.T y) = aux_sym_4629 (L.a y) (v y)

def auxDef_12415 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : AuxNs3273 w) (π : L.aux_sym_3628 → ℝ) (c : Kernel (L.Ξ × ℝ) (ℕ → L.I))
  [IsMarkovKernel c] (G : Set L.aux_sym_3628), L.aux_sym_7050 → Measurable π → (L.P.map fun y => (y.1, π y)).compProd c = L.P.map (fun y => ((y.1, π y), y.2)) →
    (∀ᵐ y ∂L.P, y ∈ G) → (∀ y ∈ G, ∀ y' ∈ G, y.1 = y'.1 → y.2 0 = y'.2 0 → (π y = π y' ↔ π (L.T y) = π (L.T y'))) →
    ∃ v : L.Ξ × ℝ → Submodule ℝ (AuxNs196 ι), measurableSubmoduleNormDef v ∧ L.aux_sym_6093 (fun y => v (y.1, π y)) ∧
      ∀ᵐ y ∂L.P, AuxNs534 (v (y.1, π y)) ((c (y.1, π y)).map fun x => (L.s y)⁻¹ * L.s (y.1, x))

structure AuxNs3481 where
  l : L.Ξ → Submodule ℝ (AuxNs196 ι)
  n : L.Ξ → Submodule ℝ (AuxNs196 ι)
  m : L.Ξ → Submodule ℝ (AuxNs196 ι)
  σ : Kernel L.Ξ (AuxNs196 ι)
  lam : Kernel L.Ξ (AuxNs196 ι)
  κ : Kernel (L.Ξ × AuxNs196 ι) (AuxNs196 ι)
  e : L.Ξ × L.I → NNReal
  sf : IsSFiniteKernel σ ∧ IsSFiniteKernel lam ∧ IsSFiniteKernel κ ∧ Measurable e
  aux_sym_5829 : L.aux_sym_6093 (l ·.1) ∧ L.aux_sym_6093 (n ·.1) ∧ L.aux_sym_6093 (m ·.1) ∧ ∀ ξ, l ξ ≤ n ξ ∧ n ξ ≤ m ξ
  eqv : ∀ᵐ z ∂L.τ.prod L.p, L.p {z.2} • σ (L.S z) = (σ z.1).map (L.Φ z) ∧ 0 < e z ∧
    ∀ g, κ (L.S z, L.Φ z g) = e z • (κ (z.1, g)).map (L.Φ z)
  pt : ∀ᵐ y ∂L.P, L.μ.map (fun x => L.s (y.1, x)) ≤ σ y.1 ∧ (∃ O ∈ 𝓝 (L.s y), σ y.1 O = L.μ.map (fun x => L.s (y.1, x)) O) ∧
    AuxNs534 (m y.1) ((σ y.1).map ((L.s y)⁻¹ * ·)) ∧ AuxNs534 (l y.1) ((κ (y.1, L.s y)).map ((L.s y)⁻¹ * ·))
  aux_sym_2866 : ∀ᵐ ξ ∂L.τ, IsLocallyFiniteMeasure (lam ξ) ∧ (∀ X ∈ l ξ, (lam ξ).map (· * ex X) = lam ξ ∧ ∀ g, κ (ξ, g * ex X) = κ (ξ, g)) ∧
    (∀ g, ∀ᵐ g' ∂κ (ξ, g), aux_sym_9554 w (g - 1) ∧ ∃ X ∈ l ξ, g' = g * ex X) ∧ (∀ᵐ g ∂lam ξ, κ (ξ, g) ≠ 0) ∧ (∀ R, ∃ C : NNReal, ∀ g, κ (ξ, g) (ball 0 R) ≤ C) ∧
    ∀ F φ, Measurable F → Measurable φ → ∫⁻ g, F g * aux_sym_7835 (l ξ) φ g ∂σ ξ = ∫⁻ g, φ g * ∫⁻ g', F g' ∂κ (ξ, g) ∂lam ξ
variable {L}
def AuxNs3481.auxDef_62 (H : AuxNs3481 L) : Prop := ∀ᵐ ξ ∂L.τ, ∀ X ∈ H.n ξ, (∀ t : ℝ, (H.lam ξ).map (· * ex (t • X)) = H.lam ξ) → X ∈ H.l ξ
def AuxNs3481.Over (K H : AuxNs3481 L) : Prop := K.n = H.n ∧ K.m = H.m ∧ K.σ = H.σ ∧ K.lam = H.lam ∧
  ∀ᵐ ξ ∂L.τ, H.l ξ ≤ K.l ξ ∧ ∀ g, K.κ (ξ, g) = (aux_decl_603 (aux_sym_1860 (K.l ξ) (H.l ξ))).bind fun v => H.κ (ξ, g * ex v)
def auxDef_6280 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : AuxNs3273 w) (H : AuxNs3481 L), L.aux_sym_7050 → ∃ K : AuxNs3481 L, K.Over H ∧ K.auxDef_62
def auxDef_9360 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : AuxNs3273 w) (K : AuxNs3481 L), L.aux_sym_7050 → ∀ η > (0 : ENNReal),
  ∃ G, MeasurableSet G ∧ L.P Gᶜ ≤ η ∧ ∀ (ψ : AuxNs196 ι → ℝ) (R : ℝ), Continuous ψ → HasCompactSupport ψ → ∀ ε > (0 : ENNReal), ∃ c₀, ∀ c ≥ c₀,
    ∀ y ∈ G, L.T^[c] y ∈ G → ∫⁻ g in ball 0 R, ‖∫ h, ψ ((L.s y)⁻¹ * h) ∂K.κ (y.1, L.s y * (aux_sym_7843 L.T L.a c y)⁻¹ * g * aux_sym_7843 L.T L.a c y) -
      ∫ h, ψ ((L.s y)⁻¹ * h) ∂K.κ (y.1, L.s y)‖ₑ ∂(K.lam (L.T^[c] y).1).map ((L.s (L.T^[c] y))⁻¹ * ·) ≤ ε

structure Pair (K : AuxNs3481 L) where
  Q : Measure (L.aux_sym_3628 × L.aux_sym_3628)
  b : L.aux_sym_3628 → AuxNs196 ι
  D : L.aux_sym_3628 → NNReal
  Γ : L.aux_sym_3628 × L.aux_sym_3628 → AuxNs196 ι → AuxNs196 ι
  inv : Measure.QuasiMeasurePreserving (Prod.map L.T L.T) Q Q ∧ Q.map Prod.fst = L.P ∧ Q.map Prod.swap = Q
  aux_sym_8596 : Measurable b ∧ Measurable D ∧ ∀ y, aux_sym_235 w (b y) ∧ 0 < D y
  aux_sym_9286 : ∀ F : L.aux_sym_3628 → ℝ, Measurable F → TendstoInMeasure Q (fun n z => F (L.T^[n] z.1) - F (L.T^[n] z.2)) atTop 0
  aux_sym_1626 : ∀ᵐ z ∂Q, z.1.2 = z.2.2 ∧ (b (L.T z.1))⁻¹ * L.a z.1 * b z.1 = (b (L.T z.2))⁻¹ * L.a z.2 * b z.2 ∧
    (∀ v ∈ [K.l, K.n, K.m], aux_sym_4629 (b z.1)⁻¹ (v z.1.1) = aux_sym_4629 (b z.2)⁻¹ (v z.2.1)) ∧
    K.e (z.1.1, z.1.2 0) * D (L.T z.1) / D z.1 = K.e (z.2.1, z.2.2 0) * D (L.T z.2) / D z.2
  aux_sym_9676 : ∀ᵐ z ∂Q, let M := aux_sym_175 (aux_sym_4629 (b z.1)⁻¹ (K.m z.1.1))
    AnalyticAt ℝ (Γ z) 1 ∧ (∀ g ∈ M, Tendsto (fun t => auxDef_4147 w t * Γ z (auxDef_4147 w (-t) * g * auxDef_4147 w t) * auxDef_4147 w (-t)) atTop (𝓝 g)) ∧
    (∀ᶠ g in 𝓝[M] 1, g⁻¹ * Γ z g ∈ aux_sym_175 (aux_sym_4629 (b z.1)⁻¹ (K.n z.1.1)) ∧ Γ z.swap (Γ z g) = g) ∧
    ∃ O ∈ 𝓝 (1 : AuxNs196 ι), ∀ᵐ x ∂L.μ, (b z.2)⁻¹ * (L.s z.2)⁻¹ * L.s (z.2.1, x) * b z.2 ∈ O →
      Γ z ((b z.2)⁻¹ * (L.s z.2)⁻¹ * L.s (z.2.1, x) * b z.2) = (b z.1)⁻¹ * (L.s z.1)⁻¹ * L.s (z.1.1, x) * b z.1
def Pair.aux_sym_311 {K : AuxNs3481 L} (Z : Pair K) : Prop :=
  ∀ᵐ z ∂Z.Q, ∀ᶠ g in 𝓝[aux_sym_175 (aux_sym_4629 (Z.b z.1)⁻¹ (K.l z.1.1))] 1, Z.Γ z g ∈ aux_sym_175 (aux_sym_4629 (Z.b z.1)⁻¹ (K.l z.1.1))
def auxDef_1132 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : AuxNs3273 w) (K : AuxNs3481 L) (Z : Pair K), L.aux_sym_7050 → K.auxDef_62 → Z.aux_sym_311

def eventuallyFilterExpDef : Prop := ∀ (J : Type) [Fintype J] (ρ j : J → ℝ) (i₀ : J), (∀ i, 0 < ρ i ∧ ρ i < j i) → ∃ c > (0 : ℝ), ∃ k : ℕ, ∀ ε ∈ Ioo 0 c,
  ∀ (N : J → ℕ → ℕ → ℝ) (C : ℕ → ℝ), (∀ n, 1 ≤ C n) → (∀ i a b, 0 ≤ N i a b) → 0 < N i₀ 0 0 →
    (∀ i (a b a' b' : ℕ), N i a' b' ≤ C a * C b * C a' * C b' *
      Real.exp (ρ i * (b' - b) - j i * (a' - a) + ε * (|(a' : ℝ) - a| + |(b' : ℝ) - b|)) * N i a b) →
    ∃ b : ℕ → ℕ, ∀ᶠ a : ℕ in atTop, (1 + c) * a ≤ b a ∧ ρ i₀ * b a ≤ 2 * j i₀ * a ∧ b a ≤ b (a + 1) ∧ b a < b (a + k) ∧
      (∀ i, c * N i a (b a) ≤ C a * C (b a)) ∧ ∃ i, 1 ≤ C a * C (b a) * N i a (b a)
def auxDef_12274 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : AuxNs3273 w) (K : AuxNs3481 L), L.aux_sym_7050 → K.auxDef_62 → ∀ᵐ y ∂L.P,
  ∀ ξ : AuxNs196 ι → AuxNs196 ι, (∀ i j, AuxNs6722 (ξ · i j)) → (∀ g ∈ aux_sym_175 (K.m y.1), ξ g ∈ K.n y.1 ∧
      Tendsto (fun t => auxDef_4147 w (-t) * ξ (auxDef_4147 w t * g * auxDef_4147 w (-t)) * auxDef_4147 w t) atTop (𝓝 0)) →
    (∀ φ : AuxNs196 ι → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∫ g, fderiv ℝ φ g (g * ξ g) ∂(K.lam y.1).map ((L.s y)⁻¹ * ·) = 0) →
    ∀ g ∈ aux_sym_175 (K.m y.1), ξ g ∈ K.l y.1
structure AuxStruct28 (L : AuxNs3273 w) where
  l : L.Ξ → Submodule ℝ (AuxNs196 ι)
  n : L.Ξ → Submodule ℝ (AuxNs196 ι)
  m : L.Ξ → Submodule ℝ (AuxNs196 ι)
  t : Kernel (L.Ξ × AuxNs196 ι) (ℕ → L.I)
  e : L.I → NNReal
  aux_sym_6522 : Set (L.Ξ × AuxNs196 ι)
  O : L.Ξ → Set (AuxNs196 ι)
  r : L.aux_sym_3628 → NNReal
  sf : IsSFiniteKernel t ∧ MeasurableSet aux_sym_6522 ∧ Measurable r ∧ ∀ i, 0 < e i
  aux_sym_5829 : L.aux_sym_6093 (l ·.1) ∧ L.aux_sym_6093 (n ·.1) ∧ L.aux_sym_6093 (m ·.1) ∧ ∀ ξ, l ξ ≤ n ξ ∧ n ξ ≤ m ξ
  eqv : ∀ᵐ z ∂L.τ.prod L.p, O (L.S z) ⊆ L.Φ z '' O z.1 ∧ (∀ᵐ x ∂L.μ, x 0 ≠ z.2 → L.Φ z (L.s (z.1, x)) ∉ O (L.S z)) ∧ ∀ g,
    ((L.S z, L.Φ z g) ∈ aux_sym_6522 ↔ (z.1, g) ∈ aux_sym_6522) ∧ t (L.S z, L.Φ z g) = e z.2 • ((t (z.1, g)).restrict {x | x 0 = z.2}).map (fun x k => x (k + 1)) ∧
      ∀ᵐ x ∂t (z.1, g), (x 0 = z.2 → L.s (L.T (z.1, x)) = L.Φ z (L.s (z.1, x))) ∧ (x 0 ≠ z.2 → L.Φ z (L.s (z.1, x)) ∉ O (L.S z))
  cos : ∀ᵐ ξ ∂L.τ, ∀ g, t (ξ, g) univ < ⊤ ∧ (∀ X ∈ l ξ, t (ξ, g * ex X) = t (ξ, g) ∧ ((ξ, g) ∈ aux_sym_6522 → (ξ, g * ex X) ∈ aux_sym_6522)) ∧
    ∀ᵐ x ∂t (ξ, g), (ξ, g) ∈ aux_sym_6522 ∧ ∃ X ∈ l ξ, L.s (ξ, x) = g * ex X
  sym : ∀ F : L.aux_sym_3628 × (ℕ → L.I) → ENNReal, Measurable F →
    ∫⁻ y, ∫⁻ x, F (y, x) ∂t (y.1, L.s y) ∂L.P = ∫⁻ y, ∫⁻ x, F ((y.1, x), y.2) ∂t (y.1, L.s y) ∂L.P
  pt : ∀ᵐ y ∂L.P, 0 < r y ∧ (y.1, L.s y) ∈ aux_sym_6522 ∧ ball (L.s y) (r y) ⊆ O y.1 ∧
    (∀ g ∈ ball (L.s y) (r y), (y.1, g) ∈ aux_sym_6522 → r y ≤ t (y.1, g) univ ∧ r y * t (y.1, g) {x | L.s (y.1, x) ∈ ball (L.s y) (r y)} ≤ 1) ∧
    AuxNs534 (m y.1) (L.μ.map fun x => (L.s y)⁻¹ * L.s (y.1, x)) ∧ AuxNs534 (l y.1) ((t (y.1, L.s y)).map fun x => (L.s y)⁻¹ * L.s (y.1, x))
def auxDef_7153 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : AuxNs3273 w) (Z : AuxStruct28 L), L.aux_sym_7050 → ∃ H : AuxNs3481 L,
  H.l = Z.l ∧ H.n = Z.n ∧ H.m = Z.m ∧ (∀ z, H.e z = Z.e z.2) ∧ ∀ᵐ y ∂L.P, (∀ᵐ g ∂H.lam y.1, (y.1, g) ∈ Z.aux_sym_6522) ∧ ∀ g,
    (H.κ (y.1, g)).restrict (ball (L.s y) (Z.r y)) = ((Z.t (y.1, g)).map fun x => L.s (y.1, x)).restrict (ball (L.s y) (Z.r y))
def AuxNs3481.AuxNs6770 (K : AuxNs3481 L) (y₁ y₂ : L.aux_sym_3628) : Prop := ∃ (c : Submodule ℝ (AuxNs196 ι)) (X Φ : AuxNs196 ι → AuxNs196 ι → AuxNs196 ι),
  c ⊓ K.l y₂.1 = ⊥ ∧ c ⊔ K.l y₂.1 = K.m y₂.1 ∧ (∀ v ∈ c, ∀ t, auxDef_4147 w t * v * auxDef_4147 w (-t) ∈ c) ∧
  (∀ i j, ∃ p : MvPolynomial (ι × ι ⊕ ι × ι) ℝ, ∀ h v, X h v i j = MvPolynomial.eval (Sum.elim (fun a => h a.1 a.2) fun a => v a.1 a.2) p) ∧
  (∀ v ∈ c, X 1 v = 0) ∧ (∃ h ∈ aux_sym_175 (K.l y₁.1), ∃ v ∈ c, X h v ≠ 0) ∧
  (∀ h ∈ aux_sym_175 (K.l y₁.1), Measurable (Φ h) ∧ ∀ v ∈ c, X h v ∈ c ∧ ex (-v) * ex (v + X h v) ∈ aux_sym_175 (K.n y₂.1) ∧
    Tendsto (fun t => auxDef_4147 w (-t) * X h (auxDef_4147 w t * v * auxDef_4147 w (-t)) * auxDef_4147 w t) atTop (𝓝 0) ∧ ∀ k ∈ aux_sym_175 (K.l y₂.1), Φ h (ex v * k) = ex (v + X h v) * k) ∧
  ∀ᵐ h ∂(K.κ (y₁.1, L.s y₁)).map ((L.s y₁)⁻¹ * ·),
    ((K.lam y₂.1).map ((L.s y₂)⁻¹ * ·)).map (Φ h) = (K.lam y₂.1).map ((L.s y₂)⁻¹ * ·)
def AuxNs5132 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : AuxNs3273 w) (K : AuxNs3481 L) (Z : Pair K) (G : Set L.aux_sym_3628), L.aux_sym_7050 → ¬ Z.aux_sym_311 →
  (∀ᵐ y ∂L.P, y ∈ G) → ∃ y₁ ∈ G, ∃ y₂ ∈ G, K.AuxNs6770 y₁ y₂
def auxDef_1836 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : AuxNs3273 w) (K : AuxNs3481 L), L.aux_sym_7050 → K.auxDef_62 →
  ∃ G : Set L.aux_sym_3628, (∀ᵐ y ∂L.P, y ∈ G) ∧ ∀ y₁ ∈ G, ∀ y₂ ∈ G, ¬ K.AuxNs6770 y₁ y₂
theorem aux_sym_3333 (a : AuxNs5132) (b : auxDef_1836) : auxDef_1132 := fun ι _ _ w L K Z hL hK => by
  by_contra hn
  obtain ⟨G, hG, h⟩ := b ι w L K hL hK
  obtain ⟨y₁, h₁, y₂, h₂, hl⟩ := a ι w L K Z G hL hn hG
  exact h y₁ h₁ y₂ h₂ hl

structure aux_sym_10649 (H : AuxNs3481 L) extends Pair H where
  aux_sym_6289 : Measure ℝ
  ρ : Measure ((ℕ → L.I) × ℝ)
  Θ : ℝ × (ℕ → L.I) × ℝ → L.aux_sym_3628
  pa : L.Ξ → ℝ
  pr : IsProbabilityMeasure aux_sym_6289 ∧ IsProbabilityMeasure ρ ∧ Measurable pa ∧ MeasurePreserving Θ (aux_sym_6289.prod ρ) L.P ∧
    Q = ((aux_sym_6289.prod aux_sym_6289).prod ρ).map fun z => (Θ (z.1.1, z.2), Θ (z.1.2, z.2))
  dep : (∀ᵐ z ∂aux_sym_6289.prod ρ, pa (Θ z).1 = z.1 ∧ (Θ z).2 = z.2.1) ∧ (∀ y, D y = 1) ∧
    ∀ ξ aux_sym_444 x, pa ξ = pa aux_sym_444 → L.s (ξ, x) = L.s (aux_sym_444, x) ∧ b (ξ, x) = b (aux_sym_444, x) ∧ H.m ξ = H.m aux_sym_444
  all : ∀ v, L.aux_sym_6093 v → ∀ᵐ z ∂Q, aux_sym_4629 (b z.1)⁻¹ (v z.1) = aux_sym_4629 (b z.2)⁻¹ (v z.2)
def aux_decl_156 {e : ℕ} (h : Submodule ℝ (AuxNs196 ι)) (X : Fin e × Bool → AuxNs196 ι) : ℝ := Matrix.det (Matrix.of fun i j =>
  inner ℝ ((h.comap aux_decl_419)ᗮ.starProjection (WithLp.toLp 2 fun a => X (i, true) a.1 a.2)) (WithLp.toLp 2 fun a => X (j, false) a.1 a.2))
def aux_decl_368 (l : Submodule ℝ (AuxNs196 ι)) (a : ι × ι) : AuxNs196 ι := aux_sym_3763 l (Matrix.single a.1 a.2 1)
def auxDef_7057 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : AuxNs3273 w) (H K : AuxNs3481 L) (Z : aux_sym_10649 H), L.aux_sym_7050 → K.Over H → K.auxDef_62 →
  (∀ᵐ z ∂Z.Q, ∀ᶠ g in 𝓝[aux_sym_175 (aux_sym_4629 (Z.b z.1)⁻¹ (K.l z.1.1))] 1, Z.Γ z g ∈ aux_sym_175 (aux_sym_4629 (Z.b z.1)⁻¹ (K.l z.1.1))) ∧
  ∃ (c : Kernel L.Ξ L.Ξ) (t : Kernel L.aux_sym_3628 (ℕ → L.I)) (m : L.aux_sym_3628 → ℝ), IsMarkovKernel c ∧ IsMarkovKernel t ∧ Measurable m ∧ (∀ y, 0 < m y) ∧
    (L.τ.compProd c).map Prod.swap = L.τ.compProd c ∧ (∀ᵐ ξ ∂L.τ, ∀ᵐ aux_sym_444 ∂c ξ, Z.pa aux_sym_444 = Z.pa ξ ∧ K.l aux_sym_444 = K.l ξ ∧ c aux_sym_444 = c ξ) ∧
    (L.P.compProd t).map (fun z => (z.1.1, z.2)) = L.P ∧ (∀ᵐ y ∂L.P, AuxNs534 (K.l y.1) ((t y).map fun x => (L.s y)⁻¹ * L.s (y.1, x))) ∧
    ∀ᵐ z ∂Z.Q, ∃ O ∈ 𝓝 (L.s z.2), ∀ᵐ x ∂t z.2, L.s (z.2.1, x) ∈ O →
      let B := Z.b (z.1.1, x) * (Z.b (z.2.1, x))⁻¹ * Z.b z.2 * (Z.b z.1)⁻¹
      aux_sym_4629 B (K.l z.1.1) = K.l z.1.1 ∧ ∀ e, let ν := (c z.1.1).restrict {ξ | Module.finrank ℝ (K.l ξ) = Module.finrank ℝ (H.l ξ) + e}
        ν.map (fun ξ (a : Fin e × Bool → ι × ι) => aux_decl_156 (H.l ξ) (fun i => aux_decl_314 B (aux_decl_368 (K.l z.1.1) (a i))) / m (ξ, z.1.2) ^ 2) =
          ν.map fun ξ (a : Fin e × Bool → ι × ι) => aux_decl_156 (H.l ξ) (fun i => aux_decl_368 (K.l z.1.1) (a i)) / m (ξ, z.1.2) ^ 2

end aux_sym_10601.G
