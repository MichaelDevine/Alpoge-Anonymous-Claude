import Proofs.MatrixLinear.GMatrixLinear900

set_option autoImplicit false
noncomputable section
def PolynomialRingsNs2250.computable_eq_lem_6 {I : Type} (i : I) (α : ℕ → I) : ℕ → I := fun n => Nat.casesOn n i α
namespace PolynomialRingsNs2250.G
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Y : Type} [MeasurableSpace Y]
def MeasurableSubmoduleInjStruct : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y Z I : Type) [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Z]
  [StandardBorelSpace Z] [Countable I] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y) (x : Y → Z) (a : Z → I) (S : Z → Z) (p : I → ℝ)
  (A : Z → AbelianHeightsNs14 ι) (v : Y → Submodule ℝ (ι → ℝ)), MeasurePreserving T P P → Measurable x → Measurable S → (∀ i, MeasurableSet {z | a z = i}) →
    Function.Injective (fun z => (a z, S z)) → (∀ᵐ y ∂P, x (T y) = S (x y)) →
    (∀ i D, MeasurableSet D → P.real {y | a (x y) = i ∧ x (T y) ∈ D} = p i * P.real (x ⁻¹' D)) → Summable (fun i => p i * Real.log (p i)) →
    Measurable A → ArtinGaloisNs60 P T 0 (A ∘ x) → IsIntegrableSubmoduleLogEqPred P (A ∘ x) → IsMeasurableSubmoduleEqPred v → (∀ᵐ y ∂P, (v y).map (A (x y)).mulVecLin = v (T y)) →
    ∀ i (c : ℕ → ι → ℝ) (D : Set (Z × (ℕ → ℝ))), MeasurableSet D →
      P.real {y | a (x y) = i ∧ (x (T y), fun k => infDist (c k) (v (T y) : Set (ι → ℝ))) ∈ D} =
        p i * P.real {y | (x y, fun k => infDist (c k) (v y : Set (ι → ℝ))) ∈ D}

structure MatrixLinearNs1300 (w : ι → ℝ) where
  Ξ : Type
  I : Type
  [measurable_fld : MeasurableSpace Ξ] [val_fld_4146 : StandardBorelSpace Ξ] [ideal_iff_lem_78 : MeasurableSpace I] [artinGaloisDef_324 : Countable I] [mvpolyPolyDerivDef_18 : DiscreteMeasurableSpace I]
  τ : Measure Ξ
  p : Measure I
  [val_fld_1798 : IsProbabilityMeasure τ] [pp : IsProbabilityMeasure p]
  S : Ξ × I ≃ᵐ Ξ
  inv : MeasurePreserving S (τ.prod p) τ
  A : Ξ × I → AbelianHeightsNs14 ι
  u : Ξ × I → AbelianHeightsNs14 ι
  s : Ξ × (ℕ → I) → AbelianHeightsNs14 ι
  measurable_exp_eq_of_cont_lem_2 : Measurable A ∧ Measurable u ∧ Measurable s
  lo : (∀ z, PolynomialRingsNs64 w (A z) ∧ CoreArithmeticNs3500 w (u z - 1)) ∧ ∀ y, CoreArithmeticNs3500 w (s y - 1)
attribute [instance] MatrixLinearNs1300.measurable_fld MatrixLinearNs1300.val_fld_4146 MatrixLinearNs1300.ideal_iff_lem_78 MatrixLinearNs1300.artinGaloisDef_324 MatrixLinearNs1300.mvpolyPolyDerivDef_18 MatrixLinearNs1300.val_fld_1798 MatrixLinearNs1300.pp
variable {w : ι → ℝ} (L : MatrixLinearNs1300 w)
abbrev MatrixLinearNs1300.ArtinGaloisNs1088 := L.Ξ × (ℕ → L.I)
def MatrixLinearNs1300.μ : Measure (ℕ → L.I) := Measure.infinitePi fun _ => L.p
def MatrixLinearNs1300.P : Measure L.ArtinGaloisNs1088 := L.τ.prod L.μ
def MatrixLinearNs1300.T (y : L.ArtinGaloisNs1088) : L.ArtinGaloisNs1088 := (L.S (y.1, y.2 0), fun n => y.2 (n + 1))
def MatrixLinearNs1300.a (y : L.ArtinGaloisNs1088) : AbelianHeightsNs14 ι := L.A (y.1, y.2 0)
def MatrixLinearNs1300.Φ (z : L.Ξ × L.I) (g : AbelianHeightsNs14 ι) : AbelianHeightsNs14 ι := L.u z * L.A z * g * (L.A z)⁻¹
def MatrixLinearNs1300.MatrixLinearNs1792 : Prop := ArtinGaloisNs60 L.P L.T w L.a ∧ (∀ᵐ y ∂L.P, L.s (L.T y) = L.Φ (y.1, y.2 0) (L.s y)) ∧
  ∃ G, (∀ᵐ y ∂L.P, y ∈ G) ∧ InjOn (fun y : L.ArtinGaloisNs1088 => (y.1, L.s y)) G
def MatrixLinearNs1300.MatrixLinearNs1560 (v : L.ArtinGaloisNs1088 → Submodule ℝ (AbelianHeightsNs14 ι)) : Prop := IsMeasurableSubmoduleEqPred v ∧ ∀ᵐ y ∂L.P, WittSubspaceNs1056 w (v y) ∧ v (L.T y) = val_lt_lem_128 (L.a y) (v y)

def MeasurableSubmoduleStruct4 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : MatrixLinearNs1300 w) (π : L.ArtinGaloisNs1088 → ℝ) (c : Kernel (L.Ξ × ℝ) (ℕ → L.I))
  [IsMarkovKernel c] (G : Set L.ArtinGaloisNs1088), L.MatrixLinearNs1792 → Measurable π → (L.P.map fun y => (y.1, π y)).compProd c = L.P.map (fun y => ((y.1, π y), y.2)) →
    (∀ᵐ y ∂L.P, y ∈ G) → (∀ y ∈ G, ∀ y' ∈ G, y.1 = y'.1 → y.2 0 = y'.2 0 → (π y = π y' ↔ π (L.T y) = π (L.T y'))) →
    ∃ v : L.Ξ × ℝ → Submodule ℝ (AbelianHeightsNs14 ι), IsMeasurableSubmoduleEqPred v ∧ L.MatrixLinearNs1560 (fun y => v (y.1, π y)) ∧
      ∀ᵐ y ∂L.P, LinearRecurrenceNs12 (v (y.1, π y)) ((c (y.1, π y)).map fun x => (L.s y)⁻¹ * L.s (y.1, x))

structure MatrixLinearNs1402 where
  l : L.Ξ → Submodule ℝ (AbelianHeightsNs14 ι)
  n : L.Ξ → Submodule ℝ (AbelianHeightsNs14 ι)
  m : L.Ξ → Submodule ℝ (AbelianHeightsNs14 ι)
  σ : Kernel L.Ξ (AbelianHeightsNs14 ι)
  lam : Kernel L.Ξ (AbelianHeightsNs14 ι)
  κ : Kernel (L.Ξ × AbelianHeightsNs14 ι) (AbelianHeightsNs14 ι)
  e : L.Ξ × L.I → NNReal
  sf : IsSFiniteKernel σ ∧ IsSFiniteKernel lam ∧ IsSFiniteKernel κ ∧ Measurable e
  convexMeasureDef_462 : L.MatrixLinearNs1560 (l ·.1) ∧ L.MatrixLinearNs1560 (n ·.1) ∧ L.MatrixLinearNs1560 (m ·.1) ∧ ∀ ξ, l ξ ≤ n ξ ∧ n ξ ≤ m ξ
  eqv : ∀ᵐ z ∂L.τ.prod L.p, L.p {z.2} • σ (L.S z) = (σ z.1).map (L.Φ z) ∧ 0 < e z ∧
    ∀ g, κ (L.S z, L.Φ z g) = e z • (κ (z.1, g)).map (L.Φ z)
  pt : ∀ᵐ y ∂L.P, L.μ.map (fun x => L.s (y.1, x)) ≤ σ y.1 ∧ (∃ O ∈ 𝓝 (L.s y), σ y.1 O = L.μ.map (fun x => L.s (y.1, x)) O) ∧
    LinearRecurrenceNs12 (m y.1) ((σ y.1).map ((L.s y)⁻¹ * ·)) ∧ LinearRecurrenceNs12 (l y.1) ((κ (y.1, L.s y)).map ((L.s y)⁻¹ * ·))
  norm_exists_of_closed_lem : ∀ᵐ ξ ∂L.τ, IsLocallyFiniteMeasure (lam ξ) ∧ (∀ X ∈ l ξ, (lam ξ).map (· * ex X) = lam ξ ∧ ∀ g, κ (ξ, g * ex X) = κ (ξ, g)) ∧
    (∀ g, ∀ᵐ g' ∂κ (ξ, g), CoreArithmeticNs3500 w (g - 1) ∧ ∃ X ∈ l ξ, g' = g * ex X) ∧ (∀ᵐ g ∂lam ξ, κ (ξ, g) ≠ 0) ∧ (∀ R, ∃ C : NNReal, ∀ g, κ (ξ, g) (ball 0 R) ≤ C) ∧
    ∀ F φ, Measurable F → Measurable φ → ∫⁻ g, F g * IsIntegralExistsPred (l ξ) φ g ∂σ ξ = ∫⁻ g, φ g * ∫⁻ g', F g' ∂κ (ξ, g) ∂lam ξ
variable {L}
def MatrixLinearNs1402.IsArtinGaloisLtPred (H : MatrixLinearNs1402 L) : Prop := ∀ᵐ ξ ∂L.τ, ∀ X ∈ H.n ξ, (∀ t : ℝ, (H.lam ξ).map (· * ex (t • X)) = H.lam ξ) → X ∈ H.l ξ
def MatrixLinearNs1402.Over (K H : MatrixLinearNs1402 L) : Prop := K.n = H.n ∧ K.m = H.m ∧ K.σ = H.σ ∧ K.lam = H.lam ∧
  ∀ᵐ ξ ∂L.τ, H.l ξ ≤ K.l ξ ∧ ∀ g, K.κ (ξ, g) = (submoduleExpNormDef (core_arithmetic_eq_lem_3926 (K.l ξ) (H.l ξ))).bind fun v => H.κ (ξ, g * ex v)
def IsMatrixLinearEqPred862 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : MatrixLinearNs1300 w) (H : MatrixLinearNs1402 L), L.MatrixLinearNs1792 → ∃ K : MatrixLinearNs1402 L, K.Over H ∧ K.IsArtinGaloisLtPred
def IsLinearRecurrenceIffPred2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : MatrixLinearNs1300 w) (K : MatrixLinearNs1402 L), L.MatrixLinearNs1792 → ∀ η > (0 : ENNReal),
  ∃ G, MeasurableSet G ∧ L.P Gᶜ ≤ η ∧ ∀ (ψ : AbelianHeightsNs14 ι → ℝ) (R : ℝ), Continuous ψ → HasCompactSupport ψ → ∀ ε > (0 : ENNReal), ∃ c₀, ∀ c ≥ c₀,
    ∀ y ∈ G, L.T^[c] y ∈ G → ∫⁻ g in ball 0 R, ‖∫ h, ψ ((L.s y)⁻¹ * h) ∂K.κ (y.1, L.s y * (IsAbsPropPred42 L.T L.a c y)⁻¹ * g * IsAbsPropPred42 L.T L.a c y) -
      ∫ h, ψ ((L.s y)⁻¹ * h) ∂K.κ (y.1, L.s y)‖ₑ ∂(K.lam (L.T^[c] y).1).map ((L.s (L.T^[c] y))⁻¹ * ·) ≤ ε

structure Pair (K : MatrixLinearNs1402 L) where
  Q : Measure (L.ArtinGaloisNs1088 × L.ArtinGaloisNs1088)
  b : L.ArtinGaloisNs1088 → AbelianHeightsNs14 ι
  D : L.ArtinGaloisNs1088 → NNReal
  Γ : L.ArtinGaloisNs1088 × L.ArtinGaloisNs1088 → AbelianHeightsNs14 ι → AbelianHeightsNs14 ι
  inv : Measure.QuasiMeasurePreserving (Prod.map L.T L.T) Q Q ∧ Q.map Prod.fst = L.P ∧ Q.map Prod.swap = Q
  measurable_exp_eq_of_cont_lem_2 : Measurable b ∧ Measurable D ∧ ∀ y, PolynomialRingsNs64 w (b y) ∧ 0 < D y
  measurable_tendsto_eq_fld : ∀ F : L.ArtinGaloisNs1088 → ℝ, Measurable F → TendstoInMeasure Q (fun n z => F (L.T^[n] z.1) - F (L.T^[n] z.2)) atTop 0
  statement_type_bridge : ∀ᵐ z ∂Q, z.1.2 = z.2.2 ∧ (b (L.T z.1))⁻¹ * L.a z.1 * b z.1 = (b (L.T z.2))⁻¹ * L.a z.2 * b z.2 ∧
    (∀ v ∈ [K.l, K.n, K.m], val_lt_lem_128 (b z.1)⁻¹ (v z.1.1) = val_lt_lem_128 (b z.2)⁻¹ (v z.2.1)) ∧
    K.e (z.1.1, z.1.2 0) * D (L.T z.1) / D z.1 = K.e (z.2.1, z.2.2 0) * D (L.T z.2) / D z.2
  artinGaloisDef_1432 : ∀ᵐ z ∂Q, let M := combinatorics_graph_eq_lem_20 (val_lt_lem_128 (b z.1)⁻¹ (K.m z.1.1))
    AnalyticAt ℝ (Γ z) 1 ∧ (∀ g ∈ M, Tendsto (fun t => matrixLinearDef_462 w t * Γ z (matrixLinearDef_462 w (-t) * g * matrixLinearDef_462 w t) * matrixLinearDef_462 w (-t)) atTop (𝓝 g)) ∧
    (∀ᶠ g in 𝓝[M] 1, g⁻¹ * Γ z g ∈ combinatorics_graph_eq_lem_20 (val_lt_lem_128 (b z.1)⁻¹ (K.n z.1.1)) ∧ Γ z.swap (Γ z g) = g) ∧
    ∃ O ∈ 𝓝 (1 : AbelianHeightsNs14 ι), ∀ᵐ x ∂L.μ, (b z.2)⁻¹ * (L.s z.2)⁻¹ * L.s (z.2.1, x) * b z.2 ∈ O →
      Γ z ((b z.2)⁻¹ * (L.s z.2)⁻¹ * L.s (z.2.1, x) * b z.2) = (b z.1)⁻¹ * (L.s z.1)⁻¹ * L.s (z.1.1, x) * b z.1
def Pair.WittSubspaceNs64 {K : MatrixLinearNs1402 L} (Z : Pair K) : Prop :=
  ∀ᵐ z ∂Z.Q, ∀ᶠ g in 𝓝[combinatorics_graph_eq_lem_20 (val_lt_lem_128 (Z.b z.1)⁻¹ (K.l z.1.1))] 1, Z.Γ z g ∈ combinatorics_graph_eq_lem_20 (val_lt_lem_128 (Z.b z.1)⁻¹ (K.l z.1.1))
def MatrixLinearStruct42 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : MatrixLinearNs1300 w) (K : MatrixLinearNs1402 L) (Z : Pair K), L.MatrixLinearNs1792 → K.IsArtinGaloisLtPred → Z.WittSubspaceNs64

def ExpAbsStruct10 : Prop := ∀ (J : Type) [Fintype J] (ρ j : J → ℝ) (i₀ : J), (∀ i, 0 < ρ i ∧ ρ i < j i) → ∃ c > (0 : ℝ), ∃ k : ℕ, ∀ ε ∈ Ioo 0 c,
  ∀ (N : J → ℕ → ℕ → ℝ) (C : ℕ → ℝ), (∀ n, 1 ≤ C n) → (∀ i a b, 0 ≤ N i a b) → 0 < N i₀ 0 0 →
    (∀ i (a b a' b' : ℕ), N i a' b' ≤ C a * C b * C a' * C b' *
      Real.exp (ρ i * (b' - b) - j i * (a' - a) + ε * (|(a' : ℝ) - a| + |(b' : ℝ) - b|)) * N i a b) →
    ∃ b : ℕ → ℕ, ∀ᶠ a : ℕ in atTop, (1 + c) * a ≤ b a ∧ ρ i₀ * b a ≤ 2 * j i₀ * a ∧ b a ≤ b (a + 1) ∧ b a < b (a + k) ∧
      (∀ i, c * N i a (b a) ≤ C a * C (b a)) ∧ ∃ i, 1 ≤ C a * C (b a) * N i a (b a)
def IsMvpolyPolyMemPred14 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : MatrixLinearNs1300 w) (K : MatrixLinearNs1402 L), L.MatrixLinearNs1792 → K.IsArtinGaloisLtPred → ∀ᵐ y ∂L.P,
  ∀ ξ : AbelianHeightsNs14 ι → AbelianHeightsNs14 ι, (∀ i j, ConvexMeasureNs2172 (ξ · i j)) → (∀ g ∈ combinatorics_graph_eq_lem_20 (K.m y.1), ξ g ∈ K.n y.1 ∧
      Tendsto (fun t => matrixLinearDef_462 w (-t) * ξ (matrixLinearDef_462 w t * g * matrixLinearDef_462 w (-t)) * matrixLinearDef_462 w t) atTop (𝓝 0)) →
    (∀ φ : AbelianHeightsNs14 ι → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∫ g, fderiv ℝ φ g (g * ξ g) ∂(K.lam y.1).map ((L.s y)⁻¹ * ·) = 0) →
    ∀ g ∈ combinatorics_graph_eq_lem_20 (K.m y.1), ξ g ∈ K.l y.1
structure CoreArithmeticNs228 (L : MatrixLinearNs1300 w) where
  l : L.Ξ → Submodule ℝ (AbelianHeightsNs14 ι)
  n : L.Ξ → Submodule ℝ (AbelianHeightsNs14 ι)
  m : L.Ξ → Submodule ℝ (AbelianHeightsNs14 ι)
  t : Kernel (L.Ξ × AbelianHeightsNs14 ι) (ℕ → L.I)
  e : L.I → NNReal
  SchemesCurvesNs588 : Set (L.Ξ × AbelianHeightsNs14 ι)
  O : L.Ξ → Set (AbelianHeightsNs14 ι)
  r : L.ArtinGaloisNs1088 → NNReal
  sf : IsSFiniteKernel t ∧ MeasurableSet SchemesCurvesNs588 ∧ Measurable r ∧ ∀ i, 0 < e i
  convexMeasureDef_462 : L.MatrixLinearNs1560 (l ·.1) ∧ L.MatrixLinearNs1560 (n ·.1) ∧ L.MatrixLinearNs1560 (m ·.1) ∧ ∀ ξ, l ξ ≤ n ξ ∧ n ξ ≤ m ξ
  eqv : ∀ᵐ z ∂L.τ.prod L.p, O (L.S z) ⊆ L.Φ z '' O z.1 ∧ (∀ᵐ x ∂L.μ, x 0 ≠ z.2 → L.Φ z (L.s (z.1, x)) ∉ O (L.S z)) ∧ ∀ g,
    ((L.S z, L.Φ z g) ∈ SchemesCurvesNs588 ↔ (z.1, g) ∈ SchemesCurvesNs588) ∧ t (L.S z, L.Φ z g) = e z.2 • ((t (z.1, g)).restrict {x | x 0 = z.2}).map (fun x k => x (k + 1)) ∧
      ∀ᵐ x ∂t (z.1, g), (x 0 = z.2 → L.s (L.T (z.1, x)) = L.Φ z (L.s (z.1, x))) ∧ (x 0 ≠ z.2 → L.Φ z (L.s (z.1, x)) ∉ O (L.S z))
  cos : ∀ᵐ ξ ∂L.τ, ∀ g, t (ξ, g) univ < ⊤ ∧ (∀ X ∈ l ξ, t (ξ, g * ex X) = t (ξ, g) ∧ ((ξ, g) ∈ SchemesCurvesNs588 → (ξ, g * ex X) ∈ SchemesCurvesNs588)) ∧
    ∀ᵐ x ∂t (ξ, g), (ξ, g) ∈ SchemesCurvesNs588 ∧ ∃ X ∈ l ξ, L.s (ξ, x) = g * ex X
  sym : ∀ F : L.ArtinGaloisNs1088 × (ℕ → L.I) → ENNReal, Measurable F →
    ∫⁻ y, ∫⁻ x, F (y, x) ∂t (y.1, L.s y) ∂L.P = ∫⁻ y, ∫⁻ x, F ((y.1, x), y.2) ∂t (y.1, L.s y) ∂L.P
  pt : ∀ᵐ y ∂L.P, 0 < r y ∧ (y.1, L.s y) ∈ SchemesCurvesNs588 ∧ ball (L.s y) (r y) ⊆ O y.1 ∧
    (∀ g ∈ ball (L.s y) (r y), (y.1, g) ∈ SchemesCurvesNs588 → r y ≤ t (y.1, g) univ ∧ r y * t (y.1, g) {x | L.s (y.1, x) ∈ ball (L.s y) (r y)} ≤ 1) ∧
    LinearRecurrenceNs12 (m y.1) (L.μ.map fun x => (L.s y)⁻¹ * L.s (y.1, x)) ∧ LinearRecurrenceNs12 (l y.1) ((t (y.1, L.s y)).map fun x => (L.s y)⁻¹ * L.s (y.1, x))
def MatrixLinearStruct202 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : MatrixLinearNs1300 w) (Z : CoreArithmeticNs228 L), L.MatrixLinearNs1792 → ∃ H : MatrixLinearNs1402 L,
  H.l = Z.l ∧ H.n = Z.n ∧ H.m = Z.m ∧ (∀ z, H.e z = Z.e z.2) ∧ ∀ᵐ y ∂L.P, (∀ᵐ g ∂H.lam y.1, (y.1, g) ∈ Z.SchemesCurvesNs588) ∧ ∀ g,
    (H.κ (y.1, g)).restrict (ball (L.s y) (Z.r y)) = ((Z.t (y.1, g)).map fun x => L.s (y.1, x)).restrict (ball (L.s y) (Z.r y))
def MatrixLinearNs1402.MatrixLinearNs2860 (K : MatrixLinearNs1402 L) (y₁ y₂ : L.ArtinGaloisNs1088) : Prop := ∃ (c : Submodule ℝ (AbelianHeightsNs14 ι)) (X Φ : AbelianHeightsNs14 ι → AbelianHeightsNs14 ι → AbelianHeightsNs14 ι),
  c ⊓ K.l y₂.1 = ⊥ ∧ c ⊔ K.l y₂.1 = K.m y₂.1 ∧ (∀ v ∈ c, ∀ t, matrixLinearDef_462 w t * v * matrixLinearDef_462 w (-t) ∈ c) ∧
  (∀ i j, ∃ p : MvPolynomial (ι × ι ⊕ ι × ι) ℝ, ∀ h v, X h v i j = MvPolynomial.eval (Sum.elim (fun a => h a.1 a.2) fun a => v a.1 a.2) p) ∧
  (∀ v ∈ c, X 1 v = 0) ∧ (∃ h ∈ combinatorics_graph_eq_lem_20 (K.l y₁.1), ∃ v ∈ c, X h v ≠ 0) ∧
  (∀ h ∈ combinatorics_graph_eq_lem_20 (K.l y₁.1), Measurable (Φ h) ∧ ∀ v ∈ c, X h v ∈ c ∧ ex (-v) * ex (v + X h v) ∈ combinatorics_graph_eq_lem_20 (K.n y₂.1) ∧
    Tendsto (fun t => matrixLinearDef_462 w (-t) * X h (matrixLinearDef_462 w t * v * matrixLinearDef_462 w (-t)) * matrixLinearDef_462 w t) atTop (𝓝 0) ∧ ∀ k ∈ combinatorics_graph_eq_lem_20 (K.l y₂.1), Φ h (ex v * k) = ex (v + X h v) * k) ∧
  ∀ᵐ h ∂(K.κ (y₁.1, L.s y₁)).map ((L.s y₁)⁻¹ * ·),
    ((K.lam y₂.1).map ((L.s y₂)⁻¹ * ·)).map (Φ h) = (K.lam y₂.1).map ((L.s y₂)⁻¹ * ·)
def CombinatoricsGraphNs804 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : MatrixLinearNs1300 w) (K : MatrixLinearNs1402 L) (Z : Pair K) (G : Set L.ArtinGaloisNs1088), L.MatrixLinearNs1792 → ¬ Z.WittSubspaceNs64 →
  (∀ᵐ y ∂L.P, y ∈ G) → ∃ y₁ ∈ G, ∃ y₂ ∈ G, K.MatrixLinearNs2860 y₁ y₂
def MatrixLinearStruct58 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : MatrixLinearNs1300 w) (K : MatrixLinearNs1402 L), L.MatrixLinearNs1792 → K.IsArtinGaloisLtPred →
  ∃ G : Set L.ArtinGaloisNs1088, (∀ᵐ y ∂L.P, y ∈ G) ∧ ∀ y₁ ∈ G, ∀ y₂ ∈ G, ¬ K.MatrixLinearNs2860 y₁ y₂
theorem IsAbsExistsPred108 (a : CombinatoricsGraphNs804) (b : MatrixLinearStruct58) : MatrixLinearStruct42 := fun ι _ _ w L K Z hL hK => by
  by_contra hn
  obtain ⟨G, hG, h⟩ := b ι w L K hL hK
  obtain ⟨y₁, h₁, y₂, h₂, hl⟩ := a ι w L K Z G hL hn hG
  exact h y₁ h₁ y₂ h₂ hl

structure CoreArithmeticNs3880 (H : MatrixLinearNs1402 L) extends Pair H where
  core_arithmetic_exists_lem_776 : Measure ℝ
  ρ : Measure ((ℕ → L.I) × ℝ)
  Θ : ℝ × (ℕ → L.I) × ℝ → L.ArtinGaloisNs1088
  pa : L.Ξ → ℝ
  pr : IsProbabilityMeasure core_arithmetic_exists_lem_776 ∧ IsProbabilityMeasure ρ ∧ Measurable pa ∧ MeasurePreserving Θ (core_arithmetic_exists_lem_776.prod ρ) L.P ∧
    Q = ((core_arithmetic_exists_lem_776.prod core_arithmetic_exists_lem_776).prod ρ).map fun z => (Θ (z.1.1, z.2), Θ (z.1.2, z.2))
  dep : (∀ᵐ z ∂core_arithmetic_exists_lem_776.prod ρ, pa (Θ z).1 = z.1 ∧ (Θ z).2 = z.2.1) ∧ (∀ y, D y = 1) ∧
    ∀ ξ val_fld_48 x, pa ξ = pa val_fld_48 → L.s (ξ, x) = L.s (val_fld_48, x) ∧ b (ξ, x) = b (val_fld_48, x) ∧ H.m ξ = H.m val_fld_48
  all : ∀ v, L.MatrixLinearNs1560 v → ∀ᵐ z ∂Q, val_lt_lem_128 (b z.1)⁻¹ (v z.1) = val_lt_lem_128 (b z.2)⁻¹ (v z.2)
def matrixMatrixDef_4 {e : ℕ} (h : Submodule ℝ (AbelianHeightsNs14 ι)) (X : Fin e × Bool → AbelianHeightsNs14 ι) : ℝ := Matrix.det (Matrix.of fun i j =>
  inner ℝ ((h.comap euclidDef)ᗮ.starProjection (WithLp.toLp 2 fun a => X (i, true) a.1 a.2)) (WithLp.toLp 2 fun a => X (j, false) a.1 a.2))
def diff_deriv_eq_lem (l : Submodule ℝ (AbelianHeightsNs14 ι)) (a : ι × ι) : AbelianHeightsNs14 ι := matrix_linear_iff_of_submodule_lem_24 l (Matrix.single a.1 a.2 1)
def SubmoduleSumStruct6 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : MatrixLinearNs1300 w) (H K : MatrixLinearNs1402 L) (Z : CoreArithmeticNs3880 H), L.MatrixLinearNs1792 → K.Over H → K.IsArtinGaloisLtPred →
  (∀ᵐ z ∂Z.Q, ∀ᶠ g in 𝓝[combinatorics_graph_eq_lem_20 (val_lt_lem_128 (Z.b z.1)⁻¹ (K.l z.1.1))] 1, Z.Γ z g ∈ combinatorics_graph_eq_lem_20 (val_lt_lem_128 (Z.b z.1)⁻¹ (K.l z.1.1))) ∧
  ∃ (c : Kernel L.Ξ L.Ξ) (t : Kernel L.ArtinGaloisNs1088 (ℕ → L.I)) (m : L.ArtinGaloisNs1088 → ℝ), IsMarkovKernel c ∧ IsMarkovKernel t ∧ Measurable m ∧ (∀ y, 0 < m y) ∧
    (L.τ.compProd c).map Prod.swap = L.τ.compProd c ∧ (∀ᵐ ξ ∂L.τ, ∀ᵐ val_fld_48 ∂c ξ, Z.pa val_fld_48 = Z.pa ξ ∧ K.l val_fld_48 = K.l ξ ∧ c val_fld_48 = c ξ) ∧
    (L.P.compProd t).map (fun z => (z.1.1, z.2)) = L.P ∧ (∀ᵐ y ∂L.P, LinearRecurrenceNs12 (K.l y.1) ((t y).map fun x => (L.s y)⁻¹ * L.s (y.1, x))) ∧
    ∀ᵐ z ∂Z.Q, ∃ O ∈ 𝓝 (L.s z.2), ∀ᵐ x ∂t z.2, L.s (z.2.1, x) ∈ O →
      let B := Z.b (z.1.1, x) * (Z.b (z.2.1, x))⁻¹ * Z.b z.2 * (Z.b z.1)⁻¹
      val_lt_lem_128 B (K.l z.1.1) = K.l z.1.1 ∧ ∀ e, let ν := (c z.1.1).restrict {ξ | Module.finrank ℝ (K.l ξ) = Module.finrank ℝ (H.l ξ) + e}
        ν.map (fun ξ (a : Fin e × Bool → ι × ι) => matrixMatrixDef_4 (H.l ξ) (fun i => polynomial_rings_eq_lem_78 B (diff_deriv_eq_lem (K.l z.1.1) (a i))) / m (ξ, z.1.2) ^ 2) =
          ν.map fun ξ (a : Fin e × Bool → ι × ι) => matrixMatrixDef_4 (H.l ξ) (fun i => diff_deriv_eq_lem (K.l z.1.1) (a i)) / m (ξ, z.1.2) ^ 2

end PolynomialRingsNs2250.G
