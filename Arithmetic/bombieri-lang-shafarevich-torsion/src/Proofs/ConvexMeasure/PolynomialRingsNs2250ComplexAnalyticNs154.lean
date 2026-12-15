import Proofs.MatrixLinear.GComputableEq6

set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs2250
open MeasureTheory Filter Topology Metric Set

abbrev E (k : ℕ) := Fin k → ℂ
def B (N : ℕ) : Set (E N) := ball 0 1
def ComplexAnalyticNs154 {k N : ℕ} (O : Set (E k)) (ψ : E k → E N) : Prop := IsOpen O ∧ AnalyticOnNhd ℂ ψ O ∧ MapsTo ψ O (B N)
def CoreArithmeticNs40 {k n : ℕ} (O : Set (E k)) (ψ : E k → E n) : Prop :=
  IsOpen O ∧ AnalyticOnNhd ℂ ψ O ∧ InjOn ψ O ∧ ∀ t ∈ O, Function.Injective (fderiv ℂ ψ t)

structure SchemesCurvesNs116 (N : ℕ) where
  T : ∀ {k : ℕ}, Set (E k) → (E k → E N) → Measure (E k)
  loc : ∀ {k} (O O' : Set (E k)) ψ ψ', ComplexAnalyticNs154 O ψ → IsOpen O' → O' ⊆ O → EqOn ψ ψ' O' → T O' ψ' = (T O ψ).restrict O'
  pull : ∀ {k} (O O' : Set (E k)) ψ γ, ComplexAnalyticNs154 O ψ → CoreArithmeticNs40 O' γ → MapsTo γ O' O →
    ∀ A ⊆ O', MeasurableSet A → T O' (ψ ∘ γ) A = T O ψ (γ '' A)
  up : ∀ {k} (O K : Set (E k)), IsCompact K → K ⊆ O → ∃ C : NNReal, ∀ ψ, ComplexAnalyticNs154 O ψ → T O ψ K ≤ C
  cont : ∀ {k} (O : Set (E k)) (ψ : ℕ → E k → E N) ψ', (∀ l, ComplexAnalyticNs154 O (ψ l)) → ComplexAnalyticNs154 O ψ' → TendstoLocallyUniformlyOn ψ ψ' atTop O →
    ∀ χ : E k → ℝ, Continuous χ → HasCompactSupport χ → tsupport χ ⊆ O → Tendsto (fun l => ∫ t, χ t ∂T O (ψ l)) atTop (𝓝 (∫ t, χ t ∂T O ψ'))
  null : ∀ {k} (O : Set (E k)) ψ (h : E k → ℂ), ComplexAnalyticNs154 O ψ → IsPreconnected O → AnalyticOnNhd ℂ h O → (∃ t ∈ O, h t ≠ 0) → T O ψ {t | h t = 0} = 0

structure Box (N s κ : ℕ) where
  I : Type
  [artinGaloisDef_324 : Countable I]
  β : I → E N → E N
  n : I → ℕ
  d : NNReal
  C : ℝ
  V : Set (E N)
  X : SchemesCurvesNs116 N
  M : SchemesCurvesNs116 N
  q : E N → E s
  l : E s → E κ
  val_fld_2636 : IsOpen V ∧ V ⊆ ball 0 (1 / 8)
  emb : ∀ i, CoreArithmeticNs40 (B N) (β i) ∧ MapsTo (β i) (B N) (ball 0 (1 / 4)) ∧ MapsTo (β i) V V ∧ LipschitzOnWith (1 / 2) (β i) (B N)
  anti : ∀ i, ∀ x ∈ B N, ∀ v, ‖v‖ ≤ Real.exp (C * n i) * ‖fderiv ℂ (β i) x v‖
  lin_indep_submodule_disjoint_exists_lem : Pairwise fun i j => Disjoint (β i '' V) (β j '' V)
  hd : 1 < d ∧ ∀ i, 0 < n i
  sum : HasSum (fun i => ((d : ℝ) ^ (N * n i))⁻¹) 1 ∧ Summable fun i => n i * ((d : ℝ) ^ (N * n i))⁻¹
  scale : ∀ i k (O : Set (E k)) ψ, ComplexAnalyticNs154 O ψ →
    X.T O ψ = (d ^ (k * n i)) • X.T O (β i ∘ ψ) ∧ M.T O ψ = (d ^ (k * n i)) • M.T O (β i ∘ ψ)
  pos : X.T V id V ≠ 0
  sub : AnalyticOnNhd ℂ q (B N) ∧ AnalyticOnNhd ℂ l (q '' B N) ∧
    ∀ x ∈ B N, Function.Surjective (fderiv ℂ q x) ∧ Function.Surjective (fderiv ℂ (l ∘ q) x)
  analytic_exists_fld : ∀ i, ∃ γ : E s → E s, AnalyticOnNhd ℂ γ (q '' B N) ∧ EqOn (q ∘ β i) (γ ∘ q) (B N)
  Mq : ∀ k (O : Set (E k)) ψ ψ', ComplexAnalyticNs154 O ψ → ComplexAnalyticNs154 O ψ' → EqOn (q ∘ ψ) (q ∘ ψ') O → M.T O ψ = M.T O ψ'
  mvpolyPolyIdealDef_66 : ∃ e : Fin κ → ℂ, (∀ j, 1 < ‖e j‖) ∧ ∀ i, ∃ (c : E κ) (a : Fin κ → Fin κ → ℂ), (∀ j k, a j k ≠ 0 → ‖e k‖ < ‖e j‖) ∧
    ∀ x ∈ B N, ∀ j, l (q x) j = e j ^ n i * l (q (β i x)) j + ∑ k, a j k * l (q (β i x)) k + c j

variable {N s κ : ℕ}
def Box.μ (X : Box N s κ) : Measure (E N) := (X.X.T X.V id X.V)⁻¹ • X.X.T X.V id
def PolynomialRingsNs2168 {k : ℕ} (b : ℕ) (h : E k → ℂ) (t : E k) : Prop := h =O[𝓝 t] fun u => ‖u - t‖ ^ (b + 1)
abbrev WittSubspaceNs304 (N b : ℕ) := Fin N → Fin (b + 1)
def matrix_linear_eq_of_mvpoly_poly_lem_274 {b : ℕ} (c : WittSubspaceNs304 N b → ℂ) (z : E N) : ℂ := ∑ m, c m * ∏ i, z i ^ (m i : ℕ)
def PolynomialRingsNs1906 (X : Box N s κ) (r' j : ℕ) (O : Set (E (r' + j))) (ψ : E (r' + j) → E N) : Prop :=
  (∀ᵐ t ∂X.X.T O ψ, j ≤ Module.finrank ℂ (LinearMap.range (fderiv ℂ (X.q ∘ ψ) t).toLinearMap)) ∧
  (∃ L : Submodule ℂ (E κ), Module.finrank ℂ L + s ≤ κ + j ∧ ∀ t ∈ O, ∀ t' ∈ O, X.l (X.q (ψ t)) - X.l (X.q (ψ t')) ∈ L) ∧
  ∀ (O₁ : Set (E r')) (O₂ : Set (E j)) (γ : E (r' + j) → E (r' + j)) (a₀ : E r'), IsOpen O₁ → IsOpen O₂ → a₀ ∈ O₁ →
    CoreArithmeticNs40 (image2 Fin.append O₁ O₂) γ → MapsTo γ (image2 Fin.append O₁ O₂) O →
    (∀ a ∈ O₁, ∀ t ∈ O₂, X.q (ψ (γ (Fin.append a t))) = X.q (ψ (γ (Fin.append a₀ t)))) →
    ∀ S, MeasurableSet S → (X.X.T (image2 Fin.append O₁ O₂) (ψ ∘ γ) S = 0 ↔
      ∀ᵐ t ∂X.M.T O₂ (fun t => ψ (γ (Fin.append a₀ t))), X.X.T O₁ (fun a => ψ (γ (Fin.append a t))) {a | Fin.append a t ∈ S} = 0)

structure LinearRecurrenceNs140 (X : Box N s κ) (r : ℕ) (PolynomialRingsNs1658 : (E r → E N) → Prop) where
  Y : Type
  [sumDef_106 : MeasurableSpace Y]
  [sY : StandardBorelSpace Y]
  P : Measure Y
  [polynomial_rings_eq_lem_3520 : IsProbabilityMeasure P]
  T : Y ≃ᵐ Y
  inv : MeasurePreserving T P P
  a : Y → X.I
  x : Y → E N
  J : ∀ b, Y → Submodule ℂ (WittSubspaceNs304 N b → ℂ)
  measurable_exp_eq_of_cont_lem_2 : (∀ i, MeasurableSet {y | a y = i}) ∧ Measurable x ∧ ∀ b c, Measurable fun y => infDist c (J b y : Set (WittSubspaceNs304 N b → ℂ))
  law : P.map x = X.μ
  step : ∀ᵐ y ∂P, x y = X.β (a y) (x (T y)) ∧ ∀ b c c', PolynomialRingsNs2168 b (matrix_linear_eq_of_mvpoly_poly_lem_274 c ∘ X.β (a y) - matrix_linear_eq_of_mvpoly_poly_lem_274 c') (x (T y)) → (c ∈ J b y ↔ c' ∈ J b (T y))
  log_card_sum_le_lem_8 : ∀ η > (0 : ENNReal), ∃ (ν : Measure ℝ) (ψ : ℝ → E r → E N) (π : ℝ × E r → Y) (K : ProbabilityTheory.Kernel ℝ (E r)),
    IsFiniteMeasure ν ∧ ProbabilityTheory.IsFiniteKernel K ∧ Measurable (Function.uncurry ψ) ∧ Measurable π ∧
    (ν.compProd K).map π ≤ P ∧ 1 ≤ ν.compProd K univ + η ∧
    ∀ g, PolynomialRingsNs1658 (ψ g) ∧ CoreArithmeticNs40 (B r) (ψ g) ∧ MapsTo (ψ g) (B r) (B N) ∧
      (∃ O ⊆ B r, IsOpen O ∧ MapsTo (ψ g) O X.V ∧ K g = X.X.T O (ψ g)) ∧ ∀ᵐ t ∂K g,
      x (π (g, t)) = ψ g t ∧ (∀ b c, c ∈ J b (π (g, t)) ↔ PolynomialRingsNs2168 b (matrix_linear_eq_of_mvpoly_poly_lem_274 c ∘ ψ g) t) ∧
      ∀ᵐ t' ∂K g, ∀ k, a (T.symm^[k + 1] (π (g, t))) = a (T.symm^[k + 1] (π (g, t')))

end PolynomialRingsNs2250


namespace PolynomialRingsNs2250
open MeasureTheory ProbabilityTheory Filter Topology Metric Set G
open scoped Matrix.Norms.Elementwise
attribute [instance] Box.artinGaloisDef_324 LinearRecurrenceNs140.sumDef_106 LinearRecurrenceNs140.sY LinearRecurrenceNs140.polynomial_rings_eq_lem_3520

structure ConvexMeasureNs1494 (N : ℕ) where
  lam : Fin N → ℝ
  b : ℕ
  top : ℝ
  pos : ∀ i, 0 < lam i ∧ lam i ≤ top ∧ top < (b + 1) * lam i
variable {N R s κ : ℕ} (Λ : ConvexMeasureNs1494 N)
def ConvexMeasureNs1494.wt (m : WittSubspaceNs304 N (Λ.b + 1)) : ℝ := ∑ i, (m i : ℕ) * Λ.lam i
def ConvexMeasureNs1494.ι : Type := {i : WittSubspaceNs304 N (Λ.b + 1) × Bool // Λ.wt i.1 ≤ Λ.top ∧ (i.1 = 0 → i.2 = true)}
instance : Fintype Λ.ι := by classical exact inferInstanceAs (Fintype (Subtype _))
instance : DecidableEq Λ.ι := Classical.decEq _
def ConvexMeasureNs1494.convexMeasureDef_8 (i : Λ.ι) : ℝ := Λ.wt i.1.1
def ConvexMeasureNs1494.prodDef_104 (z : E N) (i : Λ.ι) : ℝ := (if i.1.2 then Complex.re else Complex.im) (∏ j, z j ^ (i.1.1 j : ℕ))
def ConvexMeasureNs1494.arithmeticAction (g : AbelianHeightsNs14 Λ.ι) (z : E N) (j : Fin N) : ℂ :=
  ∑ i : Λ.ι, if i.1.1 = Pi.single j 1 then (if i.1.2 then 1 else Complex.I) * (g.mulVec (Λ.prodDef_104 z) i : ℝ) else 0
def ConvexMeasureNs1494.SchemesCurvesNs400 (g : AbelianHeightsNs14 Λ.ι) : Prop := IsUnit g ∧ (∀ i j, g i j ≠ 0 → Λ.convexMeasureDef_8 j ≤ Λ.convexMeasureDef_8 i) ∧ Differentiable ℂ (Λ.arithmeticAction g) ∧ ∀ z, g.mulVec (Λ.prodDef_104 z) = Λ.prodDef_104 (Λ.arithmeticAction g z)
def ConvexMeasureNs1494.AbsStruct68 (φ : E N → E N) : Prop := AnalyticAt ℂ φ 0 ∧ ∀ z, Tendsto (fun t => Λ.arithmeticAction (matrixLinearDef_462 Λ.convexMeasureDef_8 t) (φ (Λ.arithmeticAction (matrixLinearDef_462 Λ.convexMeasureDef_8 (-t)) z))) atTop (𝓝 z)
def ConvexMeasureNs1494.convex_measure_eq_lem_120 (Λ : ConvexMeasureNs1494 (R + s)) : ConvexMeasureNs1494 R := ⟨fun i => Λ.lam (Fin.castAdd s i), Λ.b, Λ.top, fun _ => Λ.pos _⟩
instance (X : Box N s κ) : MeasurableSpace X.I := ⊤
def Box.p (X : Box N s κ) : Measure X.I := Measure.sum fun i => ((X.d ^ (N * X.n i))⁻¹ : NNReal) • Measure.dirac i
def Box.τ (X : Box N s κ) : Measure (ℕ → X.I) := Measure.infinitePi fun _ => X.p

structure CoreArithmeticCalculusNs (X : Box (R + s) s κ) where
  Λ : ConvexMeasureNs1494 (R + s)
  z : (ℕ → X.I) × E (R + s) → E (R + s) → E (R + s)
  A : E (R + s) → AbelianHeightsNs14 Λ.ι
  F : E (R + s) → E (R + s)
  a : E (R + s) → X.I
  measurable_exp_eq_of_cont_lem_2 : Measurable (Function.uncurry z) ∧ Measurable F ∧ Measurable a ∧ Measurable A ∧ ∀ i, ∀ x ∈ X.V, F (X.β i x) = x ∧ a (X.β i x) = i
  witt_subspace_prop_of_exp_tot_deg_lem : ArtinGaloisNs60 (X.τ.prod X.μ) (fun y => (computable_eq_lem_6 (a y.2) y.1, F y.2)) Λ.convexMeasureDef_8 fun y => A y.2
  emb : ∀ᵐ y ∂X.τ.prod X.μ, CoreArithmeticNs40 (B _) (z y) ∧ z y y.2 = 0 ∧
    (∃ ζ : E s → E s, AnalyticOnNhd ℂ ζ (X.q '' B _) ∧ ∀ u ∈ B _, ∀ j, z y u (Fin.natAdd R j) = ζ (X.q u) j) ∧
    (∀ i, Λ.SchemesCurvesNs400 (A (X.β i y.2)) ∧ EqOn (z (computable_eq_lem_6 i y.1, y.2)) (Λ.arithmeticAction (A (X.β i y.2)) ∘ z (y.1, X.β i y.2) ∘ X.β i) (B _)) ∧
    (∀ᵐ x ∂X.μ, ∃ g, Λ.SchemesCurvesNs400 g ∧ EqOn (z (y.1, x)) (Λ.arithmeticAction g ∘ z y) (B _)) ∧
    ∀ᵐ α ∂X.τ, ∃ γ, Λ.AbsStruct68 γ ∧ z y =ᶠ[𝓝 y.2] γ ∘ z (α, y.2)
  two : ∃ G : Set ((ℕ → X.I) × E (R + s)), (∀ᵐ y ∂X.τ.prod X.μ, y ∈ G) ∧ ∀ y ∈ G, ∀ y' ∈ G,
    (y.1 = y'.1 → ∃ g, Λ.SchemesCurvesNs400 g ∧ EqOn (z y') (Λ.arithmeticAction g ∘ z y) (B _)) ∧ (y.2 = y'.2 → ∃ γ, Λ.AbsStruct68 γ ∧ z y =ᶠ[𝓝 y.2] γ ∘ z y')
def WittSubspaceNs70 : Prop := ∀ (R s κ : ℕ) (X : Box (R + s) s κ), Nonempty (CoreArithmeticCalculusNs X)

def WittSubspaceNs64 {X : Box N s κ} {r : ℕ} {PolynomialRingsNs1658} (S : LinearRecurrenceNs140 X r PolynomialRingsNs1658) : Prop :=
  (∀ i (c : ℕ → (b : ℕ) × (WittSubspaceNs304 N b → ℂ)) (D : Set (E N × (ℕ → ℝ))), MeasurableSet D →
    S.P {y | S.a (S.T.symm y) = i ∧ (S.x y, fun k => infDist (c k).2 (S.J (c k).1 y : Set _)) ∈ D} =
      X.p {i} * S.P {y | (S.x y, fun k => infDist (c k).2 (S.J (c k).1 y : Set _)) ∈ D}) ∧
  ∃ (z : E N → E N) (D k : ℕ), r + k = N ∧ CoreArithmeticNs40 (B N) z ∧ ∀ᵐ y ∂S.P, ∃ (c : Fin k → WittSubspaceNs304 N D → ℂ) (ψ : E r → E N),
    Function.Surjective (fderiv ℂ (fun u i => matrix_linear_eq_of_mvpoly_poly_lem_274 (c i) (z u)) (S.x y)) ∧ AnalyticAt ℂ ψ 0 ∧ ψ 0 = S.x y ∧ Function.Injective (fderiv ℂ ψ 0) ∧
    (∀ᶠ t in 𝓝 0, ∀ i, matrix_linear_eq_of_mvpoly_poly_lem_274 (c i) (z (ψ t)) = 0) ∧ ∀ b c', c' ∈ S.J b y ↔ PolynomialRingsNs2168 b (matrix_linear_eq_of_mvpoly_poly_lem_274 c' ∘ ψ) 0
def IsSubmoduleMatrixHasDerivExistsPred {X : Box (R + s) s κ} (Z : CoreArithmeticCalculusNs X) : Prop := ∀ᵐ y ∂X.τ.prod X.μ, let Λ := Z.Λ.convex_measure_eq_lem_120
  ∃ (k g : Submodule ℝ (AbelianHeightsNs14 Λ.ι)) (G₁ : Submonoid (AbelianHeightsNs14 Λ.ι)), WittSubspaceNs1056 Λ.convexMeasureDef_8 k ∧ (∀ u ∈ combinatorics_graph_eq_lem_20 k, Λ.SchemesCurvesNs400 u) ∧ (∃ v ∈ k, Λ.arithmeticAction v 0 ≠ 0) ∧
    (∀ a ∈ G₁, Λ.SchemesCurvesNs400 a ∧ PolynomialRingsNs64 Λ.convexMeasureDef_8 a ∧ a⁻¹ ∈ G₁ ∧ val_lt_lem_128 a k = k ∧ val_lt_lem_128 a g = g) ∧ Matrix.diagonal Λ.convexMeasureDef_8 ∉ g ∧
    (∀ v ∈ g, (∀ t : ℝ, NormedSpace.exp (t • v) ∈ G₁) ∧ ∀ v' ∈ g, v * v' - v' * v ∈ g) ∧
    (∀ (c : ℝ → AbelianHeightsNs14 Λ.ι) v, HasDerivAt c v 0 → c 0 = 1 → (∀ᶠ t in 𝓝 0, c t ∈ G₁) → v ∈ g) ∧
    ∀ᵐ α ∂X.τ, ∃ γ, Λ.AbsStruct68 γ ∧
      (∀ᶠ u in 𝓝 y.2, X.q u = X.q y.2 → γ (fun i => Z.z (α, y.2) u (Fin.castAdd s i)) = fun i => Z.z y u (Fin.castAdd s i)) ∧
      ∀ᶠ u in 𝓝[combinatorics_graph_eq_lem_20 k] 1, ∃ u' ∈ combinatorics_graph_eq_lem_20 k, ∃ a ∈ G₁, Λ.AbsStruct68 (Λ.arithmeticAction (u' * a)⁻¹ ∘ γ ∘ Λ.arithmeticAction u)
def polynomialRingsDef_1072 (z : E (R + s)) : E s := fun j => z (Fin.natAdd R j)
structure CoreArithmeticNs2200 {X : Box (R + s) s κ} {r : ℕ} {PolynomialRingsNs1658} (S : LinearRecurrenceNs140 X r PolynomialRingsNs1658) (Z : CoreArithmeticCalculusNs X) where
  L : MatrixLinearNs1300 Z.Λ.convexMeasureDef_8
  ok : L.MatrixLinearNs1792
  e : L.I ≃ X.I
  al : L.Ξ → ℕ → X.I
  cod : (ℕ → L.I) → E (R + s)
  c : (ℕ → X.I) → E (R + s) → E (R + s)
  b : L.ArtinGaloisNs1088 → AbelianHeightsNs14 Z.Λ.ι
  a : L.Ξ → AbelianHeightsNs14 Z.Λ.ι
  f : L.Ξ → (Fin r ↪ Fin (R + s))
  matrixLinearDef_1292 : L.Ξ → E r → E (R + s)
  pr : S.Y → L.ArtinGaloisNs1088
  ρ : Measure ((ℕ → L.I) × ℝ)
  Θ : (ℕ → X.I) × (ℕ → L.I) × ℝ → L.ArtinGaloisNs1088
  mp : L.p.map e = X.p ∧ MeasurePreserving al L.τ X.τ ∧ MeasurePreserving cod L.μ X.μ ∧ MeasurePreserving pr S.P L.P ∧
    IsProbabilityMeasure ρ ∧ MeasurePreserving Θ (X.τ.prod ρ) L.P
  measurable_exp_eq_of_cont_lem_2 : Measurable (Function.uncurry c) ∧ Measurable b ∧ Measurable a ∧ ∀ φ, MeasurableSet {ξ | f ξ = φ}
  code : (∀ x, cod x ∈ closure X.V ∧ cod x = X.β (e (x 0)) (cod fun k => x (k + 1))) ∧ (∀ z, al (L.S z) = computable_eq_lem_6 (e z.2) (al z.1)) ∧
    (∀ ξ t, matrixLinearDef_1292 ξ t = Z.Λ.arithmeticAction (a ξ) (Function.extend (f ξ) t 0)) ∧ (∀ y, PolynomialRingsNs64 Z.Λ.convexMeasureDef_8 (b y)) ∧ (∀ z, al (Θ z).1 = z.1 ∧ (Θ z).2 = z.2.1) ∧
    ∀ ξ val_fld_48 x, al ξ = al val_fld_48 → L.s (ξ, x) = L.s (val_fld_48, x) ∧ b (ξ, x) = b (val_fld_48, x)
  fr : ∀ᵐ y ∂L.P, Z.Λ.SchemesCurvesNs400 (L.s y) ∧ Z.Λ.SchemesCurvesNs400 (b y) ∧ Z.Λ.SchemesCurvesNs400 (L.u (y.1, y.2 0)) ∧ Z.Λ.SchemesCurvesNs400 (a y.1) ∧ PolynomialRingsNs64 Z.Λ.convexMeasureDef_8 (a y.1) ∧
    EqOn (c (al y.1)) (Z.Λ.arithmeticAction (L.s y * b y) ∘ Z.z (al y.1, cod y.2)) (B _) ∧ (∀ g ∈ [L.s y, b y, L.a y], ∀ z z', polynomialRingsDef_1072 z = polynomialRingsDef_1072 z' ↔ polynomialRingsDef_1072 (Z.Λ.arithmeticAction g z) = polynomialRingsDef_1072 (Z.Λ.arithmeticAction g z')) ∧
    (b (L.T y))⁻¹ * L.a y * b y = Z.A (cod y.2) ∧ range (matrixLinearDef_1292 (L.T y).1) = Z.Λ.arithmeticAction (L.a y) '' range (matrixLinearDef_1292 y.1)
  inj : ∃ G, (∀ᵐ ξ ∂L.τ, ξ ∈ G) ∧ InjOn (fun ξ => (al ξ, range (matrixLinearDef_1292 ξ))) G
  mvpoly_poly_ideal_eq_zero_lem_10 : ∀ᵐ y ∂S.P, pr (S.T y) = L.T (pr y) ∧ cod (pr y).2 = S.x y ∧ (∀ k, al (pr y).1 k = S.a (S.T.symm^[k + 1] y)) ∧
    ∃ ψ : E r → E (R + s), AnalyticAt ℂ ψ 0 ∧ ψ 0 = S.x y ∧ c (al (pr y).1) ∘ ψ =ᶠ[𝓝 0] Z.Λ.arithmeticAction (L.s (pr y)) ∘ matrixLinearDef_1292 (pr y).1 ∧
      ∀ k c', c' ∈ S.J k y ↔ PolynomialRingsNs2168 k (matrix_linear_eq_of_mvpoly_poly_lem_274 c' ∘ ψ) 0
  fn : ∀ v, L.MatrixLinearNs1560 v → ∃ v' : L.Ξ → Submodule ℝ (AbelianHeightsNs14 Z.Λ.ι), IsMeasurableSubmoduleEqPred v' ∧ ∀ᵐ y ∂L.P, v y = v' y.1
  all : ∀ v, L.MatrixLinearNs1560 v → ∀ᵐ z ∂(X.τ.prod X.τ).prod ρ, val_lt_lem_128 (b (Θ (z.1.1, z.2)))⁻¹ (v (Θ (z.1.1, z.2))) = val_lt_lem_128 (b (Θ (z.1.2, z.2)))⁻¹ (v (Θ (z.1.2, z.2))) ∧
    Z.Λ.arithmeticAction (b (Θ (z.1.1, z.2)))⁻¹ '' range (matrixLinearDef_1292 (Θ (z.1.1, z.2)).1) = Z.Λ.arithmeticAction (b (Θ (z.1.2, z.2)))⁻¹ '' range (matrixLinearDef_1292 (Θ (z.1.2, z.2)).1)
  shift : ∃ F : (ℕ → L.I) × ℝ → (ℕ → L.I) × ℝ, MeasurePreserving (fun z => (computable_eq_lem_6 (e (z.2.1 0)) z.1, F z.2)) (X.τ.prod ρ) (X.τ.prod ρ) ∧
    ∀ᵐ z ∂X.τ.prod ρ, L.T (Θ z) = Θ (computable_eq_lem_6 (e (z.2.1 0)) z.1, F z.2)
section
variable {r' j : ℕ} {X : Box (R + s) s κ} {PolynomialRingsNs1658 : (E (r' + j) → E (R + s)) → Prop} {S : LinearRecurrenceNs140 X (r' + j) PolynomialRingsNs1658} {Z : CoreArithmeticCalculusNs X} (Y : CoreArithmeticNs2200 S Z)
def CoreArithmeticNs2200.matrix_linear_prop_of_mvpoly_poly_lem_2 (ξ : Y.L.Ξ) (g : AbelianHeightsNs14 Z.Λ.ι) : Set (E (r' + j)) := (Z.Λ.arithmeticAction g ∘ Y.matrixLinearDef_1292 ξ) ⁻¹' (Y.c (Y.al ξ) '' B _)
def CoreArithmeticNs2200.complex_analytic_eq_lem_4 (ξ : Y.L.Ξ) (g : AbelianHeightsNs14 Z.Λ.ι) : E (r' + j) → E (R + s) := Function.invFunOn (Y.c (Y.al ξ)) (B _) ∘ Z.Λ.arithmeticAction g ∘ Y.matrixLinearDef_1292 ξ
def CoreArithmeticNs2200.CoreArithmeticNs1034 (P : CoreArithmeticNs228 Y.L) : Prop := (∀ i, P.e i = X.d ^ ((r' + j) * X.n (Y.e i))) ∧ (∀ ξ val_fld_48, Y.al ξ = Y.al val_fld_48 → P.m ξ = P.m val_fld_48) ∧ ∀ᵐ ξ ∂Y.L.τ,
  (∀ g ∈ combinatorics_graph_eq_lem_20 (P.m ξ), Z.Λ.SchemesCurvesNs400 g ∧ (∀ z z', polynomialRingsDef_1072 z = polynomialRingsDef_1072 z' → polynomialRingsDef_1072 (Z.Λ.arithmeticAction g z) = polynomialRingsDef_1072 (Z.Λ.arithmeticAction g z')) ∧
    (g ∈ combinatorics_graph_eq_lem_20 (P.n ξ) ↔ range (polynomialRingsDef_1072 ∘ Z.Λ.arithmeticAction g ∘ Y.matrixLinearDef_1292 ξ) = range (polynomialRingsDef_1072 ∘ Y.matrixLinearDef_1292 ξ))) ∧
  (∀ g ∈ combinatorics_graph_eq_lem_20 (P.l ξ), range (Z.Λ.arithmeticAction g ∘ Y.matrixLinearDef_1292 ξ) = range (Y.matrixLinearDef_1292 ξ)) ∧ ∀ g, (ξ, g) ∈ P.SchemesCurvesNs588 → Z.Λ.SchemesCurvesNs400 g ∧ PolynomialRingsNs1906 X r' j (Y.matrix_linear_prop_of_mvpoly_poly_lem_2 ξ g ∩ Y.complex_analytic_eq_lem_4 ξ g ⁻¹' X.V) (Y.complex_analytic_eq_lem_4 ξ g) ∧
    (P.t (ξ, g)).map Y.cod = ((X.X.T (Y.matrix_linear_prop_of_mvpoly_poly_lem_2 ξ g) (Y.complex_analytic_eq_lem_4 ξ g)).map (Y.complex_analytic_eq_lem_4 ξ g)).restrict X.V ∧
    ∀ᵐ x ∂P.t (ξ, g), (∀ k, Y.cod (fun n => x (n + k)) ∈ X.V) ∧ Z.Λ.arithmeticAction (Y.L.s (ξ, x)) 0 = Y.c (Y.al ξ) (Y.cod x)
def CoreArithmeticNs2200.CoreArithmeticNs6 {H : MatrixLinearNs1402 Y.L} (W : CoreArithmeticNs3880 H) : Prop := W.b = Y.b ∧ (∀ ξ val_fld_48, W.pa ξ = W.pa val_fld_48 ↔ Y.al ξ = Y.al val_fld_48) ∧
  W.Q = ((X.τ.prod X.τ).prod Y.ρ).map (fun z => (Y.Θ (z.1.1, z.2), Y.Θ (z.1.2, z.2))) ∧ ∀ᵐ z ∂W.Q, ∃ (γ : E (R + s) → E (R + s)) (d : AbelianHeightsNs14 Z.Λ.ι → AbelianHeightsNs14 Z.Λ.ι),
    Z.Λ.AbsStruct68 γ ∧ Z.z (Y.al z.1.1, Y.cod z.1.2) =ᶠ[𝓝 (Y.cod z.1.2)] γ ∘ Z.z (Y.al z.2.1, Y.cod z.1.2) ∧ AnalyticAt ℝ d 1 ∧
    ∀ᶠ g in 𝓝[combinatorics_graph_eq_lem_20 (val_lt_lem_128 (Y.b z.1)⁻¹ (H.m z.1.1))] 1, Z.Λ.SchemesCurvesNs400 (d g) ∧ PolynomialRingsNs64 Z.Λ.convexMeasureDef_8 (d g) ∧ Z.Λ.AbsStruct68 (Z.Λ.arithmeticAction (W.Γ z g * d g)⁻¹ ∘ γ ∘ Z.Λ.arithmeticAction g)
def CoreArithmeticNs2200.TensorLiouvilleUltraNs (H K : MatrixLinearNs1402 Y.L) : Prop := ∀ᵐ ξ ∂Y.L.τ, ∃ k : Submodule ℝ (AbelianHeightsNs14 Z.Λ.ι), WittSubspaceNs1056 Z.Λ.convexMeasureDef_8 k ∧
  (∀ v, v ∈ k ↔ v ∈ K.l ξ ∧ polynomialRingsDef_1072 (Z.Λ.arithmeticAction v 0) = 0) ∧ k ⊔ H.l ξ = K.l ξ ∧ (∀ v ∈ k, (∀ z, polynomialRingsDef_1072 z = 0 → Z.Λ.arithmeticAction v z = 0) → v ∈ H.l ξ) ∧
  (K.l ξ ≠ H.l ξ → ∃ v ∈ k, Z.Λ.arithmeticAction v 0 ≠ 0)
def CoreArithmeticNs2200.CoreArithmeticNs3494 (P : CoreArithmeticNs228 Y.L) (H : MatrixLinearNs1402 Y.L) : Prop := H.l = P.l ∧ H.n = P.n ∧ H.m = P.m ∧ (∀ z, H.e z = P.e z.2) ∧
  ∀ᵐ y ∂Y.L.P, (∀ᵐ g ∂H.lam y.1, (y.1, g) ∈ P.SchemesCurvesNs588) ∧ ∀ g,
    (H.κ (y.1, g)).restrict (ball (Y.L.s y) (P.r y)) = ((P.t (y.1, g)).map fun x => Y.L.s (y.1, x)).restrict (ball (Y.L.s y) (P.r y))
end
def CoreArithmeticNs186 (p : ∀ {R s κ r' j : ℕ} {X : Box (R + s) s κ} {PolynomialRingsNs1658 : (E (r' + j) → E (R + s)) → Prop} {S : LinearRecurrenceNs140 X (r' + j) PolynomialRingsNs1658} {Z : CoreArithmeticCalculusNs X}, CoreArithmeticNs2200 S Z → Prop) : Prop :=
  ∀ (R s κ r' j : ℕ) (X : Box (R + s) s κ) (PolynomialRingsNs1658 : (E (r' + j) → E (R + s)) → Prop) (S : LinearRecurrenceNs140 X (r' + j) PolynomialRingsNs1658) (Z : CoreArithmeticCalculusNs X) (Y : CoreArithmeticNs2200 S Z),
    (∀ ψ, PolynomialRingsNs1658 ψ → PolynomialRingsNs1906 X r' j (B _) ψ) → p Y
def IsConvexMeasureEqPred220 : Prop := ∀ (R s κ r : ℕ) (X : Box (R + s) s κ) (PolynomialRingsNs1658 : (E r → E (R + s)) → Prop) (S : LinearRecurrenceNs140 X r PolynomialRingsNs1658) (Z : CoreArithmeticCalculusNs X), Nonempty (CoreArithmeticNs2200 S Z)
def IsMatrixLinearIffPred50 : Prop := CoreArithmeticNs186 fun Y => ∃ P, Y.CoreArithmeticNs1034 P
def ComplexAnalyticStruct22 : Prop := CoreArithmeticNs186 fun Y => ∀ P H, Y.CoreArithmeticNs1034 P → Y.CoreArithmeticNs3494 P H → ∃ W : CoreArithmeticNs3880 H, Y.CoreArithmeticNs6 W
def MvpolyPolyIdealStruct148 : Prop := CoreArithmeticNs186 fun Y => ∀ P H K, Y.CoreArithmeticNs1034 P → Y.CoreArithmeticNs3494 P H → K.Over H → Y.TensorLiouvilleUltraNs H K
def ConvexMeasureStruct12 : Prop := CoreArithmeticNs186 fun {_ _ _ _ _ _ _ S _} Y => ∀ P (H K : MatrixLinearNs1402 Y.L) (W : CoreArithmeticNs3880 H), Y.CoreArithmeticNs1034 P → Y.CoreArithmeticNs3494 P H → K.Over H → K.IsArtinGaloisLtPred → Y.CoreArithmeticNs6 W →
  (∀ᵐ ξ ∂Y.L.τ, K.l ξ = H.l ξ) → WittSubspaceNs64 S
def IsConvexMeasureEqPred224 : Prop := CoreArithmeticNs186 fun {_ _ _ _ _ _ _ _ Z} Y => ∀ P H K (W : CoreArithmeticNs3880 H), Y.CoreArithmeticNs1034 P → Y.CoreArithmeticNs3494 P H → K.Over H → K.IsArtinGaloisLtPred → Y.CoreArithmeticNs6 W → Y.TensorLiouvilleUltraNs H K →
  ¬ (∀ᵐ ξ ∂Y.L.τ, K.l ξ = H.l ξ) → IsSubmoduleMatrixHasDerivExistsPred Z
def IsConvexMeasureEqPred150 : Prop := ∀ (R s κ r' j : ℕ) (X : Box (R + s) s κ) (PolynomialRingsNs1658 : (E (r' + j) → E (R + s)) → Prop) (S : LinearRecurrenceNs140 X (r' + j) PolynomialRingsNs1658) (Z : CoreArithmeticCalculusNs X),
  (∀ ψ, PolynomialRingsNs1658 ψ → PolynomialRingsNs1906 X r' j (B _) ψ) → WittSubspaceNs64 S ∨ IsSubmoduleMatrixHasDerivExistsPred Z
theorem convex_measure_eq_lem_2338 (h1 : IsConvexMeasureEqPred220) (h2 : IsMatrixLinearIffPred50) (h3 : MatrixLinearStruct202) (h4 : IsMatrixLinearEqPred862) (h5 : ComplexAnalyticStruct22) (core_arithmetic_eq_lem_23628 : MvpolyPolyIdealStruct148) (h7 : ConvexMeasureStruct12) (h_dvd_hyp_98 : IsConvexMeasureEqPred224) : IsConvexMeasureEqPred150 := by
  intro R s κ r' j X PolynomialRingsNs1658 S Z h
  obtain ⟨Y⟩ := h1 R s κ _ X PolynomialRingsNs1658 S Z
  obtain ⟨P, hP⟩ := h2 R s κ r' j X PolynomialRingsNs1658 S Z Y h
  obtain ⟨H, hH⟩ := h3 _ _ Y.L P Y.ok
  obtain ⟨K, hK, hM⟩ := h4 _ _ Y.L H Y.ok
  obtain ⟨W, hW⟩ := h5 R s κ r' j X PolynomialRingsNs1658 S Z Y h P H hP hH
  by_cases hc : ∀ᵐ ξ ∂Y.L.τ, K.l ξ = H.l ξ
  · exact .inl (h7 R s κ r' j X PolynomialRingsNs1658 S Z Y h P H K W hP hH hK hM hW hc)
  · exact .inr (h_dvd_hyp_98 R s κ r' j X PolynomialRingsNs1658 S Z Y h P H K W hP hH hK hM hW (core_arithmetic_eq_lem_23628 R s κ r' j X PolynomialRingsNs1658 S Z Y h P H K hP hH hK) hc)

end PolynomialRingsNs2250
