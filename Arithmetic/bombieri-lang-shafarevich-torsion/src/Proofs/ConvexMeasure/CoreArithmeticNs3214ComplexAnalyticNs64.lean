import Proofs.ConvexMeasure.CoreArithmeticNs3214CoreArithmeticNs1920

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214

namespace ProjectiveVarieties.CoreArithmeticNs3214

variable {n : ℕ}

abbrev ComplexAnalyticNs64 (n : ℕ) (M : Type) [TopologicalSpace M] : Type := OpenPartialHomeomorph M (E n)

section WittSubspaceNs1084
variable {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]

def mvpoly_poly_eq_lem_4 (c c' : ComplexAnalyticNs64 n M) (y : E n) : E n →L[ℝ] E n := fderiv ℝ (c' ∘ c.symm) y

def toP (c : ComplexAnalyticNs64 n M) (y : E n) : E n →L[ℝ] E n := mvpoly_poly_eq_lem_4 c (chartAt (E n) (c.symm y)) y
def convexMeasureDef_260 (c : ComplexAnalyticNs64 n M) (y : E n) : E n →L[ℝ] E n := mvpoly_poly_eq_lem_4 (chartAt (E n) (c.symm y)) c (chartAt (E n) (c.symm y) (c.symm y))

def IsDetLtPred (c : ComplexAnalyticNs64 n M) : Prop := ∀ x₀ : M, ∀ x ∈ c.source ∩ (chartAt (E n) x₀).source,
  ContDiffAt ℝ ∞ (chartAt (E n) x₀ ∘ c.symm) (c x) ∧ ContDiffAt ℝ ∞ (c ∘ (chartAt (E n) x₀).symm) (chartAt (E n) x₀ x) ∧
    0 < (mvpoly_poly_eq_lem_4 c (chartAt (E n) x₀) (c x)).det
def IsDiffMemPred (c : ComplexAnalyticNs64 n M) : Prop := ∀ x₀ : M, ∀ x ∈ c.source ∩ (chartAt (E n) x₀).source,
  DifferentiableAt ℂ (chartAt (E n) x₀ ∘ c.symm) (c x) ∧
    DifferentiableAt ℂ (c ∘ (chartAt (E n) x₀).symm) (chartAt (E n) x₀ x)

def convexMeasureDef_610 (g : M → CoreArithmeticNs1920 n) (c : ComplexAnalyticNs64 n M) (y : E n) : CoreArithmeticNs1920 n := pull (toP c y) (g (c.symm y))
def convexMeasureDef_910 (w : M → E n) (c : ComplexAnalyticNs64 n M) (y : E n) : E n := convexMeasureDef_260 c y (w (c.symm y))
def convexMeasureDef_224 (μ : M → E n →L[ℝ] E n) (c : ComplexAnalyticNs64 n M) (y : E n) : E n →L[ℝ] E n := convexMeasureDef_260 c y ∘L μ (c.symm y) ∘L toP c y
def convexMeasureDef_870 (η : M → E n →L[ℝ] ℂ) (c : ComplexAnalyticNs64 n M) (y : E n) : E n →L[ℝ] ℂ := η (c.symm y) ∘L toP c y
def detDef_4 (Ω : M → ℂ) (c : ComplexAnalyticNs64 n M) (y : E n) : ℂ := (matrix_linear_eq_lem_128 (toP c y)).det * Ω (c.symm y)

def IsConvexMeasureEventuallyPred26 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (R : ComplexAnalyticNs64 n M → E n → F) : Prop :=
  ∀ x : M, ∃ c, IsDiffMemPred c ∧ x ∈ c.source ∧ ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ (R c) y

def IsConvexMeasureEventuallyPred24 (g : E n → CoreArithmeticNs1920 n) (θ : E n → Fin n → ℂ) (y₀ : E n) : Prop := ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ θ y ∧
  ∀ j k, polynomialRingsDef_2 k (fun z => θ z j) y = g y j k ∧ core_arithmetic_eq_zero_lem_70 k (fun z => θ z j) y = core_arithmetic_eq_zero_lem_70 j (fun z => θ z k) y

def CoreArithmeticNs54 (Ω : M → ℂ) : Prop := ∀ x : M, ∃ c : ComplexAnalyticNs64 n M, IsDiffMemPred c ∧ x ∈ c.source ∧ IsMatrixLinearEventuallyPred26 (detDef_4 Ω c) (c x)

def ConvexMeasureNs16 (μ : M → E n →L[ℝ] E n) (c : ComplexAnalyticNs64 n M) (W : E n → E n) (x : M) : Prop := IsDiffMemPred c ∧ x ∈ c.source ∧
  ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ W y ∧ norm_sum_le_lem (convexMeasureDef_224 μ c y) = norm_sum_le_lem (fderiv ℝ W y)

def IsConvexMeasureExistsPred108 (μ : M → E n →L[ℝ] E n) : Prop := ∀ x, ∃ c W, ConvexMeasureNs16 μ c W x
def IsConvexMeasureExistsPred22 (μ : M → E n →L[ℝ] E n) : Prop := ∃ w : M → E n, ∀ x, ∃ c, ConvexMeasureNs16 μ c (convexMeasureDef_910 w c) x

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ConvexMeasureNs1070 n V)

def ConvexMeasureNs1070.rep (u : M → V) (c : ComplexAnalyticNs64 n M) (y : E n) : V := G.Γ (toP c y) (u (c.symm y))
def ConvexMeasureNs1070.convexMeasureDef_672 (a : M → V →L[ℂ] V) (c : ComplexAnalyticNs64 n M) (y : E n) : V →L[ℂ] V :=
  G.Γ (toP c y) * a (c.symm y) * G.Γ (convexMeasureDef_260 c y)
def ConvexMeasureNs1070.convexMeasureDef_96 (u : M → V) (x : M) : V := G.IsConvexMeasureEqPred148 (G.rep u (chartAt (E n) x)) (chartAt (E n) x x)
def ConvexMeasureNs1070.ext (c : ComplexAnalyticNs64 n M) (f : E n → V) : M → V := c.source.indicator fun x => G.Γ (convexMeasureDef_260 c (c x)) (f (c x))

end WittSubspaceNs1084

structure MatrixLinearNs2890 (n : ℕ) where
  M : Type
  [top : TopologicalSpace M]
  [t2 : T2Space M]
  [matrix_linear_exists_lem_198 : CompactSpace M]
  [ch : ChartedSpace (E n) M]
  artin_galois_prop_lem_1672 : ∀ x : M, IsDiffMemPred (chartAt (E n) x)
  g : M → CoreArithmeticNs1920 n
  pos : ∀ x, (g x).PosDef
  tensorLiouvilleDef_76 : ∀ x : M, ∃ c θ, IsDiffMemPred c ∧ x ∈ c.source ∧ IsConvexMeasureEventuallyPred24 (convexMeasureDef_610 g c) θ (c x)

attribute [instance] MatrixLinearNs2890.top MatrixLinearNs2890.t2 MatrixLinearNs2890.matrix_linear_exists_lem_198 MatrixLinearNs2890.ch
instance (Z : MatrixLinearNs2890 n) : MeasurableSpace Z.M := borel Z.M
instance (Z : MatrixLinearNs2890 n) : BorelSpace Z.M := ⟨rfl⟩

def MatrixLinearNs2890.IsContMeasurableDetSubsetPred (Z : MatrixLinearNs2890 n) (μ : Measure Z.M) : Prop := IsFiniteMeasure μ ∧ μ.IsOpenPosMeasure ∧ ∀ c : ComplexAnalyticNs64 n Z.M, IsDetLtPred c →
  ∀ F : Z.M → ℂ, Continuous F → ∀ A ⊆ c.source, MeasurableSet A →
    ∫ x in A, F x ∂μ = ∫ y in c '' A, ((toP c y).det : ℝ) * (Z.g (c.symm y)).det * F (c.symm y)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

structure ArtinGaloisNs80 (G : ConvexMeasureNs1070 n V) (Z : MatrixLinearNs2890 n) where
  μ : Measure Z.M
  convex_measure_eq_lem_7024 : Z.IsContMeasurableDetSubsetPred μ
  S : Type
  [grp : NormedAddCommGroup S]
  [sum_eq_lem_2258 : InnerProductSpace ℂ S]
  ι : S →ₗ[ℂ] Z.M → V
  inj : Function.Injective ι
  range : ∀ u, (∃ s, ι s = u) ↔ IsConvexMeasureEventuallyPred26 (G.rep u)
  inner : ∀ s s', ⟪s, s'⟫_ℂ = ∫ x, G.q (ι s x) (G.σ (Z.g x) (ι s' x)) / (Z.g x).det ∂μ
  d : Module.End ℂ S
  d_eq : ∀ s, ι (d s) = G.convexMeasureDef_96 (ι s)

attribute [instance] ArtinGaloisNs80.grp ArtinGaloisNs80.sum_eq_lem_2258

namespace ArtinGaloisNs80
variable {G : ConvexMeasureNs1070 n V} {Z Z₀ : MatrixLinearNs2890 n} (K : ArtinGaloisNs80 G Z)

def IsCoreArithmeticPropPred12 (X : K.S →L[ℂ] K.S) (a : Z.M → V →L[ℂ] V) : Prop := ∀ s x, K.ι (X s) x = a x (K.ι s x)
open Classical in
def polynomial_rings_le_of_nat_deg_lem (a : Z.M → V →L[ℂ] V) : K.S →L[ℂ] K.S := if h : ∃ X, K.IsCoreArithmeticPropPred12 X a then h.choose else 0
open Classical in
def sum_eq_lem_32 (u : Z.M → V) : K.S := if h : ∃ s, K.ι s = u then h.choose else 0
def P : MatrixLinearNs696 K.S := ⟨n, K.d, K.polynomial_rings_le_of_nat_deg_lem fun _ => G.N, K.polynomial_rings_le_of_nat_deg_lem fun x => G.L (Z.g x), K.polynomial_rings_le_of_nat_deg_lem fun x => G.Λ (Z.g x), K.polynomial_rings_le_of_nat_deg_lem fun _ => G.h⟩
def sumDef_80 (μ : Z.M → E n →L[ℝ] E n) : K.S →L[ℂ] K.S := K.polynomial_rings_le_of_nat_deg_lem fun x => G.sumDef_80 (μ x)
def sumDef_116 (μ : Z.M → E n →L[ℝ] E n) : K.S →L[ℂ] K.S := K.polynomial_rings_le_of_nat_deg_lem fun x => G.sumDef_116 (μ x)
def top (Ω : Z.M → ℂ) : K.S := K.sum_eq_lem_32 fun x => Ω x • G.top
def artinGaloisDef_56 : ℕ := Module.finrank ℂ K.P.ConvexMeasureNs1628
end ArtinGaloisNs80

def abs_le_of_sum_lem {Z₀ Z : MatrixLinearNs2890 n} (Φ : Z₀.M ≃ₜ Z.M) (c : ComplexAnalyticNs64 n Z.M) : ComplexAnalyticNs64 n Z₀.M := Φ.toOpenPartialHomeomorph.trans c

def IsConvexMeasureEqPred210 {Z₀ Z : MatrixLinearNs2890 n} (Φ : Z₀.M ≃ₜ Z.M) : Prop := ∀ z : Z.M, IsDetLtPred (abs_le_of_sum_lem Φ (chartAt (E n) z))
def IsConvexMeasureEqPred214 {Z₀ Z : MatrixLinearNs2890 n} (Φ : Z₀.M ≃ₜ Z.M) : Prop := ∀ z : Z.M, IsDiffMemPred (abs_le_of_sum_lem Φ (chartAt (E n) z))

def IsConvexMeasureMemPred8 {G : ConvexMeasureNs1070 n V} {Z₀ Z : MatrixLinearNs2890 n} (K₀ : ArtinGaloisNs80 G Z₀) (K : ArtinGaloisNs80 G Z) (Φ : Z₀.M ≃ₜ Z.M) (e : K.S →L[ℂ] K₀.S) : Prop :=
  ∀ c, IsDetLtPred c → ∀ s, ∀ y ∈ c.target, G.rep (K₀.ι (e s)) (abs_le_of_sum_lem Φ c) y = G.rep (K.ι s) c y

def IsMatrixLinearDvdPred2 {Z₀ Z : MatrixLinearNs2890 n} (Φ : Z₀.M ≃ₜ Z.M) : Prop := ∃ η : Z₀.M → E n →L[ℝ] ℂ, ∀ x, ∃ (c₀ : ComplexAnalyticNs64 n Z₀.M)
  (c : ComplexAnalyticNs64 n Z.M) (val_fld_6330 θ : E n → Fin n → ℂ) (ψ : E n → ℂ), IsDiffMemPred c₀ ∧ IsDiffMemPred c ∧ x ∈ c₀.source ∧ Φ x ∈ c.source ∧
    IsConvexMeasureEventuallyPred24 (convexMeasureDef_610 Z₀.g c₀) val_fld_6330 (c₀ x) ∧ IsConvexMeasureEventuallyPred24 (convexMeasureDef_610 Z.g c) θ (c (Φ x)) ∧ ∀ᶠ y in 𝓝 (c₀ x), ContDiffAt ℝ ∞ ψ y ∧
      convexMeasureDef_870 η c₀ y = ∑ j, θ (c (Φ (c₀.symm y))) j • (mvpoly_poly_tot_deg_le_lem_236 j ∘L mvpoly_poly_eq_lem_4 c₀ (abs_le_of_sum_lem Φ c) y) - ∑ j, val_fld_6330 y j • mvpoly_poly_tot_deg_le_lem_236 j + fderiv ℝ ψ y

section MatrixLinearNs2602
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]

structure MatrixLinearNs82 (O : Set B) (Z : B → MatrixLinearNs2890 n) (Z₀ : MatrixLinearNs2890 n) (Φ : ∀ t : O, Z₀.M ≃ₜ (Z t).M)
    (μ : ∀ t, B → (Z t).M → E n →L[ℝ] E n) (𝓢 : Set (∀ t, (Z t).M → ℂ)) (D : Set (E n × B)) (c₀ : ComplexAnalyticNs64 n Z₀.M)
    (c : ∀ t : O, ComplexAnalyticNs64 n (Z t).M) (φ : E n × B → E n) : Prop where
  isOpen : IsOpen D
  sub : D ⊆ c₀.target ×ˢ O
  val_fld_474 : IsDiffMemPred c₀
  artin_galois_prop_lem_1672 : ∀ t, IsDiffMemPred (c t)
  smooth : ContDiffOn ℝ ∞ φ D
  holo : ∀ q ∈ D, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2
  det : ∀ q ∈ D, 0 < (fderiv ℝ (fun y => φ (y, q.2)) q.1).det
  eq : ∀ (t : O) y, (y, t.1) ∈ D → Φ t (c₀.symm y) ∈ (c t).source ∧ c t (Φ t (c₀.symm y)) = φ (y, t)
  metric : ∃ γ : E n × B → CoreArithmeticNs1920 n, ContinuousOn γ D ∧ ∀ (t : O) y, (y, t.1) ∈ D → convexMeasureDef_610 (Z t).g (c t) (φ (y, t)) = γ (y, t)
  derivCoeffSumDef : ∀ (t : O) y v, (y, t.1) ∈ D → ∃ X, norm_sum_le_lem X = norm_sum_le_lem (convexMeasureDef_224 (μ t v) (c t) (φ (y, t))) ∧
    X ∘L fderiv ℝ (fun y' => φ (y', t)) y = fderiv ℝ (fun y' => fderiv ℝ φ (y', t) (0, v)) y
  top : ∀ Ω ∈ 𝓢, ∃ F : E n × B → ℂ, ContDiffOn ℝ ∞ F D ∧ (∀ q ∈ D, DifferentiableAt ℂ (fun t => F (q.1, t)) q.2) ∧
    ∀ (t : O) y, (y, t.1) ∈ D → detDef_4 (Ω t) (c t) (φ (y, t)) = F (y, t)

structure ConvexMeasureStruct24 (O : Set B) (Z : B → MatrixLinearNs2890 n) (Z₀ : MatrixLinearNs2890 n) (Φ : ∀ t : O, Z₀.M ≃ₜ (Z t).M)
    (μ : ∀ t, B → (Z t).M → E n →L[ℝ] E n) (𝓢 : Set (∀ t, (Z t).M → ℂ)) : Prop where
  isOpen : IsOpen O
  loc : ∀ x : Z₀.M, ∀ s ∈ O, ∃ D c₀ c φ, MatrixLinearNs82 O Z Z₀ Φ μ 𝓢 D c₀ c φ ∧ x ∈ c₀.source ∧ (c₀ x, s) ∈ D
  cls : ∀ t, IsMatrixLinearDvdPred2 (Φ t)
  top : ∀ Ω ∈ 𝓢, ∀ t ∈ O, CoreArithmeticNs54 (n := n) (Ω t)

end MatrixLinearNs2602

def IsArtinGaloisEqPred414 (p : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (G : ConvexMeasureNs1070 n V) (Z : MatrixLinearNs2890 n) (_K : ArtinGaloisNs80 G Z), Prop) : Prop :=
  IsConvexMeasurePropPred8 fun n V _ _ _ G => ∀ (Z : MatrixLinearNs2890 n) (K : ArtinGaloisNs80 G Z), p n V G Z K

def IsConvexMeasureExistsPred136 : Prop := IsConvexMeasurePropPred8 fun n _ _ _ _ G => ∀ Z : MatrixLinearNs2890 n, Nonempty (ArtinGaloisNs80 G Z) ∧
  ∀ K : ArtinGaloisNs80 G Z, K.P.IsMatrixLinearExistsPred410 ∧ ∃ b : Fin K.artinGaloisDef_56 → Completion K.S, K.P.IsFrame b

def IsNormLePred : Prop := IsArtinGaloisEqPred414 fun n _ _ _ _ _ Z K => ∀ (r : ℕ) (b : Fin r → Completion K.S), K.P.IsFrame b →
  ∀ μ μ' : Z.M → E n →L[ℝ] E n, IsConvexMeasureExistsPred108 μ → IsConvexMeasureExistsPred108 μ' →
    (∀ a : ℂ, IsConvexMeasureExistsPred108 (a • μ + μ') ∧ K.sumDef_80 (a • μ + μ') = a • K.sumDef_80 μ + K.sumDef_80 μ') ∧
    (IsConvexMeasureExistsPred22 (μ - μ') → matrixLinearDef_1188 b (K.sumDef_80 μ) = matrixLinearDef_1188 b (K.sumDef_80 μ')) ∧
    ∀ c ≥ (0 : ℝ), (∀ x w, convexMeasureDef_628 (Z.g x) (norm_sum_le_lem (μ x) w) ≤ c ^ 2 * convexMeasureDef_628 (Z.g x) w) → ‖suppCoeffDef (matrixLinearDef_1188 b (K.sumDef_80 μ))‖ ^ 2 ≤ r * (n * c) ^ 2

def IsNormExistsPred84 : Prop := IsArtinGaloisEqPred414 fun n _ _ _ _ G Z K => ∀ (Z₀ : MatrixLinearNs2890 n) (K₀ : ArtinGaloisNs80 G Z₀) (Φ : Z₀.M ≃ₜ Z.M), IsConvexMeasureEqPred214 Φ →
  IsMatrixLinearDvdPred2 Φ → K.artinGaloisDef_56 = K₀.artinGaloisDef_56 ∧ ∀ (r r₀ : ℕ) (b : Fin r → Completion K.S) (b₀ : Fin r₀ → Completion K₀.S), K.P.IsFrame b →
    K₀.P.IsFrame b₀ → ∀ μ μ₀, (∀ x, ∃ c W, ConvexMeasureNs16 μ c W (Φ x) ∧ ConvexMeasureNs16 μ₀ (abs_le_of_sum_lem Φ c) W x) →
      ‖suppCoeffDef (matrixLinearDef_1188 b (K.sumDef_80 μ))‖ = ‖suppCoeffDef (matrixLinearDef_1188 b₀ (K₀.sumDef_80 μ₀))‖

def IsMatrixAbsExistsPred2 : Prop := IsArtinGaloisEqPred414 fun n _ _ _ _ G Z₀ K₀ => TensorLiouvilleStruct46 fun B _ _ _ => ∀ (O : Set B) (Z : B → MatrixLinearNs2890 n)
  (K : ∀ t, ArtinGaloisNs80 G (Z t)) Φ μ 𝓢, ConvexMeasureStruct24 O Z Z₀ Φ μ 𝓢 → (∀ t ∈ O, (K t).artinGaloisDef_56 = K₀.artinGaloisDef_56 ∧ ∀ v, IsConvexMeasureExistsPred108 (μ t v)) ∧
    ∀ (r : ℕ) (b : ∀ t, Fin r → Completion (K t).S), (∀ t ∈ O, (K t).P.IsFrame (b t)) →
      ∃ θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ, (∀ t ∈ O, ∀ v, θ t v = matrixLinearDef_1188 (b t) ((K t).sumDef_80 (μ t v))) ∧
        MatrixStruct64 n r O θ fun _ => {x | ∃ Ω ∈ 𝓢, x = fun t => co (b t) ((K t).top (Ω t))}

def IsConvexMeasureEqPred44 : Prop := IsArtinGaloisEqPred414 fun n _ _ _ _ _ Z K => ∀ (r : ℕ) (b : Fin r → Completion K.S), K.P.IsFrame b →
  ∀ (μ : Z.M → E n →L[ℝ] E n) (Ω : Z.M → ℂ), CoreArithmeticNs54 (n := n) Ω → (∀ x, Ω x ≠ 0) → matrixLinearDef_1188 b (K.sumDef_80 μ) = 0 →
    (∀ x, ∃ c W θ, ∃ φ : E n → ℂ, ConvexMeasureNs16 μ c W x ∧ IsConvexMeasureEventuallyPred24 (convexMeasureDef_610 Z.g c) θ (c x) ∧
      ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ φ y ∧ ∀ k, polynomialRingsDef_2 k φ y = ∑ j, W y j * convexMeasureDef_610 Z.g c y j k) →
    ∃ (w : Z.M → E n) (f : Z.M → ℂ), ∀ c x, IsDiffMemPred c → x ∈ c.source → ConvexMeasureNs16 μ c (convexMeasureDef_910 w c) x ∧
      ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) ∧ ∀ k, polynomialRingsDef_2 k (f ∘ c.symm) (c x) = ∑ j, convexMeasureDef_910 w c (c x) j * convexMeasureDef_610 Z.g c (c x) j k

def IsDetNormIntegralEqZeroPred : Prop := IsArtinGaloisEqPred414 fun n _ _ _ _ G Z K => ∀ Ω : Z.M → ℂ, CoreArithmeticNs54 (n := n) Ω →
  K.ι (K.top Ω) = (fun x => Ω x • G.top) ∧ K.d (K.top Ω) = 0 ∧ K.P.IsPolynomialRingsExistsPred102 (K.top Ω) = 0 ∧ K.P.T (K.top Ω) = (n : ℂ) • K.top Ω ∧
    ‖K.top Ω‖ ^ 2 = ∫ x, ‖Ω x‖ ^ 2 / (Z.g x).det.re ∂K.μ

end ProjectiveVarieties.CoreArithmeticNs3214
