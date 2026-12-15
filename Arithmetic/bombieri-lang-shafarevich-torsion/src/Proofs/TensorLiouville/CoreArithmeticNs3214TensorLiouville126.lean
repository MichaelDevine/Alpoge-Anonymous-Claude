import Proofs.ConvexMeasure.CoreArithmeticNs3214ComplexAnalyticNs64
import Proofs.ComplexAnalytic.ProjectiveVarietiesMvpolyPolyMvpoly

noncomputable section

open MvPolynomial Filter Topology Metric UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214

namespace ProjectiveVarieties.CoreArithmeticNs3214

variable {n N k : ℕ} {J : Type}

def tensorLiouvilleDef_126 (x y : E N) : ℂ := star x ⬝ᵥ y
def matrix_linear_iff_of_submodule_lem_24 (x : E N) : CoreArithmeticNs1920 N := Matrix.of fun i j => x i * star (x j) / tensorLiouvilleDef_126 x x

def tensorLiouvilleDef_162 (x u u' : E N) : ℂ := tensorLiouvilleDef_126 u' u / tensorLiouvilleDef_126 x x - tensorLiouvilleDef_126 x u * tensorLiouvilleDef_126 u' x / tensorLiouvilleDef_126 x x ^ 2

def derivDef (p : E n → E N) (y : E n) (j : Fin n) : E N := fderiv ℂ p y (Pi.single j 1)
def norm_ne_zero_of_deriv_inj_lem (p : E n → E N) (y : E n) : CoreArithmeticNs1920 n := Matrix.of fun j l => tensorLiouvilleDef_162 (p y) (derivDef p y j) (derivDef p y l)
def tensorLiouvilleDef_76 (p : E n → E N) (y : E n) (j : Fin n) : ℂ := tensorLiouvilleDef_126 (p y) (derivDef p y j) / tensorLiouvilleDef_126 (p y) (p y)
def tensorLiouvilleDef_46 (p Y : E n → E N) (y : E n) : E n := (fun l => tensorLiouvilleDef_162 (p y) (Y y) (derivDef p y l)) ᵥ* (norm_ne_zero_of_deriv_inj_lem p y)⁻¹

def IsDerivEqZeroPred8 (p : E n → E N) (y : E n) : Prop :=
  AnalyticAt ℂ p y ∧ ∀ (a : ℂ) (w : E n), a • p y + fderiv ℂ p y w = 0 → a = 0 ∧ w = 0

def derivSumDef_2 (G : J → MatrixLinearNs2040 N) (x w : E N) (j : J) : ℂ := ∑ i, eval x (pderiv i (G j)) * w i

section
variable {M : Type} [TopologicalSpace M]

def ConvexMeasureNs1122 (G : J → MatrixLinearNs2040 N) (ε : M → CoreArithmeticNs1920 N) (c : ComplexAnalyticNs64 n M) (p : E n → E N) (x : M) : Prop := x ∈ c.source ∧
  ∀ᶠ y in 𝓝 (c x), IsDerivEqZeroPred8 p y ∧ p y ∈ cone_2 G ∧ matrix_linear_iff_of_submodule_lem_24 (p y) = ε (c.symm y) ∧
    ∀ w, derivSumDef_2 G (p y) w = 0 ↔ ∃ (a : ℂ) (u : E n), w = a • p y + fderiv ℂ p y u

def IsTensorLiouvilleEventuallyPred4 (ε : M → CoreArithmeticNs1920 N) (c : ComplexAnalyticNs64 n M) (p : E n → E N) (x : M) : Prop :=
  x ∈ c.source ∧ ∀ᶠ y in 𝓝 (c x), IsDerivEqZeroPred8 p y ∧ matrix_linear_iff_of_submodule_lem_24 (p y) = ε (c.symm y)

def IsTensorLiouvilleEqPred68 (G : J → MatrixLinearNs2040 N) (ε : M → CoreArithmeticNs1920 N) : Prop := IsEmbedding ε ∧ Set.range ε = matrix_linear_iff_of_submodule_lem_24 '' cone_2 G

variable [ChartedSpace (E n) M]

def Loc (G ξ : J → MatrixLinearNs2040 N) (ε : M → CoreArithmeticNs1920 N) (c : ComplexAnalyticNs64 n M) (p Y : E n → E N) (x : M) : Prop := IsDiffMemPred c ∧ ConvexMeasureNs1122 G ε c p x ∧
  AnalyticAt ℂ Y (c x) ∧ ∀ᶠ y in 𝓝 (c x), ∀ j, derivSumDef_2 G (p y) (Y y) j + eval (p y) (ξ j) = 0

def IsTensorLiouvilleExistsPred34 (d : ℕ) (G ξ : J → MatrixLinearNs2040 N) (ε : M → CoreArithmeticNs1920 N) (μ : M → E n →L[ℝ] E n) : Prop := (∀ j, (ξ j).IsHomogeneous d) ∧
  (∀ (c : ComplexAnalyticNs64 n M) p x, IsDiffMemPred c → ConvexMeasureNs1122 G ε c p x → ∃ Y, Loc G ξ ε c p Y x) ∧
    ∀ (c : ComplexAnalyticNs64 n M) p Y x, Loc G ξ ε c p Y x → ConvexMeasureNs16 μ c (-tensorLiouvilleDef_46 p Y) x
end

structure MatrixLinearNs80 (d : ℕ) (G : J → MatrixLinearNs2040 N) (Z : MatrixLinearNs2890 n) (ε : Z.M → CoreArithmeticNs1920 N) : Prop where
  form : ∀ j, (G j).IsHomogeneous d
  lines : IsTensorLiouvilleEqPred68 G ε
  artin_galois_prop_lem_1672 : ∀ c : ComplexAnalyticNs64 n Z.M, IsDiffMemPred c ↔ ∀ x ∈ c.source, ∃ p, ConvexMeasureNs1122 G ε c p x
  metric : ∀ (c : ComplexAnalyticNs64 n Z.M) p x, IsDiffMemPred c → ConvexMeasureNs1122 G ε c p x → convexMeasureDef_610 Z.g c =ᶠ[𝓝 (c x)] norm_ne_zero_of_deriv_inj_lem p

structure MatrixLinearNs506 (G : E k → J → MatrixLinearNs2040 N) (Ω : Set (E N)) (D : Set (E n)) (O : Set (E k)) (l : E N) (L : E N →L[ℂ] E n)
    (P : E n × E k → E N) : Prop where
  val_fld_1310 : IsOpen Ω ∧ IsOpen D ∧ IsOpen O
  matrix_linear_eq_lem_6810 : AnalyticOnNhd ℂ P (D ×ˢ O)
  mem : ∀ y ∈ D, ∀ t ∈ O, P (y, t) ∈ cone_2 (G t) ∩ Ω ∧ tensorLiouvilleDef_126 l (P (y, t)) = 1 ∧ L (P (y, t)) = y ∧
    ∀ w, derivSumDef_2 (G t) (P (y, t)) w = 0 ↔ ∃ (a : ℂ) (u : E n), w = a • P (y, t) + fderiv ℂ (fun y' => P (y', t)) y u
  combinatorics_graph_eq_lem_462 : ∀ t ∈ O, ∀ z ∈ cone_2 (G t) ∩ Ω, tensorLiouvilleDef_126 l z = 1 → L z ∈ D ∧ P (L z, t) = z

def IsTensorLiouvillePropPred6 (q : ∀ (n N k d a b : ℕ) (J : Type) [Fintype J] (_U : Set (E k)) (_G : E k → J → MatrixLinearNs2040 N) (Z : E k → MatrixLinearNs2890 n)
    (_ε : ∀ t, (Z t).M → CoreArithmeticNs1920 N), Prop) : Prop := ∀ (n N k d a b : ℕ) (J : Type) [Fintype J] (U : Set (E k))
  (G : E k → J → MatrixLinearNs2040 N) (Z : E k → MatrixLinearNs2890 n) (ε : ∀ t, (Z t).M → CoreArithmeticNs1920 N), ProjectiveVarieties.ComplexAnalyticStruct8 n d a b U G →
    (∀ t ∈ U, MatrixLinearNs80 d (G t) (Z t) (ε t)) → q n N k d a b J U G Z ε

def IsDerivSumIffPred2 : Prop := ∀ (n N : ℕ) (p Y : E n → E N) (y : E n), IsDerivEqZeroPred8 p y → (∀ᶠ z in 𝓝 y, IsDerivEqZeroPred8 p z) ∧ (norm_ne_zero_of_deriv_inj_lem p y).PosDef ∧
  IsConvexMeasureEventuallyPred24 (norm_ne_zero_of_deriv_inj_lem p) (tensorLiouvilleDef_76 p) y ∧ (∀ w, convexMeasureDef_628 (norm_ne_zero_of_deriv_inj_lem p y) w = (tensorLiouvilleDef_162 (p y) (fderiv ℂ p y w) (fderiv ℂ p y w)).re) ∧
  (∀ w, tensorLiouvilleDef_46 p Y y = w ↔ ∀ u, tensorLiouvilleDef_162 (p y) (Y y - fderiv ℂ p y w) (fderiv ℂ p y u) = 0) ∧
  (ContDiffAt ℝ ∞ Y y → ContDiffAt ℝ ∞ (tensorLiouvilleDef_46 p Y) y) ∧ (AnalyticAt ℂ Y y →
    (∀ l, polynomialRingsDef_2 l (fun z => tensorLiouvilleDef_126 (p z) (Y z) / tensorLiouvilleDef_126 (p z) (p z)) y = ∑ j, tensorLiouvilleDef_46 p Y y j * norm_ne_zero_of_deriv_inj_lem p y j l) ∧
      ((∀ᶠ z in 𝓝 y, ∃ (a : ℂ) (u : E n), Y z = a • p z + fderiv ℂ p z u) → AnalyticAt ℂ (tensorLiouvilleDef_46 p Y) y)) ∧
  ∀ (p' Y' : E n → E N) (τ : E n → E n) (s : E n → ℂ) (a : ℂ), IsDerivEqZeroPred8 p' (τ y) → AnalyticAt ℂ τ y → AnalyticAt ℂ s y →
    (∀ᶠ z in 𝓝 y, p' (τ z) = s z • p z) → norm_ne_zero_of_deriv_inj_lem p y = pull (fderiv ℝ τ y) (norm_ne_zero_of_deriv_inj_lem p' (τ y)) ∧
      (Y' (τ y) = s y • Y y + a • p y → tensorLiouvilleDef_46 p' Y' (τ y) = fderiv ℝ τ y (tensorLiouvilleDef_46 p Y y))

def IsTensorLiouvilleEventuallyPred8 : Prop := ∀ (n N d : ℕ) (J M : Type) [TopologicalSpace M] (G : J → MatrixLinearNs2040 N) (ε : M → CoreArithmeticNs1920 N) (c c' : ComplexAnalyticNs64 n M)
  (p p' : E n → E N) (x : M), (ConvexMeasureNs1122 G ε c p x → IsTensorLiouvilleEventuallyPred4 ε c p x ∧ ∀ᶠ y in 𝓝 (c x), ConvexMeasureNs1122 G ε c p (c.symm y)) ∧
    (IsTensorLiouvilleEventuallyPred4 ε c p x → IsTensorLiouvilleEventuallyPred4 ε c' p' x → ((∀ j, (G j).IsHomogeneous d) → ConvexMeasureNs1122 G ε c' p' x → ConvexMeasureNs1122 G ε c p x) ∧
      AnalyticAt ℂ (c' ∘ c.symm) (c x) ∧ ∃ s : E n → ℂ, AnalyticAt ℂ s (c x) ∧
        ∀ᶠ y in 𝓝 (c x), s y ≠ 0 ∧ p' (c' (c.symm y)) = s y • p y)

def IsTensorLiouvilleEqPred4 : Prop := ∀ (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (f : E n → F) (y : E n), IsMatrixLinearEventuallyPred26 f y → AnalyticAt ℂ f y

def IsTensorLiouvilleExistsPred14 : Prop := ∀ (n N k d a b : ℕ) (J : Type) [Fintype J] (U : Set (E k)) (G : E k → J → MatrixLinearNs2040 N),
  ProjectiveVarieties.ComplexAnalyticStruct8 n d a b U G → ∀ s ∈ U, ∀ x ∈ cone_2 (G s), ∃ (Ω : Set (E N)) (D : Set (E n)) (O : Set (E k)) (l : E N)
    (L : E N →L[ℂ] E n) (P : E n × E k → E N), MatrixLinearNs506 G Ω D O l L P ∧ x ∈ Ω ∧ s ∈ O ∧ O ⊆ U ∧ tensorLiouvilleDef_126 l x = 1

def IsContExistsPred24 : Prop := ∀ (n N k d : ℕ) (J : Type) (G : E k → J → MatrixLinearNs2040 N) Ω (D : Set (E n)) O l L P, MatrixLinearNs506 G Ω D O l L P →
  D.Nonempty → ∃ A : Set (CoreArithmeticNs1920 N), IsOpen A ∧ ∃ f : CoreArithmeticNs1920 N → E n, ContinuousOn f A ∧ ∀ t ∈ O, (∀ j, (G t j).IsHomogeneous d) →
    ∀ (M : Type) [TopologicalSpace M] (ε : M → CoreArithmeticNs1920 N), IsTensorLiouvilleEqPred68 (G t) ε → ∃ c : ComplexAnalyticNs64 n M, c.target = D ∧ c.source = ε ⁻¹' A ∧
      ∀ x ∈ c.source, c x = f (ε x) ∧ ε x = matrix_linear_iff_of_submodule_lem_24 (P (c x, t)) ∧ ConvexMeasureNs1122 (G t) ε c (fun y => P (y, t)) x

def IsTensorLiouvilleExistsPred68 : Prop := ∀ (n N k d a b : ℕ) (J : Type) [Fintype J] (U : Set (E k)) (G : E k → J → MatrixLinearNs2040 N),
  ProjectiveVarieties.ComplexAnalyticStruct8 n d a b U G → ∀ s ∈ U, ∃ (Z : MatrixLinearNs2890 n) (ε : Z.M → CoreArithmeticNs1920 N), MatrixLinearNs80 d (G s) Z ε

def IsTensorLiouvilleEventuallyPred : Prop := ∀ (n : ℕ) (Z : MatrixLinearNs2890 n) (𝓦 : ComplexAnalyticNs64 n Z.M → (E n → E n) → Z.M → Prop),
  (∀ c W x, 𝓦 c W x → IsDiffMemPred c ∧ x ∈ c.source ∧ ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ W y ∧ 𝓦 c W (c.symm y)) →
  ((∀ c W c' W' x, 𝓦 c W x → 𝓦 c' W' x → IsMatrixLinearEventuallyPred26 (fun y => W' (c' (c.symm y)) - mvpoly_poly_eq_lem_4 c c' y (W y)) (c x)) →
    ∃ μ, ∀ c W x, 𝓦 c W x → ConvexMeasureNs16 μ c W x) ∧
  ((∀ c W c' W' x, 𝓦 c W x → 𝓦 c' W' x → W' (c' x) = mvpoly_poly_eq_lem_4 c c' (c x) (W (c x))) → ∀ μ μ',
    (∀ x, ∃ c W W', ConvexMeasureNs16 μ c W x ∧ ConvexMeasureNs16 μ' c W' x ∧ 𝓦 c (W - W') x) → IsConvexMeasureExistsPred22 (μ - μ'))

def IsTensorLiouvilleExistsPred46 : Prop := (∀ (n N d : ℕ) (J : Type) (G ξ : J → MatrixLinearNs2040 N) (Z : MatrixLinearNs2890 n) (ε : Z.M → CoreArithmeticNs1920 N), MatrixLinearNs80 d G Z ε →
    ((∀ j, (ξ j).IsHomogeneous d) → (∀ x, ∃ (c : ComplexAnalyticNs64 n Z.M), ∃ p Y, Loc G ξ ε c p Y x) → ∃ μ, IsTensorLiouvilleExistsPred34 (n := n) d G ξ ε μ) ∧
    IsTensorLiouvilleExistsPred34 (n := n) d G 0 ε 0 ∧ ∀ μ, IsTensorLiouvilleExistsPred34 (n := n) d G ξ ε μ → IsConvexMeasureExistsPred108 μ ∧ (∀ μ', IsTensorLiouvilleExistsPred34 d G ξ ε μ' → IsConvexMeasureExistsPred22 (μ - μ')) ∧
      ∀ (a : ℂ) val_fld_48 μ', IsTensorLiouvilleExistsPred34 d G val_fld_48 ε μ' → IsTensorLiouvilleExistsPred34 d G (a • ξ + val_fld_48) ε (a • μ + μ')) ∧
  IsTensorLiouvillePropPred6 fun n N k d _ _ _ _ U G Z ε => ∀ t ∈ U, ∀ v, (∃ μ, IsTensorLiouvilleExistsPred34 (n := n) d (G t) (derivCoeffSumDef d G t v) (ε t) μ) ∧
    ∀ (c : ComplexAnalyticNs64 n (Z t).M) (P : E n × E k → E N) x, IsDiffMemPred c → ConvexMeasureNs1122 (G t) (ε t) c (fun y => P (y, t)) x →
      AnalyticAt ℂ P (c x, t) → (∀ᶠ q in 𝓝 (c x, t), P q ∈ cone_2 (G q.2)) →
        Loc (G t) (derivCoeffSumDef d G t v) (ε t) c (fun y => P (y, t)) (fun y => fderiv ℂ P (y, t) (0, v)) x

def IsDiffDerivInjEventuallyPred2 : Prop := ∀ (n k : ℕ) (F : E n × E k × E n → E n) (y₀ : E n) (s : E k),
  (∀ᶠ q in 𝓝 (y₀, s, y₀), ContDiffAt ℝ ∞ F q ∧ DifferentiableAt ℂ (fun r => F (q.1, r)) q.2) → (∀ᶠ y in 𝓝 y₀, F (y, s, y) = 0) →
  Function.Injective (fderiv ℝ (fun y' => F (y₀, s, y')) y₀) → ∃ (D : Set (E n × E k)) (D' : Set (E n))
    (φ : E n × E k → E n), IsOpen D ∧ IsOpen D' ∧ (y₀, s) ∈ D ∧ φ (y₀, s) = y₀ ∧ ContDiffOn ℝ ∞ φ D ∧
      (∀ q ∈ D, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2 ∧ 0 < (fderiv ℝ (fun y => φ (y, q.2)) q.1).det ∧ φ q ∈ D' ∧
        ∀ y' ∈ D', F (q.1, q.2, y') = 0 ↔ y' = φ q) ∧ Set.InjOn (fun q => (φ q, q.2)) D ∧
      𝓝 (y₀, s) ≤ Filter.map (fun q => (φ q, q.2)) (𝓝 (y₀, s))

def CompactStruct : Prop := ∀ (X B : Type) [MetricSpace X] [TopologicalSpace B] (M : B → Set X) (R : X → X → Prop) (s : B),
  IsCompact (M s) → (∀ A, IsOpen A → M s ⊆ A → ∀ᶠ t in 𝓝 s, M t ⊆ A) →
  (∀ x₀ ∈ M s, (∃ A ∈ 𝓝 x₀, ∀ᶠ t in 𝓝 s, ∀ x ∈ M s ∩ A, ∀ x' ∈ M s ∩ A, ∀ z ∈ M t ∩ A, ∀ z' ∈ M t ∩ A,
      R x z → R x' z' → (x = x' ↔ z = z')) ∧ ∀ A ∈ 𝓝 x₀, ∃ A' ∈ 𝓝 x₀, ∀ᶠ t in 𝓝 s,
    (∀ x ∈ M s ∩ A', ∃ z ∈ M t ∩ A, R x z) ∧ ∀ z ∈ M t ∩ A', ∃ x ∈ M s ∩ A, R x z) →
  ∃ δ > (0 : ℝ), ∀ᶠ t in 𝓝 s, (∀ x ∈ M s, ∃! z, z ∈ M t ∧ dist x z < δ ∧ R x z) ∧
    ∀ z ∈ M t, ∃! x, x ∈ M s ∧ dist x z < δ ∧ R x z

structure TensorLiouvilleStruct32 (G : E k → J → MatrixLinearNs2040 N) (O : Set (E k)) (Z : E k → MatrixLinearNs2890 n) (ε : ∀ t, (Z t).M → CoreArithmeticNs1920 N) (s : E k)
    (Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M) (D : Set (E n × E k)) (c₀ : ComplexAnalyticNs64 n (Z s).M) (c : ∀ t : O, ComplexAnalyticNs64 n (Z t).M)
    (φ : E n × E k → E n) (P : E n × E k → E N) : Prop where
  isOpen : IsOpen D
  sub : D ⊆ c₀.target ×ˢ O
  val_fld_474 : IsDiffMemPred c₀
  artin_galois_prop_lem_1672 : ∀ t, IsDiffMemPred (c t)
  smooth : ContDiffOn ℝ ∞ φ D
  holo : ∀ q ∈ D, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2
  det : ∀ q ∈ D, 0 < (fderiv ℝ (fun y => φ (y, q.2)) q.1).det
  eq : ∀ (t : O) y, (y, t.1) ∈ D → c t (Φ t (c₀.symm y)) = φ (y, t) ∧
    ConvexMeasureNs1122 (G t) (ε t) (c t) (fun y' => P (y', t)) (Φ t (c₀.symm y)) ∧ ConvexMeasureNs1122 (G s) (ε s) c₀ (fun y' => P (y', s)) (c₀.symm y) ∧
    AnalyticAt ℂ P (φ (y, t), t) ∧ (∀ᶠ q in 𝓝 (φ (y, t), t.1), P q ∈ cone_2 (G q.2)) ∧ tensorLiouvilleDef_126 (P (y, s)) (P (φ (y, t), t)) ≠ 0

def IsTensorLiouvilleExistsPred18 : Prop := IsTensorLiouvillePropPred6 fun _ _ k _ _ _ _ _ U G Z ε => ∀ s ∈ U, ∃ O : Set (E k), IsOpen O ∧ s ∈ O ∧ O ⊆ U ∧
  ∃ Φ, ∀ x, ∀ t ∈ O, ∃ D c₀ c φ P, TensorLiouvilleStruct32 G O Z ε s Φ D c₀ c φ P ∧ x ∈ c₀.source ∧ (c₀ x, t) ∈ D

def IsTensorLiouvilleEventuallyPred6 : Prop := ∀ (n N d : ℕ) (J : Type) (G₀ G : J → MatrixLinearNs2040 N) (Z₀ Z : MatrixLinearNs2890 n) (ε₀ : Z₀.M → CoreArithmeticNs1920 N) (ε : Z.M → CoreArithmeticNs1920 N)
  (Φ : Z₀.M ≃ₜ Z.M) (g : CoreArithmeticNs1920 N), MatrixLinearNs80 d G₀ Z₀ ε₀ → MatrixLinearNs80 d G Z ε → (∀ x, ∃ (c₀ : ComplexAnalyticNs64 n Z₀.M) (c : ComplexAnalyticNs64 n Z.M), ∃ p₀ p,
    IsDiffMemPred c₀ ∧ IsDiffMemPred c ∧ ConvexMeasureNs1122 G₀ ε₀ c₀ p₀ x ∧ ConvexMeasureNs1122 G ε c p (Φ x) ∧ tensorLiouvilleDef_126 (g *ᵥ p₀ (c₀ x)) (p (c (Φ x))) ≠ 0 ∧
      ∀ᶠ y in 𝓝 (c₀ x), ContDiffAt ℝ ∞ (c ∘ Φ ∘ c₀.symm) y) → IsMatrixLinearDvdPred2 Φ

def IsTensorLiouvilleExistsPred60 : Prop := IsTensorLiouvillePropPred6 fun n _ k d _ _ _ _ U G Z ε => ∀ s ∈ U, ∃ O : Set (E k), s ∈ O ∧ O ⊆ U ∧
  ∃ Φ μ', ConvexMeasureStruct24 O Z (Z s) Φ μ' ∅ ∧ ∀ t ∈ O, ∀ v μ, IsTensorLiouvilleExistsPred34 (n := n) d (G t) (derivCoeffSumDef d G t v) (ε t) μ → IsConvexMeasureExistsPred22 (μ' t v - μ)

def IsDetIffPred : Prop := ∀ (n N d : ℕ) (J : Type) (G₀ G : J → MatrixLinearNs2040 N) (Z₀ Z : MatrixLinearNs2890 n) (ε₀ : Z₀.M → CoreArithmeticNs1920 N) (ε : Z.M → CoreArithmeticNs1920 N)
  (g : CoreArithmeticNs1920 N), MatrixLinearNs80 d G₀ Z₀ ε₀ → MatrixLinearNs80 d G Z ε → g.det ≠ 0 → (∀ x, x ∈ cone_2 G₀ ↔ g *ᵥ x ∈ cone_2 G) →
    ∃ Φ : Z₀.M ≃ₜ Z.M, IsConvexMeasureEqPred214 Φ ∧ IsMatrixLinearDvdPred2 Φ ∧ ∀ (c : ComplexAnalyticNs64 n Z.M), (IsDiffMemPred c ↔ IsDiffMemPred (abs_le_of_sum_lem Φ c)) ∧
      ∀ p x, ConvexMeasureNs1122 G₀ ε₀ (abs_le_of_sum_lem Φ c) p x ↔ ConvexMeasureNs1122 G ε c (fun y => g *ᵥ p y) (Φ x)

def IsAnalyticDetIffPred2 : Prop := IsTensorLiouvillePropPred6 fun n N k d a b J _ U G Z ε => ∀ (G' : E k → J → MatrixLinearNs2040 N) (g : E k → CoreArithmeticNs1920 N) (t v : E k) (Z' : MatrixLinearNs2890 n)
  (ε' : Z'.M → CoreArithmeticNs1920 N) μ μ', ProjectiveVarieties.ComplexAnalyticStruct8 n d a b U G' → (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
  (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ cone_2 (G' y) ↔ g y *ᵥ x ∈ cone_2 (G y)) → t ∈ U → MatrixLinearNs80 d (G' t) Z' ε' →
  IsTensorLiouvilleExistsPred34 d (G t) (derivCoeffSumDef d G t v) (ε t) μ → IsTensorLiouvilleExistsPred34 d (G' t) (derivCoeffSumDef d G' t v) ε' μ' → ∃ (Φ : Z'.M ≃ₜ (Z t).M) (μ₀ : _),
    IsConvexMeasureEqPred214 Φ ∧ IsMatrixLinearDvdPred2 Φ ∧ (∀ x, ∃ c W, ConvexMeasureNs16 μ c W (Φ x) ∧ ConvexMeasureNs16 μ₀ (abs_le_of_sum_lem Φ c) W x) ∧ IsConvexMeasureExistsPred22 (μ₀ - μ')

def IsDerivEqPred16 : Prop := ∀ (n N : ℕ) (p Y : E n → E N) (y u u' : E n), IsDerivEqZeroPred8 p y → AnalyticAt ℂ Y y →
  tensorLiouvilleDef_162 (p y) (fderiv ℂ p y (norm_sum_le_lem (fderiv ℝ (tensorLiouvilleDef_46 p Y) y) u)) (fderiv ℂ p y u') =
    tensorLiouvilleDef_162 (p y) (Y y - fderiv ℂ p y (tensorLiouvilleDef_46 p Y y)) (fderiv ℂ (fun z => fderiv ℂ p z u') y u)

def IsCoeffNormExistsPred2 : Prop := ∀ n N d : ℕ, ∃ (B : ℝ) (e : ℕ), 0 ≤ B ∧ ∀ (J : Type) (G ξ : J → MatrixLinearNs2040 N) (Z : MatrixLinearNs2890 n) (ε : Z.M → CoreArithmeticNs1920 N) μ
  (R ρ : ℝ), MatrixLinearNs80 d G Z ε → IsTensorLiouvilleExistsPred34 d G ξ ε μ → 1 ≤ R → 0 < ρ → (∀ j α, ‖(G j).coeff α‖ ≤ R ∧ ‖(ξ j).coeff α‖ ≤ 1) →
  (∀ x ∈ cone_2 G, ‖x‖ = 1 → ∃ (ι : Fin (N - (n + 1)) → J) (κ : Fin (N - (n + 1)) → Fin N), ρ ≤ ‖eval x (mvpolyPolyMvpolyDef G ι κ)‖) →
    ∀ x w, convexMeasureDef_628 (Z.g x) (norm_sum_le_lem (μ x) w) ≤ (B * R ^ e / ρ ^ 2) ^ 2 * convexMeasureDef_628 (Z.g x) w

def IsIdealExistsPred6 : Prop := ∀ (n N d e : ℕ) (J : Type) (G : J → MatrixLinearNs2040 N) (Z : MatrixLinearNs2890 n) (ε : Z.M → CoreArithmeticNs1920 N) γ, MatrixLinearNs80 d G Z ε →
  WittSubspaceNs614 n 1 0 e (Ideal.span (Set.range G)) γ → ∃ Ω : Z.M → ℂ, CoreArithmeticNs54 (n := n) Ω ∧ ∀ x, Ω x ≠ 0

def matrixLinearDef_1530 : Prop := IsTensorLiouvillePropPred6 fun n N _ d _ _ J _ U G Z ε => ∀ t ∈ U, ∀ (ξ : J → MatrixLinearNs2040 N) μ (w : (Z t).M → E n)
  (f : (Z t).M → ℂ), IsTensorLiouvilleExistsPred34 d (G t) ξ (ε t) μ → (∀ c x, IsDiffMemPred c → x ∈ c.source → ConvexMeasureNs16 μ c (convexMeasureDef_910 w c) x ∧
    ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) ∧ ∀ l, polynomialRingsDef_2 l (f ∘ c.symm) (c x) = ∑ j, convexMeasureDef_910 w c (c x) j * convexMeasureDef_610 (Z t).g c (c x) j l) →
  ∃ Y : Fin N → (Fin N → ℂ) → ℂ, (∀ i, IsComplexAnalyticEventuallyPred6 (cone_2 (G t)) (Y i)) ∧ ∀ x ∈ cone_2 (G t),
    (∀ i (a : ℂ), a ≠ 0 → Y i (a • x) = a * Y i x) ∧ ∀ j, ∑ i, eval x (pderiv i (G t j)) * Y i x = eval x (ξ j)

def CoreArithmeticNs218 (n d : ℕ) (θ : ConvexMeasureNs86 N J) : Prop := ∃ (m : ℕ) (Γ : ConvexMeasureNs1070 n (Fin m → ℂ)) (Z : (J → MatrixLinearNs2040 N) → MatrixLinearNs2890 n)
  (ε : ∀ G, (Z G).M → CoreArithmeticNs1920 N) (K : ∀ G, ArtinGaloisNs80 Γ (Z G)), ∀ G, (∃ (Z' : MatrixLinearNs2890 n) (ε' : Z'.M → CoreArithmeticNs1920 N), MatrixLinearNs80 d G Z' ε') →
    MatrixLinearNs80 d G (Z G) (ε G) ∧ ∀ r, (K G).artinGaloisDef_56 = r → ∃ (b : Fin r → Completion (K G).S)
      (ι : EuclideanSpace ℂ (Fin r × Fin r) →ₗᵢ[ℂ] ComplexAnalyticStruct16), (K G).P.IsFrame b ∧
        ∀ ξ μ, IsTensorLiouvilleExistsPred34 d G ξ (ε G) μ → θ G ξ = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (suppCoeffDef (matrixLinearDef_1188 b ((K G).sumDef_80 μ)))

def IsTensorLiouvilleEqPred44 (q : ∀ (n N d : ℕ) (J : Type) [Fintype J] (h_step_hyp_13814 : ConvexMeasureNs86 N J), Prop) : Prop :=
  ∀ (n N d : ℕ) (J : Type) [Fintype J] (θ : ConvexMeasureNs86 N J), CoreArithmeticNs218 n d θ → q n N d J θ

def IsTensorLiouvilleExistsPred62 : Prop := ∀ (n N d : ℕ) (J : Type), ∃ θ : ConvexMeasureNs86 N J, CoreArithmeticNs218 n d θ

def IsMatrixExistsPred158 : Prop := IsTensorLiouvilleEqPred44 fun n _ d _ _ θ => ∀ (k a b : ℕ) (U : Set (E k)) G, ProjectiveVarieties.ComplexAnalyticStruct8 n d a b U G → ∀ s ∈ U,
  ∃ (r : ℕ) (O : Set (E k)) (θ' : E k → E k →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (𝓗 : _), s ∈ O ∧ MatrixStruct64 n r O θ' 𝓗 ∧
    ∀ t ∈ O, ∀ v w, ⟪mvpolyPolyDef_720 d θ G t v, mvpolyPolyDef_720 d θ G t w⟫_ℂ = (r : ℂ)⁻¹ * ⟪suppCoeffDef (θ' t v), suppCoeffDef (θ' t w)⟫_ℂ

def IsTensorLiouvilleExistsPred54 : Prop := IsTensorLiouvilleEqPred44 fun n _ d _ _ θ => ∀ a b, ∃ c, ProjectiveVarieties.ContSuppStruct n d a b c θ

def IsTensorLiouvilleEqPred42 : Prop := IsTensorLiouvilleEqPred44 fun n _ d _ _ θ => IsDerivSumExistsPred n d 1 0 θ

structure TensorLiouvilleNs78 : Prop where
  MatrixLinearNs766 : IsDerivSumIffPred2
  PolynomialRingsNs1846 : IsTensorLiouvilleEventuallyPred8
  PolynomialRingsNs1210 : IsTensorLiouvilleExistsPred14
  PolynomialRingsNs1130 : IsContExistsPred24
  PolynomialRingsNs1896 : IsTensorLiouvilleEqPred4 → IsDerivSumIffPred2 → IsTensorLiouvilleEventuallyPred8 → IsTensorLiouvilleExistsPred14 → IsContExistsPred24 → IsTensorLiouvilleExistsPred68
  SchemesCurvesNs568 : IsTensorLiouvilleEqPred4 → IsTensorLiouvilleEventuallyPred
  MatrixLinearNs2568 : IsDerivSumIffPred2 → IsTensorLiouvilleEventuallyPred8 → IsTensorLiouvilleExistsPred14 → IsContExistsPred24 → IsTensorLiouvilleEventuallyPred → IsTensorLiouvilleExistsPred46
  PolynomialRingsNs2004 : IsDiffDerivInjEventuallyPred2
  MatrixLinearNs150 : CompactStruct
  PolynomialRingsNs898 : IsDerivSumIffPred2 → IsTensorLiouvilleEventuallyPred8 → IsTensorLiouvilleExistsPred14 → IsContExistsPred24 → IsDiffDerivInjEventuallyPred2 → CompactStruct → IsTensorLiouvilleExistsPred18
  CoreArithmeticNs1658 : IsDerivSumIffPred2 → IsTensorLiouvilleEventuallyPred8 → IsTensorLiouvilleEventuallyPred6
  CoreArithmeticNs3748 : IsDerivSumIffPred2 → IsTensorLiouvilleEventuallyPred8 → IsTensorLiouvilleEventuallyPred → IsTensorLiouvilleExistsPred46 → IsTensorLiouvilleExistsPred18 → IsTensorLiouvilleEventuallyPred6 → IsTensorLiouvilleExistsPred60
  CoreArithmeticNs560 : IsTensorLiouvilleEventuallyPred8 → IsTensorLiouvilleEventuallyPred6 → IsDetIffPred
  PolynomialRingsNs1272 : IsDerivSumIffPred2 → IsTensorLiouvilleEventuallyPred8 → IsTensorLiouvilleExistsPred14 → IsContExistsPred24 → IsTensorLiouvilleEventuallyPred → IsTensorLiouvilleExistsPred46 → IsDetIffPred → IsAnalyticDetIffPred2
  CoreArithmeticNs3178 : IsDerivSumIffPred2 → IsDerivEqPred16
  MatrixLinearNs924 : IsDerivSumIffPred2 → IsDerivEqPred16 → IsCoeffNormExistsPred2
  MatrixLinearNs2286 : IsTensorLiouvilleEventuallyPred8 → IsIdealExistsPred6
  PolynomialRingsNs804 : IsTensorLiouvilleEqPred4 → IsDerivSumIffPred2 → IsTensorLiouvilleEventuallyPred8 → IsTensorLiouvilleExistsPred14 → IsContExistsPred24 → matrixLinearDef_1530
  PolynomialRingsNs1678 : IsConvexMeasureExistsPred104 → IsConvexMeasureExistsPred136 → IsNormLePred → IsTensorLiouvilleExistsPred46 → IsTensorLiouvilleExistsPred62
  val_fld_6394 : IsNormLePred → IsMatrixAbsExistsPred2 → IsTensorLiouvilleExistsPred68 → IsTensorLiouvilleExistsPred46 → IsTensorLiouvilleExistsPred60 → IsMatrixExistsPred158
  MatrixLinearNs2638 : IsNormLePred → IsNormExistsPred84 → IsContAbsMemPred2 → IsSubmoduleDerivLtPred → IsTensorLiouvilleExistsPred68 → IsTensorLiouvilleExistsPred46 → IsAnalyticDetIffPred2 → IsCoeffNormExistsPred2 → IsMatrixExistsPred158 → IsTensorLiouvilleExistsPred54
  TensorLiouvilleNs134 : IsConvexMeasureEqPred44 → IsDerivSumIffPred2 → IsTensorLiouvilleExistsPred68 → IsTensorLiouvilleExistsPred46 → IsIdealExistsPred6 → matrixLinearDef_1530 → IsTensorLiouvilleEqPred42
  CoreArithmeticNs3034 : IsTensorLiouvilleEqPred4

theorem TensorLiouvilleNs78.artinGaloisDef_8 (R : TensorLiouvilleNs78) (ge : IsConvexMeasureExistsPred104) (hg : IsContAbsMemPred2) (mvpoly_poly_ideal_mem_lem_34 : IsSubmoduleDerivLtPred) (om : IsConvexMeasureExistsPred136)
    (of : IsNormLePred) (sum_mem_lem_736 : IsNormExistsPred84) (h_step_hyp_15438 : IsMatrixAbsExistsPred2) (core_arithmetic_prop_lem_698 : IsConvexMeasureEqPred44) : ProjectiveVarieties.MatrixLinearNs206 1 0 := by
  intro N n d J _
  have h_step_hyp_2702 := R.CoreArithmeticNs3034
  have co := R.SchemesCurvesNs568 h_step_hyp_2702
  have combinatorics_graph_eq_lem_5482 := R.PolynomialRingsNs1896 h_step_hyp_2702 R.MatrixLinearNs766 R.PolynomialRingsNs1846 R.PolynomialRingsNs1210 R.PolynomialRingsNs1130
  have polynomial_rings_eq_lem_1228 := R.MatrixLinearNs2568 R.MatrixLinearNs766 R.PolynomialRingsNs1846 R.PolynomialRingsNs1210 R.PolynomialRingsNs1130 co
  have cl := R.CoreArithmeticNs1658 R.MatrixLinearNs766 R.PolynomialRingsNs1846
  obtain ⟨θ, hθ⟩ := R.PolynomialRingsNs1678 ge om of polynomial_rings_eq_lem_1228 n N d J
  obtain ⟨c, hc⟩ := R.MatrixLinearNs2638 of sum_mem_lem_736 hg mvpoly_poly_ideal_mem_lem_34 combinatorics_graph_eq_lem_5482 polynomial_rings_eq_lem_1228 (R.PolynomialRingsNs1272 R.MatrixLinearNs766 R.PolynomialRingsNs1846 R.PolynomialRingsNs1210 R.PolynomialRingsNs1130 co polynomial_rings_eq_lem_1228 (R.CoreArithmeticNs560 R.PolynomialRingsNs1846 cl)) (R.MatrixLinearNs924 R.MatrixLinearNs766 (R.CoreArithmeticNs3178 R.MatrixLinearNs766))
    (R.val_fld_6394 of h_step_hyp_15438 combinatorics_graph_eq_lem_5482 polynomial_rings_eq_lem_1228 (R.CoreArithmeticNs3748 R.MatrixLinearNs766 R.PolynomialRingsNs1846 co polynomial_rings_eq_lem_1228 (R.PolynomialRingsNs898 R.MatrixLinearNs766 R.PolynomialRingsNs1846 R.PolynomialRingsNs1210 R.PolynomialRingsNs1130 R.PolynomialRingsNs2004 R.MatrixLinearNs150) cl)) n N d J θ hθ 1 0
  exact ⟨c, θ, hc, R.TensorLiouvilleNs134 core_arithmetic_prop_lem_698 R.MatrixLinearNs766 combinatorics_graph_eq_lem_5482 polynomial_rings_eq_lem_1228 (R.MatrixLinearNs2286 R.PolynomialRingsNs1846) (R.PolynomialRingsNs804 h_step_hyp_2702 R.MatrixLinearNs766 R.PolynomialRingsNs1846 R.PolynomialRingsNs1210 R.PolynomialRingsNs1130) n N d J θ hθ⟩

end ProjectiveVarieties.CoreArithmeticNs3214
