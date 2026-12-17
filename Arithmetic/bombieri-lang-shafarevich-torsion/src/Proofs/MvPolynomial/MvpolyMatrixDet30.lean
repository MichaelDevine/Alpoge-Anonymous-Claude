import Proofs.Measure.MeasurableMeasureIntegral18
import Proofs.MvPolynomial.MvpolyMatrixDet25

noncomputable section

open MvPolynomial Filter Topology Metric UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open aux_sym_4033 aux_sym_4033.aux_sym_8701

namespace aux_sym_7646.aux_sym_8701

variable {n N k : ℕ} {J : Type}

def aux_sym_6129 (x y : E N) : ℂ := star x ⬝ᵥ y
def aux_sym_3763 (x : E N) : aux_sym_5046 N := Matrix.of fun i j => x i * star (x j) / aux_sym_6129 x x

def complexDef_530 (x u u' : E N) : ℂ := aux_sym_6129 u' u / aux_sym_6129 x x - aux_sym_6129 x u * aux_sym_6129 u' x / aux_sym_6129 x x ^ 2

def aux_decl_36 (p : E n → E N) (y : E n) (j : Fin n) : E N := fderiv ℂ p y (Pi.single j 1)
def aux_sym_98 (p : E n → E N) (y : E n) : aux_sym_5046 n := Matrix.of fun j l => complexDef_530 (p y) (aux_decl_36 p y j) (aux_decl_36 p y l)
def aux_sym_3103 (p : E n → E N) (y : E n) (j : Fin n) : ℂ := aux_sym_6129 (p y) (aux_decl_36 p y j) / aux_sym_6129 (p y) (p y)
def aux_decl_538 (p Y : E n → E N) (y : E n) : E n := (fun l => complexDef_530 (p y) (Y y) (aux_decl_36 p y l)) ᵥ* (aux_sym_98 p y)⁻¹

def auxDef_8270 (p : E n → E N) (y : E n) : Prop :=
  AnalyticAt ℂ p y ∧ ∀ (a : ℂ) (w : E n), a • p y + fderiv ℂ p y w = 0 → a = 0 ∧ w = 0

def aux_sym_3888 (G : J → aux_sym_7951 N) (x w : E N) (j : J) : ℂ := ∑ i, eval x (pderiv i (G j)) * w i

section
variable {M : Type} [TopologicalSpace M]

def aux_sym_5591 (G : J → aux_sym_7951 N) (ε : M → aux_sym_5046 N) (c : AuxStruct121 n M) (p : E n → E N) (x : M) : Prop := x ∈ c.source ∧
  ∀ᶠ y in 𝓝 (c x), auxDef_8270 p y ∧ p y ∈ aux_decl_194 G ∧ aux_sym_3763 (p y) = ε (c.symm y) ∧
    ∀ w, aux_sym_3888 G (p y) w = 0 ↔ ∃ (a : ℂ) (u : E n), w = a • p y + fderiv ℂ p y u

def eventuallyNhdsDef_5 (ε : M → aux_sym_5046 N) (c : AuxStruct121 n M) (p : E n → E N) (x : M) : Prop :=
  x ∈ c.source ∧ ∀ᶠ y in 𝓝 (c x), auxDef_8270 p y ∧ aux_sym_3763 (p y) = ε (c.symm y)

def auxDef_11902 (G : J → aux_sym_7951 N) (ε : M → aux_sym_5046 N) : Prop := IsEmbedding ε ∧ Set.range ε = aux_sym_3763 '' aux_decl_194 G

variable [ChartedSpace (E n) M]

def Loc (G ξ : J → aux_sym_7951 N) (ε : M → aux_sym_5046 N) (c : AuxStruct121 n M) (p Y : E n → E N) (x : M) : Prop := complexDerivDef_28 c ∧ aux_sym_5591 G ε c p x ∧
  AnalyticAt ℂ Y (c x) ∧ ∀ᶠ y in 𝓝 (c x), ∀ j, aux_sym_3888 G (p y) (Y y) j + eval (p y) (ξ j) = 0

def auxDef_6963 (d : ℕ) (G ξ : J → aux_sym_7951 N) (ε : M → aux_sym_5046 N) (μ : M → E n →L[ℝ] E n) : Prop := (∀ j, (ξ j).IsHomogeneous d) ∧
  (∀ (c : AuxStruct121 n M) p x, complexDerivDef_28 c → aux_sym_5591 G ε c p x → ∃ Y, Loc G ξ ε c p Y x) ∧
    ∀ (c : AuxStruct121 n M) p Y x, Loc G ξ ε c p Y x → aux_sym_57 μ c (-aux_decl_538 p Y) x
end

structure AuxNs244 (d : ℕ) (G : J → aux_sym_7951 N) (Z : AuxNs6851 n) (ε : Z.M → aux_sym_5046 N) : Prop where
  form : ∀ j, (G j).IsHomogeneous d
  lines : auxDef_11902 G ε
  aux_sym_5811 : ∀ c : AuxStruct121 n Z.M, complexDerivDef_28 c ↔ ∀ x ∈ c.source, ∃ p, aux_sym_5591 G ε c p x
  metric : ∀ (c : AuxStruct121 n Z.M) p x, complexDerivDef_28 c → aux_sym_5591 G ε c p x → auxDef_9352 Z.g c =ᶠ[𝓝 (c x)] aux_sym_98 p

structure AuxNs1349 (G : E k → J → aux_sym_7951 N) (Ω : Set (E N)) (D : Set (E n)) (O : Set (E k)) (l : E N) (L : E N →L[ℂ] E n)
    (P : E n × E k → E N) : Prop where
  fld_601 : IsOpen Ω ∧ IsOpen D ∧ IsOpen O
  aux_sym_5420 : AnalyticOnNhd ℂ P (D ×ˢ O)
  mem : ∀ y ∈ D, ∀ t ∈ O, P (y, t) ∈ aux_decl_194 (G t) ∩ Ω ∧ aux_sym_6129 l (P (y, t)) = 1 ∧ L (P (y, t)) = y ∧
    ∀ w, aux_sym_3888 (G t) (P (y, t)) w = 0 ↔ ∃ (a : ℂ) (u : E n), w = a • P (y, t) + fderiv ℂ (fun y' => P (y', t)) y u
  aux_sym_1139 : ∀ t ∈ O, ∀ z ∈ aux_decl_194 (G t) ∩ Ω, aux_sym_6129 l z = 1 → L z ∈ D ∧ P (L z, t) = z

def auxDef_9181 (q : ∀ (n N k d a b : ℕ) (J : Type) [Fintype J] (_U : Set (E k)) (_G : E k → J → aux_sym_7951 N) (Z : E k → AuxNs6851 n)
    (_ε : ∀ t, (Z t).M → aux_sym_5046 N), Prop) : Prop := ∀ (n N k d a b : ℕ) (J : Type) [Fintype J] (U : Set (E k))
  (G : E k → J → aux_sym_7951 N) (Z : E k → AuxNs6851 n) (ε : ∀ t, (Z t).M → aux_sym_5046 N), aux_sym_7646.aux_decl_738 n d a b U G →
    (∀ t ∈ U, AuxNs244 d (G t) (Z t) (ε t)) → q n N k d a b J U G Z ε

def complexAnalyticDerivDef_6 : Prop := ∀ (n N : ℕ) (p Y : E n → E N) (y : E n), auxDef_8270 p y → (∀ᶠ z in 𝓝 y, auxDef_8270 p z) ∧ (aux_sym_98 p y).PosDef ∧
  complexEventuallyNhdsDef_26 (aux_sym_98 p) (aux_sym_3103 p) y ∧ (∀ w, auxDef_9734 (aux_sym_98 p y) w = (complexDef_530 (p y) (fderiv ℂ p y w) (fderiv ℂ p y w)).re) ∧
  (∀ w, aux_decl_538 p Y y = w ↔ ∀ u, complexDef_530 (p y) (Y y - fderiv ℂ p y w) (fderiv ℂ p y u) = 0) ∧
  (ContDiffAt ℝ ∞ Y y → ContDiffAt ℝ ∞ (aux_decl_538 p Y) y) ∧ (AnalyticAt ℂ Y y →
    (∀ l, aux_decl_11 l (fun z => aux_sym_6129 (p z) (Y z) / aux_sym_6129 (p z) (p z)) y = ∑ j, aux_decl_538 p Y y j * aux_sym_98 p y j l) ∧
      ((∀ᶠ z in 𝓝 y, ∃ (a : ℂ) (u : E n), Y z = a • p z + fderiv ℂ p z u) → AnalyticAt ℂ (aux_decl_538 p Y) y)) ∧
  ∀ (p' Y' : E n → E N) (τ : E n → E n) (s : E n → ℂ) (a : ℂ), auxDef_8270 p' (τ y) → AnalyticAt ℂ τ y → AnalyticAt ℂ s y →
    (∀ᶠ z in 𝓝 y, p' (τ z) = s z • p z) → aux_sym_98 p y = pull (fderiv ℝ τ y) (aux_sym_98 p' (τ y)) ∧
      (Y' (τ y) = s y • Y y + a • p y → aux_decl_538 p' Y' (τ y) = fderiv ℝ τ y (aux_decl_538 p Y y))

def complexAnalyticEventuallyDef_16 : Prop := ∀ (n N d : ℕ) (J M : Type) [TopologicalSpace M] (G : J → aux_sym_7951 N) (ε : M → aux_sym_5046 N) (c c' : AuxStruct121 n M)
  (p p' : E n → E N) (x : M), (aux_sym_5591 G ε c p x → eventuallyNhdsDef_5 ε c p x ∧ ∀ᶠ y in 𝓝 (c x), aux_sym_5591 G ε c p (c.symm y)) ∧
    (eventuallyNhdsDef_5 ε c p x → eventuallyNhdsDef_5 ε c' p' x → ((∀ j, (G j).IsHomogeneous d) → aux_sym_5591 G ε c' p' x → aux_sym_5591 G ε c p x) ∧
      AnalyticAt ℂ (c' ∘ c.symm) (c x) ∧ ∃ s : E n → ℂ, AnalyticAt ℂ s (c x) ∧
        ∀ᶠ y in 𝓝 (c x), s y ≠ 0 ∧ p' (c' (c.symm y)) = s y • p y)

def complexAnalyticNormDef : Prop := ∀ (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (f : E n → F) (y : E n), complexEventuallyNhdsDef_25 f y → AnalyticAt ℂ f y

def complexDef_130 : Prop := ∀ (n N k d a b : ℕ) (J : Type) [Fintype J] (U : Set (E k)) (G : E k → J → aux_sym_7951 N),
  aux_sym_7646.aux_decl_738 n d a b U G → ∀ s ∈ U, ∀ x ∈ aux_decl_194 (G s), ∃ (Ω : Set (E N)) (D : Set (E n)) (O : Set (E k)) (l : E N)
    (L : E N →L[ℂ] E n) (P : E n × E k → E N), AuxNs1349 G Ω D O l L P ∧ x ∈ Ω ∧ s ∈ O ∧ O ⊆ U ∧ aux_sym_6129 l x = 1

def continuousDef_27 : Prop := ∀ (n N k d : ℕ) (J : Type) (G : E k → J → aux_sym_7951 N) Ω (D : Set (E n)) O l L P, AuxNs1349 G Ω D O l L P →
  D.Nonempty → ∃ A : Set (aux_sym_5046 N), IsOpen A ∧ ∃ f : aux_sym_5046 N → E n, ContinuousOn f A ∧ ∀ t ∈ O, (∀ j, (G t j).IsHomogeneous d) →
    ∀ (M : Type) [TopologicalSpace M] (ε : M → aux_sym_5046 N), auxDef_11902 (G t) ε → ∃ c : AuxStruct121 n M, c.target = D ∧ c.source = ε ⁻¹' A ∧
      ∀ x ∈ c.source, c x = f (ε x) ∧ ε x = aux_sym_3763 (P (c x, t)) ∧ aux_sym_5591 (G t) ε c (fun y => P (y, t)) x

def auxDef_13457 : Prop := ∀ (n N k d a b : ℕ) (J : Type) [Fintype J] (U : Set (E k)) (G : E k → J → aux_sym_7951 N),
  aux_sym_7646.aux_decl_738 n d a b U G → ∀ s ∈ U, ∃ (Z : AuxNs6851 n) (ε : Z.M → aux_sym_5046 N), AuxNs244 d (G s) Z ε

def auxDef_266 : Prop := ∀ (n : ℕ) (Z : AuxNs6851 n) (𝓦 : AuxStruct121 n Z.M → (E n → E n) → Z.M → Prop),
  (∀ c W x, 𝓦 c W x → complexDerivDef_28 c ∧ x ∈ c.source ∧ ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ W y ∧ 𝓦 c W (c.symm y)) →
  ((∀ c W c' W' x, 𝓦 c W x → 𝓦 c' W' x → complexEventuallyNhdsDef_25 (fun y => W' (c' (c.symm y)) - aux_sym_79 c c' y (W y)) (c x)) →
    ∃ μ, ∀ c W x, 𝓦 c W x → aux_sym_57 μ c W x) ∧
  ((∀ c W c' W' x, 𝓦 c W x → 𝓦 c' W' x → W' (c' x) = aux_sym_79 c c' (c x) (W (c x))) → ∀ μ μ',
    (∀ x, ∃ c W W', aux_sym_57 μ c W x ∧ aux_sym_57 μ' c W' x ∧ 𝓦 c (W - W') x) → auxDef_2403 (μ - μ'))

def complexAnalyticDerivDef_12 : Prop := (∀ (n N d : ℕ) (J : Type) (G ξ : J → aux_sym_7951 N) (Z : AuxNs6851 n) (ε : Z.M → aux_sym_5046 N), AuxNs244 d G Z ε →
    ((∀ j, (ξ j).IsHomogeneous d) → (∀ x, ∃ (c : AuxStruct121 n Z.M), ∃ p Y, Loc G ξ ε c p Y x) → ∃ μ, auxDef_6963 (n := n) d G ξ ε μ) ∧
    auxDef_6963 (n := n) d G 0 ε 0 ∧ ∀ μ, auxDef_6963 (n := n) d G ξ ε μ → auxDef_9328 μ ∧ (∀ μ', auxDef_6963 d G ξ ε μ' → auxDef_2403 (μ - μ')) ∧
      ∀ (a : ℂ) aux_sym_444 μ', auxDef_6963 d G aux_sym_444 ε μ' → auxDef_6963 d G (a • ξ + aux_sym_444) ε (a • μ + μ')) ∧
  auxDef_9181 fun n N k d _ _ _ _ U G Z ε => ∀ t ∈ U, ∀ v, (∃ μ, auxDef_6963 (n := n) d (G t) (aux_sym_2737 d G t v) (ε t) μ) ∧
    ∀ (c : AuxStruct121 n (Z t).M) (P : E n × E k → E N) x, complexDerivDef_28 c → aux_sym_5591 (G t) (ε t) c (fun y => P (y, t)) x →
      AnalyticAt ℂ P (c x, t) → (∀ᶠ q in 𝓝 (c x, t), P q ∈ aux_decl_194 (G q.2)) →
        Loc (G t) (aux_sym_2737 d G t v) (ε t) c (fun y => P (y, t)) (fun y => fderiv ℂ P (y, t) (0, v)) x

def detComplexDerivDef_2 : Prop := ∀ (n k : ℕ) (F : E n × E k × E n → E n) (y₀ : E n) (s : E k),
  (∀ᶠ q in 𝓝 (y₀, s, y₀), ContDiffAt ℝ ∞ F q ∧ DifferentiableAt ℂ (fun r => F (q.1, r)) q.2) → (∀ᶠ y in 𝓝 y₀, F (y, s, y) = 0) →
  Function.Injective (fderiv ℝ (fun y' => F (y₀, s, y')) y₀) → ∃ (D : Set (E n × E k)) (D' : Set (E n))
    (φ : E n × E k → E n), IsOpen D ∧ IsOpen D' ∧ (y₀, s) ∈ D ∧ φ (y₀, s) = y₀ ∧ ContDiffOn ℝ ∞ φ D ∧
      (∀ q ∈ D, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2 ∧ 0 < (fderiv ℝ (fun y => φ (y, q.2)) q.1).det ∧ φ q ∈ D' ∧
        ∀ y' ∈ D', F (q.1, q.2, y') = 0 ↔ y' = φ q) ∧ Set.InjOn (fun q => (φ q, q.2)) D ∧
      𝓝 (y₀, s) ≤ Filter.map (fun q => (φ q, q.2)) (𝓝 (y₀, s))

def eventuallyNhdsCompactDef : Prop := ∀ (X B : Type) [MetricSpace X] [TopologicalSpace B] (M : B → Set X) (R : X → X → Prop) (s : B),
  IsCompact (M s) → (∀ A, IsOpen A → M s ⊆ A → ∀ᶠ t in 𝓝 s, M t ⊆ A) →
  (∀ x₀ ∈ M s, (∃ A ∈ 𝓝 x₀, ∀ᶠ t in 𝓝 s, ∀ x ∈ M s ∩ A, ∀ x' ∈ M s ∩ A, ∀ z ∈ M t ∩ A, ∀ z' ∈ M t ∩ A,
      R x z → R x' z' → (x = x' ↔ z = z')) ∧ ∀ A ∈ 𝓝 x₀, ∃ A' ∈ 𝓝 x₀, ∀ᶠ t in 𝓝 s,
    (∀ x ∈ M s ∩ A', ∃ z ∈ M t ∩ A, R x z) ∧ ∀ z ∈ M t ∩ A', ∃ x ∈ M s ∩ A, R x z) →
  ∃ δ > (0 : ℝ), ∀ᶠ t in 𝓝 s, (∀ x ∈ M s, ∃! z, z ∈ M t ∧ dist x z < δ ∧ R x z) ∧
    ∀ z ∈ M t, ∃! x, x ∈ M s ∧ dist x z < δ ∧ R x z

structure DetComplexAnalyticStruct (G : E k → J → aux_sym_7951 N) (O : Set (E k)) (Z : E k → AuxNs6851 n) (ε : ∀ t, (Z t).M → aux_sym_5046 N) (s : E k)
    (Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M) (D : Set (E n × E k)) (c₀ : AuxStruct121 n (Z s).M) (c : ∀ t : O, AuxStruct121 n (Z t).M)
    (φ : E n × E k → E n) (P : E n × E k → E N) : Prop where
  isOpen : IsOpen D
  sub : D ⊆ c₀.target ×ˢ O
  fld_224 : complexDerivDef_28 c₀
  aux_sym_5811 : ∀ t, complexDerivDef_28 (c t)
  smooth : ContDiffOn ℝ ∞ φ D
  holo : ∀ q ∈ D, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2
  det : ∀ q ∈ D, 0 < (fderiv ℝ (fun y => φ (y, q.2)) q.1).det
  eq : ∀ (t : O) y, (y, t.1) ∈ D → c t (Φ t (c₀.symm y)) = φ (y, t) ∧
    aux_sym_5591 (G t) (ε t) (c t) (fun y' => P (y', t)) (Φ t (c₀.symm y)) ∧ aux_sym_5591 (G s) (ε s) c₀ (fun y' => P (y', s)) (c₀.symm y) ∧
    AnalyticAt ℂ P (φ (y, t), t) ∧ (∀ᶠ q in 𝓝 (φ (y, t), t.1), P q ∈ aux_decl_194 (G q.2)) ∧ aux_sym_6129 (P (y, s)) (P (φ (y, t), t)) ≠ 0

def auxDef_3964 : Prop := auxDef_9181 fun _ _ k _ _ _ _ _ U G Z ε => ∀ s ∈ U, ∃ O : Set (E k), IsOpen O ∧ s ∈ O ∧ O ⊆ U ∧
  ∃ Φ, ∀ x, ∀ t ∈ O, ∃ D c₀ c φ P, DetComplexAnalyticStruct G O Z ε s Φ D c₀ c φ P ∧ x ∈ c₀.source ∧ (c₀ x, t) ∈ D

def auxDef_10248 : Prop := ∀ (n N d : ℕ) (J : Type) (G₀ G : J → aux_sym_7951 N) (Z₀ Z : AuxNs6851 n) (ε₀ : Z₀.M → aux_sym_5046 N) (ε : Z.M → aux_sym_5046 N)
  (Φ : Z₀.M ≃ₜ Z.M) (g : aux_sym_5046 N), AuxNs244 d G₀ Z₀ ε₀ → AuxNs244 d G Z ε → (∀ x, ∃ (c₀ : AuxStruct121 n Z₀.M) (c : AuxStruct121 n Z.M), ∃ p₀ p,
    complexDerivDef_28 c₀ ∧ complexDerivDef_28 c ∧ aux_sym_5591 G₀ ε₀ c₀ p₀ x ∧ aux_sym_5591 G ε c p (Φ x) ∧ aux_sym_6129 (g *ᵥ p₀ (c₀ x)) (p (c (Φ x))) ≠ 0 ∧
      ∀ᶠ y in 𝓝 (c₀ x), ContDiffAt ℝ ∞ (c ∘ Φ ∘ c₀.symm) y) → auxDef_3789 Φ

def auxDef_11816 : Prop := auxDef_9181 fun n _ k d _ _ _ _ U G Z ε => ∀ s ∈ U, ∃ O : Set (E k), s ∈ O ∧ O ⊆ U ∧
  ∃ Φ μ', ComplexStruct2 O Z (Z s) Φ μ' ∅ ∧ ∀ t ∈ O, ∀ v μ, auxDef_6963 (n := n) d (G t) (aux_sym_2737 d G t v) (ε t) μ → auxDef_2403 (μ' t v - μ)

def detDef_2 : Prop := ∀ (n N d : ℕ) (J : Type) (G₀ G : J → aux_sym_7951 N) (Z₀ Z : AuxNs6851 n) (ε₀ : Z₀.M → aux_sym_5046 N) (ε : Z.M → aux_sym_5046 N)
  (g : aux_sym_5046 N), AuxNs244 d G₀ Z₀ ε₀ → AuxNs244 d G Z ε → g.det ≠ 0 → (∀ x, x ∈ aux_decl_194 G₀ ↔ g *ᵥ x ∈ aux_decl_194 G) →
    ∃ Φ : Z₀.M ≃ₜ Z.M, auxDef_12139 Φ ∧ auxDef_3789 Φ ∧ ∀ (c : AuxStruct121 n Z.M), (complexDerivDef_28 c ↔ complexDerivDef_28 (aux_decl_16 Φ c)) ∧
      ∀ p x, aux_sym_5591 G₀ ε₀ (aux_decl_16 Φ c) p x ↔ aux_sym_5591 G ε c (fun y => g *ᵥ p y) (Φ x)

def detComplexDef_8 : Prop := auxDef_9181 fun n N k d a b J _ U G Z ε => ∀ (G' : E k → J → aux_sym_7951 N) (g : E k → aux_sym_5046 N) (t v : E k) (Z' : AuxNs6851 n)
  (ε' : Z'.M → aux_sym_5046 N) μ μ', aux_sym_7646.aux_decl_738 n d a b U G' → (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
  (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ aux_decl_194 (G' y) ↔ g y *ᵥ x ∈ aux_decl_194 (G y)) → t ∈ U → AuxNs244 d (G' t) Z' ε' →
  auxDef_6963 d (G t) (aux_sym_2737 d G t v) (ε t) μ → auxDef_6963 d (G' t) (aux_sym_2737 d G' t v) ε' μ' → ∃ (Φ : Z'.M ≃ₜ (Z t).M) (μ₀ : _),
    auxDef_12139 Φ ∧ auxDef_3789 Φ ∧ (∀ x, ∃ c W, aux_sym_57 μ c W (Φ x) ∧ aux_sym_57 μ₀ (aux_decl_16 Φ c) W x) ∧ auxDef_2403 (μ₀ - μ')

def complexAnalyticDerivDef_16 : Prop := ∀ (n N : ℕ) (p Y : E n → E N) (y u u' : E n), auxDef_8270 p y → AnalyticAt ℂ Y y →
  complexDef_530 (p y) (fderiv ℂ p y (aux_sym_19 (fderiv ℝ (aux_decl_538 p Y) y) u)) (fderiv ℂ p y u') =
    complexDef_530 (p y) (Y y - fderiv ℂ p y (aux_decl_538 p Y y)) (fderiv ℂ (fun z => fderiv ℂ p z u') y u)

def normCoeffEvalDef : Prop := ∀ n N d : ℕ, ∃ (B : ℝ) (e : ℕ), 0 ≤ B ∧ ∀ (J : Type) (G ξ : J → aux_sym_7951 N) (Z : AuxNs6851 n) (ε : Z.M → aux_sym_5046 N) μ
  (R ρ : ℝ), AuxNs244 d G Z ε → auxDef_6963 d G ξ ε μ → 1 ≤ R → 0 < ρ → (∀ j α, ‖(G j).coeff α‖ ≤ R ∧ ‖(ξ j).coeff α‖ ≤ 1) →
  (∀ x ∈ aux_decl_194 G, ‖x‖ = 1 → ∃ (ι : Fin (N - (n + 1)) → J) (κ : Fin (N - (n + 1)) → Fin N), ρ ≤ ‖eval x (aux_sym_14 G ι κ)‖) →
    ∀ x w, auxDef_9734 (Z.g x) (aux_sym_19 (μ x) w) ≤ (B * R ^ e / ρ ^ 2) ^ 2 * auxDef_9734 (Z.g x) w

def idealComplexDef_2 : Prop := ∀ (n N d e : ℕ) (J : Type) (G : J → aux_sym_7951 N) (Z : AuxNs6851 n) (ε : Z.M → aux_sym_5046 N) γ, AuxNs244 d G Z ε →
  AuxNs3658 n 1 0 e (Ideal.span (Set.range G)) γ → ∃ Ω : Z.M → ℂ, AuxNs103 (n := n) Ω ∧ ∀ x, Ω x ≠ 0

def auxDef_13519 : Prop := auxDef_9181 fun n N _ d _ _ J _ U G Z ε => ∀ t ∈ U, ∀ (ξ : J → aux_sym_7951 N) μ (w : (Z t).M → E n)
  (f : (Z t).M → ℂ), auxDef_6963 d (G t) ξ (ε t) μ → (∀ c x, complexDerivDef_28 c → x ∈ c.source → aux_sym_57 μ c (auxDef_14233 w c) x ∧
    ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) ∧ ∀ l, aux_decl_11 l (f ∘ c.symm) (c x) = ∑ j, auxDef_14233 w c (c x) j * auxDef_9352 (Z t).g c (c x) j l) →
  ∃ Y : Fin N → (Fin N → ℂ) → ℂ, (∀ i, complexAnalyticEventuallyDef_19 (aux_decl_194 (G t)) (Y i)) ∧ ∀ x ∈ aux_decl_194 (G t),
    (∀ i (a : ℂ), a ≠ 0 → Y i (a • x) = a * Y i x) ∧ ∀ j, ∑ i, eval x (pderiv i (G t j)) * Y i x = eval x (ξ j)

def AuxNs431 (n d : ℕ) (θ : aux_sym_318 N J) : Prop := ∃ (m : ℕ) (Γ : AuxNs3443 n (Fin m → ℂ)) (Z : (J → aux_sym_7951 N) → AuxNs6851 n)
  (ε : ∀ G, (Z G).M → aux_sym_5046 N) (K : ∀ G, AuxNs400 Γ (Z G)), ∀ G, (∃ (Z' : AuxNs6851 n) (ε' : Z'.M → aux_sym_5046 N), AuxNs244 d G Z' ε') →
    AuxNs244 d G (Z G) (ε G) ∧ ∀ r, (K G).aux_sym_332 = r → ∃ (b : Fin r → Completion (K G).S)
      (ι : EuclideanSpace ℂ (Fin r × Fin r) →ₗᵢ[ℂ] complexDef_525), (K G).P.AuxNs564 b ∧
        ∀ ξ μ, auxDef_6963 d G ξ (ε G) μ → θ G ξ = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (aux_sym_317 (auxDef_10385 b ((K G).aux_sym_1211 μ)))

def auxDef_5686 (q : ∀ (n N d : ℕ) (J : Type) [Fintype J] (h_step_12181 : aux_sym_318 N J), Prop) : Prop :=
  ∀ (n N d : ℕ) (J : Type) [Fintype J] (θ : aux_sym_318 N J), AuxNs431 n d θ → q n N d J θ

def auxDef_11973 : Prop := ∀ (n N d : ℕ) (J : Type), ∃ θ : aux_sym_318 N J, AuxNs431 n d θ

def matrixLinearMapComplexDef_15 : Prop := auxDef_5686 fun n _ d _ _ θ => ∀ (k a b : ℕ) (U : Set (E k)) G, aux_sym_7646.aux_decl_738 n d a b U G → ∀ s ∈ U,
  ∃ (r : ℕ) (O : Set (E k)) (θ' : E k → E k →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (𝓗 : _), s ∈ O ∧ MatrixLinearMapComplexStruct n r O θ' 𝓗 ∧
    ∀ t ∈ O, ∀ v w, ⟪aux_sym_5344 d θ G t v, aux_sym_5344 d θ G t w⟫_ℂ = (r : ℂ)⁻¹ * ⟪aux_sym_317 (θ' t v), aux_sym_317 (θ' t w)⟫_ℂ

def auxDef_9687 : Prop := auxDef_5686 fun n _ d _ _ θ => ∀ a b, ∃ c, aux_sym_7646.ComplexNormStruct3 n d a b c θ

def auxDef_5526 : Prop := auxDef_5686 fun n _ d _ _ θ => mvpolyComplexEvalDef_27 n d 1 0 θ

structure AuxNs2330 : Prop where
  aux_sym_2679 : complexAnalyticDerivDef_6
  aux_sym_8729 : complexAnalyticEventuallyDef_16
  aux_sym_5471 : complexDef_130
  aux_sym_5185 : continuousDef_27
  aux_sym_9015 : complexAnalyticNormDef → complexAnalyticDerivDef_6 → complexAnalyticEventuallyDef_16 → complexDef_130 → continuousDef_27 → auxDef_13457
  aux_sym_6276 : complexAnalyticNormDef → auxDef_266
  aux_sym_9640 : complexAnalyticDerivDef_6 → complexAnalyticEventuallyDef_16 → complexDef_130 → continuousDef_27 → auxDef_266 → complexAnalyticDerivDef_12
  AuxNs5979 : detComplexDerivDef_2
  AuxNs502 : eventuallyNhdsCompactDef
  AuxNs2740 : complexAnalyticDerivDef_6 → complexAnalyticEventuallyDef_16 → complexDef_130 → continuousDef_27 → detComplexDerivDef_2 → eventuallyNhdsCompactDef → auxDef_3964
  AuxNs2828 : complexAnalyticDerivDef_6 → complexAnalyticEventuallyDef_16 → auxDef_10248
  AuxNs6461 : complexAnalyticDerivDef_6 → complexAnalyticEventuallyDef_16 → auxDef_266 → complexAnalyticDerivDef_12 → auxDef_3964 → auxDef_10248 → auxDef_11816
  AuxNs1065 : complexAnalyticEventuallyDef_16 → auxDef_10248 → detDef_2
  AuxNs3741 : complexAnalyticDerivDef_6 → complexAnalyticEventuallyDef_16 → complexDef_130 → continuousDef_27 → auxDef_266 → complexAnalyticDerivDef_12 → detDef_2 → detComplexDef_8
  AuxNs5441 : complexAnalyticDerivDef_6 → complexAnalyticDerivDef_16
  AuxNs2377 : complexAnalyticDerivDef_6 → complexAnalyticDerivDef_16 → normCoeffEvalDef
  AuxNs5521 : complexAnalyticEventuallyDef_16 → idealComplexDef_2
  AuxNs2539 : complexAnalyticNormDef → complexAnalyticDerivDef_6 → complexAnalyticEventuallyDef_16 → complexDef_130 → continuousDef_27 → auxDef_13519
  AuxNs4929 : complexDef_411 → auxDef_11799 → complexNormDef → complexAnalyticDerivDef_12 → auxDef_11973
  fld_2832 : complexNormDef → matrixLinearMapComplexDef_2 → auxDef_13457 → complexAnalyticDerivDef_12 → auxDef_11816 → matrixLinearMapComplexDef_15
  AuxNs6189 : complexNormDef → normDef_29 → complexContinuousDef_6 → submoduleComplexAnalyticDef → auxDef_13457 → complexAnalyticDerivDef_12 → detComplexDef_8 → normCoeffEvalDef → matrixLinearMapComplexDef_15 → auxDef_9687
  AuxNs4118 : complexEventuallyNhdsDef_10 → complexAnalyticDerivDef_6 → auxDef_13457 → complexAnalyticDerivDef_12 → idealComplexDef_2 → auxDef_13519 → auxDef_5526
  AuxNs5168 : complexAnalyticNormDef

theorem AuxNs2330.aux_sym_41 (R : AuxNs2330) (ge : complexDef_411) (hg : complexContinuousDef_6) (aux_sym_6786 : submoduleComplexAnalyticDef) (om : auxDef_11799)
    (of : complexNormDef) (aux_sym_4208 : normDef_29) (h_step_13632 : matrixLinearMapComplexDef_2) (aux_sym_2141 : complexEventuallyNhdsDef_10) : aux_sym_7646.AuxNs643 1 0 := by
  intro N n d J _
  have h_step_2333 := R.AuxNs5168
  have co := R.aux_sym_6276 h_step_2333
  have aux_sym_9551 := R.aux_sym_9015 h_step_2333 R.aux_sym_2679 R.aux_sym_8729 R.aux_sym_5471 R.aux_sym_5185
  have aux_sym_2124 := R.aux_sym_9640 R.aux_sym_2679 R.aux_sym_8729 R.aux_sym_5471 R.aux_sym_5185 co
  have cl := R.AuxNs2828 R.aux_sym_2679 R.aux_sym_8729
  obtain ⟨θ, hθ⟩ := R.AuxNs4929 ge om of aux_sym_2124 n N d J
  obtain ⟨c, hc⟩ := R.AuxNs6189 of aux_sym_4208 hg aux_sym_6786 aux_sym_9551 aux_sym_2124 (R.AuxNs3741 R.aux_sym_2679 R.aux_sym_8729 R.aux_sym_5471 R.aux_sym_5185 co aux_sym_2124 (R.AuxNs1065 R.aux_sym_8729 cl)) (R.AuxNs2377 R.aux_sym_2679 (R.AuxNs5441 R.aux_sym_2679))
    (R.fld_2832 of h_step_13632 aux_sym_9551 aux_sym_2124 (R.AuxNs6461 R.aux_sym_2679 R.aux_sym_8729 co aux_sym_2124 (R.AuxNs2740 R.aux_sym_2679 R.aux_sym_8729 R.aux_sym_5471 R.aux_sym_5185 R.AuxNs5979 R.AuxNs502) cl)) n N d J θ hθ 1 0
  exact ⟨c, θ, hc, R.AuxNs4118 aux_sym_2141 R.aux_sym_2679 aux_sym_9551 aux_sym_2124 (R.AuxNs5521 R.aux_sym_8729) (R.AuxNs2539 h_step_2333 R.aux_sym_2679 R.aux_sym_8729 R.aux_sym_5471 R.aux_sym_5185) n N d J θ hθ⟩

end aux_sym_7646.aux_sym_8701
