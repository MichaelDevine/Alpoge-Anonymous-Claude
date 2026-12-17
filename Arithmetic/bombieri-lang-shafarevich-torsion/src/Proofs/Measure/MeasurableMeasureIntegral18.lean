import Proofs.Measure.MeasurableMeasureIntegrable23

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open aux_sym_4033 aux_sym_4033.aux_sym_8701

namespace aux_sym_7646.aux_sym_8701

variable {n : ℕ}

abbrev AuxStruct121 (n : ℕ) (M : Type) [TopologicalSpace M] : Type := OpenPartialHomeomorph M (E n)

section AuxNs6103
variable {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]

def aux_sym_79 (c c' : AuxStruct121 n M) (y : E n) : E n →L[ℝ] E n := fderiv ℝ (c' ∘ c.symm) y

def toP (c : AuxStruct121 n M) (y : E n) : E n →L[ℝ] E n := aux_sym_79 c (chartAt (E n) (c.symm y)) y
def auxDef_3953 (c : AuxStruct121 n M) (y : E n) : E n →L[ℝ] E n := aux_sym_79 (chartAt (E n) (c.symm y)) c (chartAt (E n) (c.symm y) (c.symm y))

def detDef_3 (c : AuxStruct121 n M) : Prop := ∀ x₀ : M, ∀ x ∈ c.source ∩ (chartAt (E n) x₀).source,
  ContDiffAt ℝ ∞ (chartAt (E n) x₀ ∘ c.symm) (c x) ∧ ContDiffAt ℝ ∞ (c ∘ (chartAt (E n) x₀).symm) (chartAt (E n) x₀ x) ∧
    0 < (aux_sym_79 c (chartAt (E n) x₀) (c x)).det
def complexDerivDef_28 (c : AuxStruct121 n M) : Prop := ∀ x₀ : M, ∀ x ∈ c.source ∩ (chartAt (E n) x₀).source,
  DifferentiableAt ℂ (chartAt (E n) x₀ ∘ c.symm) (c x) ∧
    DifferentiableAt ℂ (c ∘ (chartAt (E n) x₀).symm) (chartAt (E n) x₀ x)

def auxDef_9352 (g : M → aux_sym_5046 n) (c : AuxStruct121 n M) (y : E n) : aux_sym_5046 n := pull (toP c y) (g (c.symm y))
def auxDef_14233 (w : M → E n) (c : AuxStruct121 n M) (y : E n) : E n := auxDef_3953 c y (w (c.symm y))
def auxDef_3530 (μ : M → E n →L[ℝ] E n) (c : AuxStruct121 n M) (y : E n) : E n →L[ℝ] E n := auxDef_3953 c y ∘L μ (c.symm y) ∘L toP c y
def complexDef_633 (η : M → E n →L[ℝ] ℂ) (c : AuxStruct121 n M) (y : E n) : E n →L[ℝ] ℂ := η (c.symm y) ∘L toP c y
def detComplexDef_3 (Ω : M → ℂ) (c : AuxStruct121 n M) (y : E n) : ℂ := (aux_sym_211 (toP c y)).det * Ω (c.symm y)

def eventuallyNhdsNormDef {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (R : AuxStruct121 n M → E n → F) : Prop :=
  ∀ x : M, ∃ c, complexDerivDef_28 c ∧ x ∈ c.source ∧ ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ (R c) y

def complexEventuallyNhdsDef_26 (g : E n → aux_sym_5046 n) (θ : E n → Fin n → ℂ) (y₀ : E n) : Prop := ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ θ y ∧
  ∀ j k, aux_decl_11 k (fun z => θ z j) y = g y j k ∧ aux_sym_874 k (fun z => θ z j) y = aux_sym_874 j (fun z => θ z k) y

def AuxNs103 (Ω : M → ℂ) : Prop := ∀ x : M, ∃ c : AuxStruct121 n M, complexDerivDef_28 c ∧ x ∈ c.source ∧ complexEventuallyNhdsDef_25 (detComplexDef_3 Ω c) (c x)

def aux_sym_57 (μ : M → E n →L[ℝ] E n) (c : AuxStruct121 n M) (W : E n → E n) (x : M) : Prop := complexDerivDef_28 c ∧ x ∈ c.source ∧
  ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ W y ∧ aux_sym_19 (auxDef_3530 μ c y) = aux_sym_19 (fderiv ℝ W y)

def auxDef_9328 (μ : M → E n →L[ℝ] E n) : Prop := ∀ x, ∃ c W, aux_sym_57 μ c W x
def auxDef_2403 (μ : M → E n →L[ℝ] E n) : Prop := ∃ w : M → E n, ∀ x, ∃ c, aux_sym_57 μ c (auxDef_14233 w c) x

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : AuxNs3443 n V)

def AuxNs3443.rep (u : M → V) (c : AuxStruct121 n M) (y : E n) : V := G.Γ (toP c y) (u (c.symm y))
def AuxNs3443.complexDef_488 (a : M → V →L[ℂ] V) (c : AuxStruct121 n M) (y : E n) : V →L[ℂ] V :=
  G.Γ (toP c y) * a (c.symm y) * G.Γ (auxDef_3953 c y)
def AuxNs3443.aux_sym_1133 (u : M → V) (x : M) : V := G.aux_sym_6275 (G.rep u (chartAt (E n) x)) (chartAt (E n) x x)
def AuxNs3443.ext (c : AuxStruct121 n M) (f : E n → V) : M → V := c.source.indicator fun x => G.Γ (auxDef_3953 c (c x)) (f (c x))

end AuxNs6103

structure AuxNs6851 (n : ℕ) where
  M : Type
  [top : TopologicalSpace M]
  [t2 : T2Space M]
  [aux_sym_1588 : CompactSpace M]
  [ch : ChartedSpace (E n) M]
  aux_sym_5811 : ∀ x : M, complexDerivDef_28 (chartAt (E n) x)
  g : M → aux_sym_5046 n
  pos : ∀ x, (g x).PosDef
  aux_sym_3103 : ∀ x : M, ∃ c θ, complexDerivDef_28 c ∧ x ∈ c.source ∧ complexEventuallyNhdsDef_26 (auxDef_9352 g c) θ (c x)

attribute [instance] AuxNs6851.top AuxNs6851.t2 AuxNs6851.aux_sym_1588 AuxNs6851.ch
instance (Z : AuxNs6851 n) : MeasurableSpace Z.M := borel Z.M
instance (Z : AuxNs6851 n) : BorelSpace Z.M := ⟨rfl⟩

def AuxNs6851.measurableMeasureIntegralDef_2 (Z : AuxNs6851 n) (μ : Measure Z.M) : Prop := IsFiniteMeasure μ ∧ μ.IsOpenPosMeasure ∧ ∀ c : AuxStruct121 n Z.M, detDef_3 c →
  ∀ F : Z.M → ℂ, Continuous F → ∀ A ⊆ c.source, MeasurableSet A →
    ∫ x in A, F x ∂μ = ∫ y in c '' A, ((toP c y).det : ℝ) * (Z.g (c.symm y)).det * F (c.symm y)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

structure AuxNs400 (G : AuxNs3443 n V) (Z : AuxNs6851 n) where
  μ : Measure Z.M
  aux_sym_10069 : Z.measurableMeasureIntegralDef_2 μ
  S : Type
  [grp : NormedAddCommGroup S]
  [aux_sym_9570 : InnerProductSpace ℂ S]
  ι : S →ₗ[ℂ] Z.M → V
  inj : Function.Injective ι
  range : ∀ u, (∃ s, ι s = u) ↔ eventuallyNhdsNormDef (G.rep u)
  inner : ∀ s s', ⟪s, s'⟫_ℂ = ∫ x, G.q (ι s x) (G.σ (Z.g x) (ι s' x)) / (Z.g x).det ∂μ
  d : Module.End ℂ S
  d_eq : ∀ s, ι (d s) = G.aux_sym_1133 (ι s)

attribute [instance] AuxNs400.grp AuxNs400.aux_sym_9570

namespace AuxNs400
variable {G : AuxNs3443 n V} {Z Z₀ : AuxNs6851 n} (K : AuxNs400 G Z)

def aux_decl_536 (X : K.S →L[ℂ] K.S) (a : Z.M → V →L[ℂ] V) : Prop := ∀ s x, K.ι (X s) x = a x (K.ι s x)
open Classical in
def aux_decl_385 (a : Z.M → V →L[ℂ] V) : K.S →L[ℂ] K.S := if h : ∃ X, K.aux_decl_536 X a then h.choose else 0
open Classical in
def aux_sym_198 (u : Z.M → V) : K.S := if h : ∃ s, K.ι s = u then h.choose else 0
def P : AuxNs1780 K.S := ⟨n, K.d, K.aux_decl_385 fun _ => G.N, K.aux_decl_385 fun x => G.L (Z.g x), K.aux_decl_385 fun x => G.Λ (Z.g x), K.aux_decl_385 fun _ => G.h⟩
def aux_sym_1211 (μ : Z.M → E n →L[ℝ] E n) : K.S →L[ℂ] K.S := K.aux_decl_385 fun x => G.aux_sym_1211 (μ x)
def complexDef_100 (μ : Z.M → E n →L[ℝ] E n) : K.S →L[ℂ] K.S := K.aux_decl_385 fun x => G.complexDef_100 (μ x)
def top (Ω : Z.M → ℂ) : K.S := K.aux_sym_198 fun x => Ω x • G.top
def aux_sym_332 : ℕ := Module.finrank ℂ K.P.AuxNs5091
end AuxNs400

def aux_decl_16 {Z₀ Z : AuxNs6851 n} (Φ : Z₀.M ≃ₜ Z.M) (c : AuxStruct121 n Z.M) : AuxStruct121 n Z₀.M := Φ.toOpenPartialHomeomorph.trans c

def auxDef_11905 {Z₀ Z : AuxNs6851 n} (Φ : Z₀.M ≃ₜ Z.M) : Prop := ∀ z : Z.M, detDef_3 (aux_decl_16 Φ (chartAt (E n) z))
def auxDef_12139 {Z₀ Z : AuxNs6851 n} (Φ : Z₀.M ≃ₜ Z.M) : Prop := ∀ z : Z.M, complexDerivDef_28 (aux_decl_16 Φ (chartAt (E n) z))

def auxDef_10329 {G : AuxNs3443 n V} {Z₀ Z : AuxNs6851 n} (K₀ : AuxNs400 G Z₀) (K : AuxNs400 G Z) (Φ : Z₀.M ≃ₜ Z.M) (e : K.S →L[ℂ] K₀.S) : Prop :=
  ∀ c, detDef_3 c → ∀ s, ∀ y ∈ c.target, G.rep (K₀.ι (e s)) (aux_decl_16 Φ c) y = G.rep (K.ι s) c y

def auxDef_3789 {Z₀ Z : AuxNs6851 n} (Φ : Z₀.M ≃ₜ Z.M) : Prop := ∃ η : Z₀.M → E n →L[ℝ] ℂ, ∀ x, ∃ (c₀ : AuxStruct121 n Z₀.M)
  (c : AuxStruct121 n Z.M) (aux_sym_10320 θ : E n → Fin n → ℂ) (ψ : E n → ℂ), complexDerivDef_28 c₀ ∧ complexDerivDef_28 c ∧ x ∈ c₀.source ∧ Φ x ∈ c.source ∧
    complexEventuallyNhdsDef_26 (auxDef_9352 Z₀.g c₀) aux_sym_10320 (c₀ x) ∧ complexEventuallyNhdsDef_26 (auxDef_9352 Z.g c) θ (c (Φ x)) ∧ ∀ᶠ y in 𝓝 (c₀ x), ContDiffAt ℝ ∞ ψ y ∧
      complexDef_633 η c₀ y = ∑ j, θ (c (Φ (c₀.symm y))) j • (aux_sym_9322 j ∘L aux_sym_79 c₀ (aux_decl_16 Φ c) y) - ∑ j, aux_sym_10320 y j • aux_sym_9322 j + fderiv ℝ ψ y

section AuxNs6129
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]

structure AuxNs245 (O : Set B) (Z : B → AuxNs6851 n) (Z₀ : AuxNs6851 n) (Φ : ∀ t : O, Z₀.M ≃ₜ (Z t).M)
    (μ : ∀ t, B → (Z t).M → E n →L[ℝ] E n) (𝓢 : Set (∀ t, (Z t).M → ℂ)) (D : Set (E n × B)) (c₀ : AuxStruct121 n Z₀.M)
    (c : ∀ t : O, AuxStruct121 n (Z t).M) (φ : E n × B → E n) : Prop where
  isOpen : IsOpen D
  sub : D ⊆ c₀.target ×ˢ O
  fld_224 : complexDerivDef_28 c₀
  aux_sym_5811 : ∀ t, complexDerivDef_28 (c t)
  smooth : ContDiffOn ℝ ∞ φ D
  holo : ∀ q ∈ D, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2
  det : ∀ q ∈ D, 0 < (fderiv ℝ (fun y => φ (y, q.2)) q.1).det
  eq : ∀ (t : O) y, (y, t.1) ∈ D → Φ t (c₀.symm y) ∈ (c t).source ∧ c t (Φ t (c₀.symm y)) = φ (y, t)
  metric : ∃ γ : E n × B → aux_sym_5046 n, ContinuousOn γ D ∧ ∀ (t : O) y, (y, t.1) ∈ D → auxDef_9352 (Z t).g (c t) (φ (y, t)) = γ (y, t)
  aux_sym_2737 : ∀ (t : O) y v, (y, t.1) ∈ D → ∃ X, aux_sym_19 X = aux_sym_19 (auxDef_3530 (μ t v) (c t) (φ (y, t))) ∧
    X ∘L fderiv ℝ (fun y' => φ (y', t)) y = fderiv ℝ (fun y' => fderiv ℝ φ (y', t) (0, v)) y
  top : ∀ Ω ∈ 𝓢, ∃ F : E n × B → ℂ, ContDiffOn ℝ ∞ F D ∧ (∀ q ∈ D, DifferentiableAt ℂ (fun t => F (q.1, t)) q.2) ∧
    ∀ (t : O) y, (y, t.1) ∈ D → detComplexDef_3 (Ω t) (c t) (φ (y, t)) = F (y, t)

structure ComplexStruct2 (O : Set B) (Z : B → AuxNs6851 n) (Z₀ : AuxNs6851 n) (Φ : ∀ t : O, Z₀.M ≃ₜ (Z t).M)
    (μ : ∀ t, B → (Z t).M → E n →L[ℝ] E n) (𝓢 : Set (∀ t, (Z t).M → ℂ)) : Prop where
  isOpen : IsOpen O
  loc : ∀ x : Z₀.M, ∀ s ∈ O, ∃ D c₀ c φ, AuxNs245 O Z Z₀ Φ μ 𝓢 D c₀ c φ ∧ x ∈ c₀.source ∧ (c₀ x, s) ∈ D
  cls : ∀ t, auxDef_3789 (Φ t)
  top : ∀ Ω ∈ 𝓢, ∀ t ∈ O, AuxNs103 (n := n) (Ω t)

end AuxNs6129

def auxDef_2715 (p : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (G : AuxNs3443 n V) (Z : AuxNs6851 n) (_K : AuxNs400 G Z), Prop) : Prop :=
  complexNormDef_8 fun n V _ _ _ G => ∀ (Z : AuxNs6851 n) (K : AuxNs400 G Z), p n V G Z K

def auxDef_11799 : Prop := complexNormDef_8 fun n _ _ _ _ G => ∀ Z : AuxNs6851 n, Nonempty (AuxNs400 G Z) ∧
  ∀ K : AuxNs400 G Z, K.P.auxDef_9438 ∧ ∃ b : Fin K.aux_sym_332 → Completion K.S, K.P.AuxNs564 b

def complexNormDef : Prop := auxDef_2715 fun n _ _ _ _ _ Z K => ∀ (r : ℕ) (b : Fin r → Completion K.S), K.P.AuxNs564 b →
  ∀ μ μ' : Z.M → E n →L[ℝ] E n, auxDef_9328 μ → auxDef_9328 μ' →
    (∀ a : ℂ, auxDef_9328 (a • μ + μ') ∧ K.aux_sym_1211 (a • μ + μ') = a • K.aux_sym_1211 μ + K.aux_sym_1211 μ') ∧
    (auxDef_2403 (μ - μ') → auxDef_10385 b (K.aux_sym_1211 μ) = auxDef_10385 b (K.aux_sym_1211 μ')) ∧
    ∀ c ≥ (0 : ℝ), (∀ x w, auxDef_9734 (Z.g x) (aux_sym_19 (μ x) w) ≤ c ^ 2 * auxDef_9734 (Z.g x) w) → ‖aux_sym_317 (auxDef_10385 b (K.aux_sym_1211 μ))‖ ^ 2 ≤ r * (n * c) ^ 2

def normDef_29 : Prop := auxDef_2715 fun n _ _ _ _ G Z K => ∀ (Z₀ : AuxNs6851 n) (K₀ : AuxNs400 G Z₀) (Φ : Z₀.M ≃ₜ Z.M), auxDef_12139 Φ →
  auxDef_3789 Φ → K.aux_sym_332 = K₀.aux_sym_332 ∧ ∀ (r r₀ : ℕ) (b : Fin r → Completion K.S) (b₀ : Fin r₀ → Completion K₀.S), K.P.AuxNs564 b →
    K₀.P.AuxNs564 b₀ → ∀ μ μ₀, (∀ x, ∃ c W, aux_sym_57 μ c W (Φ x) ∧ aux_sym_57 μ₀ (aux_decl_16 Φ c) W x) →
      ‖aux_sym_317 (auxDef_10385 b (K.aux_sym_1211 μ))‖ = ‖aux_sym_317 (auxDef_10385 b₀ (K₀.aux_sym_1211 μ₀))‖

def matrixLinearMapComplexDef_2 : Prop := auxDef_2715 fun n _ _ _ _ G Z₀ K₀ => complexNormDef_35 fun B _ _ _ => ∀ (O : Set B) (Z : B → AuxNs6851 n)
  (K : ∀ t, AuxNs400 G (Z t)) Φ μ 𝓢, ComplexStruct2 O Z Z₀ Φ μ 𝓢 → (∀ t ∈ O, (K t).aux_sym_332 = K₀.aux_sym_332 ∧ ∀ v, auxDef_9328 (μ t v)) ∧
    ∀ (r : ℕ) (b : ∀ t, Fin r → Completion (K t).S), (∀ t ∈ O, (K t).P.AuxNs564 (b t)) →
      ∃ θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ, (∀ t ∈ O, ∀ v, θ t v = auxDef_10385 (b t) ((K t).aux_sym_1211 (μ t v))) ∧
        MatrixLinearMapComplexStruct n r O θ fun _ => {x | ∃ Ω ∈ 𝓢, x = fun t => co (b t) ((K t).top (Ω t))}

def complexEventuallyNhdsDef_10 : Prop := auxDef_2715 fun n _ _ _ _ _ Z K => ∀ (r : ℕ) (b : Fin r → Completion K.S), K.P.AuxNs564 b →
  ∀ (μ : Z.M → E n →L[ℝ] E n) (Ω : Z.M → ℂ), AuxNs103 (n := n) Ω → (∀ x, Ω x ≠ 0) → auxDef_10385 b (K.aux_sym_1211 μ) = 0 →
    (∀ x, ∃ c W θ, ∃ φ : E n → ℂ, aux_sym_57 μ c W x ∧ complexEventuallyNhdsDef_26 (auxDef_9352 Z.g c) θ (c x) ∧
      ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ φ y ∧ ∀ k, aux_decl_11 k φ y = ∑ j, W y j * auxDef_9352 Z.g c y j k) →
    ∃ (w : Z.M → E n) (f : Z.M → ℂ), ∀ c x, complexDerivDef_28 c → x ∈ c.source → aux_sym_57 μ c (auxDef_14233 w c) x ∧
      ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) ∧ ∀ k, aux_decl_11 k (f ∘ c.symm) (c x) = ∑ j, auxDef_14233 w c (c x) j * auxDef_9352 Z.g c (c x) j k

def integralDetComplexDef_2 : Prop := auxDef_2715 fun n _ _ _ _ G Z K => ∀ Ω : Z.M → ℂ, AuxNs103 (n := n) Ω →
  K.ι (K.top Ω) = (fun x => Ω x • G.top) ∧ K.d (K.top Ω) = 0 ∧ K.P.aux_sym_2528 (K.top Ω) = 0 ∧ K.P.T (K.top Ω) = (n : ℂ) • K.top Ω ∧
    ‖K.top Ω‖ ^ 2 = ∫ x, ‖Ω x‖ ^ 2 / (Z.g x).det.re ∂K.μ

end aux_sym_7646.aux_sym_8701
