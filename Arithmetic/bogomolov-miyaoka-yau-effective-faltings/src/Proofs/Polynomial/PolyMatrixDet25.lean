import Proofs.Polynomial.PolyComplexAnalytic4

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace aux_sym_5167.aux_sym_7962.AuxNs5779
open Order AuxNs102 Complex

def continuousDef {B : Type} [TopologicalSpace B] (A : AuxStruct14 B) (x : ℝ → B) (g : A.G) : Prop :=
  ∃ γ : ℝ → A.Z, Continuous γ ∧ (∀ θ, A.π (γ θ) = x θ) ∧ γ (2 * Real.pi) = g • γ 0

def continuousDef_16 : Prop := ∀ (B : Type) [TopologicalSpace B] (A : AuxStruct14 B) (g : A.G),
  (∀ x : ℝ → B, Continuous x → (∀ γ : ℝ → A.Z, ContinuousOn γ (Icc 0 (2 * Real.pi)) →
      (∀ θ ∈ Icc 0 (2 * Real.pi), A.π (γ θ) = x θ) → γ (2 * Real.pi) = g • γ 0 → continuousDef A x g) ∧
    (Function.Periodic x (2 * Real.pi) → continuousDef A x g → ∀ (ω : ℝ) (n : ℕ), continuousDef A (fun θ => x (ω + n * θ)) (g ^ n))) ∧
  ∀ x : ℝ × ℝ → B, Continuous x → (∀ t, x (2 * Real.pi, t) = x (0, t)) → continuousDef A (fun θ => x (θ, 0)) g →
    continuousDef A (fun θ => x (θ, 1)) g

def continuousDef_2 : Prop := ∀ (B X : Type) [TopologicalSpace B] [TopologicalSpace X] (A : AuxStruct14 B) (y : X → B),
  Continuous y → ∃ A' : AuxStruct14 X, ∀ σ, (∀ m, A.AuxNs407 (y ∘ σ) (A.auxDef_9381 m) → A'.AuxNs407 σ (A'.auxDef_9381 m)) ∧
    ∀ p : Prop, (A.AuxNs407 (y ∘ σ) fun g => g = 1 ↔ p) → A'.AuxNs407 σ fun g => g = 1 ↔ p

abbrev aux_sym_8606 (k d : ℕ) : Type := {u : AuxNs1909 k d // u.aux_sym_8606}

variable {k d : ℕ}

def aux_sym_8606.aux_decl_326 (u : aux_sym_8606 k d) : AuxNs46 d := ⟨u.1.2, u.2.2⟩

open Classical in
def AuxNs141.at (R : AuxNs141 d) (u : aux_sym_8606 k d) (O : Set ℂ) : Finset (Fin d) := {i | R.y u.aux_decl_326 i ∈ O}

def auxDef_12043 (R : AuxNs141 d) (S : Frame k d) (u : aux_sym_8606 k d) (ε : Fin d → Sym2 (Fin k)) : Prop := auxDef_2301 ε ∧
  (∀ i, ¬(u.1.F (R.y u.aux_decl_326 i)).Separable) ∧ ∀ a b h v, aux_sym_7570 u.1 a b h →
    S.M u.1 a b h v = auxDef_106 ε v (aux_sym_160 (R.at u {T | T.re ∈ Ioo a b ∧ T.im < h}))

def auxDef_8011 : Prop := ∀ (k d : ℕ) (R : AuxNs141 (d + 2)) (S : Frame k (d + 2)) (u : aux_sym_8606 k (d + 2)), 0 < k →
  ∃ ε, auxDef_12043 R S u ε

structure AuxStruct41 (k d : ℕ) where
  R : AuxNs141 d
  S : Frame k d
  ε : aux_sym_8606 k d → Fin d → Sym2 (Fin k)
  edges : ∀ u, auxDef_12043 R S u (ε u)
  pos : 0 < k
  aux_sym_2928 : k ≤ d

def eventuallyNhdsContinuousDef : Prop := ∀ (k d : ℕ) (Q : AuxStruct41 k (d + 2)),
  (∀ u, ∀ᶠ u' in 𝓝 u, aux_sym_9908 (Q.R.K u.aux_decl_326 u'.aux_decl_326) (Q.ε u) (Q.ε u')) ∧ ∀ (x : ℝ → aux_sym_8606 k (d + 2)) φ,
    Continuous x → aux_sym_8435 Q.R.K (fun θ => (x θ).aux_decl_326) φ → aux_sym_9908 φ (Q.ε (x 0)) (Q.ε (x (2 * Real.pi)))

def AuxStruct41.AuxNs1591 (Q : AuxStruct41 k d) (A : AuxStruct14 (aux_sym_8606 k d)) (Ω : Set (aux_sym_8606 k d)) (v : Fin k) : Prop := IsClopen Ω ∧
  ∀ (x : ℝ → aux_sym_8606 k d) φ g, Continuous x → x 0 ∈ Ω → aux_sym_8435 Q.R.K (fun θ => (x θ).aux_decl_326) φ → continuousDef A x g →
    (g = 1 ↔ AuxNs5938 φ (Q.ε (x 0))) ∧ ∀ w (n : ℤ), aux_sym_10349 (Q.ε (x 0)) .univ v w →
      φ w = (aux_sym_160 .univ ^ (k * n))⁻¹ * w * aux_sym_160 .univ ^ (k * n) → ∃ b, ∀ t, A.c t (g • b) = A.c t b - n

def auxDef_6677 : Prop := ∀ (k d : ℕ) (Q : AuxStruct41 k (d + 2)) (u : aux_sym_8606 k (d + 2)) (v : Fin k),
  ∃ A Ω, u ∈ Ω ∧ Q.AuxNs1591 A Ω v

def AuxNs435 (u : AuxNs1909 k d) (L : ℕ) (a : ℕ → ℝ) (β : ℕ → ℂ) : Prop := StrictMono a ∧
  (∀ t < L, (β t).re ∈ Ioo (a t) (a (t + 1))) ∧ ∀ T, ¬(u.F T).Separable ∨ (aux_decl_332 u.2).IsRoot T → ∃ t < L, T = β t

def complexExpDef_2 : Prop := ∀ (k d : ℕ) (u : AuxNs1909 k d), 0 < k → ∃ (η : ℝ) (L : ℕ) (a : ℕ → ℝ) (β : ℕ → ℂ),
  AuxNs435 (AuxNs1909.aux_sym_226 (exp (η * I)) u) L a β

def auxDef_4448 (R : AuxNs141 d) (u : aux_sym_8606 k d) (L : ℕ) (a : ℕ → ℝ) (col : Fin d → ℕ) : Prop :=
  Monotone col ∧ ∀ i, col i < L ∧ (R.y u.aux_decl_326 i).re ∈ Ioo (a (col i)) (a (col i + 1))

def nhdsFinsetCardDef : Prop := ∀ (k d : ℕ) (Q : AuxStruct41 k (d + 2)) (u₀ : AuxNs1909 k (d + 2)) L a β, AuxNs435 u₀ L a β →
  (∀ T, (∀ t < L, T ≠ β t) → u₀.auxDef_3065 T) ∧ ∃ O ∈ 𝓝 u₀, ∀ u : aux_sym_8606 k (d + 2), u.1 ∈ O → ∃ col, auxDef_4448 Q.R u L a col ∧
    ∀ t < L, Finset.card {i | col i = t} = (aux_decl_332 u₀.2).rootMultiplicity (β t) ∧
      u₀.complexEventuallyNhdsDef_29 (β t) (finsetCardDef_55 (Q.ε u) {i | col i = t}) ∧ (u₀.auxDef_3065 (β t) ↔ ∀ v, aux_sym_223 (Q.ε u) {i | col i = t} v)

def continuousDef_17 : Prop := ∀ (k d : ℕ) (R : AuxNs141 d) (x : ℝ → aux_sym_8606 k d) L (a : ℕ → ℝ) col φ, StrictMono a →
  Continuous x → (∀ θ, ∃ col', auxDef_4448 R (x θ) L a col') → auxDef_4448 R (x 0) L a col →
  aux_sym_8435 R.K (fun θ => (x θ).aux_decl_326) φ → ∀ t,
    φ (aux_sym_160 {i | col i ≤ t}) = aux_sym_160 {i | col i ≤ t} ∧ φ (aux_sym_160 {i | col i = t}) = aux_sym_160 {i | col i = t}

def auxDef_10291 : Prop := ∀ (k d : ℕ) (u : AuxNs1909 k d) (O : Set ℂ) (b : ℂ × ℂ → Fin k → ℂ) (e : ℂ × ℂ → ℂ) (c M : ℝ),
  0 < k → IsOpen O → 0 < c → u.aux_sym_8606 →
  (∀ z ∈ u.aux_sym_5632 O, AnalyticAt ℂ b z ∧ ‖b z‖ ≤ M ∧ ‖e z‖ ≤ M ∧ ∀ᶠ z' in 𝓝[u.aux_sym_5632 univ] z, e z' = e z) →
  (∀ T ∈ O, (u.F T).Separable → c * ‖(aux_decl_332 u.2).eval T‖ ≤
    ‖(Matrix.of fun a a' => ((u.F T).roots.map fun Y => b (T, Y) a * b (T, Y) a').sum).det‖) →
    ∃ f : ℂ → Fin k → ℂ, DifferentiableOn ℂ f O ∧ ∀ z ∈ u.aux_sym_5632 O, e z = ∑ a, f z.1 a * b z a

def AuxNs264 : Prop := ∀ (k d : ℕ) (Q : AuxStruct41 k (d + 2)) (u : ℂ → AuxNs1909 k (d + 2)) L a β t b, ContinuousAt u 0 →
  AuxNs435 (u 0) L a β → t < L → AuxNs1909.AuxNs564 u (β t) b → (∃ᶠ s in 𝓝 (0 : ℂ), ∃ (w : aux_sym_8606 k (d + 2)) (col : _), w.1 = u s ∧
    auxDef_4448 Q.R w L a col ∧ ∀ v, ∀ g ∈ aux_sym_60 {i | col i = t}, ∃ n : ℕ,
      auxDef_106 (Q.ε w) v g = auxDef_106 (Q.ε w) v (aux_sym_160 {i | col i = t} ^ n)) →
  ∃ c > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ (u 0).aux_sym_5632 (ball (β t) r \ {β t}),
    ∀ z' ∈ (u 0).aux_sym_5632 (ball (β t) r \ {β t}), z'.1 = z.1 →
      z' ∉ connectedComponentIn ((u 0).aux_sym_5632 (ball (β t) r \ {β t})) z → c ≤ ‖b (0, z') - b (0, z)‖

def complexEventuallyNhdsDef_24 : Prop := ∀ (k d : ℕ) (Q : AuxStruct41 k (d + 2)) (u : ℂ → AuxNs1909 k (d + 2)) L a β v, ContinuousAt u 0 →
  AuxNs435 (u 0) L a β → ¬AuxNs1909.complexDef_341 u → ∀ᶠ s in 𝓝 (0 : ℂ), ∀ (w : aux_sym_8606 k (d + 2)) col, w.1 = u s →
    auxDef_4448 Q.R w L a col → ∃ n t : ℕ, aux_sym_10349 (Q.ε w) .univ v (aux_sym_160 .univ ^ n * aux_sym_160 {j | col j ≤ t})

def auxDef_5089 (P : ∀ {k d : ℕ}, AuxStruct14 (aux_sym_8606 k d) → Set (aux_sym_8606 k d) → Prop) : Prop :=
  ∀ (k d : ℕ) (Q : AuxStruct41 k (d + 2)) A Ω v, Q.AuxNs1591 A Ω v → P A Ω

def nhdsDef_2 : Prop := auxDef_5089 fun {k d} A Ω => ∀ u₀ : AuxNs1909 k d, u₀.AuxNs285 → ∃ O ∈ 𝓝 u₀,
  ∀ x g, x 0 ∈ Ω → (∀ θ, (x θ).1 ∈ O) → continuousDef A x g → g = 1

def complexContinuousDef_9 : Prop := auxDef_5089 fun {k d} A Ω => ∀ (H : ℝ × ℂ → AuxNs1909 k d) x x' g, Continuous H → (∀ w, (H w).AuxNs285) →
  (∀ l, H (2 * Real.pi, l) = H (0, l)) → (∀ θ, {l | ¬(H (θ, l)).aux_sym_8606}.Finite ∧ (x θ).1 = H (θ, 0) ∧ (x' θ).1 = H (θ, 1)) →
    x 0 ∈ Ω → continuousDef A x g → x' 0 ∈ Ω ∧ continuousDef A x' g

def complexAnalyticEventuallyDef_15 : Prop := auxDef_5089 fun {k d} A Ω => ∀ (u : ℂ → AuxNs1909 k d) (e : ℤ), AnalyticAt ℂ u 0 → ¬AuxNs1909.complexDef_341 u →
  ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x g, x 0 ∈ Ω → (∀ θ, (x θ).1 = AuxNs1909.aux_sym_226 (circleMap 0 r θ ^ e) (u (circleMap 0 r θ))) →
    continuousDef A x g → ∃ b, ∀ t, A.c t (g • b) = A.c t b - e

def complexAnalyticEventuallyDef_13 : Prop := auxDef_5089 fun {k d} A Ω => ∀ u : ℂ → AuxNs1909 k d, AnalyticAt ℂ u 0 → ¬(u 0).AuxNs285 →
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), (u s).aux_sym_8606) → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x g, x 0 ∈ Ω → (∀ θ, (x θ).1 = u (circleMap 0 r θ)) →
    continuousDef A x g → g ≠ 1

def complexEventuallyNhdsDef_21 : Prop := auxDef_5089 fun {k d} A Ω => ∀ (y : ℂ → aux_sym_8606 k d) N e u,
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt y s ∧ y s ∈ Ω) → AuxNs1909.AuxNs6188 (fun s => (y s).1) N e u → ¬AuxNs1909.complexDef_341 u →
    A.AuxNs407 y (A.auxDef_9381 (-(e / N))) ∧ A.AuxNs407 y fun g => g = 1 ↔ e = 0 ∧ (u 0).AuxNs285

end aux_sym_5167.aux_sym_7962.AuxNs5779
