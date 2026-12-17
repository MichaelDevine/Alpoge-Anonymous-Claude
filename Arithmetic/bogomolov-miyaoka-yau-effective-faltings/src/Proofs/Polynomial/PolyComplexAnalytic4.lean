import Proofs.MvPolynomial.MvpolyPolyMatrix97
import Proofs.Convex.ConvexIntegralComplex
import Proofs.General.AuxLemmas866

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace aux_sym_5167.aux_sym_7962.AuxNs5779
open Order AuxNs102 Complex

def AuxNs136 {P B G : Type} [TopologicalSpace P] [Group G] (K : B → B → G) (x : P → B) (f : P → G) : Prop :=
  ∀ p, ∀ᶠ p' in 𝓝 p, f p' = K (x p) (x p') * f p

def aux_sym_8435 {B G : Type} [Group G] (K : B → B → G) (x : ℝ → B) (g : G) : Prop :=
  ∃ f, AuxNs136 K x f ∧ f 0 = 1 ∧ f (2 * Real.pi) = g

def continuousDef_24 : Prop := ∀ (B G : Type) [TopologicalSpace B] [Group G] (K : B → B → G), auxDef_7880 K →
  (∀ x : ℝ → B, Continuous x → (∃! g, aux_sym_8435 K x g) ∧ ∀ g, Function.Periodic x (2 * Real.pi) → aux_sym_8435 K x g →
    ∀ n : ℤ, aux_sym_8435 K (fun θ => x (n * θ)) (g ^ n)) ∧ ∀ (x : ℝ × ℝ → B) g g', Continuous x →
  Function.Periodic x (2 * Real.pi, 0) → Function.Periodic x (0, 2 * Real.pi) → aux_sym_8435 K (fun θ => x (θ, 0)) g →
    aux_sym_8435 K (fun θ => x (0, θ)) g' → Commute g g' ∧ aux_sym_8435 K (fun θ => x (θ, θ)) (g' * g)

abbrev AuxNs46 (d : ℕ) : Type := {b : Fin d → ℂ // (aux_decl_332 b).Separable}

structure AuxNs141 (d : ℕ) where
  y : AuxNs46 d → Fin d → ℂ
  π : AuxNs46 d → AuxNs46 d → Perm (Fin d)
  K : AuxNs46 d → AuxNs46 d → MulAut (Order.aux_sym_348 d)
  prod : ∀ b, aux_decl_332 b.1 = ∏ i, (X - C (y b i))
  sorted : ∀ b, StrictMono fun i => toLex ((y b i).re, (y b i).im)
  aux_sym_3679 : ∀ b p, Tendsto (fun b' => y b' (π b b' p)) (𝓝 b) (𝓝 (y b p))
  cocycle : auxDef_7880 K
  lift : ∀ b b', AuxNs1031 (π b b') (K b b')
  low : ∀ b b' (P : Finset (Fin d)), (∀ p ∈ P, ∀ q ∉ P, q < p → π b b' q < π b b' p) →
    K b b' (aux_sym_160 P) = aux_sym_160 (P.map (π b b').toEmbedding)

def AuxNs6016 : Prop := ∀ d : ℕ, ∃ lift : Perm (Fin d) → MulAut (Order.aux_sym_348 d), (∀ π, AuxNs1031 π (lift π)) ∧
  (∀ π π', auxDef_8143 π π' → lift (π' * π) = lift π' * lift π) ∧ ∀ (π : Perm (Fin d)) (P : Finset (Fin d)),
    (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) → lift π (aux_sym_160 P) = aux_sym_160 (P.map π.toEmbedding)

def polyComplexEventuallyDef_2 : Prop := ∀ (d : ℕ) (b : Fin d → ℂ), (aux_decl_332 b).Monic ∧ (aux_decl_332 b).natDegree = d ∧
  (∃ v : (Fin d → ℂ) → Fin d → ℂ, AnalyticOnNhd ℂ v univ ∧ ∀ y, aux_decl_332 (v y) = ∏ i, (X - C (y i))) ∧
  (∀ b', aux_decl_332 b' = aux_decl_332 b → b' = b) ∧ ∀ y : Fin d → ℂ, aux_decl_332 b = ∏ i, (X - C (y i)) → ∀ δ > (0 : ℝ),
    ∀ᶠ b' in 𝓝 b, ∃ y' : Fin d → ℂ, aux_decl_332 b' = ∏ i, (X - C (y' i)) ∧ ‖y' - y‖ < δ

def auxDef_8737 : Prop := ∀ d : ℕ, Nonempty (AuxNs141 d)

def AuxNs4590 : Prop := ∀ (d : ℕ) (R : AuxNs141 d) (x : ℝ → AuxNs46 d) (a : ℝ) g, Continuous x →
  (∀ θ i, (R.y (x θ) i).re ≠ a) → aux_sym_8435 R.K x g → g (aux_sym_160 .univ) = aux_sym_160 .univ ∧
    g (aux_sym_160 {i | (R.y (x 0) i).re < a}) = aux_sym_160 {i | (R.y (x 0) i).re < a}

def complexContinuousNormDef_3 : Prop := ∀ (d : ℕ) (R : AuxNs141 d) (x : ℝ → AuxNs46 d) (col : Fin d → ℕ) (c : Fin d → ℂ) (m : ℕ) g,
  Continuous x → Monotone col → (∀ i j, col i = col j → c i = c j) → (∀ i j, col i < col j →
    (c i).re + ‖R.y (x 0) i - c i‖ < (c j).re - ‖R.y (x 0) j - c j‖) →
  (∀ θ : ℝ, aux_decl_332 (x θ).1 = ∏ i, (X - C (c i + exp (m * θ * I) * (R.y (x 0) i - c i)))) → aux_sym_8435 R.K x g → auxDef_9720 col m g

def complexAnalyticEventuallyDef_20 : Prop := ∀ (d : ℕ) (b : ℂ → Fin d → ℂ), AnalyticAt ℂ b 0 → (∀ᶠ s in 𝓝[≠] (0 : ℂ), (aux_decl_332 (b s)).Separable) →
  ∃ (N : ℕ) (y : ℂ → Fin d → ℂ), 0 < N ∧ AnalyticAt ℂ y 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), aux_decl_332 (b (s ^ N)) = ∏ i, (X - C (y s i))

def complexAnalyticEventuallyDef_17 : Prop := ∀ (d : ℕ) (R : AuxNs141 d) (y : ℂ → Fin d → ℂ), AnalyticAt ℂ y 0 →
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (y s)) → (∀ i j, (y 0 i).re = (y 0 j).re → y 0 i = y 0 j) →
  ∃ ω : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (m : ℕ) (x : ℝ → AuxNs46 d) g,
    (∀ θ, aux_decl_332 (x θ).1 = ∏ i, (X - C (y (circleMap 0 r (ω + m * θ)) i))) → aux_sym_8435 R.K x g →
      ∃ (col : Fin d → ℕ) (φ : MulAut (Order.aux_sym_348 d)) (l : List (MulAut (Order.aux_sym_348 d))), g = l.prod * φ ∧ Monotone col ∧
        auxDef_9720 col m φ ∧ (∀ ψ ∈ l, ∃ col', Monotone col' ∧ auxDef_9720 col' m ψ) ∧ ∀ p q i j,
          R.y (x 0) p = y (circleMap 0 r ω) i → R.y (x 0) q = y (circleMap 0 r ω) j → (col p = col q ↔ y 0 i = y 0 j)

variable {k d : ℕ}

def aux_sym_8954 (u : AuxNs1909 k d) (a h : ℝ) : Prop := (u.F ⟨a, h⟩).Separable

def aux_sym_7570 (u : AuxNs1909 k d) (a b h : ℝ) : Prop := a ≤ b ∧ (∀ t, aux_sym_8954 u a t ∧ aux_sym_8954 u b t) ∧ ∀ x ∈ Icc a b, aux_sym_8954 u x h

def aux_decl_857 : Prop := ∀ k d : ℕ, 0 < k →
  IsCoveringMapOn (fun z : {z : (AuxNs1909 k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1)
    {w | (w.1.F w.2).Separable} ∧ IsOpen {w : AuxNs1909 k d × ℂ | (w.1.F w.2).Separable} ∧ ∀ u : AuxNs1909 k d,
  (∀ T, (u.F T).Monic ∧ (u.F T).natDegree = k) ∧ {T | ¬(u.F T).Separable}.Finite ∧
  (∃ ρ : ℝ, ∀ᶠ u' in 𝓝 u, ∀ T, ρ < ‖T‖ → (u'.F T).Separable) ∧ (∀ β, (u.F β).Separable → u.complexEventuallyNhdsDef_29 β k) ∧
  ∀ (O : Set ℂ) (Y : ℂ → ℂ), IsOpen O → ContinuousOn Y O → (∀ T ∈ O, (T, Y T) ∈ u.aux_sym_5632 O) → DifferentiableOn ℂ Y O

def complexContinuousNormDef : Prop := ∀ k d : ℕ, 0 < k → ∃ (ρ : AuxNs1909 k d → ℝ) (W : AuxNs1909 k d × ℂ → ℂ), Continuous ρ ∧
  ContinuousOn W {w | ρ w.1 < ‖w.2‖} ∧ ∀ u t, ρ u < ‖t‖ → t ≠ 0 ∧ (u.F (t ^ k)).Separable ∧
    BijOn (fun t' => W (u, t')) {t' | t' ^ k = t ^ k} ((u.F (t ^ k)).rootSet ℂ)

structure Frame (k d : ℕ) where
  Y : Fin k → AuxNs1909 k d × ℝ × ℝ → ℂ
  M : AuxNs1909 k d → ℝ → ℝ → ℝ → Perm (Fin k)
  line : ∀ u a h, (∀ t, aux_sym_8954 u a t) → BijOn (fun j => Y j (u, a, h)) univ ((u.F ⟨a, h⟩).rootSet ℂ) ∧
    (∀ j, ContinuousAt (Y j) (u, a, h)) ∧ ∀ᶠ w in 𝓝 (u, a), ∀ t, aux_sym_8954 w.1 w.2 t
  cross : ∀ u a b h j, aux_sym_7570 u a b h → ∃ η : ℝ → ℂ, ContinuousOn η (Icc a b) ∧
    (∀ x ∈ Icc a b, (u.F ⟨x, h⟩).IsRoot (η x)) ∧ η a = Y j (u, a, h) ∧ η b = Y (M u a b h j) (u, b, h)
  low : ∀ u, ∀ᶠ h in atBot, ∀ a b, aux_sym_7570 u a b h → M u a b h = 1
  top : ∀ u, ∀ᶠ a in atTop, aux_sym_7570 u (-a) a a ∧ ∀ j j', (M u (-a) a a).SameCycle j j'

def auxDef_7911 : Prop := ∀ k d : ℕ, 0 < k → Nonempty (Frame k d)

def auxDef_5234 : Prop := ∀ (k d : ℕ) (S : Frame k d) (u : AuxNs1909 k d) (a b h : ℝ), 0 < k → aux_sym_7570 u a b h →
  (∀ c, aux_sym_7570 u b c h → S.M u a c h = S.M u b c h * S.M u a b h) ∧
  (∀ h', h ≤ h' → (∀ x ∈ Icc a b, ∀ t ∈ Icc h h', aux_sym_8954 u x t) → S.M u a b h' = S.M u a b h) ∧
  ∀ᶠ u' in 𝓝 u, aux_sym_7570 u' a b h ∧ S.M u' a b h = S.M u a b h

def complexEventuallyNhdsDef : Prop := ∀ (k d : ℕ) (S : Frame k d) (u : AuxNs1909 k d) (a b h h' : ℝ) (β : ℂ), 0 < k → β.re ∈ Ioo a b →
  β.im ∈ Ioo h h' → (∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → aux_sym_8954 u x t) →
  u.complexEventuallyNhdsDef_29 β (Nat.card (Quot fun v w => (S.M u a b h' * (S.M u a b h)⁻¹) v = w)) ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
    ∀ x t j j', (⟨x, t⟩ : ℂ) ∈ ball β r → x ≠ β.re →
      (if x < β.re then (S.M u a b h)⁻¹ * S.M u a b h' else S.M u a b h' * (S.M u a b h)⁻¹).SameCycle j j' →
        (⟨x, t⟩, S.Y j' (u, x, t)) ∈ connectedComponentIn (u.aux_sym_5632 (ball β r \ {β})) (⟨x, t⟩, S.Y j (u, x, t))

def complexEventuallyNhdsDef_2 : Prop := ∀ (k d : ℕ) (S : Frame k d) (u : AuxNs1909 k d) (a b : ℝ) (l : Fin k → ℂ), 0 < k →
  (∀ a' b' h j, a < a' → b' < b → aux_sym_7570 u a' b' h → l (S.M u a' b' h j) = l j) → ∃ e : ℂ × ℂ → ℂ,
    (∀ z ∈ u.aux_sym_5632 {T | T.re ∈ Ioo a b}, e z ∈ range l ∧ ∀ᶠ z' in 𝓝[u.aux_sym_5632 univ] z, e z' = e z) ∧
    ∀ x ∈ Ioo a b, (∀ t, aux_sym_8954 u x t) → ∀ t j, e (⟨x, t⟩, S.Y j (u, x, t)) = l j

def auxDef_1866 : Prop := ∀ k d : ℕ, AnalyticOnNhd ℂ (fun w : ℂ × AuxNs1909 k d => AuxNs1909.aux_sym_226 w.1 w.2) univ ∧
  ∀ (u : AuxNs1909 k d) (κ : ℂ), AuxNs1909.aux_sym_226 1 u = u ∧ (∀ κ', AuxNs1909.aux_sym_226 (κ' * κ) u = AuxNs1909.aux_sym_226 κ' (AuxNs1909.aux_sym_226 κ u)) ∧
    (∀ y : Fin d → ℂ, aux_decl_332 u.2 = ∏ i, (X - C (y i)) → aux_decl_332 (AuxNs1909.aux_sym_226 κ u).2 = ∏ i, (X - C (κ ^ k * y i))) ∧
    (κ ≠ 0 → (∀ T, ((AuxNs1909.aux_sym_226 κ u).F (κ ^ k * T)).Separable ↔ (u.F T).Separable) ∧
      ((AuxNs1909.aux_sym_226 κ u).AuxNs285 ↔ u.AuxNs285) ∧ ((AuxNs1909.aux_sym_226 κ u).aux_sym_8606 ↔ u.aux_sym_8606)) ∧
    (‖κ‖ = 1 → ∀ v : ℂ → AuxNs1909 k d, AuxNs1909.complexDef_341 (fun s => AuxNs1909.aux_sym_226 κ (v s)) → AuxNs1909.complexDef_341 v)

end aux_sym_5167.aux_sym_7962.AuxNs5779
