import Proofs.MvPolynomial.MvpolyPolyIdeal10
import Proofs.Measure.MeasurableMeasureIntegral29
import Proofs.Measure.MeasurableMeasureIntegral19

set_option autoImplicit false
noncomputable section
namespace aux_sym_10601.Z
open MeasureTheory Filter Topology Metric Set MvPolynomial aux_sym_10601.K aux_sym_10583
open scoped NNReal ENNReal
open Function (Injective update)
open AuxNs3410.aux_sym_5701 (aux_sym_1908 aux_sym_7528 aux_sym_10665)
open AuxNs2240.aux_sym_995 (E AuxStruct114 aux_decl_194)

section aux_sym_4681
variable {ι : Type} [Fintype ι] {k : ℕ}
def aux_sym_384 (k : ℕ) (Z : Set (ι → ℂ)) : Prop := ∃ (p : Ideal (MvPolynomial ι ℂ)) (σ : MvPolynomial ι ℂ), p.IsPrime ∧ σ ∉ p ∧
  Algebra.trdeg ℂ (MvPolynomial ι ℂ ⧸ p) = k ∧ Z = {x ∈ aux_sym_1908 p | eval x σ ≠ 0}
def aux_sym_6166 (Z : Set (ι → ℂ)) (P : MvPolynomial ι ℂ) : Prop := ∃ x ∈ Z, eval x P ≠ 0
def aux_sym_90 (Z : Set (ι → ℂ)) (P : MvPolynomial ι ℂ) : Set (ι → ℂ) := {x ∈ Z | eval x P ≠ 0}
def ev {μ : Type} (q : μ → MvPolynomial ι ℂ) (x : ι → ℂ) : μ → ℂ := fun j => eval x (q j)
def AuxStruct76 (Z : Set (ι → ℂ)) (D : Set (E k)) (γ : E k → ι → ℂ) : Prop := AuxNs677 D γ Z ∧ IsPreconnected D ∧ InjOn γ D ∧
  (∀ z ∈ D, Injective (fderiv ℂ γ z)) ∧ ∀ P, aux_sym_6166 Z P → aux_sym_6166 (γ '' D) P
def aux_sym_5128 (Z : Set (ι → ℂ)) (u : (ι → ℂ) → ℝ) : Prop := ContinuousOn u Z ∧ (∃ C : ℝ, ∀ x ∈ Z, u x ≤ C * aux_sym_98 x + C) ∧
  ∃ w : ℕ → (ι → ℂ) → ℝ, AuxNs366 fun κ _ _ => ∀ (D : Set (κ → ℂ)) γ, AuxNs677 D γ Z → aux_sym_1633 D (u ∘ γ) (w · ∘ γ)
def aux_sym_10331 (Z : Set (ι → ℂ)) (u : Fin k → (ι → ℂ) → ℝ) (m : Measure (ι → ℂ)) : Prop := m Zᶜ = 0 ∧ (∀ P, aux_sym_6166 Z P → m {x | eval x P = 0} = 0) ∧
  ∀ D γ, AuxStruct76 Z D γ → ∀ A ⊆ D, MeasurableSet A → m (γ '' A) = aux_sym_9440 D (u · ∘ γ) A
def aux_sym_3795 (Z : Set (ι → ℂ)) (u : Fin k → (ι → ℂ) → ℝ) : Measure (ι → ℂ) := Classical.epsilon (aux_sym_10331 Z u)
def aux_sym_4644 {μ : Type} [Fintype μ] (Z : Set (ι → ℂ)) (π : (ι → ℂ) → μ → ℂ) (Z' : Set (μ → ℂ)) : Prop := MapsTo π Z Z' ∧ (∀ P, aux_sym_6166 Z' P → aux_sym_6166 (π '' Z) P) ∧
  ∃ (q : μ → MvPolynomial ι ℂ) (b : MvPolynomial ι ℂ), ∀ x ∈ Z, eval x b ≠ 0 ∧ π x = (eval x b)⁻¹ • ev q x
def aux_sym_10648 (o : ι) (x : ι → ℂ) : ι → ℂ := (x o)⁻¹ • x
def aux_sym_120 (p : Ideal (MvPolynomial ι ℂ)) (o : ι) : Set (ι → ℂ) := {x ∈ aux_sym_1908 p | x o = 1}
def aux_sym_10993 (r : ℕ) (p : Ideal (MvPolynomial ι ℂ)) (o : ι) : Prop := p.IsPrime ∧ Hom p ∧ X o ∉ p ∧ Algebra.trdeg ℂ (MvPolynomial ι ℂ ⧸ p) = (r + 1 : ℕ)
end aux_sym_4681
def auxDef_8334 (P : ∀ {ι : Type} [Fintype ι] (k : ℕ), Set (ι → ℂ) → Prop) : Prop := ∀ (ι : Type) [Fintype ι] k (Z : Set (ι → ℂ)), aux_sym_384 k Z → P k Z

def aux_sym_3121 : Prop := (auxDef_8334 fun {ι _} k Z => (∀ P, aux_sym_6166 Z P → aux_sym_384 k (aux_sym_90 Z P)) ∧ ∃ p y N w, ∃ C : ℝ, 0 < N ∧ Z ⊆ aux_sym_1908 p ∧ aux_sym_7528 p ⊥ (ev (μ := Fin k) y) N w ∧
    aux_sym_6166 Z (bind₁ y w) ∧ aux_sym_90 (aux_sym_1908 p) (bind₁ y w) ⊆ Z ∧ (∀ P, aux_sym_6166 Z P ↔ P ∉ p) ∧ ∀ x ∈ aux_sym_1908 p, aux_sym_98 x ≤ C * aux_sym_98 (ev y x) + C) ∧
  ∀ (ι : Type) [Fintype ι] r p (o : ι), aux_sym_10993 r p o → aux_sym_384 r (aux_sym_120 p o) ∧ ∀ m P, P.IsHomogeneous m → (aux_sym_6166 (aux_sym_120 p o) P ↔ P ∉ p)
def auxDef_13077 : Prop := auxDef_8334 fun _ Z => ∀ P, aux_sym_6166 Z P → Z ⊆ closure (aux_sym_90 Z P) ∧ ∃ w, aux_sym_6166 Z w ∧ P ∣ w ∧ IsPreconnected (aux_sym_90 Z w)
def mvpolyComplexFilterDef : Prop := ∀ (ι : Type) [Fintype ι] (Z : Set (ι → ℂ)), (∀ u v (c : ℝ≥0) (a : ℝ), aux_sym_5128 Z u → aux_sym_5128 Z v → aux_sym_5128 Z (fun x => u x + c * v x + a) ∧ aux_sym_5128 Z (u ⊔ v)) ∧
  (∀ (μ : Type) [Fintype μ] (q : μ → MvPolynomial ι ℂ), (∀ x ∈ Z, ev q x ≠ 0) → aux_sym_5128 Z (aux_decl_292 ∘ ev q)) ∧
  ∀ (u : ℕ → (ι → ℂ) → ℝ) v, (∀ l, aux_sym_5128 Z (u l) ∧ AuxNs366 fun κ _ _ => ∀ (D : Set (κ → ℂ)) γ, AuxNs677 D γ Z → AuxNs2056 D (u l ∘ γ)) → TendstoUniformlyOn u v atTop Z → aux_sym_5128 Z v
def Loc {ι : Type} [Fintype ι] {k : ℕ} (Z : Set (ι → ℂ)) (u : Fin k → (ι → ℂ) → ℝ) : Prop := ∀ (D : Set (E k)) γ, AuxNs677 D γ Z → AuxNs149 D (u · ∘ γ)
def auxDef_9209 : Prop := auxDef_8334 fun {ι _} k Z => (∀ u : Fin k → _, Loc Z u → aux_sym_10331 Z u (aux_sym_3795 Z u)) ∧ ∀ (m m' : Measure (ι → ℂ)) (O : Set (ι → ℂ)) Q, IsOpen O → aux_sym_6166 Z Q → m Zᶜ = 0 →
  (∀ P, aux_sym_6166 Z P → m {x | eval x P = 0} = 0) → (∀ (D : Set (E k)) γ, AuxStruct76 Z D γ → MapsTo γ D (aux_sym_90 O Q) → ∀ A ⊆ D, MeasurableSet A → m (γ '' A) ≤ m' (γ '' A)) →
    m.restrict O ≤ m'
def complexCompactDef : Prop := auxDef_8334 fun {ι _} k Z => ∀ p y N w, p.IsPrime → aux_sym_7528 p ⊥ (ev (μ := Fin k) y) N w → Z = aux_sym_90 (aux_sym_1908 p) (bind₁ y w) → ∀ (K : Set (ι → ℂ)) (u u' : Fin k → _),
  IsCompact K → K ⊆ Z → (∀ i, aux_sym_5128 Z (u i) ∧ aux_sym_5128 Z (u' i) ∧ EqOn (u i) (u' i) (Z \ K)) → aux_sym_3795 Z u K = aux_sym_3795 Z u' K
def auxDef_4036 : Prop := auxDef_8334 fun k Z => ∀ u u' : Fin k → _, (∀ i, aux_sym_5128 Z (u i) ∧ aux_sym_5128 Z (u' i) ∧ ∃ C : ℝ, ∀ x ∈ Z, u i x ≤ u' i x + C) →
  aux_sym_3795 Z u univ ≤ aux_sym_3795 Z u' univ ∧ aux_sym_3795 Z u' univ ≠ ⊤
def aux_sym_10769 : Prop := auxDef_8334 fun k Z => ∀ u u' a b (g C : ℝ) (ε : ℝ≥0), aux_sym_5128 Z u → aux_sym_5128 Z u' → aux_sym_5128 Z a → aux_sym_5128 Z b →
  (∀ x ∈ Z, |u x - u' x| ≤ g ∧ a x ≤ ε * u' x + C ∧ b x ≤ ε * u' x + C) → (aux_sym_3795 Z fun _ : Fin k => u).real {x | g < a x - b x} ≤
    (aux_sym_3795 Z fun _ : Fin k => u').real {x | -g ≤ a x - b x} + ((1 + ε) ^ k - 1) * (aux_sym_3795 Z fun _ : Fin k => u').real univ
def auxDef_6107 : Prop := auxDef_8334 fun k Z => auxDef_8334 fun j Z' => ∀ π, aux_sym_4644 Z π Z' → (∀ (D : Set (E k)) γ, AuxStruct76 Z D γ → (∀ z ∈ D, aux_sym_332 (π ∘ γ) z ≤ j) ∧ ∃ z ∈ D, aux_sym_332 (π ∘ γ) z = j) ∧
  (j = k → (∀ P, aux_sym_6166 Z P → ∃ Q, aux_sym_6166 Z' Q ∧ ∀ x ∈ Z, eval x P = 0 → eval (π x) Q = 0) ∧
    ∃ (N : ℕ) (Q : _), 0 < N ∧ aux_sym_6166 Z' Q ∧ ∀ y ∈ aux_sym_90 Z' Q, {x ∈ Z | π x = y}.encard = N)
def measurableIntegralComplexDef_4 : Prop := auxDef_8334 fun k Z => ∀ (μ : Type) [Fintype μ] (Z' : Set (μ → ℂ)) π (u : Fin k → _), aux_sym_384 k Z' → aux_sym_4644 Z π Z' → Loc Z' u → ∀ g, Measurable g →
  ∫⁻ x, g x ∂aux_sym_3795 Z (u · ∘ π) = ∫⁻ y, ∑' x : {x ∈ Z | π x = y}, g x ∂aux_sym_3795 Z' u
def auxDef_2938 : Prop := auxDef_8334 fun k Z => auxDef_8334 fun j Z' => ∀ (μ : Type) [Fintype μ] (Z₀ : Set (μ → ℂ)) π π₀ (s : Finset (Fin k)), aux_sym_384 k Z₀ → aux_sym_4644 Z π Z' → aux_sym_4644 Z π₀ Z₀ →
  (aux_sym_3795 Z (fun i => if i ∈ s then aux_sym_98 ∘ π else aux_sym_98 ∘ π₀) = 0 ↔ j < s.card)
def complexDef_522 : Prop := ∀ (T : aux_sym_10109 ℂ) G, AuxStruct114 T G → ∀ (ι : Type) [Fintype ι] (Z : Set (ι → ℂ)) q, MapsTo (ev q) Z (aux_decl_194 T) → aux_sym_5128 Z (G ∘ ev q)

variable (S : aux_sym_10109 ℂ) (G : (S.ι → ℂ) → ℝ) (o : S.ι)
def aux_sym_255 (r : ℕ) (p : Ideal S.R) : Measure (S.ι → ℂ) := (aux_sym_3795 (aux_sym_120 p o) (fun _ : Fin r => G) univ)⁻¹ • aux_sym_3795 (aux_sym_120 p o) fun _ : Fin r => G
def aux_sym_262 (n : ℕ) (x : S.ι → ℂ) : S.ι → ℂ := aux_sym_10648 o (S.aux_sym_387^[n] x)
def aux_sym_10952 (r : ℕ) (p : Ideal S.R) : Prop := ∃ φ : ℕ → ℕ, StrictMono φ ∧
  measureIntegralTendstoDef univ atTop (fun M => (φ M : ℝ≥0∞)⁻¹ • ∑ n ∈ Finset.range (φ M), (aux_sym_255 S G o r p).map (aux_sym_262 S o n)) (aux_sym_255 S G o (S.n - 1) S.I)
def aux_sym_4509 {r : ℕ} (p : Ideal S.R) (n : ℕ) (l : (S.ι → ℂ) →L[ℂ] E r) (c : E r) (e C : ℝ) (s : E r → S.ι → ℂ) : Prop := aux_sym_10665 s c e ∧
  ∀ w ∈ ball c e, s w ∈ aux_sym_120 p o ∧ aux_sym_262 S o n (s w) o = 1 ∧ l (aux_sym_262 S o n (s w)) = w ∧ ‖aux_sym_262 S o n (s w)‖ ≤ C
def aux_sym_8373 : Prop := ∀ (S : aux_sym_10109 ℂ) G o r p, AuxStruct114 S G → S.I ≤ p → aux_sym_10993 r p o → ∃ L : Finset ((S.ι → ℂ) →L[ℂ] E r),
  (∃ C : ℕ, ∀ n, ∀ l ∈ L, ∀ᵐ w, {x ∈ aux_sym_120 p o | aux_sym_262 S o n x o = 1 ∧ l (aux_sym_262 S o n x) = w}.encard ≤ (C * S.d ^ (n * r) : ℕ)) ∧
  ∀ R ε : ℝ, 0 < ε → ∃ e > (0 : ℝ), ∃ C : ℝ, ∀ n, (aux_sym_255 S G o r p).real {x | aux_sym_262 S o n x o = 1 ∧ ‖aux_sym_262 S o n x‖ ≤ R ∧
    ¬ ∃ l ∈ L, ∃ s, aux_sym_4509 S o p n l (l (aux_sym_262 S o n x)) e C s ∧ s (l (aux_sym_262 S o n x)) = x} ≤ ε
def auxDef_8819 : Prop := ∀ (S : aux_sym_10109 ℂ) o r p, S.I ≤ p → aux_sym_10993 r p o → ∃ g : (S.ι → ℂ) ≃L[ℂ] S.ι → ℂ, ∀ n (φ : Fin r ↪ S.ι), X o ∉ S.push^[n] p →
  ∃ N w, 0 < N ∧ aux_sym_7528 p ⊥ (fun x => (Fin.cons (S.aux_sym_387^[n] x o) (g (S.aux_sym_387^[n] x) ∘ φ) : E (r + 1))) N w ∧
    ∀ x ∈ aux_sym_1908 p, S.aux_sym_387^[n] x o = 0 → g (S.aux_sym_387^[n] x) ∘ φ = 0 → x = 0
def auxDef_13631 : Prop := auxDef_8334 fun {ι _} k Z => ∃ c : ℕ, ∀ (m : ℕ) (q : Fin k → _) b, 1 ≤ m → (∀ i, (q i).totalDegree ≤ m) → b.totalDegree ≤ m → aux_sym_6166 Z b →
  aux_sym_4644 (aux_sym_90 Z b) (fun x => (eval x b)⁻¹ • ev q x) univ → ∃ δ, aux_sym_6166 Z δ ∧ b ∣ δ ∧ δ.totalDegree ≤ c * m ∧ ∃ aux_sym_4569 : E k → MvPolynomial ι ℂ → MvPolynomial ι ℂ,
    (∀ v P, (aux_sym_4569 v P).totalDegree ≤ P.totalDegree + c * m) ∧ ∀ x ∈ aux_sym_90 Z δ, ∃ s : E k → ι → ℂ, ∃ z, AnalyticAt ℂ s z ∧ s z = x ∧ map s (𝓝 z) = 𝓝[Z] x ∧
      (∀ᶠ w in 𝓝 z, (eval (s w) b)⁻¹ • ev q (s w) = w) ∧ ∀ v P, eval x δ * fderiv ℂ (fun w => eval (s w) P) z v = eval x (aux_sym_4569 v P)
def complexDistNormDef_11 : Prop := ∃ Γ : Finset ℂ, ∀ R : ℝ, ∃ A ≥ (1 : ℝ), ∀ (e : ℝ) (φ : ℂ → ℂ), AnalyticOnNhd ℂ φ (ball 0 e) → (∀ τ ∈ ball (0 : ℂ) e, φ τ ∉ Γ) → ‖φ 0‖ ≤ R →
  ∀ τ ∈ ball (0 : ℂ) (e / A), ‖φ τ‖ ≤ A
def aux_sym_8814 {k : ℕ} (φ : E k → ℂ) (c v : E k) (j : ℕ) : ℂ := iteratedDeriv j (fun τ : ℂ => φ (c + τ • v)) 0 / j.factorial
def auxDef_10730 : Prop := ∀ k, ∃ A ≥ (1 : ℝ), ∀ (φ : E k → ℂ) c (t : ℝ), 0 < t → AnalyticAt ℂ φ c → (∀ j, Continuous (aux_sym_8814 φ c · j)) ∧
  (volume (ball (0 : E k) 1) ≤ 2 * volume {v ∈ ball (0 : E k) 1 | ∀ j ≥ 1, ‖aux_sym_8814 φ c v j‖ ≤ t ^ j} → ∀ v ∈ ball (0 : E k) 1, ∀ j ≥ 1, ‖aux_sym_8814 φ c v j‖ ≤ (A * t) ^ j) ∧
  ((∀ v ∈ ball (0 : E k) 1, ∀ j ≥ 1, ‖aux_sym_8814 φ c v j‖ ≤ t ^ j) → ∃ ψ, aux_sym_10665 ψ c (1 / (2 * t)) ∧ ψ =ᶠ[𝓝 c] φ ∧ ∀ w ∈ ball c (1 / (2 * t)), ‖ψ w - φ c‖ ≤ 1)
def aux_sym_1601 {ι μ : Type} [Fintype ι] {k : ℕ} (Z : Set (ι → ℂ)) (π : (ι → ℂ) → E k) (ψ : (ι → ℂ) → μ → ℂ) (t : ℝ) (x : ι → ℂ) : Prop := ∃ s, AnalyticAt ℂ s (π x) ∧ s (π x) = x ∧
  (∀ᶠ w in 𝓝 (π x), s w ∈ Z ∧ π (s w) = w) ∧ ∀ i, ∀ v ∈ ball (0 : E k) 1, ∀ j ≥ 1, ‖aux_sym_8814 (fun w => ψ (s w) i) (π x) v j‖ ≤ t ^ j
def aux_sym_626 {ι μ : Type} [Fintype ι] (q : μ → MvPolynomial ι ℂ) (b : MvPolynomial ι ℂ) (x : ι → ℂ) : μ → ℂ := (eval x b)⁻¹ • ev q x
def auxDef_11301 : Prop := auxDef_8334 fun {ι _} k Z => ∃ c : ℕ, ∀ (m : ℕ) (μ : Type) [Fintype μ] (q : μ → _) b (φ : Fin k → μ), 1 ≤ m → (∀ i, (q i).totalDegree ≤ m) → b.totalDegree ≤ m →
  aux_sym_6166 Z b → aux_sym_4644 (aux_sym_90 Z b) (aux_sym_626 (q ∘ φ) b) univ → ∃ (δ : _) (A : ℕ → (ι → ℂ) → ℝ), aux_sym_6166 Z δ ∧ b ∣ δ ∧ δ.totalDegree ≤ c * m ∧ Monotone A ∧
    (∀ J, aux_sym_5128 (aux_sym_90 Z δ) (A J) ∧ ∃ C : ℝ, ∀ x ∈ aux_sym_90 Z δ, A J x ≤ c * m * aux_sym_98 x + C) ∧ ∀ x ∈ aux_sym_90 Z δ, ∀ t ≥ (1 : ℝ),
      (aux_sym_1601 Z (aux_sym_626 (q ∘ φ) b) (fun x => Sum.elim x (aux_sym_626 q b x)) t x → ∀ J, A J x ≤ 2 * Real.log ‖eval x δ‖ + Real.log t + 1) ∧
      ((∀ J, A J x ≤ 2 * Real.log ‖eval x δ‖ + Real.log t) → aux_sym_1601 Z (aux_sym_626 (q ∘ φ) b) (fun x => Sum.elim x (aux_sym_626 q b x)) t x)
def aux_sym_6624 : Prop := auxDef_8334 fun k Z => ∀ (μ : Type) [Fintype μ] [DecidableEq μ] (q : μ → _) b, (∀ x ∈ Z, eval x b ≠ 0) →
  (aux_sym_3795 Z fun _ : Fin k => aux_sym_98 ∘ aux_sym_626 q b) ≤ ∑ φ : Fin k ↪ μ, aux_sym_3795 Z fun i x => ‖aux_sym_626 q b x (φ i)‖ ^ 2
def auxDef_3078 : Prop := ∀ (ι μ : Type) [Fintype ι] [Fintype μ] r p (o : ι), aux_sym_10993 r p o → ∀ (R : ℝ) (ε : ℝ≥0), 0 < ε → ∃ t ≥ (1 : ℝ), ∀ (m : ℕ) (q : μ → _) b (φ : Fin r → μ) N w,
  1 ≤ m → (∀ i, (q i).IsHomogeneous m) → b.IsHomogeneous m → aux_sym_7528 p ⊥ (ev (Fin.cons b (q ∘ φ) : Fin (r + 1) → _)) N w → 0 < N →
  (∀ x ∈ aux_sym_1908 p, eval x b = 0 → ev (q ∘ φ) x = 0 → x = 0) → aux_sym_4644 (aux_sym_90 (aux_sym_120 p o) b) (aux_sym_626 (q ∘ φ) b) univ ∧
    (∀ᵐ c, m * {x ∈ aux_sym_90 (aux_sym_120 p o) b | aux_sym_626 (q ∘ φ) b x = c}.encard = N) ∧ m * ∫⁻ c, ({x ∈ aux_sym_90 (aux_sym_120 p o) b | aux_sym_626 (q ∘ φ) b x = c ∧ ‖x‖ ≤ R ∧ ‖aux_sym_626 q b x‖ ≤ R ∧
      ¬ aux_sym_1601 (aux_sym_120 p o) (aux_sym_626 (q ∘ φ) b) (fun x => Sum.elim x (aux_sym_626 q b x)) t x}.encard : ℝ≥0∞) ≤ ε * N
def auxDef_8898 : Prop := aux_sym_605 → aux_sym_10643 → matrixComplexNormDef_3 → aux_sym_3121 → mvpolyComplexFilterDef → auxDef_9209 → auxDef_4036 → aux_sym_10769 → measurableIntegralComplexDef_4 → auxDef_2938 → complexDef_522 → auxDef_8819 → auxDef_10730 → auxDef_11301 → aux_sym_6624 → auxDef_3078 → aux_sym_8373

def aux_sym_9311 : Prop := ∀ (S : aux_sym_10109 ℂ) G o, AuxStruct114 S G → X o ∉ S.I → MeasurePreserving (aux_sym_262 S o 1) (aux_sym_255 S G o (S.n - 1) S.I) (aux_sym_255 S G o (S.n - 1) S.I) ∧
  IsProbabilityMeasure (aux_sym_255 S G o (S.n - 1) S.I) ∧ ∀ N e, AuxNs3410.aux_sym_5701.aux_sym_8690 S N e → N = S.d ^ S.n
def complexDistNormDef_5 : Prop := AuxNs3410.aux_sym_5701.auxDef_3007 fun S N => ∀ P ∉ S.I, ∃ W ∉ S.I, ∀ a r s, AuxNs3410.aux_sym_5701.AuxStruct76 S a r s → (∀ z ∈ ball a r, eval (s z) W ≠ 0) → ∀ ε > (0 : ℝ), ∃ b, ∀ i,
  ∃ (m : ℕ) (σ : Fin m → E S.n → S.ι → ℂ), N ^ i ≤ 2 * m ∧ AuxNs3410.aux_sym_5701.aux_sym_10325 S i a (r / 32) σ ∧ ∀ j, ∀ z ∈ ball a (r / 32), S.aux_sym_387^[i] (σ j z) = s z ∧
    ∀ k ≤ i, eval (S.aux_sym_387^[k] (σ j z)) P ≠ 0 ∧ (k + b ≤ i → ‖S.aux_sym_387^[k] (σ j z) - S.aux_sym_387^[k] (σ j a)‖ ≤ ε)

end aux_sym_10601.Z
