import Proofs.Measure.MeasurableMeasureIntegral31

set_option autoImplicit false
noncomputable section
namespace aux_sym_10601
open MeasureTheory Filter Topology Metric Set

abbrev E (k : ℕ) := Fin k → ℂ
def B (N : ℕ) : Set (E N) := ball 0 1
def aux_sym_8435 {k N : ℕ} (O : Set (E k)) (ψ : E k → E N) : Prop := IsOpen O ∧ AnalyticOnNhd ℂ ψ O ∧ MapsTo ψ O (B N)
def AuxNs79 {k n : ℕ} (O : Set (E k)) (ψ : E k → E n) : Prop :=
  IsOpen O ∧ AnalyticOnNhd ℂ ψ O ∧ InjOn ψ O ∧ ∀ t ∈ O, Function.Injective (fderiv ℂ ψ t)

structure aux_sym_1065 (N : ℕ) where
  T : ∀ {k : ℕ}, Set (E k) → (E k → E N) → Measure (E k)
  loc : ∀ {k} (O O' : Set (E k)) ψ ψ', aux_sym_8435 O ψ → IsOpen O' → O' ⊆ O → EqOn ψ ψ' O' → T O' ψ' = (T O ψ).restrict O'
  pull : ∀ {k} (O O' : Set (E k)) ψ γ, aux_sym_8435 O ψ → AuxNs79 O' γ → MapsTo γ O' O →
    ∀ A ⊆ O', MeasurableSet A → T O' (ψ ∘ γ) A = T O ψ (γ '' A)
  up : ∀ {k} (O K : Set (E k)), IsCompact K → K ⊆ O → ∃ C : NNReal, ∀ ψ, aux_sym_8435 O ψ → T O ψ K ≤ C
  cont : ∀ {k} (O : Set (E k)) (ψ : ℕ → E k → E N) ψ', (∀ l, aux_sym_8435 O (ψ l)) → aux_sym_8435 O ψ' → TendstoLocallyUniformlyOn ψ ψ' atTop O →
    ∀ χ : E k → ℝ, Continuous χ → HasCompactSupport χ → tsupport χ ⊆ O → Tendsto (fun l => ∫ t, χ t ∂T O (ψ l)) atTop (𝓝 (∫ t, χ t ∂T O ψ'))
  null : ∀ {k} (O : Set (E k)) ψ (h : E k → ℂ), aux_sym_8435 O ψ → IsPreconnected O → AnalyticOnNhd ℂ h O → (∃ t ∈ O, h t ≠ 0) → T O ψ {t | h t = 0} = 0

structure Box (N s κ : ℕ) where
  I : Type
  [aux_sym_2016 : Countable I]
  β : I → E N → E N
  n : I → ℕ
  d : NNReal
  C : ℝ
  V : Set (E N)
  X : aux_sym_1065 N
  M : aux_sym_1065 N
  q : E N → E s
  l : E s → E κ
  aux_sym_4456 : IsOpen V ∧ V ⊆ ball 0 (1 / 8)
  emb : ∀ i, AuxNs79 (B N) (β i) ∧ MapsTo (β i) (B N) (ball 0 (1 / 4)) ∧ MapsTo (β i) V V ∧ LipschitzOnWith (1 / 2) (β i) (B N)
  anti : ∀ i, ∀ x ∈ B N, ∀ v, ‖v‖ ≤ Real.exp (C * n i) * ‖fderiv ℂ (β i) x v‖
  aux_sym_9193 : Pairwise fun i j => Disjoint (β i '' V) (β j '' V)
  hd : 1 < d ∧ ∀ i, 0 < n i
  sum : HasSum (fun i => ((d : ℝ) ^ (N * n i))⁻¹) 1 ∧ Summable fun i => n i * ((d : ℝ) ^ (N * n i))⁻¹
  scale : ∀ i k (O : Set (E k)) ψ, aux_sym_8435 O ψ →
    X.T O ψ = (d ^ (k * n i)) • X.T O (β i ∘ ψ) ∧ M.T O ψ = (d ^ (k * n i)) • M.T O (β i ∘ ψ)
  pos : X.T V id V ≠ 0
  sub : AnalyticOnNhd ℂ q (B N) ∧ AnalyticOnNhd ℂ l (q '' B N) ∧
    ∀ x ∈ B N, Function.Surjective (fderiv ℂ q x) ∧ Function.Surjective (fderiv ℂ (l ∘ q) x)
  complex_fld_16 : ∀ i, ∃ γ : E s → E s, AnalyticOnNhd ℂ γ (q '' B N) ∧ EqOn (q ∘ β i) (γ ∘ q) (B N)
  Mq : ∀ k (O : Set (E k)) ψ ψ', aux_sym_8435 O ψ → aux_sym_8435 O ψ' → EqOn (q ∘ ψ) (q ∘ ψ') O → M.T O ψ = M.T O ψ'
  aux_sym_3151 : ∃ e : Fin κ → ℂ, (∀ j, 1 < ‖e j‖) ∧ ∀ i, ∃ (c : E κ) (a : Fin κ → Fin κ → ℂ), (∀ j k, a j k ≠ 0 → ‖e k‖ < ‖e j‖) ∧
    ∀ x ∈ B N, ∀ j, l (q x) j = e j ^ n i * l (q (β i x)) j + ∑ k, a j k * l (q (β i x)) k + c j

variable {N s κ : ℕ}
def Box.μ (X : Box N s κ) : Measure (E N) := (X.X.T X.V id X.V)⁻¹ • X.X.T X.V id
def AuxNs6466 {k : ℕ} (b : ℕ) (h : E k → ℂ) (t : E k) : Prop := h =O[𝓝 t] fun u => ‖u - t‖ ^ (b + 1)
abbrev aux_sym_2678 (N b : ℕ) := Fin N → Fin (b + 1)
def aux_sym_5331 {b : ℕ} (c : aux_sym_2678 N b → ℂ) (z : E N) : ℂ := ∑ m, c m * ∏ i, z i ^ (m i : ℕ)
def aux_sym_9112 (X : Box N s κ) (r' j : ℕ) (O : Set (E (r' + j))) (ψ : E (r' + j) → E N) : Prop :=
  (∀ᵐ t ∂X.X.T O ψ, j ≤ Module.finrank ℂ (LinearMap.range (fderiv ℂ (X.q ∘ ψ) t).toLinearMap)) ∧
  (∃ L : Submodule ℂ (E κ), Module.finrank ℂ L + s ≤ κ + j ∧ ∀ t ∈ O, ∀ t' ∈ O, X.l (X.q (ψ t)) - X.l (X.q (ψ t')) ∈ L) ∧
  ∀ (O₁ : Set (E r')) (O₂ : Set (E j)) (γ : E (r' + j) → E (r' + j)) (a₀ : E r'), IsOpen O₁ → IsOpen O₂ → a₀ ∈ O₁ →
    AuxNs79 (image2 Fin.append O₁ O₂) γ → MapsTo γ (image2 Fin.append O₁ O₂) O →
    (∀ a ∈ O₁, ∀ t ∈ O₂, X.q (ψ (γ (Fin.append a t))) = X.q (ψ (γ (Fin.append a₀ t)))) →
    ∀ S, MeasurableSet S → (X.X.T (image2 Fin.append O₁ O₂) (ψ ∘ γ) S = 0 ↔
      ∀ᵐ t ∂X.M.T O₂ (fun t => ψ (γ (Fin.append a₀ t))), X.X.T O₁ (fun a => ψ (γ (Fin.append a t))) {a | Fin.append a t ∈ S} = 0)

structure AuxNs5779 (X : Box N s κ) (r : ℕ) (AuxStruct242 : (E r → E N) → Prop) where
  Y : Type
  [aux_sym_1612 : MeasurableSpace Y]
  [sY : StandardBorelSpace Y]
  P : Measure Y
  [aux_sym_5409 : IsProbabilityMeasure P]
  T : Y ≃ᵐ Y
  inv : MeasurePreserving T P P
  a : Y → X.I
  x : Y → E N
  J : ∀ b, Y → Submodule ℂ (aux_sym_2678 N b → ℂ)
  aux_sym_8596 : (∀ i, MeasurableSet {y | a y = i}) ∧ Measurable x ∧ ∀ b c, Measurable fun y => infDist c (J b y : Set (aux_sym_2678 N b → ℂ))
  law : P.map x = X.μ
  step : ∀ᵐ y ∂P, x y = X.β (a y) (x (T y)) ∧ ∀ b c c', AuxNs6466 b (aux_sym_5331 c ∘ X.β (a y) - aux_sym_5331 c') (x (T y)) → (c ∈ J b y ↔ c' ∈ J b (T y))
  aux_sym_848 : ∀ η > (0 : ENNReal), ∃ (ν : Measure ℝ) (ψ : ℝ → E r → E N) (π : ℝ × E r → Y) (K : ProbabilityTheory.Kernel ℝ (E r)),
    IsFiniteMeasure ν ∧ ProbabilityTheory.IsFiniteKernel K ∧ Measurable (Function.uncurry ψ) ∧ Measurable π ∧
    (ν.compProd K).map π ≤ P ∧ 1 ≤ ν.compProd K univ + η ∧
    ∀ g, AuxStruct242 (ψ g) ∧ AuxNs79 (B r) (ψ g) ∧ MapsTo (ψ g) (B r) (B N) ∧
      (∃ O ⊆ B r, IsOpen O ∧ MapsTo (ψ g) O X.V ∧ K g = X.X.T O (ψ g)) ∧ ∀ᵐ t ∂K g,
      x (π (g, t)) = ψ g t ∧ (∀ b c, c ∈ J b (π (g, t)) ↔ AuxNs6466 b (aux_sym_5331 c ∘ ψ g) t) ∧
      ∀ᵐ t' ∂K g, ∀ k, a (T.symm^[k + 1] (π (g, t))) = a (T.symm^[k + 1] (π (g, t')))

end aux_sym_10601


namespace aux_sym_10601
open MeasureTheory ProbabilityTheory Filter Topology Metric Set G
open scoped Matrix.Norms.Elementwise
attribute [instance] Box.aux_sym_2016 AuxNs5779.aux_sym_1612 AuxNs5779.sY AuxNs5779.aux_sym_5409

structure aux_sym_7418 (N : ℕ) where
  lam : Fin N → ℝ
  b : ℕ
  top : ℝ
  pos : ∀ i, 0 < lam i ∧ lam i ≤ top ∧ top < (b + 1) * lam i
variable {N R s κ : ℕ} (Λ : aux_sym_7418 N)
def aux_sym_7418.wt (m : aux_sym_2678 N (Λ.b + 1)) : ℝ := ∑ i, (m i : ℕ) * Λ.lam i
def aux_sym_7418.ι : Type := {i : aux_sym_2678 N (Λ.b + 1) × Bool // Λ.wt i.1 ≤ Λ.top ∧ (i.1 = 0 → i.2 = true)}
instance : Fintype Λ.ι := by classical exact inferInstanceAs (Fintype (Subtype _))
instance : DecidableEq Λ.ι := Classical.decEq _
def aux_sym_7418.aux_decl_88 (i : Λ.ι) : ℝ := Λ.wt i.1.1
def aux_sym_7418.aux_sym_7313 (z : E N) (i : Λ.ι) : ℝ := (if i.1.2 then Complex.re else Complex.im) (∏ j, z j ^ (i.1.1 j : ℕ))
def aux_sym_7418.aux_sym_47 (g : AuxNs196 Λ.ι) (z : E N) (j : Fin N) : ℂ :=
  ∑ i : Λ.ι, if i.1.1 = Pi.single j 1 then (if i.1.2 then 1 else Complex.I) * (g.mulVec (Λ.aux_sym_7313 z) i : ℝ) else 0
def aux_sym_7418.aux_sym_4202 (g : AuxNs196 Λ.ι) : Prop := IsUnit g ∧ (∀ i j, g i j ≠ 0 → Λ.aux_decl_88 j ≤ Λ.aux_decl_88 i) ∧ Differentiable ℂ (Λ.aux_sym_47 g) ∧ ∀ z, g.mulVec (Λ.aux_sym_7313 z) = Λ.aux_sym_7313 (Λ.aux_sym_47 g z)
def aux_sym_7418.aux_sym_6592 (φ : E N → E N) : Prop := AnalyticAt ℂ φ 0 ∧ ∀ z, Tendsto (fun t => Λ.aux_sym_47 (auxDef_4147 Λ.aux_decl_88 t) (φ (Λ.aux_sym_47 (auxDef_4147 Λ.aux_decl_88 (-t)) z))) atTop (𝓝 z)
def aux_sym_7418.aux_sym_347 (Λ : aux_sym_7418 (R + s)) : aux_sym_7418 R := ⟨fun i => Λ.lam (Fin.castAdd s i), Λ.b, Λ.top, fun _ => Λ.pos _⟩
instance (X : Box N s κ) : MeasurableSpace X.I := ⊤
def Box.p (X : Box N s κ) : Measure X.I := Measure.sum fun i => ((X.d ^ (N * X.n i))⁻¹ : NNReal) • Measure.dirac i
def Box.τ (X : Box N s κ) : Measure (ℕ → X.I) := Measure.infinitePi fun _ => X.p

structure AuxNs236 (X : Box (R + s) s κ) where
  Λ : aux_sym_7418 (R + s)
  z : (ℕ → X.I) × E (R + s) → E (R + s) → E (R + s)
  A : E (R + s) → AuxNs196 Λ.ι
  F : E (R + s) → E (R + s)
  a : E (R + s) → X.I
  aux_sym_8596 : Measurable (Function.uncurry z) ∧ Measurable F ∧ Measurable a ∧ Measurable A ∧ ∀ i, ∀ x ∈ X.V, F (X.β i x) = x ∧ a (X.β i x) = i
  aux_sym_4420 : AuxNs296 (X.τ.prod X.μ) (fun y => (aux_decl_83 (a y.2) y.1, F y.2)) Λ.aux_decl_88 fun y => A y.2
  emb : ∀ᵐ y ∂X.τ.prod X.μ, AuxNs79 (B _) (z y) ∧ z y y.2 = 0 ∧
    (∃ ζ : E s → E s, AnalyticOnNhd ℂ ζ (X.q '' B _) ∧ ∀ u ∈ B _, ∀ j, z y u (Fin.natAdd R j) = ζ (X.q u) j) ∧
    (∀ i, Λ.aux_sym_4202 (A (X.β i y.2)) ∧ EqOn (z (aux_decl_83 i y.1, y.2)) (Λ.aux_sym_47 (A (X.β i y.2)) ∘ z (y.1, X.β i y.2) ∘ X.β i) (B _)) ∧
    (∀ᵐ x ∂X.μ, ∃ g, Λ.aux_sym_4202 g ∧ EqOn (z (y.1, x)) (Λ.aux_sym_47 g ∘ z y) (B _)) ∧
    ∀ᵐ α ∂X.τ, ∃ γ, Λ.aux_sym_6592 γ ∧ z y =ᶠ[𝓝 y.2] γ ∘ z (α, y.2)
  two : ∃ G : Set ((ℕ → X.I) × E (R + s)), (∀ᵐ y ∂X.τ.prod X.μ, y ∈ G) ∧ ∀ y ∈ G, ∀ y' ∈ G,
    (y.1 = y'.1 → ∃ g, Λ.aux_sym_4202 g ∧ EqOn (z y') (Λ.aux_sym_47 g ∘ z y) (B _)) ∧ (y.2 = y'.2 → ∃ γ, Λ.aux_sym_6592 γ ∧ z y =ᶠ[𝓝 y.2] γ ∘ z y')
def aux_sym_349 : Prop := ∀ (R s κ : ℕ) (X : Box (R + s) s κ), Nonempty (AuxNs236 X)

def aux_sym_311 {X : Box N s κ} {r : ℕ} {AuxStruct242} (S : AuxNs5779 X r AuxStruct242) : Prop :=
  (∀ i (c : ℕ → (b : ℕ) × (aux_sym_2678 N b → ℂ)) (D : Set (E N × (ℕ → ℝ))), MeasurableSet D →
    S.P {y | S.a (S.T.symm y) = i ∧ (S.x y, fun k => infDist (c k).2 (S.J (c k).1 y : Set _)) ∈ D} =
      X.p {i} * S.P {y | (S.x y, fun k => infDist (c k).2 (S.J (c k).1 y : Set _)) ∈ D}) ∧
  ∃ (z : E N → E N) (D k : ℕ), r + k = N ∧ AuxNs79 (B N) z ∧ ∀ᵐ y ∂S.P, ∃ (c : Fin k → aux_sym_2678 N D → ℂ) (ψ : E r → E N),
    Function.Surjective (fderiv ℂ (fun u i => aux_sym_5331 (c i) (z u)) (S.x y)) ∧ AnalyticAt ℂ ψ 0 ∧ ψ 0 = S.x y ∧ Function.Injective (fderiv ℂ ψ 0) ∧
    (∀ᶠ t in 𝓝 0, ∀ i, aux_sym_5331 (c i) (z (ψ t)) = 0) ∧ ∀ b c', c' ∈ S.J b y ↔ AuxNs6466 b (aux_sym_5331 c' ∘ ψ) 0
def matrixSubmoduleSubmonoidDef_2 {X : Box (R + s) s κ} (Z : AuxNs236 X) : Prop := ∀ᵐ y ∂X.τ.prod X.μ, let Λ := Z.Λ.aux_sym_347
  ∃ (k g : Submodule ℝ (AuxNs196 Λ.ι)) (G₁ : Submonoid (AuxNs196 Λ.ι)), aux_sym_9507 Λ.aux_decl_88 k ∧ (∀ u ∈ aux_sym_175 k, Λ.aux_sym_4202 u) ∧ (∃ v ∈ k, Λ.aux_sym_47 v 0 ≠ 0) ∧
    (∀ a ∈ G₁, Λ.aux_sym_4202 a ∧ aux_sym_235 Λ.aux_decl_88 a ∧ a⁻¹ ∈ G₁ ∧ aux_sym_4629 a k = k ∧ aux_sym_4629 a g = g) ∧ Matrix.diagonal Λ.aux_decl_88 ∉ g ∧
    (∀ v ∈ g, (∀ t : ℝ, NormedSpace.exp (t • v) ∈ G₁) ∧ ∀ v' ∈ g, v * v' - v' * v ∈ g) ∧
    (∀ (c : ℝ → AuxNs196 Λ.ι) v, HasDerivAt c v 0 → c 0 = 1 → (∀ᶠ t in 𝓝 0, c t ∈ G₁) → v ∈ g) ∧
    ∀ᵐ α ∂X.τ, ∃ γ, Λ.aux_sym_6592 γ ∧
      (∀ᶠ u in 𝓝 y.2, X.q u = X.q y.2 → γ (fun i => Z.z (α, y.2) u (Fin.castAdd s i)) = fun i => Z.z y u (Fin.castAdd s i)) ∧
      ∀ᶠ u in 𝓝[aux_sym_175 k] 1, ∃ u' ∈ aux_sym_175 k, ∃ a ∈ G₁, Λ.aux_sym_6592 (Λ.aux_sym_47 (u' * a)⁻¹ ∘ γ ∘ Λ.aux_sym_47 u)
def aux_sym_9366 (z : E (R + s)) : E s := fun j => z (Fin.natAdd R j)
structure aux_sym_5838 {X : Box (R + s) s κ} {r : ℕ} {AuxStruct242} (S : AuxNs5779 X r AuxStruct242) (Z : AuxNs236 X) where
  L : AuxNs3273 Z.Λ.aux_decl_88
  ok : L.aux_sym_7050
  e : L.I ≃ X.I
  al : L.Ξ → ℕ → X.I
  cod : (ℕ → L.I) → E (R + s)
  c : (ℕ → X.I) → E (R + s) → E (R + s)
  b : L.aux_sym_3628 → AuxNs196 Z.Λ.ι
  a : L.Ξ → AuxNs196 Z.Λ.ι
  f : L.Ξ → (Fin r ↪ Fin (R + s))
  aux_sym_8744 : L.Ξ → E r → E (R + s)
  pr : S.Y → L.aux_sym_3628
  ρ : Measure ((ℕ → L.I) × ℝ)
  Θ : (ℕ → X.I) × (ℕ → L.I) × ℝ → L.aux_sym_3628
  mp : L.p.map e = X.p ∧ MeasurePreserving al L.τ X.τ ∧ MeasurePreserving cod L.μ X.μ ∧ MeasurePreserving pr S.P L.P ∧
    IsProbabilityMeasure ρ ∧ MeasurePreserving Θ (X.τ.prod ρ) L.P
  aux_sym_8596 : Measurable (Function.uncurry c) ∧ Measurable b ∧ Measurable a ∧ ∀ φ, MeasurableSet {ξ | f ξ = φ}
  code : (∀ x, cod x ∈ closure X.V ∧ cod x = X.β (e (x 0)) (cod fun k => x (k + 1))) ∧ (∀ z, al (L.S z) = aux_decl_83 (e z.2) (al z.1)) ∧
    (∀ ξ t, aux_sym_8744 ξ t = Z.Λ.aux_sym_47 (a ξ) (Function.extend (f ξ) t 0)) ∧ (∀ y, aux_sym_235 Z.Λ.aux_decl_88 (b y)) ∧ (∀ z, al (Θ z).1 = z.1 ∧ (Θ z).2 = z.2.1) ∧
    ∀ ξ aux_sym_444 x, al ξ = al aux_sym_444 → L.s (ξ, x) = L.s (aux_sym_444, x) ∧ b (ξ, x) = b (aux_sym_444, x)
  fr : ∀ᵐ y ∂L.P, Z.Λ.aux_sym_4202 (L.s y) ∧ Z.Λ.aux_sym_4202 (b y) ∧ Z.Λ.aux_sym_4202 (L.u (y.1, y.2 0)) ∧ Z.Λ.aux_sym_4202 (a y.1) ∧ aux_sym_235 Z.Λ.aux_decl_88 (a y.1) ∧
    EqOn (c (al y.1)) (Z.Λ.aux_sym_47 (L.s y * b y) ∘ Z.z (al y.1, cod y.2)) (B _) ∧ (∀ g ∈ [L.s y, b y, L.a y], ∀ z z', aux_sym_9366 z = aux_sym_9366 z' ↔ aux_sym_9366 (Z.Λ.aux_sym_47 g z) = aux_sym_9366 (Z.Λ.aux_sym_47 g z')) ∧
    (b (L.T y))⁻¹ * L.a y * b y = Z.A (cod y.2) ∧ range (aux_sym_8744 (L.T y).1) = Z.Λ.aux_sym_47 (L.a y) '' range (aux_sym_8744 y.1)
  inj : ∃ G, (∀ᵐ ξ ∂L.τ, ξ ∈ G) ∧ InjOn (fun ξ => (al ξ, range (aux_sym_8744 ξ))) G
  aux_sym_3864 : ∀ᵐ y ∂S.P, pr (S.T y) = L.T (pr y) ∧ cod (pr y).2 = S.x y ∧ (∀ k, al (pr y).1 k = S.a (S.T.symm^[k + 1] y)) ∧
    ∃ ψ : E r → E (R + s), AnalyticAt ℂ ψ 0 ∧ ψ 0 = S.x y ∧ c (al (pr y).1) ∘ ψ =ᶠ[𝓝 0] Z.Λ.aux_sym_47 (L.s (pr y)) ∘ aux_sym_8744 (pr y).1 ∧
      ∀ k c', c' ∈ S.J k y ↔ AuxNs6466 k (aux_sym_5331 c' ∘ ψ) 0
  fn : ∀ v, L.aux_sym_6093 v → ∃ v' : L.Ξ → Submodule ℝ (AuxNs196 Z.Λ.ι), measurableSubmoduleNormDef v' ∧ ∀ᵐ y ∂L.P, v y = v' y.1
  all : ∀ v, L.aux_sym_6093 v → ∀ᵐ z ∂(X.τ.prod X.τ).prod ρ, aux_sym_4629 (b (Θ (z.1.1, z.2)))⁻¹ (v (Θ (z.1.1, z.2))) = aux_sym_4629 (b (Θ (z.1.2, z.2)))⁻¹ (v (Θ (z.1.2, z.2))) ∧
    Z.Λ.aux_sym_47 (b (Θ (z.1.1, z.2)))⁻¹ '' range (aux_sym_8744 (Θ (z.1.1, z.2)).1) = Z.Λ.aux_sym_47 (b (Θ (z.1.2, z.2)))⁻¹ '' range (aux_sym_8744 (Θ (z.1.2, z.2)).1)
  shift : ∃ F : (ℕ → L.I) × ℝ → (ℕ → L.I) × ℝ, MeasurePreserving (fun z => (aux_decl_83 (e (z.2.1 0)) z.1, F z.2)) (X.τ.prod ρ) (X.τ.prod ρ) ∧
    ∀ᵐ z ∂X.τ.prod ρ, L.T (Θ z) = Θ (aux_decl_83 (e (z.2.1 0)) z.1, F z.2)
section
variable {r' j : ℕ} {X : Box (R + s) s κ} {AuxStruct242 : (E (r' + j) → E (R + s)) → Prop} {S : AuxNs5779 X (r' + j) AuxStruct242} {Z : AuxNs236 X} (Y : aux_sym_5838 S Z)
def aux_sym_5838.aux_sym_94 (ξ : Y.L.Ξ) (g : AuxNs196 Z.Λ.ι) : Set (E (r' + j)) := (Z.Λ.aux_sym_47 g ∘ Y.aux_sym_8744 ξ) ⁻¹' (Y.c (Y.al ξ) '' B _)
def aux_sym_5838.aux_sym_78 (ξ : Y.L.Ξ) (g : AuxNs196 Z.Λ.ι) : E (r' + j) → E (R + s) := Function.invFunOn (Y.c (Y.al ξ)) (B _) ∘ Z.Λ.aux_sym_47 g ∘ Y.aux_sym_8744 ξ
def aux_sym_5838.AuxStruct92 (P : AuxStruct28 Y.L) : Prop := (∀ i, P.e i = X.d ^ ((r' + j) * X.n (Y.e i))) ∧ (∀ ξ aux_sym_444, Y.al ξ = Y.al aux_sym_444 → P.m ξ = P.m aux_sym_444) ∧ ∀ᵐ ξ ∂Y.L.τ,
  (∀ g ∈ aux_sym_175 (P.m ξ), Z.Λ.aux_sym_4202 g ∧ (∀ z z', aux_sym_9366 z = aux_sym_9366 z' → aux_sym_9366 (Z.Λ.aux_sym_47 g z) = aux_sym_9366 (Z.Λ.aux_sym_47 g z')) ∧
    (g ∈ aux_sym_175 (P.n ξ) ↔ range (aux_sym_9366 ∘ Z.Λ.aux_sym_47 g ∘ Y.aux_sym_8744 ξ) = range (aux_sym_9366 ∘ Y.aux_sym_8744 ξ))) ∧
  (∀ g ∈ aux_sym_175 (P.l ξ), range (Z.Λ.aux_sym_47 g ∘ Y.aux_sym_8744 ξ) = range (Y.aux_sym_8744 ξ)) ∧ ∀ g, (ξ, g) ∈ P.aux_sym_6522 → Z.Λ.aux_sym_4202 g ∧ aux_sym_9112 X r' j (Y.aux_sym_94 ξ g ∩ Y.aux_sym_78 ξ g ⁻¹' X.V) (Y.aux_sym_78 ξ g) ∧
    (P.t (ξ, g)).map Y.cod = ((X.X.T (Y.aux_sym_94 ξ g) (Y.aux_sym_78 ξ g)).map (Y.aux_sym_78 ξ g)).restrict X.V ∧
    ∀ᵐ x ∂P.t (ξ, g), (∀ k, Y.cod (fun n => x (n + k)) ∈ X.V) ∧ Z.Λ.aux_sym_47 (Y.L.s (ξ, x)) 0 = Y.c (Y.al ξ) (Y.cod x)
def aux_sym_5838.AuxNs21 {H : AuxNs3481 Y.L} (W : aux_sym_10649 H) : Prop := W.b = Y.b ∧ (∀ ξ aux_sym_444, W.pa ξ = W.pa aux_sym_444 ↔ Y.al ξ = Y.al aux_sym_444) ∧
  W.Q = ((X.τ.prod X.τ).prod Y.ρ).map (fun z => (Y.Θ (z.1.1, z.2), Y.Θ (z.1.2, z.2))) ∧ ∀ᵐ z ∂W.Q, ∃ (γ : E (R + s) → E (R + s)) (d : AuxNs196 Z.Λ.ι → AuxNs196 Z.Λ.ι),
    Z.Λ.aux_sym_6592 γ ∧ Z.z (Y.al z.1.1, Y.cod z.1.2) =ᶠ[𝓝 (Y.cod z.1.2)] γ ∘ Z.z (Y.al z.2.1, Y.cod z.1.2) ∧ AnalyticAt ℝ d 1 ∧
    ∀ᶠ g in 𝓝[aux_sym_175 (aux_sym_4629 (Y.b z.1)⁻¹ (H.m z.1.1))] 1, Z.Λ.aux_sym_4202 (d g) ∧ aux_sym_235 Z.Λ.aux_decl_88 (d g) ∧ Z.Λ.aux_sym_6592 (Z.Λ.aux_sym_47 (W.Γ z g * d g)⁻¹ ∘ γ ∘ Z.Λ.aux_sym_47 g)
def aux_sym_5838.AuxNs473 (H K : AuxNs3481 Y.L) : Prop := ∀ᵐ ξ ∂Y.L.τ, ∃ k : Submodule ℝ (AuxNs196 Z.Λ.ι), aux_sym_9507 Z.Λ.aux_decl_88 k ∧
  (∀ v, v ∈ k ↔ v ∈ K.l ξ ∧ aux_sym_9366 (Z.Λ.aux_sym_47 v 0) = 0) ∧ k ⊔ H.l ξ = K.l ξ ∧ (∀ v ∈ k, (∀ z, aux_sym_9366 z = 0 → Z.Λ.aux_sym_47 v z = 0) → v ∈ H.l ξ) ∧
  (K.l ξ ≠ H.l ξ → ∃ v ∈ k, Z.Λ.aux_sym_47 v 0 ≠ 0)
def aux_sym_5838.AuxNs5983 (P : AuxStruct28 Y.L) (H : AuxNs3481 Y.L) : Prop := H.l = P.l ∧ H.n = P.n ∧ H.m = P.m ∧ (∀ z, H.e z = P.e z.2) ∧
  ∀ᵐ y ∂Y.L.P, (∀ᵐ g ∂H.lam y.1, (y.1, g) ∈ P.aux_sym_6522) ∧ ∀ g,
    (H.κ (y.1, g)).restrict (ball (Y.L.s y) (P.r y)) = ((P.t (y.1, g)).map fun x => Y.L.s (y.1, x)).restrict (ball (Y.L.s y) (P.r y))
end
def AuxNs366 (p : ∀ {R s κ r' j : ℕ} {X : Box (R + s) s κ} {AuxStruct242 : (E (r' + j) → E (R + s)) → Prop} {S : AuxNs5779 X (r' + j) AuxStruct242} {Z : AuxNs236 X}, aux_sym_5838 S Z → Prop) : Prop :=
  ∀ (R s κ r' j : ℕ) (X : Box (R + s) s κ) (AuxStruct242 : (E (r' + j) → E (R + s)) → Prop) (S : AuxNs5779 X (r' + j) AuxStruct242) (Z : AuxNs236 X) (Y : aux_sym_5838 S Z),
    (∀ ψ, AuxStruct242 ψ → aux_sym_9112 X r' j (B _) ψ) → p Y
def auxDef_12506 : Prop := ∀ (R s κ r : ℕ) (X : Box (R + s) s κ) (AuxStruct242 : (E r → E (R + s)) → Prop) (S : AuxNs5779 X r AuxStruct242) (Z : AuxNs236 X), Nonempty (aux_sym_5838 S Z)
def auxDef_5738 : Prop := AuxNs366 fun Y => ∃ P, Y.AuxStruct92 P
def aux_sym_10561 : Prop := AuxNs366 fun Y => ∀ P H, Y.AuxStruct92 P → Y.AuxNs5983 P H → ∃ W : aux_sym_10649 H, Y.AuxNs21 W
def auxDef_11671 : Prop := AuxNs366 fun Y => ∀ P H K, Y.AuxStruct92 P → Y.AuxNs5983 P H → K.Over H → Y.AuxNs473 H K
def auxDef_595 : Prop := AuxNs366 fun {_ _ _ _ _ _ _ S _} Y => ∀ P (H K : AuxNs3481 Y.L) (W : aux_sym_10649 H), Y.AuxStruct92 P → Y.AuxNs5983 P H → K.Over H → K.auxDef_62 → Y.AuxNs21 W →
  (∀ᵐ ξ ∂Y.L.τ, K.l ξ = H.l ξ) → aux_sym_311 S
def auxDef_12822 : Prop := AuxNs366 fun {_ _ _ _ _ _ _ _ Z} Y => ∀ P H K (W : aux_sym_10649 H), Y.AuxStruct92 P → Y.AuxNs5983 P H → K.Over H → K.auxDef_62 → Y.AuxNs21 W → Y.AuxNs473 H K →
  ¬ (∀ᵐ ξ ∂Y.L.τ, K.l ξ = H.l ξ) → matrixSubmoduleSubmonoidDef_2 Z
def auxDef_8263 : Prop := ∀ (R s κ r' j : ℕ) (X : Box (R + s) s κ) (AuxStruct242 : (E (r' + j) → E (R + s)) → Prop) (S : AuxNs5779 X (r' + j) AuxStruct242) (Z : AuxNs236 X),
  (∀ ψ, AuxStruct242 ψ → aux_sym_9112 X r' j (B _) ψ) → aux_sym_311 S ∨ matrixSubmoduleSubmonoidDef_2 Z
theorem aux_lem_10200 (h1 : auxDef_12506) (h2 : auxDef_5738) (h3 : auxDef_7153) (h4 : auxDef_6280) (h5 : aux_sym_10561) (aux_sym_10106 : auxDef_11671) (h7 : auxDef_595) (h_step_21241 : auxDef_12822) : auxDef_8263 := by
  intro R s κ r' j X AuxStruct242 S Z h
  obtain ⟨Y⟩ := h1 R s κ _ X AuxStruct242 S Z
  obtain ⟨P, hP⟩ := h2 R s κ r' j X AuxStruct242 S Z Y h
  obtain ⟨H, hH⟩ := h3 _ _ Y.L P Y.ok
  obtain ⟨K, hK, hM⟩ := h4 _ _ Y.L H Y.ok
  obtain ⟨W, hW⟩ := h5 R s κ r' j X AuxStruct242 S Z Y h P H hP hH
  by_cases hc : ∀ᵐ ξ ∂Y.L.τ, K.l ξ = H.l ξ
  · exact .inl (h7 R s κ r' j X AuxStruct242 S Z Y h P H K W hP hH hK hM hW hc)
  · exact .inr (h_step_21241 R s κ r' j X AuxStruct242 S Z Y h P H K W hP hH hK hM hW (aux_sym_10106 R s κ r' j X AuxStruct242 S Z Y h P H K hP hH hK) hc)

end aux_sym_10601
