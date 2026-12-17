import Proofs.IntermediateField.IntermediateFieldMatrixDet19
import Proofs.IntermediateField.IntermediateFieldMatrixFinrank12

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3000
open Matrix MvPowerSeries aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64
open AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_sym_10349 AuxNs104 finrankDef_2 aux_sym_6058 aux_sym_3395 aux_decl_38 aux_sym_79 aux_sym_326 auxDef_501 auxDef_8790 AuxStruct76 aux_sym_5458 aux_sym_5701 aux_sym_3254 AuxNs4222 AuxNs5212 aux_sym_9369 AuxNs235 auxDef_9 CoprimeStruct2)

abbrev aux_sym_6424 := IntermediateField ℚ ℂ
def AuxNs4126 (K : aux_sym_6424) (V : ValuationSubring ℂ) (p : ℕ) : Prop := ∀ a ∈ K, a ∈ V → V.valuation (a ^ p - a) < 1
def aux_sym_1633 (P : ∀ p, aux_sym_360 p → Prop) : Prop := aux_sym_3372 fun p V => ∀ h, P p ⟨V, h⟩
def aux_sym_298 (P : ∀ p, aux_sym_360 p → Prop) : Prop := ∃ K : aux_sym_6424, FiniteDimensional ℚ K ∧ aux_sym_1633 fun p v => AuxNs4126 K v.V p → P p v
variable {p : ℕ} (v : aux_sym_360 p) {D : AuxStruct54} (C : D.AuxNs171) (c : aux_sym_3583 D.n ℝ) (𝔱 : aux_sym_5898 D.n)
def aux_sym_9214 (M j : ℕ) (α β : aux_sym_5046 D.n ℚ) : Prop := Eqv p M α β ∧ aux_sym_10349 v D j α β
def aux_sym_491 (q : ℕ) (δ : aux_sym_5046 D.n ℚ) (M j : ℕ) : Prop := ∀ σ u, aux_sym_3981 v.V q σ → C.AuxNs1714 σ c c u → aux_sym_9214 v M j δ (aux_sym_3395 (u (M * p ^ j)))
def aux_sym_5412 : Prop := ∀ σ u (π : ℂ), aux_sym_3981 v.V 1 σ → C.AuxNs1714 σ c c u → π ^ (p - 1) = -p → ∀ i j, v.V.valuation
  ((aux_decl_38 (aux_sym_3395 (u p)) - (1 + (σ π / π - 1) • D.pm c + (π / σ π - 1) • D.aux_sym_68 c)) i j) < 1
abbrev aux_sym_6522 (δ : aux_sym_5046 D.n ℚ) : Prop := AuxNs104 v 𝔱 3 (Complex.I • aux_sym_135 c) δ
def coprimeDef_31 : Prop := (aux_sym_1633 fun p v => ∀ M ∈ auxDef_501 D.n p, aux_sym_491 v C c 1 1 M 0) ∧
  aux_sym_298 fun p v => ∀ M j : ℕ, M.Coprime p → aux_sym_491 v C c 1 1 M j ∧ ∀ δ, aux_sym_6522 v c 𝔱 δ → aux_sym_491 v C c p δ M j
def AuxNs3567 : Prop := coprimeDef_31 C c 𝔱 ∧ aux_sym_298 fun _ v => aux_sym_5412 v C c
def aux_sym_2428 (h : aux_sym_3583 D.n ℂ) : Prop := h ∈ Submodule.span ℂ (aux_sym_135 '' (aux_sym_4713 𝔱 : Set (aux_sym_3583 D.n ℝ))) ∧
  ∀ (x : aux_sym_3583 D.n ℂ) (l : ℂ), x ≠ 0 → ad D.L ℂ h *ᵥ x = l • x → ∃ k : ℤ, l = k
def aux_sym_9512 (D : AuxStruct54) (r M : ℕ) (α : aux_sym_5046 D.n ℚ) : Prop := (∃ j, aux_sym_10430 D D (r ^ j) α) ∧ Eqv r M α 1
def auxDef_8318 (r M : ℕ) (U : aux_sym_5898 D.n) (α : aux_sym_5046 D.n ℚ) : Prop := aux_sym_9512 D r M α ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧ ∀ a ∈ D.aux_sym_5619 U, α *ᵥ a = a
structure AuxNs3273 (U : aux_sym_5898 D.n) (D₁ : AuxStruct54) (h_step_7904 : aux_sym_5898 D₁.n) (φ : Matrix (Fin D.n) (Fin D₁.n) ℤ) (z : aux_sym_3583 D.n ℝ) : Prop where
  one : One D₁ h_step_7904 ∧ aux_sym_6058 D c 𝔱 ∧ finrankDef_2 c 𝔱 U
  aux_sym_4565 : Top.aux_sym_10258 D₁ D (φ.map Int.cast) z ∧ Function.Injective φ.mulVec ∧ ∀ x, aux_sym_7755 x ∈ U ↔ ∃ x₁, x = φ *ᵥ x₁
  pt : c = φ.map Int.cast *ᵥ D₁.y₀ + z ∧ D.aux_sym_179 U c = (φ.map Int.cast *ᵥ · + z) '' D₁.X
  tor : h_step_7904.map (φ.map Int.cast).mulVecLin = U ⊓ 𝔱
variable {T : aux_sym_6157} (o : AuxNs895 T D) (m : T.aux_sym_6412)
def auxDef_11428 (M j : ℕ) (A : Subgroup T.G) : Prop := ∀ g, g ∈ A ↔ ∃ γ ∈ aux_sym_326 v D M j, o.mat g = aux_sym_3395 γ.1
def AuxStruct247 (M : ℕ) (σ : ℂ ≃+* ℂ) (u : ℕ → aux_sym_5046 D.n ℤ) (Ψ : T.R ≃+* T.R) : Prop := T.AuxNs6449 σ Ψ ∧ (∀ i, Ψ (m.z i) = m.z i) ∧
  ∀ N (A : Subgroup T.G), 0 < N → (∀ g, ∀ γ ∈ D.aux_sym_5807 N, o.mat g = aux_sym_3395 γ.1 → g ∈ A) → ∀ x x' w,
    C.AuxNs1714 σ (o.pr x) (o.pr x') w → aux_sym_2711 (M * N) (w (M * N)) (u (M * N)) → ∃ s : ℂˣ, T.aux_sym_8306 σ Ψ A x (s • x')
def aux_decl_1001 (A : Subgroup T.G) (O : Set (aux_sym_3583 D.n ℝ)) : Prop := ∀ x, m.aux_sym_3628 v.V x → o.pr x ∈ O → ∃ j, ∃ f ∈ m.B v.V A, T.aux_sym_235 j f ∧
  v.V.valuation (T.ev x f) = 1 ∧ ∀ x', m.aux_sym_3628 v.V x' → m.AuxNs243 aux_sym_4014 x' → v.V.valuation (T.ev x' f) = 1 → o.pr x' ∈ O
def aux_sym_7815 (I : aux_sym_6119 m) (U : aux_sym_5898 D.n) : Set (Fin (T.n + 1) → ℂ) := insert (fun b => T.ev (o.sec c) (m.z (I b)))
  {ξ | ∃ w, D.AuxNs4853 w ∧ w 0 = c ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, w t ∈ D.aux_sym_179 U c) ∧ ξ = fun b => deriv (fun t => T.ev (o.sec (w t)) (m.z (I b))) 0}
def auxDef_13530 (P : ∀ (D : AuxStruct54) (_ : D.AuxNs171) (_ : ℕ) (T : aux_sym_6157), AuxNs895 T D → T.aux_sym_6412 → Prop) : Prop :=
  ∀ D C M T o m, 0 < M → 3 ∣ M → Is o 1 C M m → P D C M T o m
def AuxStruct114 (P : aux_sym_5046 D.n ℚ → Prop) (Δ : Subgroup T.G) : Prop := ∀ g, g ∈ Δ ↔ P (o.mat g)
def AuxNs313 (M r : ℕ) : Prop := aux_sym_298 fun _ v => ∀ Δ x, AuxStruct114 o (aux_sym_9512 D r M) Δ → o.pr x = c → m.aux_sym_3628 v.V x → aux_sym_10647 m v.V Δ x
def auxDef_6134 : Prop := aux_sym_298 fun p v => ∀ δ x I τ, aux_sym_6522 v c 𝔱 (o.mat δ) → o.pr x = c → m.AuxNs243 aux_sym_4014 x → auxDef_1495 m v.V x I τ → ∃ s Φ,
  aux_sym_10325 m v.V p s δ Φ x I τ ∧ ∀ w, aux_sym_7418 m v.V τ w → ∃ j, ∃ h ∈ m.A v.V ⊤, T.aux_sym_235 j h ∧ v.V.valuation (T.ev x h) = 1 ∧ ∀ y,
    v.V.valuation (T.ev y h) = 1 → aux_sym_7508 m v.V w (m.Γ ⊓ aux_sym_4629 δ m.Γ) y → m.aux_sym_3628 v.V (s • δ • y) ∧ aux_sym_7723 m v.V Φ (m.Γ ⊓ aux_sym_4629 δ m.Γ) y

def auxDef_11570 : Prop := ∀ D c 𝔱 m, aux_sym_6058 D c 𝔱 → 0 < m → aux_sym_298 fun _ v => ∀ h, aux_sym_2428 𝔱 h → ∃ δ, AuxNs104 v 𝔱 m h δ
def AuxNs5946 : Prop := AuxNs1431 fun D _ _ M _ o m => aux_sym_298 fun r _ => AuxNs313 D.y₀ o m M r
def primeDef_43 : Prop := auxDef_13530 fun D C M _ o m => ∀ c 𝔱 r, aux_sym_6058 D c 𝔱 → AuxNs3567 C c 𝔱 → r.Prime → ¬ r ∣ M → AuxNs313 c o m M r → auxDef_6134 c 𝔱 o m
def auxDef_8215 : Prop := auxDef_13530 fun _ C M T o m => ∀ σ y y' u Ψ g g', C.AuxNs1714 σ y y' u → aux_sym_2711 M (u M) 1 → AuxStruct247 C o m M σ u Ψ →
  aux_sym_5838 u u (o.mat g) (o.mat g') → ∀ i, Ψ (T.ρ g⁻¹ (m.z i)) = T.ρ g'⁻¹ (m.z i)
def complexDef_243 : Prop := auxDef_13530 fun D C M T o m => (∀ y, D.aux_sym_3590 y → ∃ x, o.pr x = y ∧ m.AuxNs243 aux_sym_4014 x) ∧ aux_sym_1633 fun p v => AuxStruct77 m v.V p ∧
  (∀ x, auxDef_8790 v C (o.pr x) ↔ ∃ t : ℂˣ, m.aux_sym_3628 v.V (t • x)) ∧ (∀ k h, MvPolynomial.IsHomogeneous h k → aux_decl_1001 v o m m.Γ {y | aux_sym_3254 v C h y}) ∧
  (M = 3 → (∀ y y', aux_sym_5458 v C 3 0 y y' ↔ ∃ i, AuxStruct76 v C i y ∧ AuxStruct76 v C i y' ∧
      ∀ j, v.V.valuation (C.θ 3 y j / C.θ 3 y i - C.θ 3 y' j / C.θ 3 y' i) < 1) ∧ ∀ j, ∀ f ∈ m.A v.V ⊤, T.aux_sym_235 j f →
      ∃ k h, MvPolynomial.IsHomogeneous h k ∧ ∀ x, m.aux_sym_3628 v.V x → (aux_sym_3254 v C h (o.pr x) ↔ v.V.valuation (T.ev x f) = 1)) ∧
  ∀ N j A, N.Coprime p → auxDef_11428 v o (M * N) j A → m.aux_sym_9612 v.V A → AuxNs5212 v C (M * N) j ∧
    (∀ x x', aux_sym_5458 v C (M * N) j (o.pr x) (o.pr x') ↔ ∃ t t' : ℂˣ, m.aux_sym_2711 v.V A (t • x) (t' • x')) ∧
    ∀ i f, aux_sym_5701 v C (3 * N) i f → aux_decl_1001 v o m A {y | AuxStruct76 v C i y ∧ v.V.valuation (f y) = 1}

def AuxNs3461 : Prop := (∀ K : aux_sym_6424, FiniteDimensional ℚ K → aux_sym_1633 fun p v => ∀ σ, aux_sym_3981 v.V 1 σ ∨ (AuxNs4126 K v.V p ∧ aux_sym_3981 v.V p σ) → ∀ a ∈ K, σ a = a) ∧
  ∀ P, aux_sym_298 P → ∀ N, 0 < N → ∃ (r : ℕ) (w : aux_sym_360 r), r.Prime ∧ ¬ r ∣ N ∧ P r w
def AuxNs3633 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) c M, D.aux_sym_3590 c → 0 < M → 3 ∣ M → ∃ K : aux_sym_6424, FiniteDimensional ℚ K ∧ ∀ σ : ℂ ≃+* ℂ,
  (∀ a ∈ K, σ a = a) → σ (C.ζ 3) = C.ζ 3 ∧ (∃ u, C.AuxNs1714 σ c c u) ∧ ∀ u, C.AuxNs1714 σ c c u → aux_sym_2711 M (u M) 1
def aux_sym_10087 : Prop := ∀ D c 𝔱, aux_sym_6058 D c 𝔱 → D.aux_sym_3590 c ∧ {U | finrankDef_2 c 𝔱 U}.Finite ∧ ∃ e : Module.Basis (Fin D.n) ℂ (aux_sym_3583 D.n ℂ),
  (∀ i j, IsAlgebraic ℚ (e i j)) ∧ ∀ i, (∀ h ∈ aux_sym_13 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ e i = l • e i) ∧ ∀ g : aux_sym_5046 D.n ℂ,
    (∀ x, g * ad D.L ℂ x = ad D.L ℂ (g *ᵥ x) * g) → (∀ h ∈ aux_sym_13 𝔱, g *ᵥ h = h) → ∃ l : ℂ, g *ᵥ e i = l • e i
def primeComplexDef_19 : Prop := ∀ D c 𝔱, aux_sym_6058 D c 𝔱 → aux_sym_2428 𝔱 (Complex.I • aux_sym_135 c) ∧ ∀ p (v : aux_sym_360 p) m h h' δ δ', p.Prime → p ≠ 3 → aux_sym_2428 𝔱 h → aux_sym_2428 𝔱 h' →
  AuxNs104 v 𝔱 m h δ → AuxNs104 v 𝔱 m h' δ' → AuxNs104 v 𝔱 m (h + h') (δ * δ') ∧ (3 ∣ m → h = h' → δ = δ')
def auxDef_13030 : Prop := ∀ (D : AuxStruct54) d α (Λ : Set (aux_sym_5527 D.n)), aux_sym_10430 D D d α → Λ ⊆ D.aux_sym_5807 3 → (∀ a, (∀ y ∈ D.X, aux_sym_2902.aux_sym_8701 D y a) → α *ᵥ a = a) →
  (∀ y ∈ D.X, ∃ γ ∈ Λ, aux_sym_79 α y = aux_sym_47 γ y) → ∃ γ ∈ Λ, α = aux_sym_3395 γ.1
def coprimeDef_10 : Prop := auxDef_13530 fun D _ M T o m => (∀ r N U, ∃ Δ Δ', AuxStruct114 o (aux_sym_9512 D r N) Δ ∧ AuxStruct114 o (auxDef_8318 r N U) Δ') ∧ (aux_sym_1633 fun p v => ∀ N j : ℕ,
    N.Coprime p → ∃ A, auxDef_11428 v o (M * N) j A ∧ AuxNs34 m A ∧ (j = 0 → N ∈ auxDef_501 D.n p → ¬ p ∣ A.relIndex m.Γ) ∧
      ∀ (d : ℕ) η A', d.Coprime p → aux_sym_10430 D D d (o.mat η) → auxDef_11428 v o (M * N * d ^ 2) j A' → A' ≤ aux_sym_4629 η A) ∧
  ∀ c 𝔱, aux_sym_6058 D c 𝔱 → aux_sym_1633 fun p v => ∀ (N : ℕ) j A δ, N.Coprime p → auxDef_11428 v o (M * N) j A → aux_sym_6522 v c 𝔱 (o.mat δ) →
    ∀ γ ∈ m.Γ, (∀ f ∈ T.aux_sym_35 A, T.ρ (δ * γ * δ⁻¹) f = f) → γ ∈ A
def coprimeDef_20 : Prop := auxDef_13530 fun _ C M T o m => aux_sym_1633 fun p v => ∀ σ y y' u Ψ (N : ℕ) j A, C.AuxNs1714 σ y y' u → aux_sym_2711 M (u M) 1 → AuxStruct247 C o m M σ u Ψ →
  N.Coprime p → auxDef_11428 v o (M * N) j A → (∀ f, Ψ f ∈ T.aux_sym_35 A ↔ f ∈ T.aux_sym_35 A) ∧ ∀ d ∈ m.Γ, ∀ d' ∈ m.Γ,
    (∀ f ∈ T.aux_sym_35 A, Ψ (T.ρ d f) = T.ρ d' (Ψ f)) → aux_sym_9214 v N j (aux_sym_3395 (u (N * p ^ j)) * o.mat d) (o.mat d' * aux_sym_3395 (u (N * p ^ j)))
def aux_sym_8668 (M e N j : ℕ) (δ : aux_sym_5046 D.n ℚ) (u : ℕ → aux_sym_5046 D.n ℤ) : Prop := ∀ γ ∈ D.aux_sym_5807 M, ∃ d d' : aux_sym_5527 D.n, d⁻¹ * γ ^ e ∈ aux_sym_326 v D N j ∧
  aux_sym_5088 d' * δ = δ * aux_sym_5088 d ∧ aux_sym_9214 v N j (aux_sym_3395 (u (N * p ^ j)) * aux_sym_5088 d) (aux_sym_5088 d' * aux_sym_3395 (u (N * p ^ j)))
def primeDef_125 : Prop := ∀ (D : AuxStruct54) M e, 0 < M → 3 ∣ M → 0 < e → D.AuxNs458 ⊤ D.y₀ → ∃ N₀, 0 < N₀ ∧ ∀ p (v : aux_sym_360 p) a N₁ i δ u u', p.Prime →
  N₀ = p ^ a * N₁ → aux_sym_10430 D D (p ^ i) δ → Eqv p 3 δ 1 → p ≠ 3 → aux_sym_2902.aux_sym_7879 D u u' → (∀ z : aux_sym_5046 D.n ℤ, (∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) →
    ∀ N, 0 < N → aux_sym_2711 N (u N * z) (z * u N)) → (∀ N, 0 < N → aux_sym_8668 v M e (N * N₁) 0 δ u → Eqv p N δ (aux_sym_3395 (u N))) ∧
    ((∀ j, aux_sym_8668 v M e 1 j δ u) → ∀ j, aux_sym_10349 v D j δ (aux_sym_3395 (u (p ^ j))))
def coprimeDef_5 : Prop := ∀ D 𝔱, One D 𝔱 → aux_sym_298 fun p _ => ∀ u u' j, aux_sym_2902.aux_sym_7879 D u u' → (∀ a ∈ 𝔱, aux_sym_2902.aux_sym_6097 u a a) → ∃ (d : ℕ) (θ : aux_sym_5046 D.n ℚ) (B : aux_sym_5046 D.n ℤ),
  d.Coprime p ∧ aux_sym_10430 D D d θ ∧ (∀ a ∈ 𝔱, θ *ᵥ a = a) ∧ (d : ℚ) • (θ - aux_sym_3395 (u (p ^ j))) = (p ^ j : ℚ) • aux_sym_3395 B
def auxDef_4967 : Prop := ∀ D c 𝔱 U, aux_sym_6058 D c 𝔱 → finrankDef_2 c 𝔱 U → ∃ D₁ h_step_7904 φ z, AuxNs3273 c 𝔱 U D₁ h_step_7904 φ z
def complexDef_81 : Prop := ∀ (K : aux_sym_6424) (N : ℕ), FiniteDimensional ℚ K → 0 < N → ∃ L : aux_sym_6424, FiniteDimensional ℚ L ∧ ∀ b : ℂ, b ^ 2 ∈ K →
  (∀ O : ValuationSubring ℂ, O.valuation N = 1 → ∃ a ∈ K, O.valuation b = O.valuation a) → b ∈ L
def complexDef_108 : Prop := ∀ D c 𝔱 U D₁ h_step_7904 φ z r, AuxNs3273 (D := D) c 𝔱 U D₁ h_step_7904 φ z → r.Prime → r ≠ 3 → ∃ (L : aux_sym_6424) (d : ℕ), FiniteDimensional ℚ L ∧
  0 < d ∧ ∀ α₁, aux_sym_9512 D₁ r 3 α₁ → ∃ g ∈ Algebra.adjoin ℂ (ad D.L ℂ '' aux_sym_13 U), (∀ x, g * ad D.L ℂ x = ad D.L ℂ (g *ᵥ x) * g) ∧ g.det ≠ 0 ∧
    (∀ a ∈ aux_sym_13 (D.aux_sym_5619 U), g *ᵥ a = a) ∧ g * φ.map (Int.cast : ℤ → ℂ) = φ.map (Int.cast : ℤ → ℂ) * aux_decl_38 α₁ ∧
    ∀ i j, g i j ∈ L ∧ ∃ k : ℕ, IsIntegral ℤ (r ^ k * d * g i j) ∧ IsIntegral ℤ (r ^ k * d * g⁻¹ i j)
def auxDef_10730 : Prop := ∀ D c 𝔱 U D₁ h_step_7904 φ z r M, AuxNs3273 (D := D) c 𝔱 U D₁ h_step_7904 φ z → r.Prime → r ≠ 3 → 0 < M → ∃ S : Set (aux_sym_5046 D₁.n ℚ), S.Finite ∧
  ∀ α₁, aux_sym_9512 D₁ r 3 α₁ → ∃ t ∈ S, aux_sym_9512 D₁ r 3 t ∧ ∃ α, auxDef_8318 r M U α ∧ α * φ.map (Int.cast : ℤ → ℚ) * t = φ.map (Int.cast : ℤ → ℚ) * α₁

def auxDef_8432 : Prop := ∀ D (C : D.AuxNs171) 𝔱, One D 𝔱 → coprimeDef_31 C D.y₀ 𝔱
def auxDef_4034 : Prop := aux_sym_2902.aux_sym_67 → aux_sym_2902.auxDef_306 → auxDef_13342 → aux_sym_7922.auxDef_3080 → auxDef_9884 → auxDef_3965 → auxDef_1136 → aux_sym_8862 → complexListProdDef_2 → aux_sym_4497 → auxDef_1261 → auxDef_11570 → AuxNs3461 → AuxNs3633 → aux_sym_10087 → primeComplexDef_19 →
  coprimeDef_10 → coprimeDef_20 → primeDef_125 → auxDef_8432
def auxDef_14125 : Prop := ∀ D (C : D.AuxNs171) 𝔱, One D 𝔱 → aux_sym_298 fun _ v => aux_sym_5412 v C D.y₀
def auxDef_1470 : Prop := F.aux_sym_3085 → aux_sym_2902.aux_sym_67 → auxDef_5492 → auxDef_10135 → auxDef_13342 → aux_sym_7922.auxDef_11297 → auxDef_9884 → auxDef_3965 → auxDef_1136 → auxDef_10400 → aux_sym_8862 → ringHomComplexCoeffDef_4 → idealRingHomDef_3 → complexListProdDef_2 → aux_sym_4497 → auxDef_12607 → primeComplexDef_12 →
  auxDef_7541 → auxDef_11570 → auxDef_8215 → AuxNs3461 → AuxNs3633 → aux_sym_10087 → primeComplexDef_19 → coprimeDef_10 → coprimeDef_5 → auxDef_8432 → auxDef_14125
def auxDef_3463 : Prop := ∀ D (C : D.AuxNs171) c 𝔱, Nonempty aux_sym_10109 → aux_sym_6058 D c 𝔱 → AuxNs3567 C c 𝔱
def auxDef_6340 : Prop := AuxNs6498.auxDef_1143 → F.aux_sym_3740 → aux_sym_2902.aux_sym_9258 → AuxNs3461 → AuxNs3633 → aux_sym_10087 → primeComplexDef_19 → auxDef_4967 → auxDef_8432 → auxDef_14125 → auxDef_3463

def polyRingHomComplexDef_4 : Prop := auxDef_13530 fun D _ _ _ o m => ∃ (T' : aux_sym_6157) (m' : T'.aux_sym_6412) (e : Ext m m'), T'.complexDef_576 ∧ ∀ (j : ℕ) (F : T'.X → ℂ), aux_sym_10576 j F →
  ((∃ f, ∀ y, T'.ev y f = F y) ↔ D.aux_sym_8435 (fun y => F (e.x.symm (o.sec y))) ∧ ∃ P : Polynomial T'.R, P.Monic ∧
    ∀ y, P.eval₂ (T'.ev y : T'.R →+* ℂ) (F y) = 0)
def auxDef_3939 : Prop := auxDef_13530 fun D _ _ T o _ => auxDef_13530 fun D₁ _ _ _ o₁ m₁ => ∀ α z, Top.aux_sym_10258 D₁ D α z → ∃ (T' : aux_sym_6157) (m' : T'.aux_sym_6412) (e : Ext m₁ m')
  (L : aux_sym_8736 T T'), T'.complexDef_576 ∧ (∀ y, o.pr (L.l y) = aux_sym_4062 α *ᵥ o₁.pr (e.x y) + z) ∧ ∀ j f, T'.aux_sym_235 j f → D₁.aux_sym_8435 fun y => T'.ev (e.x.symm (o₁.sec y)) f
def submoduleComplexIUnionDef : Prop := auxDef_13530 fun D _ _ T o m => ∀ c 𝔱, aux_sym_6058 D c 𝔱 → ∀ a ∈ m.χ, ∀ I, T.ev (o.sec c) (aux_sym_260 m a I) ≠ 0 →
  Submodule.span ℂ (⋃ U, ⋃ _ : finrankDef_2 c 𝔱 U, aux_sym_7815 c o m I U) = ⊤
def coprimeDef_26 : Prop := auxDef_13530 fun D C M _ o m => aux_sym_1633 fun p v => (∀ d α y, aux_sym_10430 D D d α → auxDef_8790 v C y → auxDef_8790 v C (aux_sym_79 α y)) → ∀ d : ℕ, d.Coprime p →
  (d ∈ auxDef_501 D.n p ∨ ∀ (N : ℕ) A, N.Coprime p → auxDef_11428 v o (M * N) 0 A → m.aux_sym_9612 v.V A) → ∀ η, aux_sym_10430 D D d (o.mat η) → aux_sym_7328 m v.V (.zpowers η)
def submoduleComplexCoeffDef (M r : ℕ) (U : aux_sym_5898 D.n) : Prop := ∀ x, o.pr x = c → m.AuxNs243 aux_sym_4014 x → ∀ I, ∃ W : Set (Fin (T.n + 1) → ℂ), W.Finite ∧
  (∀ ξ ∈ W, ∀ b, ξ b ∈ aux_sym_4014) ∧ aux_sym_7815 c o m I U ⊆ Submodule.span ℂ W ∧ aux_sym_298 fun _ v => (∀ y ∈ D.aux_sym_179 U c, auxDef_8790 v C y) ∧
    ∀ Δ j j', AuxStruct114 o (auxDef_8318 r M U) Δ → ∀ f ∈ m.B v.V ⊥, ∀ f' ∈ m.B v.V ⊥, T.aux_sym_235 j f → T.aux_sym_235 j' f' →
      (∀ y I τ, auxDef_1495 m v.V y I τ → aux_sym_4592 v.V (τ f) ∧ aux_sym_4592 v.V (τ f')) → AuxNs6466 v.V Δ x (f * f') → ∃ g ∈ ({f, f'} : Set T.R),
        (∀ y, m.aux_sym_3628 v.V y → o.pr y ∈ D.aux_sym_179 U c → v.V.valuation (T.ev y g) < 1) ∧
          ∀ τ, auxDef_1495 m v.V x I τ → ∀ ξ ∈ W, v.V.valuation (∑ b, coeff (.single b 1) (τ g) * ξ b) < 1
def auxDef_2564 (P : ∀ (D : AuxStruct54) (_ : D.AuxNs171) (_ : aux_sym_3583 D.n ℝ) (_ : aux_sym_5898 D.n) (_ : ℕ) (T : aux_sym_6157), AuxNs895 T D → T.aux_sym_6412 → Prop) : Prop :=
  ∀ S : aux_sym_10109, AuxNs6498.auxDef_8567 S → ∀ D c 𝔱 M T o m, aux_sym_6058 D c 𝔱 → 0 < M → 3 ∣ M → Is o 1 (S.C D) M m → P D (S.C D) c 𝔱 M T o m
def auxDef_3265 : Prop := auxDef_2564 fun _ C c 𝔱 M _ o m => aux_sym_298 fun r _ => ∀ U, finrankDef_2 c 𝔱 U → submoduleComplexCoeffDef C c o m M r U
def auxDef_2775 : Prop := auxDef_13342 → aux_sym_7922.auxDef_5076 → aux_sym_7922.auxDef_11956 → auxDef_9884 → aux_sym_7338 → auxDef_6731 → auxDef_3965 → auxDef_1136 → auxDef_2600 → ringHomComplexCoeffDef_4 → auxDef_5237 → subgroupDef_21 → auxDef_11408 → comapDef_17 → AuxNs5946 → complexDef_243 → aux_sym_10087 → coprimeDef_10 → auxDef_4967 →
  auxDef_10730 → auxDef_3939 → coprimeDef_26 → auxDef_3265
def auxDef_3736 : Prop := auxDef_2564 fun _ _ c _ M _ o m => aux_sym_298 fun r _ => AuxNs313 c o m M r
def auxDef_9414 : Prop := aux_sym_7922.auxDef_11956 → auxDef_9884 → auxDef_6731 → auxDef_3965 → coeffDef_22 → complexDef_243 → aux_sym_10087 → coprimeDef_10 → submoduleComplexIUnionDef → coprimeDef_26 → auxDef_3265 → auxDef_3736
def auxDef_8135 : Prop := auxDef_2564 fun _ _ _ _ M _ o m => aux_sym_298 fun p v => ∀ (N : ℕ) j A, N.Coprime p → auxDef_11428 v o (M * N) j A → m.aux_sym_9612 v.V A
def auxDef_2887 : Prop := aux_sym_7922.auxDef_11956 → auxDef_3965 → aux_sym_4497 → auxDef_11570 → primeDef_43 → complexDef_243 → AuxNs3461 → aux_sym_10087 → primeComplexDef_19 → coprimeDef_10 → auxDef_3463 → auxDef_3736 → auxDef_8135

def auxDef_7753 (P : ∀ (D : AuxStruct54), D.AuxNs171 → aux_sym_3583 D.n ℝ → aux_sym_5898 D.n → Prop) : Prop := ∀ S : aux_sym_10109, AuxNs6498.auxDef_8567 S → ∀ D c 𝔱, aux_sym_6058 D c 𝔱 → P D (S.C D) c 𝔱
def auxDef_191 : Prop := auxDef_7753 fun D C c 𝔱 => ∀ m, 0 < m → aux_sym_298 fun r _ => aux_sym_298 fun p v => (AuxNs235 v C r (3 * m) c ⊤ ∧ ∀ U, finrankDef_2 c 𝔱 U →
  AuxNs235 v C r (3 * m) c U ∧ ∀ y ∈ D.aux_sym_179 U c, auxDef_8790 v C y) ∧ ∀ M : ℕ, M.Coprime p → ∀ U, U = ⊤ ∨ finrankDef_2 c 𝔱 U → auxDef_9 v C r (3 * m) (3 * M) c U
def auxDef_10593 : Prop := auxDef_13342 → aux_sym_7922.auxDef_11956 → idealRingHomDef_3 → finsetSumDef_22 → subgroupDef_21 → complexDef_243 → aux_sym_10087 → coprimeDef_10 → coprimeDef_26 → auxDef_3265 → auxDef_3736 → auxDef_8135 → auxDef_191
def coprimeDef_6 : Prop := auxDef_7753 fun D C _ _ => (aux_sym_1633 fun p v => ∀ M ∈ auxDef_501 D.n p, AuxNs4222 v C M 0) ∧ aux_sym_298 fun p v => ∀ M j : ℕ, M.Coprime p →
  AuxNs5212 v C (3 * M) j ∧ AuxNs4222 v C M j ∧ ∀ d : ℕ, d.Coprime p → aux_sym_9369 v C C (3 * M) j d
def auxDef_12696 : Prop := aux_sym_2902.aux_sym_67 → aux_sym_2902.auxDef_306 → auxDef_13342 → aux_sym_7922.auxDef_3080 → aux_sym_7922.auxDef_11956 → auxDef_9884 → auxDef_3965 → finsetSumDef_22 → auxDef_5237 → auxDef_1029 → complexDef_511 → complexDef_243 → AuxNs3461 → AuxNs3633 → aux_sym_10087 → coprimeDef_10 → coprimeDef_20 → auxDef_3463 →
  coprimeDef_26 → auxDef_8135 → coprimeDef_6
def auxDef_13535 : Prop := auxDef_2564 fun _ C c 𝔱 M T o m => M = 3 → aux_sym_298 fun p v => ∀ s δ Φ x I τ w y, aux_sym_6522 v c 𝔱 (o.mat δ) → o.pr x = c →
  T.ev x (m.z (I 0)) = 1 → aux_sym_10325 m v.V p s δ Φ x I τ → aux_sym_7418 m v.V τ w → m.aux_sym_3628 v.V y → (∀ γ ∈ m.Γ, aux_sym_7508 m v.V w (m.Γ ⊓ aux_sym_4629 δ m.Γ) (γ • y) →
    m.aux_sym_3628 v.V (s • δ • γ • y) ∧ aux_sym_7723 m v.V Φ (m.Γ ⊓ aux_sym_4629 δ m.Γ) (γ • y)) → ∃ γ ∈ m.Γ, aux_sym_7508 m v.V w (m.Γ ⊓ aux_sym_4629 δ m.Γ) (γ • y) ∧
      AuxNs6498.aux_sym_2504 v C (o.mat (δ * γ)) (o.pr y)
def auxDef_4577 : Prop := aux_sym_2902.aux_sym_67 → aux_sym_2902.auxDef_306 → auxDef_9884 → auxDef_6731 → auxDef_3965 → finsetSumDef_22 → auxDef_1029 → complexDef_511 → complexDef_243 → AuxNs3461 → AuxNs3633 → aux_sym_10087 → coprimeDef_10 → coprimeDef_20 → auxDef_3463 → auxDef_8135 → auxDef_13535
def auxDef_11148 : Prop := auxDef_7753 fun D C c 𝔱 => ∀ m, 0 < m → (aux_sym_1633 fun p v => ∀ M ∈ auxDef_501 D.n p, AuxNs4222 v C M 0) ∧
  aux_sym_298 fun r _ => aux_sym_298 fun _ v => ∃ δ, CoprimeStruct2 v C r (3 * m) c 𝔱 δ
def aux_decl_692 : Prop := aux_sym_2902.aux_sym_67 → auxDef_13342 → aux_sym_7922.auxDef_11956 → auxDef_9884 → auxDef_6731 → auxDef_3965 → auxDef_5237 → auxDef_11570 → primeDef_43 → complexDef_243 → AuxNs3461 → AuxNs3633 → aux_sym_10087 → primeComplexDef_19 → auxDef_3463 → auxDef_3736 → auxDef_191 → coprimeDef_6 → auxDef_13535 → auxDef_11148
def auxDef_3413 : Prop := AuxNs6498.auxDef_1143 → F.aux_sym_3740 → aux_sym_2902.aux_sym_9258 → auxDef_13342 → aux_sym_7922.auxDef_5076 → auxDef_11408 → auxDef_12477 → comapDef_17 → complexDef_243 → auxDef_3939 → coprimeDef_6 → ∀ S, AuxNs6498.auxDef_8567 S → AuxNs6498.auxDef_7272 S

end aux_sym_6671.aux_sym_3000
