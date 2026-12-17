import Proofs.Derivation.DerivationMvpolyPoly71
import Proofs.Derivation.DerivationMvpolyMatrix95
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly140

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206
open Matrix MvPolynomial NumberField Filter Topology aux_sym_6671.AuxNs6498
open aux_sym_7961 (aux_sym_6279 aux_sym_5294 AuxNs199 aux_sym_10149)
open Subring (inclusion closure)

abbrev aux_sym_6424 := IntermediateField ℚ ℂ
def aux_sym_34 (K : aux_sym_6424) (σ : ℂ ≃+* ℂ) : Prop := ∀ a ∈ K, σ a = a
def AuxNs1460 (M : ℕ) : Prop := 0 < M ∧ 3 ∣ M
def aux_sym_7954 {D : AuxStruct54} (C : D.AuxNs171) (σ : ℂ ≃+* ℂ) (M : ℕ) : Prop := ∃ y y' u, C.AuxNs1714 σ y y' u ∧ aux_sym_2711 M (u M) 1
structure aux_sym_1752 (D : AuxStruct54) (C : D.AuxNs171) (s : AuxNs38) (K : aux_sym_6424) where
  F : Type
  [aux_sym_4696 : Field F]
  [alg : Algebra aux_sym_4014 F]
  L : aux_sym_3583 D.n ℝ → Subring F
  ev : ∀ y, L y →+* ℂ
  π : aux_sym_5046 D.n ℚ → F ≃ₐ[aux_sym_4014] F
  k : ℕ
  ζ : aux_sym_5046 D.n ℚ → Fin (C.r 3) → F
  κ : 𝓞 K →+* F
  n : ℕ
  i : Fin n → Fin (C.r 3)
  U : Fin n → MvPolynomial (Fin (C.r 3)) (𝓞 K)
  S : Fin n → Subring F
  P : ∀ j, aux_sym_6279 (S j) s.N s.m
  d : Fin n → Fin s.m → Derivation ℤ F F
  𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)
  E₀ : Matrix (Fin s.N) (Fin D.n) ℂ
  E : Fin n → aux_sym_3583 D.n ℝ → Matrix (Fin s.N) (Fin D.n) ℂ
  c : Fin n → Fin n → aux_sym_5046 D.n ℚ → aux_sym_5046 s.N F
attribute [instance] aux_sym_1752.aux_sym_4696 aux_sym_1752.alg
namespace aux_sym_1752
variable {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {K : aux_sym_6424} (W : aux_sym_1752 D C s K)
def aux_sym_9184 (y : aux_sym_3583 D.n ℝ) (a : W.F) (z : ℂ) : Prop := y ∈ D.X ∧ ∃ h : a ∈ W.L y, W.ev y ⟨a, h⟩ = z
def aux_sym_3628 {S : Subring W.F} (y : aux_sym_3583 D.n ℝ) (ε : S →+* ℂ) : Prop := ∀ a : S, W.aux_sym_9184 y a (ε a)
def f (i l : Fin (C.r 3)) : W.F := W.ζ 1 l / W.ζ 1 i
def AuxNs34 (M : ℕ) : Subring W.F := ⨅ γ ∈ D.aux_sym_5807 M, RingHom.eqLocus (W.π (aux_sym_3395 γ.1) : W.F →+* W.F) (.id _)
def Z (O : Subring ℂ) (i : Fin (C.r 3)) : Subring W.F := aux_sym_2745 W.F O ⊔ closure (Set.range (W.f i))
def aux_sym_5530 (S : Subring W.F) : Subring W.F := (integralClosure S W.F).toSubring
def B (O : Subring ℂ) (M : ℕ) (i : Fin (C.r 3)) : Subring W.F := W.AuxNs34 M ⊓ W.aux_sym_5530 (W.Z O i)
def h (i : Fin (C.r 3)) (j' : Fin W.n) (α : aux_sym_5046 D.n ℚ) : W.F := eval₂ W.κ (fun l => W.ζ α l / W.ζ 1 i) (W.U j')
def pS (α : aux_sym_5046 D.n ℚ) (S : Subring W.F) : Subring W.F := S.map (W.π α : W.F →+* W.F)
def aux_sym_9612 (O : Subring ℂ) (M : ℕ) : Prop := ∀ j, ∃ l : W.S j ⊔ aux_sym_2745 W.F O ≤ W.S j ⊔ W.B O M (W.i j), (inclusion l).Etale ∧ (inclusion l).Finite
def aux_sym_8668 (σ : ℂ ≃+* ℂ) (M : ℕ) (u₀ : aux_sym_5046 D.n ℤ) (a a' : W.F) : Prop :=
  ∀ y y' u z, C.AuxNs1714 σ y y' u → aux_sym_2711 M (u M) u₀ → W.aux_sym_9184 y a z → W.aux_sym_9184 y' a' (σ z)
structure AuxStruct247 (σ : ℂ ≃+* ℂ) (u₀ : ℕ → aux_sym_5046 D.n ℤ) (Ψ : W.F ≃+* W.F) : Prop where
  cs : ∀ c c' : aux_sym_4014, c'.1 = σ c → Ψ (algebraMap _ _ c) = algebraMap _ _ c'
  fx : ∀ i l, Ψ (W.f i l) = W.f i l
  lv : ∀ M, AuxNs1460 M → ∀ a, (Ψ a ∈ W.AuxNs34 M ↔ a ∈ W.AuxNs34 M) ∧ (a ∈ W.AuxNs34 M → W.aux_sym_8668 σ M (u₀ M) a (Ψ a))
  hk : ∀ d α β x x' u, aux_sym_10430 D D d α → aux_sym_10430 D D d β → C.AuxNs1714 σ x x' u → aux_sym_5838 u₀ u α β → ∀ i l, Ψ (W.ζ α l / W.ζ 1 i) = W.ζ β l / W.ζ 1 i
variable {l : ℕ} (H : aux_sym_7836.AuxNs4060 s.N l) (N : ℕ)
structure AuxNs5052 : Prop where
  fin : FiniteDimensional ℚ K ∧ C.ζ 3 ∈ K ∧ 0 < N ∧ ∀ (a : 𝓞 K) (c : aux_sym_4014), c.1 = (a : K) → W.κ a = algebraMap _ _ c
  loc : ∀ y ∈ D.X, (∀ c : aux_sym_4014, W.aux_sym_9184 y (algebraMap _ _ c) c) ∧ ∀ a : W.L y, W.ev y a ≠ 0 → a.1⁻¹ ∈ W.L y
  den : ∀ A : Finset W.F, ∃ y ∈ D.X, ∀ a ∈ A, ∃ z, W.aux_sym_9184 y a z ∧ (z = 0 → a = 0)
  pull : ∀ d α, aux_sym_10430 D D d α → ∀ y ∈ D.X, ∀ a z, W.aux_sym_9184 y (W.π α a) z ↔ W.aux_sym_9184 (aux_sym_79 α y) a z
  val : ∀ d α, aux_sym_10430 D D d α → ∀ i l, W.ζ α l / W.ζ 1 i ∈ W.aux_sym_5530 (W.Z ⊤ i) ∧ ∀ y ∈ D.X, D.aux_sym_9256 (aux_decl_38 α) y ≠ 0 ∧ (C.θ 3 y i ≠ 0 →
    W.aux_sym_9184 y (W.ζ α l / W.ζ 1 i) (C.θ 3 (aux_sym_79 α y) l / (D.aux_sym_9256 (aux_decl_38 α) y ^ W.k * C.θ 3 y i)) ∧ W.aux_sym_9184 y (W.f i l) (C.θ 3 y l / C.θ 3 y i))
  aux_sym_7843 : ∀ d α d' β, aux_sym_10430 D D d α → aux_sym_10430 D D d' β → (∀ i l, W.π α (W.ζ β l / W.ζ 1 i) = W.ζ (β * α) l / W.ζ α i) ∧
    ∀ γ ∈ D.aux_sym_5807 3, W.ζ (aux_sym_3395 γ.1 * α) = W.ζ α
  aux_sym_5190 : ∀ a, ∃ M, AuxNs1460 M ∧ a ∈ W.AuxNs34 M
  reg : ∀ y ∈ D.X, ∀ i, C.θ 3 y i ≠ 0 ↔ W.ζ 1 i ≠ 0 ∧ W.aux_sym_5530 (W.Z ⊤ i) ≤ W.L y
  aux_sym_8060 : ∀ M i (ε : W.B ⊤ M i →+* ℂ), AuxNs1460 M → (∀ a (c : aux_sym_4014), a.1 = algebraMap _ _ c → ε a = c) → W.ζ 1 i ≠ 0 →
    (∃ T ∈ C.𝒯 3, ∀ l ∈ T, ∀ a, a.1 = W.f i l → ε a ≠ 0) → ∃ y, W.aux_sym_3628 y ε
  sep : ∀ M i (ε : W.B ⊤ M i →+* ℂ) y y', AuxNs1460 M → W.ζ 1 i ≠ 0 → W.aux_sym_3628 y ε → W.aux_sym_3628 y' ε → ∃ γ ∈ D.aux_sym_5807 M, y' = aux_sym_47 γ y
  free : ∀ γ ∈ D.aux_sym_5807 3, ∀ y ∈ D.X, aux_sym_47 γ y = y → γ = 1
  aux_sym_2804 : ∀ i, W.B ⊤ 3 i ≤ W.Z ⊤ i
  act : ∀ σ y y' u, aux_sym_34 K σ → C.AuxNs1714 σ y y' u → ∃ Ψ, W.AuxStruct247 σ u Ψ
  aux_sym_9957 : ∀ M, AuxNs1460 M → W.aux_sym_9612 ⊤ M
  gen : ∀ j, W.S j = closure (Set.range W.κ ∪ Set.range (W.f (W.i j)) ∪ {(N : W.F)⁻¹, (W.h (W.i j) j 1)⁻¹}) ∧ W.h (W.i j) j 1 ≠ 0 ∧
    (∃ e, (W.U j).IsHomogeneous e) ∧ ∃ T ∈ C.𝒯 3, X (W.i j) * ∏ l ∈ T, X l ∣ W.U j
  aux_sym_5928 : ∀ T ∈ C.𝒯 3, ∀ i, W.ζ 1 i ≠ 0 → ∃ (a n : ℕ) (b : Fin W.n → _),
    (N : W.F) ^ a * (∏ l ∈ T, W.f i l) ^ n = ∑ j, eval₂ W.κ (W.f i) (b j * W.U j)
  aux_sym_10587 : ∀ M, AuxNs1460 M → ∀ a ∈ W.AuxNs34 M, ∃ A : Finset aux_sym_4014, ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ A, σ c = c) → aux_sym_7954 C σ M ∧ W.aux_sym_8668 σ M 1 a a
  aux_sym_4369 : ∀ j, aux_sym_10607 (W.P j).t ∧ (W.P j).AuxNs149 ∧ aux_sym_7961.aux_sym_3254 s (W.S j) ∧ (∀ b a, ((W.P j).d b a).1 = W.d j b a) ∧
    ∀ κ' : 𝓞 K →+* W.S j, (∀ a, (κ' a).1 = W.κ a) → (eval₂Hom κ' (W.P j).t).Etale
  aux_sym_7444 : ∀ j (p e : ℕ), p.Prime → 0 < e → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (x : W.S j →+* k), (∀ a, x a ^ p ^ e = x a) →
    ∃ (R : Type) (_ : CommRing R) (ι : W.S j →+* R) (g : aux_sym_5046 s.N R) (y : R →+* k),
      ι.Etale ∧ AuxNs199 (W.P j) W.𝒬 ι g ∧ y.comp ι = x ∧ ∀ r, y r ^ p ^ e = y r
  fr : ∀ j y (ε : W.S j →+* ℂ), W.aux_sym_3628 y ε → (∃ g, AuxNs199 (W.P j) W.𝒬 ε g) ∧ (∀ g, AuxNs199 (W.P j) W.𝒬 ε g → Frame s y (g * W.E j y) ∧
    ∃ k ∈ aux_sym_5566.G H ⊤ (⊤ : Subring ℂ), g * W.E j y = k * W.E₀) ∧ ∀ γ ∈ D.aux_sym_5807 3, W.E j (aux_sym_6671.aux_sym_47 γ y) * γ.1.map (Int.cast : ℤ → ℂ) = W.E j y
  aux_sym_8474 : ∀ j y (ε₀ : W.S j →+* ℂ) w, W.aux_sym_3628 y ε₀ → D.AuxNs4853 w → w 0 = y → ∃ ε : ℂ → W.S j →+* ℂ, ∀ᶠ z in 𝓝 (0 : ℂ), W.aux_sym_3628 (w z) (ε z) ∧
    (∀ a, DifferentiableAt ℂ (ε · a) z) ∧ ∀ i k, HasDerivAt (fun z => W.E j (w z) i k)
      (((∑ b, deriv (ε · ((W.P j).t b)) z • ((W.P j).Γ b).map (ε z)) * W.E j (w z)) i k) z
  hk : ∀ j j' d α, aux_sym_10430 D D d α → (W.P j).aux_sym_328 (W.S j).subtype (W.P j') ((W.π α : W.F →+* W.F).comp (W.S j').subtype) (W.d j) (W.c j j' α) ∧
    ∀ y ∈ D.X, W.S j ≤ W.L y → W.S j' ≤ W.L (aux_sym_79 α y) → ∃ c₀ : aux_sym_5046 s.N ℂ, (∀ a b, W.aux_sym_9184 y (W.c j j' α a b) (c₀ a b)) ∧
      W.E j' (aux_sym_79 α y) * aux_decl_38 α = c₀ * W.E j y
def aux_sym_6592 (O : Subring ℂ) (d : ℕ) : Prop := W.aux_sym_9612 O (3 * d ^ 2) ∧ ∀ α, aux_sym_10430 D D d α → ∀ i l, W.ζ α l / W.ζ 1 i ∈ W.aux_sym_5530 (W.Z O i)
def primeDef_54 : Prop := ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ v : aux_sym_360 p, ∀ d ∈ auxDef_501 D.n p, W.aux_sym_6592 v.V.toSubring d
variable {p : ℕ} (v : aux_sym_360 p)
structure AuxNs635 : Prop where
  pr : p.Prime ∧ ¬ p ∣ 3 * N ∧ aux_sym_1951 p v.V ∧ ∀ a ∈ K, a ∈ v.V → ∃ z : ℤ, (a - z) / p ∈ v.V
  aux_sym_4369 : ∀ M, AuxNs1460 M → M.Coprime p → W.aux_sym_9612 v.V.toSubring M
  iso : ∀ d : ℕ, d.Coprime p → W.aux_sym_6592 v.V.toSubring d
  aux_sym_2804 : ∀ i, W.B v.V.toSubring 3 i ≤ W.Z v.V.toSubring i
  aux_sym_2926 : ∀ d α y, aux_sym_10430 D D d α → auxDef_8790 v C y → auxDef_8790 v C (aux_sym_79 α y)
  aux_sym_2759 : ∀ M i, AuxNs1460 M → ∀ b ∈ W.B v.V.toSubring M i, ∃ g, aux_sym_5701 v C M i g ∧ ∀ y ∈ D.X, C.θ 3 y i ≠ 0 → W.aux_sym_9184 y b (g y)
  aux_sym_3268 : ∀ M j g, AuxNs1460 M → M.Coprime p → aux_sym_5701 v C M (W.i j) g → ∃ (n : ℕ) (a : Fin n → v.V) (b : Fin n → ↥(W.S j ⊔ W.B v.V.toSubring M (W.i j))),
    ∀ y ε, W.aux_sym_3628 y ε → g y = ∑ l, a l * ε (b l)
  aux_sym_8025 : ∀ σ M, AuxStruct101 v.V σ → AuxNs1460 M → M.Coprime p → ∃ y y' u, C.AuxNs1714 σ y y' u ∧ aux_sym_2711 M (u M) 1 ∧ ∀ Ψ, W.AuxStruct247 σ u Ψ → ∀ i,
    ∀ b ∈ W.B v.V.toSubring M i, ∃ n : ℕ, (Ψ b - b) ^ n / p ∈ W.B v.V.toSubring M i
  off : ∀ [Fact p.Prime] σ d α β y y' u u', aux_sym_34 K σ → aux_sym_10430 D D d α → C.AuxNs1714 σ y y' u → C.AuxNs1714 σ (aux_sym_79 α y) (aux_sym_79 β y') u' → aux_sym_5838 u u' α β →
    auxDef_12172 v D α → auxDef_12172 v D β
  res : ∀ b ∈ v.V, ∃ c : aux_sym_4014, v.V.valuation (b - c) < 1
def auxDef_241 (S : Subring W.F) (σ : ℂ ≃+* ℂ) : Prop := ∀ c : aux_sym_4014, algebraMap _ _ c ∈ S → σ c = c
def AuxNs231 (O : Subring ℂ) (M : ℕ) (i : Fin (C.r 3)) (S : Subring W.F) : Prop := AuxNs1460 M ∧ S ≤ W.AuxNs34 M ∧ ∃ h ∈ W.AuxNs34 M, h ≠ 0 ∧
  h⁻¹ ∈ W.aux_sym_5530 (S ⊔ aux_sym_2745 W.F O) ∧ ∀ a ∈ S, ∃ n, h ^ (n + 1) * a ∈ W.aux_sym_5530 (W.Z O i)
structure aux_decl_14 (V : ValuationSubring ℂ) (M : ℕ) (j : Fin W.n) (S : Subring W.F) : Prop where
  le : W.S j ≤ S
  aux_sym_4369 : (inclusion le).Etale
  full : W.B V.toSubring M (W.i j) ≤ S ⊔ aux_sym_2745 W.F V.toSubring
  aux_sym_10587 : W.AuxNs231 V.toSubring M (W.i j) S
  aux_sym_6944 : ∀ σ, (W.auxDef_241 S σ → aux_sym_7954 C σ M) ∧ (W.auxDef_241 S σ ∨ AuxNs399 V σ → ∀ a ∈ S, W.aux_sym_8668 σ M 1 a a)
abbrev aux_sym_5049 {R : Type} [CommRing R] (x : R →+* v.V) : R →+* ℂ := v.V.subtype.comp x
structure AuxStruct249 (M : ℕ) (R : Type) [CommRing R] where
  j : Fin W.n
  S : Subring W.F
  aux_sym_8942 : W.aux_decl_14 v.V M j S
  aux_sym_1175 : M.Coprime p
  lam : S →+* R
  g : aux_sym_5046 s.N R
  aux_sym_8744 : AuxStruct114 p (lam.comp (inclusion aux_sym_8942.le) ∘ (W.P j).t)
  iso : AuxNs199 (W.P j) W.𝒬 (lam.comp (inclusion aux_sym_8942.le)) g
  pt : ∃ (x : R →+* v.V) (y : _), W.aux_sym_3628 y ((aux_sym_5049 v x).comp lam)
variable {W v} {M M' : ℕ} {R R' : Type} [CommRing R] [CommRing R']
abbrev AuxStruct249.φ (δ : W.AuxStruct249 v M R) : W.S δ.j →+* R := δ.lam.comp (inclusion δ.aux_sym_8942.le)
abbrev AuxStruct249.aux_sym_6738 (δ : W.AuxStruct249 v M R) (x : R →+* v.V) (y : aux_sym_3583 D.n ℝ) : Prop := W.aux_sym_3628 y ((aux_sym_5049 v x).comp δ.lam)
def AuxStruct249.aux_sym_328 (δ : W.AuxStruct249 v M R) (δ' : W.AuxStruct249 v M' R') (α : aux_sym_5046 D.n ℚ) (η : R' →+* R) : Prop := (∃ d, aux_sym_10430 D D d α) ∧
  (∀ a : δ'.S, ∃ h : W.π α a ∈ δ.S, η (δ'.lam a) = δ.lam ⟨_, h⟩) ∧ ∀ a b, (W.c δ.j δ'.j α)⁻¹ a b ∈ δ.S ∧ W.c δ.j δ'.j α a b ∈ δ.S
def AuxStruct249.aux_sym_10453 (δ : W.AuxStruct249 v M R) (δ' : W.AuxStruct249 v M' R') (η : R' →+* R) : Prop := ∃ e : δ'.j = δ.j, δ'.g.map η = δ.g ∧
  ∀ a : W.S δ'.j, η (δ'.φ a) = δ.φ ⟨a.1, e ▸ a.2⟩
variable [Fact p.Prime]
structure AuxNs346 (a : AuxStruct121 v C s M) (δ : W.AuxStruct249 v M R) (ι : R →+* a.R) : Prop where
  cp : aux_sym_7783 p ι
  t : ∀ b, a.t b = ι (δ.φ ((W.P δ.j).t b)) ∧ aux_sym_10149 (W.P δ.j) (ι.comp δ.φ) (δ.g.map ι) (a.d b) (a.A b)
  on : ∀ x y E, a.aux_sym_7508 x y E ↔ δ.aux_sym_6738 (x.comp ι) y ∧ E = δ.g.map (aux_sym_5049 v (x.comp ι)) * W.E δ.j y
variable (W v)
def auxDef_38 (M : ℕ) : Set (AuxStruct121 v C s M) := {a | ∃ (R : Type) (_ : CommRing R) (δ : W.AuxStruct249 v M R), ∃ ι, AuxNs346 a δ ι}
structure RingHomStruct {N : ℕ} (a : DerivationMatrixDetStruct C s K N) (j : Fin W.n) (φ : W.S j →+* a.R) (g : aux_sym_5046 s.N a.R) : Prop where
  aux_sym_4369 : φ.Etale ∧ AuxNs199 (W.P j) W.𝒬 φ g
  t : ∀ b, a.t b = φ ((W.P j).t b) ∧ aux_sym_10149 (W.P j) φ g (a.d b) (a.A b)
  on : ∀ x y E, a.aux_sym_7508 x y E ↔ W.aux_sym_3628 y (RingHom.comp x φ) ∧ E = g.map x * W.E j y
def ringHomDef_64 (𝒢 : Set (DerivationMatrixDetStruct C s K N)) : Prop := 𝒢.Finite ∧ (∀ a ∈ 𝒢, ∃ j φ g, W.RingHomStruct a j φ g) ∧ ∀ j (k : Type) [Field k] [IsAlgClosed k]
  (x : W.S j →+* k), ∃ a ∈ 𝒢, ∃ φ g, ∃ y : a.R →+* k, W.RingHomStruct a j φ g ∧ y.comp φ = x
def ringHomSubringComplexDef : Subring ℂ := ⨅ σ, ⨅ _ : AuxNs399 v.V σ, RingHom.eqLocus (σ : ℂ →+* ℂ) (.id _)
def aux_sym_7292 (j : Fin W.n) (𝓗 : Set (aux_sym_5046 D.n ℚ)) (q : 𝓗 → W.F) : Prop := ∀ β, q β ∈ W.aux_sym_5530 (W.S j ⊔ aux_sym_2745 W.F ⊤) ∧ ∀ σ y y' u u' β' z, AuxNs399 v.V σ →
  C.AuxNs1714 σ y y' u → C.AuxNs1714 σ (aux_sym_79 β.1 y) (aux_sym_79 β'.1 y') u' → aux_sym_5838 u u' β.1 β'.1 → W.aux_sym_9184 y (q β) z → W.aux_sym_9184 y' (q β') (σ z)
def aux_sym_6097 {T : aux_sym_4702.aux_sym_6157} (o : aux_sym_4702.AuxNs895 T D) (m : T.aux_sym_6412) (e : Fin (C.r 3) → m.κ) : Prop := ∀ y (τ : T.R →ₐ[aux_sym_4702.aux_sym_4014] AuxNs64.AuxNs30 T ℂ),
  (∀ f, MvPowerSeries.constantCoeff (τ f) = T.ev y f) → ∃ τ' : W.L (o.pr y) →+* AuxNs64.AuxNs30 T ℂ, (∀ a, MvPowerSeries.constantCoeff (τ' a) =
    W.ev _ a) ∧ ∀ i, C.θ 3 (o.pr y) i ≠ 0 → T.ev y (m.z (e i)) ≠ 0 ∧ ∀ β l a, a.1 = W.ζ (o.mat β) l / W.ζ 1 i →
      τ' a * τ (m.z (e i)) = τ (T.ρ β⁻¹ (m.z (e l)))
end aux_sym_1752

end aux_sym_6671.aux_sym_2206
