import Proofs.Matrix.MatrixDetSubmodule10
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962
open Matrix Complex Filter Topology
open aux_sym_9078 (aux_sym_5591)

section
variable (D : AuxStruct54)
abbrev aux_sym_6710 := aux_sym_3583 D.n ℝ → ℂ
def aux_sym_120 (g : aux_sym_5046 D.n ℝ) (k : ℕ) (f : aux_sym_6710 D) : aux_sym_6710 D := fun y => f (g *ᵥ y) / D.aux_sym_9256 (g.map ofReal) y ^ k
def aux_sym_2682 (k : ℕ) (x : aux_sym_3583 D.n ℝ) (f : aux_sym_6710 D) : aux_sym_6710 D := fun y =>
  deriv (fun t : ℝ => aux_sym_120 D (NormedSpace.exp (ad D.L ℝ (t • x))) k f y) 0
def aux_sym_3864 (k : ℕ) (w : List (aux_sym_3583 D.n ℂ)) (f : aux_sym_6710 D) : aux_sym_6710 D :=
  w.foldr (fun x f y => aux_sym_2682 D k (re ∘ x) f y + I * aux_sym_2682 D k (im ∘ x) f y) f
def complexEventuallyNhdsDef_25 (f : aux_sym_6710 D) (y : aux_sym_3583 D.n ℝ) : Prop := ∃ φ, AnalyticAt ℂ φ (D.co D.y₀ y) ∧ ∀ᶠ x in 𝓝[D.X] y, f x = φ (D.co D.y₀ x)
structure aux_sym_8668 where
  σ : ℂ ≃+* ℂ
  y : aux_sym_3583 D.n ℝ
  y' : aux_sym_3583 D.n ℝ
  h : aux_sym_5046 D.n ℂ
  s : ℂ
  ok : y ∈ D.X ∧ y' ∈ D.X ∧ N.AuxNs120 D h ∧ s ≠ 0 ∧ D.aux_sym_68 y' * h * (D.aux_sym_68 y).map σ = h * (D.aux_sym_68 y).map σ
def aux_sym_9710 (g : aux_sym_5046 D.n ℚ) : Prop := D.AuxNs199 D g ∧ ∀ x, (∀ y ∈ D.X, ad D.L ℝ y *ᵥ aux_sym_8218 x = 0) → g *ᵥ x = x
def aux_sym_9784 (k : ℕ) (f : aux_sym_6710 D) : Prop := f ∈ D.aux_sym_4913 ∧ ((fun γ (y : D.X) => aux_sym_10665.aux_sym_120 D γ k f y) '' D.aux_sym_5807 3).Finite
def submoduleDef_111 (e : aux_sym_5046 D.n ℝ) : Prop := (∀ y ∈ D.X, e *ᵥ y = y) ∧ ∀ v, e *ᵥ v ∈ Submodule.span ℝ D.X ∧
  ∀ y ∈ D.X, ad D.L ℝ y *ᵥ (v - e *ᵥ v) = 0
def aux_sym_10005 (α : aux_sym_5046 D.n ℚ) (y : aux_sym_3583 D.n ℝ) (x : aux_sym_3583 D.n ℚ) : Prop := aux_sym_9710 D α ∧ D.aux_sym_3590 y ∧ aux_sym_4062 α *ᵥ y = y ∧ x ∈ D.aux_decl_364 y ∧
  Algebra.adjoin ℚ {α} = Algebra.adjoin ℚ {ad D.L ℚ x}
def aux_sym_10825 : Submonoid (aux_sym_5046 D.n ℚ) := Submonoid.closure {α | ∃ y x, aux_sym_10005 D α y x}
variable {D}
def aux_sym_8668.J (c : aux_sym_8668 D) (k : ℕ) (f f' : aux_sym_6710 D) : Prop := complexEventuallyNhdsDef_25 D f c.y ∧ complexEventuallyNhdsDef_25 D f' c.y' ∧ ∀ w : List (aux_sym_3583 D.n ℚ),
  c.σ (aux_sym_3864 D k (w.map fun x => aux_sym_135 (aux_sym_8218 x)) f c.y) = c.s ^ k * aux_sym_3864 D k (w.map fun x => c.h *ᵥ aux_sym_135 (aux_sym_8218 x)) f' c.y'
def aux_sym_8668.aux_sym_733 (c : aux_sym_8668 D) {κ : Type} (k : ℕ) (θ θ' : aux_sym_3583 D.n ℝ → κ → ℂ) : Prop := ∀ i, c.J k (θ · i) (θ' · i)
def AuxStruct50 (M k : ℕ) {r : ℕ} (θ : aux_sym_3583 D.n ℝ → Fin r → ℂ) : Prop := (∃ 𝒯, D.Base M θ 𝒯 ∧ ∀ T ∈ 𝒯, T.card = 1) ∧
   0 < k ∧ (∀ i, D.AuxStruct153 M k (θ · i)) ∧ (LinearIndependent ℂ fun i (y : D.X) => θ y i) ∧ ∀ j f, D.AuxStruct153 M (k * j) f →
    ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = MvPolynomial.eval (θ y) P
end
def aux_sym_10648 : Filter (ℂ ≃+* ℂ) := 𝓟 {σ | ∀ z, IsAlgebraic ℚ z → σ z = z} ⊓ ⨅ z, comap (fun σ => σ z) (𝓝 z)
def aux_sym_7508 (P : ∀ {D : AuxStruct54} (_ : ℕ) {r : ℕ}, (aux_sym_3583 D.n ℝ → Fin r → ℂ) → Prop) : Prop := ∀ (D : AuxStruct54) k r θ, AuxStruct50 (D := D) 3 k θ → @P D k r θ

def aux_sym_9673 : Prop := ∀ (D : AuxStruct54) (c : aux_sym_8668 D), (∀ k f f' f'', c.J k f f' → (c.J k f f'' ↔ f' =ᶠ[𝓝[D.X] c.y'] f'')) ∧
  (∀ k l f f' g g' a, c.J k f f' → c.J l g g' → c.J (k + l) (f * g) (f' * g') ∧ (k = l → c.J k (a • f + g) (c.σ a • f' + g'))) ∧
  c.J 0 1 1 ∧ (∃ d : aux_sym_8668 D, d.σ = c.σ.symm ∧ d.y = c.y' ∧ d.y' = c.y ∧ ∀ k f f', c.J k f f' ↔ d.J k f' f) ∧
  (∀ d : aux_sym_8668 D, d.y = c.y' → ∃ e : aux_sym_8668 D, e.σ = c.σ.trans d.σ ∧ e.y = c.y ∧ e.y' = d.y' ∧ e.h = d.h * c.h.map d.σ ∧
    ∀ k f f' f'', c.J k f f' → d.J k f' f'' → e.J k f f'') ∧ ∀ g, aux_sym_10665.aux_sym_4497 D g → ∃ d : aux_sym_8668 D, d.σ = .refl ℂ ∧ d.y = c.y ∧
    d.y' = g *ᵥ c.y ∧ d.h = g.map ofReal ∧ ∀ k f, complexEventuallyNhdsDef_25 D f d.y' → d.J k (aux_sym_120 D g k f) f
def aux_sym_2288 : Prop := ∀ (D : AuxStruct54) M k, 0 < M → 3 ∣ M → 0 < k → ∃ j r θ, AuxStruct50 (D := D) M (k * j) (r := r) θ
def aux_sym_6966 : Prop := ∀ D : AuxStruct54, ∃ e, submoduleDef_111 D e ∧ (∀ i j, IsAlgebraic ℚ (e i j)) ∧ (∀ g, aux_sym_10665.aux_sym_4497 D g → g * e = e * g) ∧
  ∀ U, D.AuxNs458 U D.y₀ → D.aux_sym_179 U D.y₀ = D.X → (∀ x ∈ U, e *ᵥ aux_sym_8218 x = 0 → x = 0) ∧
    ∀ a ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X), (∀ b ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X), (e * a * b).trace = 0) → e * a = 0
def nhdsNormExpDef_2 : Prop := ∀ (D : AuxStruct54) y, D.aux_sym_3590 y → (∀ i, IsAlgebraic ℚ (y i)) ∧ ∃ T ≤ aux_sym_10825 D, (∀ g ∈ T, g⁻¹ ∈ T ∧ aux_sym_4062 g *ᵥ y = y) ∧
  IsPreconnected (closure (aux_sym_4062 '' (T : Set (aux_sym_5046 D.n ℚ)))) ∧
  (∀ t : ℝ, NormedSpace.exp (ad D.L ℝ (t • y)) ∈ closure (aux_sym_4062 '' (T : Set (aux_sym_5046 D.n ℚ)))) ∧
  ∀ V < D.aux_decl_364 y, ∀ O ∈ 𝓝 (1 : aux_sym_5046 D.n ℝ), ∃ α ∈ T, ∃ x ∉ V, aux_sym_10005 D α y x ∧ aux_sym_4062 α ∈ O
def auxDef_5261 : Prop := ∀ D : AuxStruct54, ∃ H ≤ aux_sym_10825 D, (∀ g ∈ H, g⁻¹ ∈ H ∧ ∀ a, aux_sym_9710 D a → a * g * a⁻¹ ∈ H) ∧
  (∀ y ∈ D.X, ∀ t : ℝ, NormedSpace.exp (ad D.L ℝ (t • y)) ∈ closure (aux_sym_4062 '' H)) ∧
  (∀ y, D.aux_sym_3590 y → ∀ V < D.aux_decl_364 y, ∀ O ∈ 𝓝 (1 : aux_sym_5046 D.n ℝ), ∃ α ∈ H, ∃ x ∉ V, aux_sym_10005 D α y x ∧ aux_sym_4062 α ∈ O) ∧
  ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A] (f : H →* A), ∀ O ∈ 𝓝 (1 : aux_sym_5046 D.n ℝ),
    Set.range f ⊆ Submodule.span K (f '' {g | aux_sym_4062 g.1 ∈ O})
def auxDef_10392 : Prop := ∀ (D : AuxStruct54), ∀ c ∈ D.X, ∀ t : ℝ, exp (t * I) ≠ 1 → ∃ O ∈ 𝓝[D.X] c, ∀ O' ∈ 𝓝[D.X] c,
  ∀ᶠ g in 𝓝 (NormedSpace.exp (ad D.L ℝ (t • c))), N.AuxNs120 D g → ∃ p ∈ O', g *ᵥ p = p ∧ ∀ q ∈ O, g *ᵥ q = q → q = p
def AuxNs317 : Prop := ∀ (D : AuxStruct54) M, 0 < M → (D.aux_sym_5807 M).FG
def auxDef_12860 : Prop := ∀ n (γ : aux_sym_5527 n) d, 0 < d → aux_sym_2711 3 γ.1 1 → aux_sym_5088 γ ∈ Algebra.adjoin ℚ {aux_sym_5088 γ ^ d}
def auxDef_4475 : Prop := ∀ (D : AuxStruct54) e (c : aux_sym_8668 D) (Γ : Subgroup (aux_sym_5527 D.n)), submoduleDef_111 D e → c.σ = .refl ℂ →
  c.h * e.map ofReal = e.map ofReal * c.h → Γ.relIndex (D.aux_sym_5807 3) ≠ 0 →
  (∀ γ ∈ Γ ⊓ D.aux_sym_5807 3, ∃ β ∈ D.aux_sym_5807 3, e.map ofReal * aux_sym_10665.aux_sym_364 D γ * c.h = e.map ofReal * c.h * aux_sym_10665.aux_sym_364 D β) →
  ∃ a, aux_sym_9710 D a ∧ (e * aux_sym_4062 a).map ofReal = e.map ofReal * c.h ∧ aux_sym_4062 a *ᵥ c.y = c.y'
def aux_sym_8642 : Prop := aux_sym_7508 fun {D} k {r} θ => ∀ j f, (aux_sym_9784 D (k * j) f → ∀ g, aux_sym_9710 D g → aux_sym_9784 D (k * j) (aux_sym_120 D (aux_sym_4062 g) (k * j) f)) ∧
  (aux_sym_9784 D (k * j) f ↔ (∀ y ∈ D.X, complexEventuallyNhdsDef_25 D f y) ∧ ∃ (d : ℕ) (P : Fin d → MvPolynomial (Fin r) ℂ),
    (∀ i, (P i).IsHomogeneous (j * (d - i))) ∧ ∀ y ∈ D.X, f y ^ d + ∑ i, MvPolynomial.eval (θ y) (P i) * f y ^ (i : ℕ) = 0) ∧
  ∀ Γ ≤ D.aux_sym_5807 3, Γ.relIndex (D.aux_sym_5807 3) ≠ 0 → ∀ y ∈ D.X, ∃ j f, f ∈ D.aux_sym_4913 ∧ ∀ γ ∈ D.aux_sym_5807 3,
    (γ ∈ Γ → ∀ x ∈ D.X, aux_sym_10665.aux_sym_120 D γ (k * j) f x = f x) ∧ (aux_sym_10665.aux_sym_120 D γ (k * j) f y = f y → γ ∈ Γ)
def aux_sym_672 : Prop := aux_sym_7508 fun {D} k {_} θ => ∀ c : aux_sym_8668 D, (∀ j f, aux_sym_9784 D (k * j) f → ∃ f', c.J (k * j) f f') ∧
  ∀ θ', c.aux_sym_733 k θ θ' → ∀ᶠ x in 𝓝[D.X] c.y', ∃ d : aux_sym_8668 D, d.σ = c.σ ∧ d.y' = x ∧ (c.σ = .refl ℂ → d.h = c.h) ∧ d.aux_sym_733 k θ θ'
def auxDef_6783 : Prop := aux_sym_7508 fun {D} k {_} θ => ∀ e (c d : aux_sym_8668 D) θ', submoduleDef_111 D e → (∀ i j, c.σ (e i j) = e i j) → c.aux_sym_733 k θ θ' →
  c.h * e.map ofReal = e.map ofReal * c.h ∧ (d.σ = c.σ → d.y' = c.y' → d.aux_sym_733 k θ θ' → ∃ β ∈ D.aux_sym_5807 3, d.y = aux_sym_47 β c.y ∧
    c.h * e.map ofReal = d.h * aux_sym_10665.aux_sym_364 D β * e.map ofReal ∧ ∀ j f f', d.J (k * j) f f' ↔ c.J (k * j) (aux_sym_10665.aux_sym_120 D β (k * j) f) f')
def auxDef_13956 : Prop := aux_sym_7508 fun {D} k {_} θ => ∀ (c : aux_sym_8668 D) θ' (S : Set (aux_sym_3583 D.n ℝ)) (ι : Type) [Fintype ι] j (f : aux_sym_3583 D.n ℝ → ι → ℂ),
  (∀ x ∈ S, S ∈ 𝓝[D.X] x ∧ ∃ d : aux_sym_8668 D, d.σ = c.σ ∧ d.y' = x ∧ d.aux_sym_733 k θ θ') → ContractibleSpace S → c.y' ∈ S → c.aux_sym_733 k θ θ' →
  (∀ i, aux_sym_9784 D (k * j) (f · i)) → ∃ f', c.aux_sym_733 (k * j) f f' ∧ ∀ x ∈ S, ∃ d : aux_sym_8668 D, d.σ = c.σ ∧ d.y' = x ∧ d.aux_sym_733 k θ θ' ∧ d.aux_sym_733 (k * j) f f'
def auxDef_12274 : Prop := aux_sym_7508 fun {D} k {_} θ => ∀ p, D.aux_sym_3590 p → ∃ U ∈ 𝓝[D.X] p, ∀ (ι : Type) [Fintype ι] j (f : aux_sym_3583 D.n ℝ → ι → ℂ)
  (𝒢 : Set (aux_sym_5046 D.n ℚ)), (∀ i, aux_sym_9784 D (k * j) (f · i)) → 𝒢.Finite → (∀ g ∈ 𝒢, aux_sym_9710 D g ∧ aux_sym_4062 g *ᵥ p ∈ U) → ∀ Q ⊆ U, Q.Finite → (∀ q ∈ Q, D.aux_sym_3590 q) →
  ∀ᶠ σ in aux_sym_10648, ∃ (c : aux_sym_8668 D) (θ' : _) (f' : _), c.σ = σ ∧ c.y = p ∧ c.y' = p ∧ c.aux_sym_733 k θ θ' ∧ c.aux_sym_733 (k * j) f f' ∧
    (∀ x ∈ U, ∃ d : aux_sym_8668 D, d.σ = σ ∧ d.y' = x ∧ (x ∈ Q → d.y = x) ∧ d.aux_sym_733 k θ θ' ∧ d.aux_sym_733 (k * j) f f') ∧
    ∀ g ∈ 𝒢, ∀ i, c.J (k * j) (aux_sym_120 D (aux_sym_4062 g) (k * j) (f · i)) (aux_sym_120 D (aux_sym_4062 g) (k * j) (f' · i))
def aux_sym_3452 (D : AuxStruct54) (c : aux_sym_3583 D.n ℝ) (r : ℝ) : Set (aux_sym_3583 D.n ℝ) := {y ∈ D.X | ((D.aux_sym_6532 c)⁻¹ * D.aux_sym_6532 y).trace < r}
def matrixNhdsIUnionDef : Prop := ∀ (D : AuxStruct54), ∀ c ∈ D.X, (∀ r, D.n < r → ContractibleSpace (aux_sym_3452 D c r)) ∧ ContractibleSpace D.X ∧
  (∀ c' ∈ D.X, ∀ r, IsPreconnected (aux_sym_3452 D c r ∩ aux_sym_3452 D c' r)) ∧ ∀ U ∈ 𝓝[D.X] c, ∃ r₀ l : ℝ, D.n < r₀ ∧ 1 < l ∧ aux_sym_3452 D c r₀ ⊆ U ∧
    ∃ 𝒜 : Set (aux_sym_5046 D.n ℚ), 𝒜.Finite ∧ 1 ∈ 𝒜 ∧ (∀ a ∈ 𝒜, aux_sym_9710 D a ∧ aux_sym_4062 a *ᵥ c ∈ aux_sym_3452 D c r₀) ∧
      ∀ r ≥ r₀, aux_sym_3452 D c (l * r) ⊆ ⋃ a ∈ 𝒜, (aux_sym_4062 a).mulVec '' aux_sym_3452 D c r
def auxDef_10730 : Prop := aux_sym_7508 fun {D} k {_} _ => ∀ M j r η, 0 < M → 3 ∣ M → AuxStruct50 (D := D) M (k * j) (r := r) η →
  ∀ Q : Set (aux_sym_3583 D.n ℝ), Q.Finite → (∀ q ∈ Q, D.aux_sym_3590 q) → ∀ᶠ σ in aux_sym_10648, ∃ A : Matrix (Fin r) (Fin r) ℂ,
    ∀ x ∈ D.X, ∃ c : aux_sym_8668 D, c.σ = σ ∧ c.y' = x ∧ (x ∈ Q → c.y = x) ∧ c.aux_sym_733 (k * j) η fun y => A *ᵥ η y
def auxDef_6945 : Prop := ∀ z : ℂ, (∀ᶠ σ in aux_sym_10648, σ z = z) → IsAlgebraic ℚ z
def aux_sym_9507 {D : AuxStruct54} {r : ℕ} (θ : aux_sym_3583 D.n ℝ → Fin r → ℂ) : Prop := ∀ y, D.aux_sym_3590 y → ∀ i j, IsAlgebraic ℚ (θ y i / θ y j)
def aux_sym_7717 : Prop := ∀ (D : AuxStruct54) M k, 0 < M → 3 ∣ M → 0 < k → ∃ j r θ, AuxStruct50 (D := D) M (k * j) (r := r) θ ∧ aux_sym_9507 θ
def aux_sym_6467 : Prop := aux_sym_7508 fun {D} k {_} θ => aux_sym_9507 θ → ∀ N j r' η, 0 < N → 3 ∣ N → AuxStruct50 (D := D) N (k * j) (r := r') η → aux_sym_9507 η →
  ∃ ζ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ y ∈ D.X, ∃ (c : aux_sym_8668 D) (t : ℂ), c.σ = σ ∧ c.y = y ∧ c.aux_sym_733 k θ θ ∧
    ∀ γ ∈ D.aux_sym_5807 3, ∀ i, c.J (k * j) (aux_sym_10665.aux_sym_120 D γ (k * j) (η · i)) (t • aux_sym_10665.aux_sym_120 D γ (k * j) (η · i))
structure aux_sym_6157 (D : AuxStruct54) (e : aux_sym_5046 D.n ℝ) (ν : ℕ → aux_sym_5046 D.n ℚ → aux_sym_5046 D.n ℚ) : Prop where
  mem : ∀ N g, aux_sym_9710 D g → aux_sym_9710 D (ν N g) ∧ ∀ N', 0 < N' → 3 ∣ N → N ∣ N' → ∃ β ∈ D.aux_sym_5807 N, ν N' g = aux_sym_5088 β * ν N g
  mul : ∀ N g g', 0 < N → 3 ∣ N → aux_sym_9710 D g → aux_sym_9710 D g' → ∃ N', 0 < N' ∧ N ∣ N' ∧ ∀ N'', 0 < N'' → N' ∣ N'' →
    ∃ β ∈ D.aux_sym_5807 N, ν N (g * g') = aux_sym_5088 β * ν N g * ν N'' g'
  int : ∀ N, 0 < N → 3 ∣ N → ∀ γ ∈ D.aux_sym_5807 3, (∃ β ∈ D.aux_sym_5807 3, ν N (aux_sym_5088 γ) = aux_sym_5088 β) ∧
    ∃ β ∈ D.aux_sym_5807 3, ∃ β' ∈ D.aux_sym_5807 N, ν N (aux_sym_5088 β) = aux_sym_5088 (β' * γ)
  aux_sym_3447 : ∀ δ, ∀ p ∈ D.X, aux_sym_9710 D δ → aux_sym_4062 δ *ᵥ p = p → ∃ δ' h, aux_sym_9710 D δ' ∧ N.AuxNs120 D h ∧ h * e.map ofReal = e.map ofReal * h ∧
    (e * aux_sym_4062 δ').map ofReal * h = h * (e * aux_sym_4062 δ).map ofReal ∧ ∀ N, 0 < N → 3 ∣ N → ∃ κ ∈ D.aux_sym_5807 3, ∃ β ∈ D.aux_sym_5807 N,
      ν N δ = aux_sym_5088 (β * κ) * δ' * aux_sym_5088 κ⁻¹
def aux_sym_7685 : Prop := aux_sym_7508 fun {D} k {_} θ => ∀ e (c : aux_sym_8668 D), submoduleDef_111 D e → (∀ i j, c.σ (e i j) = e i j) → c.aux_sym_733 k θ θ →
  (∀ y ∈ D.X, (∃ d : aux_sym_8668 D, d.σ = c.σ ∧ d.y = y ∧ d.aux_sym_733 k θ θ) ∧ ∃ d : aux_sym_8668 D, d.σ = c.σ ∧ d.y' = y ∧ d.aux_sym_733 k θ θ) →
  ∃ ν, aux_sym_6157 D e ν ∧ ∀ N j f f' g, 0 < N → 3 ∣ N → aux_sym_9710 D g → aux_sym_9784 D (k * j) f → D.AuxStruct153 N (k * j) f' → c.J (k * j) f f' →
    c.J (k * j) (aux_sym_120 D (aux_sym_4062 g) (k * j) f) (aux_sym_120 D (aux_sym_4062 (ν N g)) (k * j) f')
def aux_sym_2206 : Prop := ∀ (D : AuxStruct54) e, submoduleDef_111 D e → ∃ N₀, 0 < N₀ ∧ ∀ M ν, 0 < M → 3 ∣ M → aux_sym_6157 D e ν →
  (∀ γ ∈ D.aux_sym_5807 3, ∃ β ∈ D.aux_sym_5807 (N₀ * M), ν (N₀ * M) (aux_sym_5088 γ) = aux_sym_5088 (β * γ)) → ∃ u : ℕ → aux_sym_5046 D.n ℤ, aux_sym_2711 M (u M) 1 ∧
    (∀ N N', 0 < N' → N ∣ N' → aux_sym_2711 N (u N) (u N')) ∧ ∀ N : ℕ, 0 < N → (∀ a, aux_sym_2711 N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
      ((∀ x ∈ D.X, ad D.L ℝ x *ᵥ aux_sym_8218 (aux_sym_7755 a) = 0) → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - a) i)) ∧ (∃ v : aux_sym_5046 D.n ℤ, aux_sym_2711 N (v * u N) 1) ∧
      ∀ γ ∈ D.aux_sym_5807 3, ∀ β : aux_sym_5527 D.n, 3 ∣ N → ν N (aux_sym_5088 γ) = aux_sym_5088 β → aux_sym_2711 N (u N * γ.1) (β.1 * u N)
def auxDef_4052 : Prop := F.aux_sym_3085 → F.aux_sym_2246 → aux_sym_122 → aux_sym_9673 → aux_sym_6966 → aux_sym_8642 → auxDef_6783 → auxDef_13956 → matrixNhdsIUnionDef → aux_sym_7717 → aux_sym_6467 → aux_sym_7685 → aux_sym_2206 →
  ∀ D : AuxStruct54, Nonempty D.AuxNs171

end aux_sym_6671.aux_sym_2962
