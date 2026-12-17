import Proofs.MvPolynomial.MvpolyPolyPowerSeries18
import Proofs.PowerSeries.PowerSeriesMatrixIdeal
import Proofs.Matrix.MatrixRingHomPrime4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390
open Matrix aux_sym_4504 AuxStruct54
open Lie (AuxNs120)
open AuxNs6498 (AuxStruct121 aux_sym_10430 aux_sym_79 aux_decl_38 Over auxDef_12172)

variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ} [Fact p.Prime] (e : aux_sym_6649 D 𝒞 p)
abbrev aux_sym_1547 := aux_sym_8950 p e.W e.s.m
abbrev aux_sym_9729 (L : ℕ) := AuxStruct121 e.w 𝒞 e.s L
abbrev aux_sym_4702 := aux_sym_5046 e.s.N e.W
def AuxStruct26 (D : AuxStruct54) (p : ℕ) (β : aux_sym_5046 D.n ℚ) : Prop := ∃ d, Nat.Coprime d p ∧ aux_sym_10430 D D d β
def aux_sym_4323 {a b : Type} (g : Matrix a b e.W) : Matrix a b ℂ := g.map fun w => (e.ι w : ℂ)
def aux_sym_10331 : Set (aux_sym_5046 e.s.N e.W) := {t | t ∈ aux_sym_5566.T e.H ⊤ ∧ t.map e.ringHomDef_149 = t}
def aux_sym_10369 (N : ℕ) (τ : aux_sym_5046 D.n ℚ) : Prop := ∃ h, AuxNs6498.AuxNs104 e.w e.𝔱 3 h τ ∧ aux_sym_10430 D D (p ^ N) τ ∧
  h ∈ Submodule.span ℂ (aux_sym_135 '' (aux_sym_4713 e.𝔱 : Set (aux_sym_3583 D.n ℝ))) ∧ ∀ x, (∀ y ∈ D.X, D.aux_sym_905 y *ᵥ x = 0) → ad D.L ℂ h *ᵥ x = 0
structure aux_sym_9612 (F : Matrix (Fin e.s.N) (Fin D.n) e.W) : Prop where
  fr : AuxNs6498.Frame e.s D.y₀ (aux_sym_4323 e F) ∧ F.map e.ringHomDef_149 = F ∧ ∀ a ∈ e.𝔱, aux_sym_5566.AuxStruct67 e.H (aux_sym_4323 e F *ᵥ aux_sym_135 (aux_sym_8218 a))
  sec : ∃ S : Matrix (Fin D.n) (Fin e.s.N) e.W, F * S = 1 ∧ ∀ d α, aux_sym_10430 D D d α → Commute (aux_decl_38 α) (aux_sym_4323 e (S * F))
  aux_sym_9570 : ∀ L, ∀ a ∈ e.𝒜 L, ∀ x y E, a.aux_sym_7508 x y E → ∃ g ∈ aux_sym_5566.G e.H ⊤ (⊤ : Subring ℂ), E = g * aux_sym_4323 e F
  del : aux_sym_10430 D D p e.δ ∧ auxDef_12172 e.w D e.δ
  ty1 : ∀ N τ, aux_sym_10369 e N τ → auxDef_12172 e.w D τ ∧ ∃ ν, ∃ t ∈ aux_sym_10331 e, (∀ i, |e.H.wt i ⬝ᵥ ν| ≤ N) ∧
    (p : ℂ) ^ (2 * N) • (aux_sym_4323 e F * aux_decl_38 (τ * e.δ ^ N)) = aux_sym_4323 e (t * aux_sym_2809 p e.H e.μ N ν e.W * F)
  ty2 : ∀ (N : ℕ) ν, (∀ i, |e.H.wt i ⬝ᵥ ν| ≤ N) → ∃ τ, ∃ t ∈ aux_sym_10331 e, aux_sym_10369 e N τ ∧
    (p : ℂ) ^ (2 * N) • (aux_sym_4323 e F * aux_decl_38 (τ * e.δ ^ N)) = aux_sym_4323 e (t * aux_sym_2809 p e.H e.μ N ν e.W * F)
def aux_sym_9152 (E₀ : AuxStruct153 e) : Prop := (∃ F, ∃ t ∈ aux_sym_5566.T e.H (⊤ : Subring ℂ), aux_sym_9612 e F ∧ E₀ = t * aux_sym_4323 e F) ∧ ∀ M, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M),
  ∀ β ξ E, AuxStruct26 D p β → a.aux_sym_7508 ξ (aux_sym_79 β D.y₀) E → ∃ x, ∃ ε : aux_sym_4702 e, ξ = e.ι.comp x ∧ AuxNs120 e.H.L ε ∧ AuxNs6441 e.H e.μ ε ∧ aux_sym_4323 e ε * E * aux_decl_38 β = E₀ ∧
    ∀ G, AuxNs3051 e a e.ringHomDef_149 x G → AuxNs4985 e.ringHomDef_149 G (aux_sym_2935 p e.H e.μ e.W) ε
def aux_sym_4890 (θ : aux_sym_5046 D.n ℚ) (y : aux_sym_3583 D.n ℝ) (E : AuxStruct153 e) (l : Fin e.s.N → e.W) : Prop := AuxStruct26 D p θ ∧ aux_sym_79 θ y = y ∧ AuxNs6498.Frame e.s y E ∧
  E * aux_decl_38 θ = aux_sym_4323 e (diagonal l) * E ∧ (∀ i j, e.H.wt i ≠ e.H.wt j → IsUnit (l i - l j)) ∧ (∀ i, e.H.wt i = 0 → l i = 1) ∧
  ∀ i, ∃ j, e.ringHomDef_149 (l i) = l j ∧ e.s.w i = e.s.w j
variable {e} {L L' : ℕ} (a : aux_sym_9729 e L) (N : ℕ) (a' : aux_sym_9729 e L) (κ : aux_sym_5046 D.n (aux_sym_1633 p)) (U : aux_sym_1547 e)
def aux_sym_2733 (x : a.R →+* U.S) : Prop := (∀ i, x (a.t i) = U.t i) ∧ ∀ z : U.S →+* e.w.V, z.comp U.j = e.ι → ∃ y E, a.aux_sym_7508 (z.comp x) y E
def aux_sym_6424 {A : Type} [CommRing A] (b : aux_sym_9729 e L') (x : a.R →+* A) (x' : b.R →+* A) (Γ : aux_sym_5046 e.s.N A) : Prop :=
  ∀ φ φ' d, derivationRingHomSumDef e.H (e.aux_sym_78 a φ) (e.aux_sym_78 b φ') d x x' Γ
def aux_sym_1951 {A : Type} [CommRing A] (b : aux_sym_9729 e L') (x : a.R →+* A) (x' : b.R →+* A) (Γ : aux_sym_5046 e.s.N A) : Prop :=
  ∀ (B : Type) [CommRing B] φ (z : A →+* B) G G', AuxNs4262 p B → Lift p φ → AuxNs3051 e a φ (z.comp x) G → AuxNs3051 e b φ (z.comp x') G' →
    AuxNs4985 φ G G' (Γ.map z)
structure aux_sym_4940 (x : a.R →+* U.S) (x' : a'.R →+* U.S) (Γ : aux_sym_5046 e.s.N U.S) : Prop where
  nb : aux_sym_2733 a U x ∧ ∀ φ, AuxNs6498.Lift a φ → IsUnit (aux_decl_814 e.H e.μ ((e.Φ a φ).map x))
  aux_sym_9054 : U.aux_sym_10647 {z | ∃ α y, aux_decl_482 e N α y ∧ AuxNs2322 e N a a' κ α y ((e.ι.comp z).comp x) ((e.ι.comp z).comp x') (Γ.map (e.ι.comp z))}
  fl : aux_sym_6424 a a' x x' Γ
def aux_sym_3548 (b : aux_sym_9729 e L') (β : aux_sym_5046 D.n ℚ) (x : a.R →+* U.S) (x' : b.R →+* U.S) (c : aux_sym_5046 e.s.N U.S) : Prop := AuxNs120 e.H.L c ∧ AuxNs6441 e.H e.μ c ∧
  aux_sym_6424 a b x x' c ∧ aux_sym_1951 a b x x' c ∧ ∀ z : U.S →+* e.w.V, z.comp U.j = e.ι → ∃ y E E', a.aux_sym_7508 (z.comp x) y E ∧
    b.aux_sym_7508 (z.comp x') (aux_sym_79 β y) E' ∧ E' * aux_decl_38 β = (c.map fun f => (z f : ℂ)) * E
variable (e) in
def AuxStruct77 (α : aux_sym_5046 D.n ℚ) (y : aux_sym_3583 D.n ℝ) : Prop := AuxNs6498.Eqv p 3 α 1 ∧ ∃ M, M.Coprime p ∧ ∃ a ∈ e.𝒜 (3 * M), ∃ a' ∈ e.𝒜 (3 * M), ∃ U x x' Γ,
  aux_sym_4940 a N a' (aux_sym_4055 p α) U x x' Γ ∧ ∃ z ∈ U.aux_sym_4509, AuxNs2322 e N a a' (aux_sym_4055 p α) α y ((e.ι.comp z).comp x) ((e.ι.comp z).comp x') (Γ.map (e.ι.comp z))
abbrev aux_sym_10610 (φ : a.R →+* a.R) (k : ℕ) := aux_sym_4592 p e.H e.μ e.ringHomDef_149 k (e.aux_sym_78 a φ) U
variable {a U} {φ : a.R →+* a.R} {k : ℕ} (I : aux_sym_10610 a U φ k)
def ringHomDef_110 (E₀ : AuxStruct153 e) (g : aux_sym_5046 e.s.N e.W) : Set (U.S →+* e.W) := {z | z ∈ U.aux_sym_4509 ∧ ∃ β E, ∃ ε : aux_sym_4702 e, AuxStruct26 D p β ∧
  a.aux_sym_7508 ((e.ι.comp z).comp I.x) (aux_sym_79 β D.y₀) E ∧ aux_sym_4323 e ε * E * aux_decl_38 β = E₀ ∧ aux_sym_7783 p k (I.e.map z) (g * ε)}
def aux_sym_1797 (E₀ : AuxStruct153 e) : Set (U.S →+* e.W) := {z | z ∈ U.aux_sym_4509 ∧ ∀ f, (∀ z' ∈ ringHomDef_110 I E₀ 1, (p : e.W) ∣ z' f) → (p : e.W) ∣ z f}
def AuxStruct242 (n : aux_sym_5046 e.s.N e.W) (V : aux_sym_1547 e) (π : U.S →+* V.S) (x' : a'.R →+* V.S) (g : aux_sym_5046 e.s.N V.S) : Prop := a' ∈ e.𝒜 L ∧ κ ∈ aux_sym_8795 D p 3 ∧
  aux_sym_10576 U V π ∧ AuxNs120 e.H.L g ∧ aux_sym_4940 a N a' κ V (π.comp I.x) x' (g * n.map V.j * I.e.map π)
variable (e)
def auxDef_2781 (Q : ∀ {L : ℕ}, aux_sym_9729 e L → Prop) : Prop := ∀ M, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M), Q a
def ringHomDef_123 (k : ℕ) (Q : ∀ {L : ℕ} {a : aux_sym_9729 e L} {U : aux_sym_1547 e} {φ : a.R →+* a.R}, aux_sym_10610 a U φ k → Prop) : Prop :=
  auxDef_2781 e fun a => ∀ U φ (I : aux_sym_10610 a U φ k), AuxNs6498.Lift a φ → aux_sym_2733 a U I.x → Q I
def aux_sym_4240 (k : ℕ) (E₀ : AuxStruct153 e) : Set (aux_sym_5046 e.s.N e.W) := {g | g ∈ aux_sym_7044 e.H e.μ e.ringHomDef_149 ∧ ringHomDef_123 e k fun I => ringHomDef_110 I E₀ g ⊆ aux_sym_1797 I E₀}

def auxDef_10796 : Prop := primeDef_117 fun {D _ _ _} e _ => AuxNs6498.coprimeSumDef e.𝒜 e.r 3 D.y₀ e.𝔱
def auxDef_14146 : Prop := primeDef_117 fun e _ => AuxNs6498.ringHomDef_70 e.𝒜
def aux_sym_4453 : Prop := primeDef_117 fun {D _ p _} e _ => auxDef_2781 e fun a => (∀ c, (∀ i, a.d i c = 0) → (∀ x : a.R →+* e.w.V, x c ∈ e.ι.range) ∧
    ∀ (A : Type) [CommRing A] (j : e.W →+* A) (x : a.R →+* A), AuxNs4262 p A → (aux_sym_6695 p A).IsPrime → x c ∈ j.range) ∧
  (∃ U x, aux_sym_2733 a U x ∧ ∀ (A : Type) [CommRing A] j ξ, IsAdicComplete (aux_sym_6695 p A) A → aux_sym_7730 e a j ξ → ∃! y : U.S →+* A, y.comp x = ξ ∧ y.comp U.j = j) ∧
  ∀ U x, aux_sym_2733 a U x → (∀ (A : Type) [CommRing A] (y : U.S →+* A), IsHausdorff (aux_sym_6695 p A) A → (aux_sym_6695 p A).IsPrime →
      aux_sym_7730 e a (y.comp U.j) (y.comp x)) ∧
    (∀ T, T = ⊤ ∨ AuxNs6498.finrankDef_2 D.y₀ e.𝔱 T → ∀ z ∈ U.aux_sym_4509, ∀ y ∈ D.aux_sym_179 T D.y₀, ∀ E f, a.aux_sym_7508 ((e.ι.comp z).comp x) y E → IsUnit (z f) →
      ∃ α E', ∃ z' : U.S →+* e.w.V, AuxNs6498.AuxNs5559 D e.r 3 T α ∧ z'.comp U.j = e.ι ∧ a.aux_sym_7508 (z'.comp x) (aux_sym_79 α D.y₀) E' ∧ IsUnit (z' f)) ∧
    ∀ φ k, AuxNs6498.Lift a φ → IsUnit (aux_decl_814 e.H e.μ ((e.Φ a φ).map x)) → ∃ (J : aux_sym_1547 e) (I : aux_sym_10610 a J φ k), ∃ π, aux_decl_886 I π x
def auxDef_5261 : Prop := primeDef_117 fun {D _ p _} e _ => auxDef_2781 e fun a => auxDef_2781 e fun b => (∀ η g β U x, AuxStruct26 D p β → Over a b η g β → aux_sym_2733 a U x →
    AuxNs2954 p η ∧ aux_sym_3548 a U b β x (x.comp η) (g.1.map x)) ∧ ∀ β (U V : aux_sym_1547 e) x x' y E E', ∀ z ∈ U.aux_sym_4509, ∀ z' ∈ V.aux_sym_4509, AuxStruct26 D p β → aux_sym_2733 a U x → aux_sym_2733 b V x' →
  a.aux_sym_7508 ((e.ι.comp z).comp x) y E → b.aux_sym_7508 ((e.ι.comp z').comp x') (aux_sym_79 β y) E' → ∀ M₀, Nat.Coprime M₀ p →
    ∃ M, M.Coprime p ∧ M₀ ∣ M ∧ ∃ c ∈ e.𝒜 (3 * M), ∃ η g η' g' E₁, ∃ (T : aux_sym_1547 e) (π : U.S →+* T.S) (ρ : V.S →+* T.S) (x₁ : c.R →+* T.S), ∃ w ∈ T.aux_sym_4509, Over c a η g 1 ∧ Over c b η' g' β ∧ aux_sym_10576 U T π ∧
      T.aux_sym_9049 ∧ ρ.comp V.j = T.j ∧ AuxNs2954 p (MvPolynomial.eval₂Hom T.j (ρ ∘ V.t)) ∧ AuxNs2954 p (MvPolynomial.eval₂Hom T.j (x₁ ∘ c.t)) ∧
      RingHom.comp x₁ η = π.comp x ∧ RingHom.comp x₁ η' = ρ.comp x' ∧ w.comp π = z ∧ w.comp ρ = z' ∧ c.aux_sym_7508 ((e.ι.comp w).comp x₁) y E₁
def ringHomDef_139 : Prop := primeDef_117 fun {D 𝒞 _ _} e _ => auxDef_2781 e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ,
  (∀ ξ aux_sym_444 Γ, (AuxNs14 e N a a' κ e.ι ξ aux_sym_444 Γ → ∃ α y, AuxNs2322 e N a a' κ α y ξ aux_sym_444 Γ) ∧ ((∀ f, (∀ α y ζ ζ' Γ', auxDef_12172 e.w D α →
    AuxNs2322 e N a a' κ α y ζ ζ' Γ' → val e a a' e.ι ζ ζ' Γ' f = 0) → val e a a' e.ι ξ aux_sym_444 Γ f = 0) →
      ∃ α y, auxDef_12172 e.w D α ∧ AuxNs2322 e N a a' κ α y ξ aux_sym_444 Γ)) ∧
  ∀ (K : Type) [Field K] [CharZero K] (j : e.W →+* K) x x' Γ, AuxNs14 e N a a' κ j x x' Γ → (∀ i, IsAlgebraic x.range (x' (a'.t i))) ∧
    (∀ i i', IsAlgebraic x.range (Γ i i')) ∧ ∀ i f (O : ValuationSubring K), AuxNs6498.AuxStruct9 a' i f → (∀ r, x r ∈ O) →
      ∃ T ∈ 𝒞.𝒯 3, ∀ l ∈ T, x' (f l) ≠ 0 ∧ ∀ l', x' (f l') / x' (f l) ∈ O
def auxDef_13910 : Prop := primeDef_117 fun e _ => auxDef_2781 e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ, ∃ P : Polynomial a.R, P ≠ 0 ∧ ∀ α y
  (x : a.R →+* aux_sym_4504.aux_sym_4890 e.s.m e.W) x' Γ, (∀ i, ∃ c, x (a.t i) = .C c + .X i) → AuxNs6441 e.H e.μ Γ → aux_sym_6424 a a' x x' Γ →
  let z := e.ι.comp MvPowerSeries.constantCoeff
  AuxNs2322 e N a a' κ α y (z.comp x) (z.comp x') (Γ.map z) → (∀ i, P.eval₂ x (x' (a'.t i)) = 0) ∧ ∀ i j, P.eval₂ x (Γ i j) = 0

def aux_sym_3121 : Prop := primeDef_117 fun e _ => ∃ F, aux_sym_9612 e F
def auxDef_8646 : Prop := primeDef_117 fun {D _ p _} e _ => ∀ F, aux_sym_9612 e F → (∀ k, ∀ t ∈ aux_sym_10331 e, ∃ θ, ∃ t' ∈ aux_sym_10331 e, AuxStruct26 D p θ ∧ aux_sym_79 θ D.y₀ = D.y₀ ∧
  aux_sym_4323 e F * aux_decl_38 θ = aux_sym_4323 e (t' * F) ∧ aux_sym_7783 p k t' t) ∧ ∃ θ l, aux_sym_4890 e θ D.y₀ (aux_sym_4323 e F) l ∧ ∀ i, e.ringHomDef_149 (l i) = l i
def aux_sym_8900 : Prop := primeDef_117 fun {D _ p _} e _ => ∀ F, aux_sym_9612 e F → ∀ i, e.H.wt i ≠ 0 → e.H.wt i ⬝ᵥ e.μ = 0 → ∃ T θ' l, ∃ π : aux_sym_4702 e, ∃ y ∈ D.aux_sym_179 T D.y₀,
  ∃ g ∈ aux_sym_5566.G e.H ⊤ (⊤ : Subring ℂ), AuxNs6498.finrankDef_2 D.y₀ e.𝔱 T ∧ aux_sym_6941 e.H π i ∧ aux_sym_4890 e θ' y (g * aux_sym_4323 e F) l ∧
    (∃ j, aux_sym_6941 e.H π j ∧ IsUnit (l j ^ (2 * (p - 1)) - 1)) ∧ ∀ ν (u : e.Wˣ), aux_sym_10459 e.H π i ν → e.ringHomDef_149 u = u → ∃ θ, ∃ t ∈ aux_sym_10331 e, AuxStruct26 D p θ ∧
      aux_sym_4323 e F * aux_decl_38 θ = aux_sym_4323 e (t * F) ∧ aux_sym_7783 p 1 t (e.H.aux_sym_9569 ν u) ∧ Commute θ θ' ∧ (∀ x ∈ D.aux_sym_179 T D.y₀, aux_sym_79 θ x = x) ∧
      ∀ α, AuxNs6498.AuxNs5559 D e.r 3 T α → Commute α θ
def subringComplexDef_11 : Prop := primeDef_117 fun {_ _ p _} e _ => auxDef_2781 e fun a => ∀ θ y (E : AuxStruct153 e) l ξ, ∀ g ∈ aux_sym_5566.G e.H ⊤ (⊤ : Subring ℂ), a.aux_sym_7508 ξ y E → aux_sym_4890 e θ y (g * E) l →
  ∃ x, ∃ ε : aux_sym_4702 e, ∃ t ∈ aux_sym_5566.T e.H (⊤ : Subring ℂ), ξ = e.ι.comp x ∧ ringHomSubringDef e.H ε ∧ AuxNs6441 e.H e.μ ε ∧ aux_sym_4323 e ε = t * g ∧ ∀ G, AuxNs3051 e a e.ringHomDef_149 x G →
    ∃ u : aux_sym_4702 e, auxDef_3608 e.H (aux_sym_5566.aux_sym_1389 ⊤ e.μ) u ∧ AuxNs4985 e.ringHomDef_149 G (aux_sym_2935 p e.H e.μ e.W * u) ε ∧ diagonal (e.ringHomDef_149 ∘ l) * u = u * diagonal l
def aux_sym_8605 : Prop := primeDef_117 fun e _ => ∃ E₀, aux_sym_9152 e E₀
def auxDef_11142 : Prop := primeDef_117 fun {D _ p _} e _ => ∀ k E₀, aux_sym_9152 e E₀ → (∀ g ∈ aux_sym_4240 e k E₀, ∀ g' ∈ aux_sym_4240 e k E₀, g * g' ∈ aux_sym_4240 e k E₀) ∧
  (∀ g ∈ aux_sym_7044 e.H e.μ e.ringHomDef_149, aux_sym_7783 p k g 1 ∨ g ∈ aux_sym_5566.T e.H ⊤ → g ∈ aux_sym_4240 e k E₀) ∧ ringHomDef_123 e k fun {_ a _ _} I => ∀ z ∈ aux_sym_1797 I E₀, ∀ θ y E (c : aux_sym_4702 e),
    ∀ g ∈ aux_sym_7044 e.H e.μ e.ringHomDef_149, AuxStruct26 D p θ → aux_sym_79 θ y = y → a.aux_sym_7508 ((e.ι.comp z).comp I.x) y E → E * aux_decl_38 θ = aux_sym_4323 e c * E →
      aux_sym_7783 p k (g * I.e.map z * c) (I.e.map z) → g ∈ aux_sym_4240 e k E₀
def auxDef_13117 : Prop := primeDef_117 fun {_ _ p _} e _ => ∀ k E₀, 0 < k → aux_sym_9152 e E₀ → ∀ i, e.H.wt i ≠ 0 → e.H.wt i ⬝ᵥ e.μ = 0 → ∃ h ∈ aux_sym_4240 e k E₀, ∃ π : aux_sym_4702 e,
  aux_sym_6941 e.H π i ∧ (∀ ν (u : e.Wˣ), aux_sym_10459 e.H π i ν → e.ringHomDef_149 u = u → aux_sym_7783 p 1 (h * e.H.aux_sym_9569 ν u) (e.H.aux_sym_9569 ν u * h)) ∧ ∃ (x : e.W) (v : aux_sym_3583 e.s.N e.W),
    IsUnit (x ^ (2 * (p - 1)) - 1) ∧ (∃ j, IsUnit (v j)) ∧ π *ᵥ v = v ∧ ∀ j, (p : e.W) ∣ (h *ᵥ v - x • v) j
def auxDef_3020 : Prop := primeDef_117 fun e _ => ∀ k E₀, aux_sym_9152 e E₀ → ringHomDef_123 e k fun {_ _ U _} I => ∀ g ∈ aux_sym_7044 e.H e.μ e.ringHomDef_149, U.aux_sym_10647 (ringHomDef_110 I E₀ g)

def ringHomDef_107 : Prop := primeDef_117 fun {D _ p _} e _ => auxDef_2781 e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ U x x' Γ, aux_sym_4940 a N a' κ U x x' Γ →
  AuxNs5395 e N a a' κ U.j x x' Γ ∧ AuxNs6441 e.H e.μ Γ ∧ aux_sym_1951 a a' x x' Γ ∧
  (∀ φ, AuxNs6498.Lift a' φ → IsUnit (aux_decl_814 e.H e.μ ((e.Φ a' φ).map x'))) ∧ (∀ z : U.S →+* e.w.V, z.comp U.j = e.ι →
    ∃ α y, auxDef_12172 e.w D α ∧ AuxNs2322 e N a a' κ α y (z.comp x) (z.comp x') (Γ.map z)) ∧
  (∀ V π, aux_sym_10576 U V π → aux_sym_4940 a N a' κ V (π.comp x) (π.comp x') (Γ.map π)) ∧
  ∀ b ∈ e.𝒜 L, ∀ c ∈ e.𝒜 L, ∀ γ ∈ D.aux_sym_5807 3, ∀ η g η' g', Over c a' η g 1 → Over c b η' g' (AuxNs6498.aux_sym_3395 γ.1) → ∀ (A : Type) [CommRing A]
    (z : U.S →+* A) (ζ : c.R →+* A), IsAdicComplete (aux_sym_6695 p A) A → ζ.comp η = z.comp x' → ∃ (V : aux_sym_1547 e) (π : _) (ζ' : c.R →+* V.S) (z' : V.S →+* A),
      aux_sym_10576 U V π ∧ z'.comp π = z ∧ z'.comp ζ' = ζ ∧ RingHom.comp ζ' η = π.comp x' ∧ aux_sym_4940 a N b (aux_sym_4055 p (AuxNs6498.aux_sym_3395 γ.1) * κ) V (π.comp x)
        (RingHom.comp ζ' η') ((g' * g⁻¹).1.map ζ' * Γ.map π)
def aux_sym_8992 : Prop := primeDef_117 fun {_ _ p _} e _ => ∀ N, ringHomDef_123 e (4 * N + 1) fun {_ _ U _} I => U.aux_sym_9049 → ∀ n ∈ AuxNs420 p e.H e.μ e.ringHomDef_149 N,
  ∃ a' κ V π x' g, AuxStruct242 N a' κ I n V π x' g ∧ V.aux_sym_9049
def auxDef_768 : Prop := primeDef_117 fun {D _ p _} e _ => ∀ N α y β β' α', AuxStruct77 e N α y → AuxStruct26 D p β → AuxStruct26 D p β' → α' * β = β' * α →
  aux_sym_10430 D D (p ^ (2 * N)) α' → auxDef_2781 e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ ξ aux_sym_444 E E', a.aux_sym_7508 ξ (aux_sym_79 β y) E → a'.aux_sym_7508 aux_sym_444 (aux_sym_79 α' (aux_sym_79 β y)) E' →
    ∃ U x x' Γ, aux_sym_4940 a N a' (aux_sym_4055 p α') U x x' Γ ∧ ∃ z ∈ U.aux_sym_4509, ξ = (e.ι.comp z).comp x ∧ aux_sym_444 = (e.ι.comp z).comp x' ∧
      AuxNs2322 e N a a' (aux_sym_4055 p α') α' (aux_sym_79 β y) ξ aux_sym_444 (Γ.map (e.ι.comp z))
def auxDef_9884 : Prop := primeDef_117 fun {D _ p _} e _ => ∀ N α, AuxStruct77 e N α D.y₀ → auxDef_12172 e.w D α ∧ aux_sym_10430 D D (p ^ N) (α * (e.δ ^ N)⁻¹) ∧
  (∃ j, 0 < j ∧ aux_sym_10430 D D (p ^ j) (α * e.δ ^ j * α⁻¹))
def aux_sym_605 : Prop := primeDef_117 fun {D _ p _} e _ => ∀ N β, AuxStruct26 D p β → (∀ α, aux_decl_482 e N α (aux_sym_79 β D.y₀) → aux_sym_10430 D D (p ^ (2 * N)) α → AuxNs6498.Eqv p 3 α 1 →
    AuxStruct77 e N α (aux_sym_79 β D.y₀)) ∧ ∀ α α', AuxStruct77 e N α (aux_sym_79 β D.y₀) → AuxStruct77 e N α' (aux_sym_79 β D.y₀) → auxDef_2781 e fun b => auxDef_2781 e fun b' => ∀ ξ aux_sym_444 (E E' : AuxStruct153 e)
      (g : aux_sym_5046 e.s.N e.w.V), b.aux_sym_7508 ξ (aux_sym_79 α (aux_sym_79 β D.y₀)) E → b'.aux_sym_7508 aux_sym_444 (aux_sym_79 α' (aux_sym_79 β D.y₀)) E' → IsUnit g →
      E' * aux_decl_38 α' = g.map e.w.V.subtype * E * aux_decl_38 α → ∃ γ ∈ D.aux_sym_5807 3, α' = AuxNs6498.aux_sym_3395 γ.1 * α
def AuxNs915 : Prop := primeDef_117 fun {D _ p _} e _ => auxDef_2781 e fun {L} a => ∀ a₁ ∈ e.𝒜 L, ∀ a₂ ∈ e.𝒜 L, ∀ N, ∀ κ₁ ∈ aux_sym_8795 D p 3, ∀ κ₂ ∈ aux_sym_8795 D p 3,
  ∀ (U : aux_sym_1547 e) x x₁ x₂ (Γ g : aux_sym_5046 e.s.N U.S), IsUnit g → aux_sym_4940 a N a₁ κ₁ U x x₁ Γ → aux_sym_4940 a N a₂ κ₂ U x x₂ (g * Γ) →
    AuxNs5395 e 0 a₁ a₂ (κ₂ * κ₁⁻¹) U.j x₁ x₂ g
def auxDef_13919 : Prop := primeDef_117 fun {D _ p _} e _ => auxDef_2781 e fun {L} a => ∀ (A : Type) [CommRing A] (j : e.W →+* A), AuxNs4262 p A →
  ∀ κ ∈ aux_sym_8795 D p 3, (∀ b ∈ e.𝒜 L, ∀ x x' g i f i' f', AuxNs5395 e 0 a b κ j x x' g → AuxNs6498.AuxStruct9 a i f → AuxNs6498.AuxStruct9 b i' f' →
    ∀ l l', x (f l) * x' (f' l') = x (f l') * x' (f' l)) ∧ ∃ (n : ℕ) (u u' : Fin n → a.R), (p : a.R) ∣ ∑ l, u l * u' l - 1 ∧
    ∀ (x x' : a.R →+* A) g, AuxNs5395 e 0 a a κ j x x' g → IsUnit (∑ l, x (u l) * x' (u' l)) → Nontrivial A → x = x' ∧ g = 1 ∧ normDef_41 L κ 1
def auxDef_7244 : Prop := primeDef_117 fun {_ _ p _} e _ => ∀ N k, ringHomDef_123 e k fun I => ∀ n a' κ V π x' g, AuxStruct242 N a' κ I n V π x' g →
  ∀ (O K : Type) [CommRing O] [Field K] [IsAlgClosed K] (ρ : O →+* LaurentSeries K) (z : V.S →+* O), AuxNs4262 p O → Function.Surjective ρ →
    RingHom.ker ρ = aux_sym_6695 p O → AuxNs3229 ρ (z.comp (π.comp I.x)) → ∃ (V' : aux_sym_1547 e) (z' : V'.S →+* O), ∃ b π' y g', aux_sym_10576 V V' π' ∧
      AuxStruct242 N b κ I n V' (π'.comp π) y g' ∧ z'.comp π' = z ∧ AuxNs3229 ρ (z'.comp y)
def auxDef_9754 : Prop := primeDef_117 fun {_ _ p _} e _ => ∀ N, ringHomDef_123 e (4 * N + 1) fun {_ _ U _} I => ∀ n ∈ AuxNs420 p e.H e.μ e.ringHomDef_149 N,
  ∀ P : Ideal U.S, P.IsPrime → (p : U.S) ∈ P → ∃ a' κ V π x' g, AuxStruct242 N a' κ I n V π x' g ∧ ∃ Q : Ideal V.S, Q.IsPrime ∧ Q.comap π = P
def auxDef_10349 : Prop := primeDef_117 fun {D _ p _} e _ => ∀ N, ringHomDef_123 e (4 * N + 1) fun {L a U _} I => ∀ a' ∈ e.𝒜 L, ∀ κ ∈ aux_sym_8795 D p 3,
  ∀ (O : Type) [CommRing O] φ (z : U.S →+* O) x' Γ, aux_sym_8272 p φ φ (RingHom.id O) → AuxNs5395 e N a a' κ (z.comp U.j) (z.comp I.x) x' Γ →
    ∃ (T : Type) (_ : CommRing T) (ψ : T →+* T) (i : O →+* T), ∃ n ∈ AuxNs420 p e.H e.μ e.ringHomDef_149 N, ∃ (V : aux_sym_1547 e) (w : V.S →+* T), ∃ π y g, aux_sym_8272 p φ ψ i ∧
      AuxStruct242 N a' κ I n V π y g ∧ w.comp π = i.comp z ∧ w.comp y = i.comp x' ∧ (g * n.map V.j * I.e.map π).map w = Γ.map i
def auxDef_10937 : Prop := auxDef_6781 → ringHomDef_31 → powerSeriesIdealRingHomDef → ringHomCoprimeDef_3 → ringHomDef_157 → aux_sym_10213 → ringHomDef_120 → aux_sym_8539 → aux_sym_8415 → auxDef_12116 → mvpolyDetRingHomDef → auxDef_7272 → laurentRingHomAlgHomDef_4 → ringHomDef_58 → auxDef_12031 → auxDef_12274 → ringHomDef_86 → aux_sym_4453 → ringHomDef_139 →
  ringHomDef_107 → AuxNs915 → auxDef_13919 → auxDef_7244 → auxDef_9754 → auxDef_10349 → auxDef_8735
def auxDef_967 : Prop := auxDef_6781 → ringHomSumDef → mvpolyDetRingHomDef → auxDef_3369 → aux_sym_4453 → auxDef_5261 → aux_sym_8605 → ringHomDef_171

end aux_sym_6671.aux_sym_6390
