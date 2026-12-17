module

public import Proofs.Measure.MeasureFilterContinuousDefs2
public import Proofs.Measure.MeasurableMeasureZmod

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028

inductive aux_sym_360
  | fin (u : ℕ → ℕ)
  | inf (u : ℕ → ℕ)
def aux_sym_360.u : aux_sym_360 → ℕ → ℕ | .fin u => u | .inf u => u
def aux_sym_360.aux_sym_199 : aux_sym_360 → auxDef_283 | .fin u => aux_sym_2745 u | .inf _ => 1
def aux_sym_360.aux_sym_198 : aux_sym_360 → auxDef_6683 → auxDef_6683 → auxDef_6683
  | .fin u, X, Y => X + aux_sym_2745 u • Y
  | .inf u, X, Y => aux_sym_2745 u • X + Y
noncomputable def aux_sym_360.depth (R : AuxNs6363) (𝔭 : aux_sym_360) : ℝ := R.aux_decl_53 fun i => Real.log (𝔭.u i)
def aux_sym_360.AuxNs149 (R : AuxNs6363) (𝔭 : aux_sym_360) : Prop :=
  (∀ᶠ i in (R.U : Filter ℕ), 2 ≤ 𝔭.u i) ∧ R.AuxNs408 (aux_sym_2745 𝔭.u) ∧ ∀ u, 𝔭 = .inf u → 0 < 𝔭.depth R
def aux_sym_360.AuxNs5081 (R : AuxNs6363) : aux_sym_360 → aux_sym_360 → Prop
  | .fin u, .fin v => ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (u i) (v i)
  | .inf _, .inf _ => False
  | _, _ => True

def aux_decl_156 (σ : Type) [DecidableEq σ] (n : ℕ) (κ : ℝ) (p q : σ × Fin n) : ℝ :=
  if p.1 = q.1 then (min (p.2 : ℕ) q.2 + 1) * κ else 0
def wt (n i : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = n then i else 1
def top (n : ℕ) (t : ℝ≥0) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = n then t else 0
def aux_sym_127 (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) : ℝ := ∑ j, (a j : ℝ) * ((j : ℕ) + 1) * κ

def aux_sym_5807 {n : ℕ} (a : Fin n → ℝ≥0) (l : ℕ) : ℝ≥0 := ∑ j : Fin n, if l ≤ (j : ℕ) then a j else 0
def aux_sym_437 {n : ℕ} (a a' : Fin n → ℝ≥0) : Prop :=
  ∀ l, aux_sym_5807 a' l ≤ aux_sym_5807 a l ∧ aux_sym_5807 a l ≤ aux_sym_5807 a' l + 1 ∧ aux_sym_5807 a (l + 1) ≤ aux_sym_5807 a' l

structure AuxStruct239 (R : AuxNs6363) where
  X : Type
  [cone : AuxNs4291 X]
  [act : MulAction aux_sym_7646 X]
  aux_sym_5795 : ∀ (g : aux_sym_7646) (x y : X), g • (x ⊞ y) = g • x ⊞ g • y
  nnreal_fld_8 : ∀ (g : aux_sym_7646) (t : ℝ≥0) (x : X), g • t • x = t • g • x
  aux_sym_5245 : ∀ (g : aux_sym_7646) (x y : X), aux_sym_6129 (g • x) (g • y) = aux_sym_6129 x y
  D : X → ℝ
  aux_sym_3481 : ∀ x, 0 ≤ D x
  aux_sym_2338 : ∀ (t : ℝ≥0) x, D (t • x) = t * D x
  aux_sym_1157 : ∀ (g : aux_sym_7646) x, D (g • x) = D x
  aux_sym_5998 : LowerSemicontinuous D
  bdd : ℝ≥0 → Set X
  clip : ℝ≥0 → X → X
  fld_612 : ∀ A x, clip A x ∈ bdd (2 * A)
  aux_sym_1367 : ∀ A x, D (clip A x) ≤ D x
  aux_sym_5230 : ∀ A x, aux_sym_2804 (clip A x) ≤ aux_sym_2804 x
  aux_sym_5583 : ∀ x, Tendsto (fun A => clip A x) atTop (𝓝 x)
  bdd_smul : ∀ A (t : ℝ≥0) x, x ∈ bdd A → t • x ∈ bdd (t * A)
  κ : ℝ
  fld_2002 : 0 < κ
  K : {σ : Type} → [Fintype σ] → (σ → auxDef_6683) → (σ × Fin R.n → ℝ≥0) → X
  aux_sym_1980 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → auxDef_6683), (∀ α, ∃ z, R.AuxNs131 (Z α) z) → R.AuxNs1924 Z →
    ∃ c : AuxNs3236 X (σ × Fin R.n) (aux_decl_156 σ R.n κ), c.comb = K Z
  aux_sym_3356 : ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → auxDef_6683) (e : τ ↪ σ) (a : σ × Fin R.n → ℝ≥0),
    (∀ α, ∃ z, R.AuxNs131 (Z α) z) → R.AuxNs1924 Z → (∀ p, p.1 ∉ Set.range e → a p = 0) →
    K Z a = K (Z ∘ e) fun p => a (e p.1, p.2)
  aux_sym_9002 : ∀ {σ : Type} [Fintype σ] (Z : σ → auxDef_6683) (g : aux_sym_7646) a, (∀ α, ∃ z, R.AuxNs131 (Z α) z) →
    g • K Z a = K (fun α => g • Z α) a
  aux_sym_1419 : ∀ {σ : Type} [Fintype σ] (Z Z' : σ → auxDef_6683) a, (∀ α, ∃ z, R.AuxNs131 (Z α) z) → (∀ α i, Loc (Z' α i)) →
    (∀ α, R.AuxNs2649 (Z α) (Z' α)) → K Z a = K Z' a
  aux_sym_10435 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → auxDef_6683) (α γ : σ) (β χ : auxDef_283) a, α ≠ γ →
    (∀ α, ∃ z, R.AuxNs131 (Z α) z) → R.AuxNs1924 Z → R.AuxNs408 β → R.AuxNs408 χ → (∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) →
    (∃ z, R.AuxNs131 (β • Z α + χ • Z γ) z) → (∀ l, aux_sym_5807 (fun j => a (α, j)) l ≤ aux_sym_5807 (fun j => a (γ, j)) l) →
    K (Function.update Z α (β • Z α + χ • Z γ)) a = K Z a
  aux_sym_3358 : ∀ (Z : auxDef_6683) z (a : Fin R.n → ℝ≥0), R.AuxNs131 Z z →
    D (K (fun _ : Unit => Z) fun p => a p.2) ≤ aux_sym_127 R.n κ a * R.aux_decl_53 z
  B : aux_sym_360 → Type
  [aux_sym_8287 : ∀ 𝔭, MetricSpace (B 𝔭)]
  [aux_sym_519 : ∀ 𝔭, AuxNs355 (B 𝔭)]
  [aux_sym_2081 : ∀ 𝔭, MulAction aux_sym_7646 (B 𝔭)]
  [aux_sym_6562 : ∀ 𝔭, IsIsometricSMul aux_sym_7646 (B 𝔭)]
  ν : ∀ 𝔭, X → B 𝔭
  aux_sym_5047 : ∀ 𝔭, X → B 𝔭 → ℝ
  fld_1903 : ∀ 𝔭 (g : aux_sym_7646) x, 𝔭.AuxNs149 R → ν 𝔭 (g • x) = g • ν 𝔭 x
  dist_fld_9 : ∀ 𝔭 x y, 𝔭.AuxNs149 R → dist (ν 𝔭 x) (ν 𝔭 y) ≤ dist x y
  dist_fld_11 : ∀ 𝔭 x, 𝔭.AuxNs149 R → dist (ν 𝔭 x) (ν 𝔭 0) = aux_sym_2804 x
  aux_sym_1938 : ∀ 𝔭 x, 𝔭.AuxNs149 R → AuxNs355.auxDef_7301 (aux_sym_5047 𝔭 x)
  aux_sym_5405 : ∀ 𝔭 x, 𝔭.AuxNs149 R → aux_sym_5047 𝔭 x (ν 𝔭 0) = 0
  aux_sym_1544 : ∀ 𝔭 (t : ℝ≥0) x p, 𝔭.AuxNs149 R → aux_sym_5047 𝔭 (t • x) p = t * aux_sym_5047 𝔭 x p
  fld_1775 : ∀ 𝔭 (g : aux_sym_7646) x p, 𝔭.AuxNs149 R → aux_sym_5047 𝔭 (g • x) (g • p) = aux_sym_5047 𝔭 x p
  aux_sym_2541 : ∀ 𝔭 x y p q, 𝔭.AuxNs149 R → (aux_sym_5047 𝔭 x p - aux_sym_5047 𝔭 y p) - (aux_sym_5047 𝔭 x q - aux_sym_5047 𝔭 y q) ≤ dist x y * dist p q
  aux_sym_10076 : ∀ 𝔭 x z, 𝔭.AuxNs149 R → aux_sym_6129 x z ≤ aux_sym_5047 𝔭 x (ν 𝔭 z)
  dist_fld_8 : ∀ 𝔭 x p, 𝔭.AuxNs149 R → dist p (ν 𝔭 x) ^ 2 ≤ dist p (ν 𝔭 0) ^ 2 + aux_sym_2804 x ^ 2 - 2 * aux_sym_5047 𝔭 x p
  col : ∀ {ι : Type} [Fintype ι] (𝔭 : ι → aux_sym_360) (p : ∀ a, B (𝔭 a)) (x z : X), (∀ a, (𝔭 a).AuxNs149 R) →
    Pairwise (fun a a' => (𝔭 a).AuxNs5081 R (𝔭 a')) →
    (-D x + ∑ a, (𝔭 a).depth R * aux_sym_5047 _ x (p a)) + (-D z + ∑ a, (𝔭 a).depth R * aux_sym_5047 _ z (p a)) ≤
      -D (x ⊞ z) + ∑ a, (𝔭 a).depth R * aux_sym_5047 _ (x ⊞ z) (p a)
  aux_sym_1373 : ∀ (Ps : ℕ → Finset ℕ) x y (e : ℝ), (∀ i, ∀ P ∈ Ps i, P.Prime) → (aux_sym_360.fin fun i => ∏ P ∈ Ps i, P).AuxNs149 R →
    (∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → dist (ν (.fin P) x) (ν (.fin P) y) ≤ e) →
    dist (ν (.fin fun i => ∏ P ∈ Ps i, P) x) (ν (.fin fun i => ∏ P ∈ Ps i, P) y) ≤ e

attribute [instance] AuxStruct239.cone AuxStruct239.act AuxStruct239.aux_sym_8287 AuxStruct239.aux_sym_519 AuxStruct239.aux_sym_2081 AuxStruct239.aux_sym_6562

namespace AuxStruct239
variable {R : AuxNs6363} (W : AuxStruct239 R)

def ζ (t : ℝ≥0) (Z : auxDef_6683) : W.X := W.K (fun _ : Unit => Z) fun p => top R.n t p.2
def aux_sym_619 : ℝ := R.n * W.κ
def aux_decl_368 (𝔭 : aux_sym_360) (z x : W.X) : ℝ := W.aux_sym_5047 𝔭 z (W.ν 𝔭 x) - aux_sym_6129 x z
def AuxNs259 (𝔭 : aux_sym_360) (S : Set W.X) : Prop := ∀ x ∈ S, ∀ z ∈ S, W.aux_decl_368 𝔭 z x = 0
def auxDef_6635 (𝔭 : aux_sym_360) (𝔖 : Set (ℕ → ℝ)) : Prop :=
  ∀ {σ : Type} [Fintype σ] (Z : σ → auxDef_6683) z, R.AuxNs212 Z z → (∀ α, z α ∈ 𝔖) → W.AuxNs259 𝔭 (Set.range (W.K Z))
def AuxNs57 (𝔭 : aux_sym_360) (𝔖 : Set (ℕ → ℝ)) (w w' : ℕ → ℝ) : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → auxDef_6683) z (α γ : σ) a, α ≠ γ → R.AuxNs212 Z z → z α = w → z γ = w' →
    (∀ δ, δ ≠ α → δ ≠ γ → z δ ∈ 𝔖) → aux_sym_437 (fun j => a (α, j)) (fun j => a (γ, j)) →
    W.ν 𝔭 (W.K (Function.update Z α (Z α + 𝔭.aux_sym_199 • Z γ)) a) = W.ν 𝔭 (W.K Z a)

def auxDef_5240 (𝔭 : aux_sym_360) (𝔖 : Set (ℕ → ℝ)) (r : ℕ) (z : ℕ → ℕ → ℝ) : Prop :=
  (∀ α ≤ r, z α ∈ 𝔖 ∧ R.AuxNs2477 (z α)) ∧ ∀ α < r, W.AuxNs57 𝔭 𝔖 (z α) (z (α + 1)) ∧
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * 𝔭.aux_sym_199 i * Real.exp (z (α + 1) i) ≤ Real.exp (z α i)
def aux_sym_8606 (𝔖 : Set (ℕ → ℝ)) (P : ℕ → ℕ) : Prop :=
  W.auxDef_6635 (.fin P) 𝔖 ∧
  (∀ (Z : Fin 2 → auxDef_6683) z, R.AuxNs212 Z z → (∀ α, z α ∈ 𝔖) →
    (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
    W.AuxNs259 (.fin P) (Set.range (W.K ![Z 0 + Z 1, Z 0]))) ∧
  ∀ w ∈ 𝔖, ∀ w' ∈ 𝔖,
    (∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (w' i) ≤ Real.exp (w i)) → W.AuxNs57 (.fin P) 𝔖 w w'

structure AuxNs3 where
  m : ℕ
  u : Fin m → ℕ → ℕ
  pt : ∀ a, W.B (.fin (u a))
  ok : ∀ a, (aux_sym_360.fin (u a)).AuxNs149 R
  aux_sym_9193 : Pairwise fun a a' => (aux_sym_360.fin (u a)).AuxNs5081 R (.fin (u a'))
  aux_sym_5767 : ∀ a i, Squarefree (u a i)
  fixed : ∃ H : Fin m → Set aux_sym_7646, AuxNs6363.AuxNs4920 H ∧ ∀ a, ∀ g ∈ H a, g • pt a = pt a
  𝔞 : ℝ
  aux_sym_2510 : ∀ a, (aux_sym_360.fin (u a)).depth R * dist (pt a) (W.ν _ 0) ≤ 𝔞
noncomputable def AuxNs3.aux_sym_5421 {W : AuxStruct239 R} (τ : W.AuxNs3) (x : W.X) : ℝ :=
  ∑ a, (aux_sym_360.fin (τ.u a)).depth R * W.aux_sym_5047 _ x (τ.pt a)
noncomputable def AuxNs3.bound {W : AuxStruct239 R} (τ : W.AuxNs3) : ℝ := 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * τ.𝔞
end AuxStruct239

structure AuxNs2914 (R : AuxNs6363) (a b c : ℕ → ℕ) extends AuxStruct239 R where
  aux_sym_3201 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → auxDef_6683) z (α γ : σ) w (𝔭 : aux_sym_360), α ≠ γ →
    R.AuxNs212 Z z → (∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) → 𝔭.AuxNs149 R →
    aux_sym_437 (fun j => w (α, j)) (fun j => w (γ, j)) →
    (∃ aux_sym_10856, R.AuxNs131 (𝔭.aux_sym_198 (Z α) (Z γ)) aux_sym_10856) →
    ∀ ε > 0, ∃ x : X, dist x (K (Function.update Z α (𝔭.aux_sym_198 (Z α) (Z γ))) w) ≤ ε ∧
      𝔭.depth R * (aux_sym_2804 (K Z w) ^ 2 - (aux_sym_127 R.n κ (fun j => w (α, j)) - aux_sym_127 R.n κ fun j => w (γ, j))) + D x
        - D (K Z w) - ε ≤ 𝔭.depth R * toAuxStruct239.aux_sym_5047 𝔭 x (ν 𝔭 (K Z w))
  good : ∀ 𝔖 : Set (ℕ → ℝ), 𝔖.Countable → ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.aux_sym_3054 i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.aux_sym_1167 ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) →
      toAuxStruct239.aux_sym_8606 𝔖 P
  fld_1070 : ∀ (τ : toAuxStruct239.AuxNs3) x, -D x + τ.aux_sym_5421 x ≤ τ.bound * aux_sym_2804 x
  S : X → X → X → ℝ
  aux_sym_2650 : ∀ x y z x' y' z', S x y z - S x' y' z' ≤ dist x x' + dist y y' + dist z z'
  aux_sym_1616 : (ℕ → ℕ) → X → X → ℝ
  aux_sym_10956 : X → X → ℝ
  aux_sym_1886 : ∀ (v v' u : ℕ → ℕ) (r : ℕ) y z, (∀ i, v i = v' i * u i ^ r) → (aux_sym_360.fin u).AuxNs149 R →
    (aux_sym_360.fin v').depth R = 0 → R.AuxNs408 (aux_sym_2745 v') → (∀ᶠ i in (R.U : Filter ℕ), v' i ≠ 0) →
    aux_sym_1616 v y z = (aux_sym_360.fin u).depth R * toAuxStruct239.aux_sym_5047 _ y (ν (.fin u) ((r : ℝ≥0) • z))
  aux_sym_4441 : ∀ v y z, (aux_sym_360.fin v).depth R = 0 → R.AuxNs408 (aux_sym_2745 v) → aux_sym_1616 v y z = 0
  aux_sym_8821 : ∀ (u : ℕ → ℕ) (ξ : ℝ≥0) y z, (aux_sym_360.inf u).AuxNs149 R →
    R.aux_decl_53 (fun i => Real.log (c i / a i)) = ξ * (aux_sym_360.inf u).depth R →
    aux_sym_10956 y z = (aux_sym_360.inf u).depth R * toAuxStruct239.aux_sym_5047 _ y (ν (.inf u) (ξ • z))
  aux_sym_2190 : ∀ v y z y' z', R.AuxNs408 (aux_sym_2745 v) → aux_sym_1616 v y z - aux_sym_1616 v y' z' ≤
    (aux_sym_360.fin v).depth R * (dist y y' * aux_sym_2804 z + aux_sym_2804 y' * dist z z')
  aux_sym_9017 : ∀ (τ : toAuxStruct239.AuxNs3) (A₀ A₁ : ℝ≥0) (z₀ z₁ aux_sym_2279 y : X),
    (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (a i * b i * c i * (a i + c i))) →
    z₀ ∈ bdd A₀ → z₁ ∈ bdd A₀ → aux_sym_2279 ∈ bdd A₀ → y ∈ bdd A₁ →
    -D y + τ.aux_sym_5421 y + aux_sym_1616 a y z₀ + aux_sym_1616 b y z₁ + aux_sym_1616 c y aux_sym_2279 + aux_sym_10956 y z₀ ≤
      (aux_sym_360.fin c).depth R * (aux_sym_2804 y * (S z₀ z₁ aux_sym_2279 + aux_sym_2804 y) + 9 * A₁ ^ 2) +
      ((D z₀ - τ.aux_sym_5421 z₀) + (D z₁ - τ.aux_sym_5421 z₁) + (D aux_sym_2279 - τ.aux_sym_5421 aux_sym_2279)) + 2 * (3 * A₀ + A₁) * τ.bound
  κ₁ : ℝ
  aux_sym_4894 : ∀ (Z : Fin 2 → auxDef_6683) z, R.AuxNs212 Z z → (∀ α, 0 < R.aux_decl_53 (z α)) →
    (∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) →
    (2 * κ - 3 / 2 * κ₁) * R.n ≤ √(R.n * κ) * (2 * √(Real.log 2) + 2 * √(5 * (R.n * κ) -
      S (toAuxStruct239.ζ 1 (Z 0)) (toAuxStruct239.ζ 1 (Z 0 + Z 1)) (toAuxStruct239.ζ 1 (Z 1)) ^ 2))

namespace AuxNs2914
variable {R : AuxNs6363} {a b c : ℕ → ℕ} (W : AuxNs2914 R a b c)

structure aux_sym_2482 (R : AuxNs6363) where
  σ : Type
  [h_step_18179 : Fintype σ]
  ι : Type
  [fι : Fintype ι]
  [h_step_34716 : DecidableEq ι]
  aux_sym_7739 : σ → ι
  Z : σ → auxDef_6683
  z : σ → ℕ → ℝ
  t : ι → ℝ
  aux_sym_2130 : ∀ k, 0 < t k
  card : ∀ k, (Finset.univ.filter fun α => aux_sym_7739 α = k).card ≤ 2
  aux_sym_662 : ∀ k, R.AuxNs212 (fun α : {α // aux_sym_7739 α = k} => Z α) fun α => z α
  aux_sym_9487 : ∀ α, 0 < R.aux_decl_53 (z α)
  aux_sym_4795 : ∀ Q : ι → ℕ → ℕ, (∀ k i, 1 ≤ Q k i) → (∀ k, R.AuxNs408 (aux_sym_2745 (Q k)) ∧ (aux_sym_360.fin (Q k)).depth R < t k) →
    R.measureDef_13 Z fun α => Q (aux_sym_7739 α)
attribute [instance] aux_sym_2482.h_step_18179 aux_sym_2482.fι aux_sym_2482.h_step_34716
noncomputable def aux_sym_2064 (d : aux_sym_2482 R) (x : W.X) : ℝ :=
  ∑ k, d.t k * aux_sym_6129 x (W.K (fun α : {α // d.aux_sym_7739 α = k} => d.Z α) fun p => top R.n 1 p.2)

end AuxNs2914

noncomputable def aux_decl_401 (n r : ℕ) : ℝ := √(32 * n / r + 64 * n ^ 2 / r ^ 2)
noncomputable def auxDef_7463 (n r : ℕ) : ℝ := 3 * √(8 * aux_decl_401 n r + 4 * aux_decl_401 n r ^ 2)

end aux_sym_4249.AuxNs1028
