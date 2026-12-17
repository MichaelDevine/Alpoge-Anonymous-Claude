import Proofs.Polynomial.PolyMatrixSubmodule6

noncomputable section

open Filter Topology Asymptotics Metric UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace
open aux_sym_4033 aux_sym_4033.aux_sym_8701

namespace aux_sym_7646.aux_sym_8701

structure AuxNs1780 (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] where
  n : ℕ
  d : Module.End ℂ S
  (N L Λ h : S →L[ℂ] S)

variable {S S₀ : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀] [InnerProductSpace ℂ S₀]

abbrev aux_sym_261 (X : S →L[ℂ] S) : Module.End ℂ S := X.toLinearMap

namespace AuxNs1780
variable (P : AuxNs1780 S)

def T : S →L[ℂ] S := P.N + I • (P.L - P.Λ)
def σ : S →L[ℂ] S := aux_sym_178 P.n P.T
def Q (u v : S) : ℂ := ⟪u, P.σ v⟫_ℂ
def aux_sym_7769 : Module.End ℂ S := aux_sym_261 P.N * P.d - P.d * aux_sym_261 P.N
def aux_sym_310 : Module.End ℂ S := (1 / 2 : ℂ) • (P.d + P.aux_sym_7769)
def aux_sym_2528 : Module.End ℂ S := (1 / 2 : ℂ) • (P.d - P.aux_sym_7769)
def d' : Module.End ℂ S := -(aux_sym_261 P.σ * P.d * aux_sym_261 P.σ)
def complexDef_409 : Module.End ℂ S := -(aux_sym_261 P.σ * P.aux_sym_2528 * aux_sym_261 P.σ)
def complexDef_181 : Module.End ℂ S := -(aux_sym_261 P.σ * P.aux_sym_310 * aux_sym_261 P.σ)
def aux_sym_299 : Subalgebra ℂ (S →L[ℂ] S) := Algebra.adjoin ℂ {P.N, P.L, P.Λ}

structure AuxNs6412 : Prop where
  sl : AuxStruct301 P.L P.Λ P.h
  aux_sym_1420 : Commute P.N P.L
  aux_sym_6417 : Commute P.N P.Λ
  aux_sym_8744 : finsetAevalDef_2 P.n P.T
  fld_627 : AuxStruct17 (aux_sym_261 P.N) (aux_sym_261 P.N)
  fld_244 : AuxStruct17 (aux_sym_261 P.L) (aux_sym_261 P.Λ)
  sq : P.d * P.d = 0
  aux_sym_5268 : Commute (aux_sym_261 P.L) P.d
  hd : aux_sym_7418 (aux_sym_261 P.h) P.d 1
  aux_sym_10849 : aux_sym_261 P.N * P.aux_sym_7769 - P.aux_sym_7769 * aux_sym_261 P.N = P.d
  aux_sym_9194 : ∀ u v, P.Q (P.d u) v = -P.Q u (P.d v)

structure ComplexEventuallyFilterStruct (J : ℕ → S →L[ℂ] S) : Prop where
  symm : ∀ k u v, P.Q (J k u) v = P.Q u (J k v)
  bdd : ∃ C, ∀ k, ‖J k‖ ≤ C
  norm_fld_3 : ∃ C, ∀ k u, ‖P.d (J k u) - J k (P.d u)‖ ≤ C * ‖u‖
  comm : ∀ b ∈ P.aux_sym_299, ∃ C, ∀ k u, ‖P.d (b (J k u) - J k (b u))‖ ≤ C * ‖u‖
  smooth : ∀ k, ∃ C, ∀ u, ‖P.d (J k u)‖ ≤ C * ‖u‖
  homotopy : ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∃ A R : S →L[ℂ] S, ‖A‖ ≤ ε ∧ ‖R‖ ≤ ε ∧
    ∀ u, J k u - u = P.d (A u) + A (P.d u) + R u
  compact : ∀ k, ∀ δ > (0 : ℝ), ∃ (m : ℕ) (F : S →L[ℂ] (Fin m → ℂ)), ∀ u, ‖J k u‖ ≤ δ * ‖u‖ + ‖F u‖

def auxDef_9438 : Prop := P.AuxNs6412 ∧ ∃ J, P.ComplexEventuallyFilterStruct J

def AuxNs2332 (X : Module.End ℂ S) (u : Completion S) : Prop := ∀ s : S, ⟪((X s : S) : Completion S), u⟫_ℂ = 0

def AuxNs5091 : Submodule ℂ (Completion S) where
  carrier := {u | AuxNs2332 P.d u ∧ AuxNs2332 P.d' u}
  add_mem' := fun hu aux_sym_6589 => ⟨fun s => by rw [inner_add_right, hu.1 s, aux_sym_6589.1 s, add_zero],
    fun s => by rw [inner_add_right, hu.2 s, aux_sym_6589.2 s, add_zero]⟩
  zero_mem' := ⟨fun _ => inner_zero_right _, fun _ => inner_zero_right _⟩
  smul_mem' := fun c _ hu => ⟨fun s => by rw [inner_smul_right, hu.1 s, mul_zero],
    fun s => by rw [inner_smul_right, hu.2 s, mul_zero]⟩

def AuxNs6770 (X : Module.End ℂ S) (u a : Completion S) : Prop := ∃ s : ℕ → S,
  Tendsto (fun j => (s j : Completion S)) atTop (𝓝 u) ∧ Tendsto (fun j => ((X (s j) : S) : Completion S)) atTop (𝓝 a)

def tendstoNhdsFilterDef (u : Completion S) : Prop := ∃ s : ℕ → S, Tendsto (fun j => (s j : Completion S)) atTop (𝓝 u) ∧
  ∀ X ∈ [P.aux_sym_310, P.aux_sym_2528, P.complexDef_409, P.complexDef_181], Tendsto (fun j => X (s j)) atTop (𝓝 0)

def AuxNs564 {r : ℕ} (b : Fin r → Completion S) : Prop := Orthonormal ℂ b ∧ Submodule.span ℂ (Set.range b) = P.AuxNs5091

def AuxNs3220 (X : Module.End ℂ S) (y : S →L[ℂ] S) : Prop := ∃ w : S →L[ℂ] S, aux_sym_261 y = X * aux_sym_261 w + aux_sym_261 w * X

structure ComplexStruct (P₀ : AuxNs1780 S₀) (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) : Prop where
  n_eq : P.n = P₀.n
  left : ∀ u, e' (e u) = u
  right : ∀ u, e (e' u) = u
  d : ∀ u, e (P.d u) = P₀.d (e u)
  h : ∀ u, e (P.h u) = P₀.h (e u)
  Q : ∀ u v, P₀.Q (e u) (e v) = P.Q u v

end AuxNs1780

open AuxNs1780

def co {r : ℕ} (b : Fin r → Completion S) (u : Completion S) : Fin r → ℂ := fun i => ⟪b i, u⟫_ℂ
def matrixLinearMapComplexDef_8 {r₀ r : ℕ} (b₀ : Fin r₀ → Completion S₀) (b : Fin r → Completion S) :
    (S →L[ℂ] S₀) →ₗ[ℂ] Matrix (Fin r₀) (Fin r) ℂ where
  toFun X := Matrix.of fun i j => ⟪b₀ i, X.completion (b j)⟫_ℂ
  map_add' X Y := by
    ext i j
    have : (X + Y).completion (b j) = X.completion (b j) + Y.completion (b j) := by
      induction b j using Completion.induction_on with
      | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
      | ih a => simp [Completion.coe_add]
    simp [this, inner_add_right]
  map_smul' c X := by
    ext i j
    have : (c • X).completion (b j) = c • X.completion (b j) := by
      induction b j using Completion.induction_on with
      | hp => exact isClosed_eq (c • X).completion.continuous (c • X.completion).continuous
      | ih a => simp [Completion.coe_smul]
    simp [this, inner_smul_right]
abbrev auxDef_10385 {r : ℕ} (b : Fin r → Completion S) := matrixLinearMapComplexDef_8 b b

def aux_decl_454 (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) (y : S →L[ℂ] S) : S₀ →L[ℂ] S₀ := e ∘L y ∘L e'

def rep {r₀ r : ℕ} (b₀ : Fin r₀ → Completion S₀) (b : Fin r → Completion S) (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S)
    (j : Fin r₀) : Completion S₀ := e.completion (∑ i, matrixLinearMapComplexDef_8 b b₀ e' i j • b i)

def complexInnerProdNormDef_3 (p : ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (_P : AuxNs1780 S), Prop) : Prop :=
  ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (P : AuxNs1780 S), p S P

def normDef_6 : Prop := complexInnerProdNormDef_3 fun _ _ _ P => P.AuxNs6412 → ComplexStruct4 P.aux_sym_2528 P.complexDef_181 P.aux_sym_310 P.complexDef_409 ∧ P.d = P.aux_sym_310 + P.aux_sym_2528 ∧
  P.d' = P.complexDef_409 + P.complexDef_181 ∧ AuxStruct17 (aux_sym_261 P.σ) (aux_sym_261 P.σ) ∧ P.σ * P.σ = 1 ∧ P.σ ∈ P.aux_sym_299 ∧ P.h ∈ P.aux_sym_299 ∧
  aux_sym_7418 (aux_sym_261 P.N) P.aux_sym_310 1 ∧ aux_sym_7418 (aux_sym_261 P.N) P.aux_sym_2528 (-1) ∧ aux_sym_7418 (aux_sym_261 P.h) P.aux_sym_310 1 ∧ aux_sym_7418 (aux_sym_261 P.h) P.aux_sym_2528 1 ∧
  Commute (aux_sym_261 P.L) P.aux_sym_310 ∧ Commute (aux_sym_261 P.L) P.aux_sym_2528 ∧
  aux_sym_261 P.Λ * P.aux_sym_2528 - P.aux_sym_2528 * aux_sym_261 P.Λ = -I • P.complexDef_409 ∧ aux_sym_261 P.Λ * P.aux_sym_310 - P.aux_sym_310 * aux_sym_261 P.Λ = I • P.complexDef_181 ∧
  (∀ y ∈ P.aux_sym_299, ∃ y' ∈ P.aux_sym_299, AuxStruct17 (aux_sym_261 y) (aux_sym_261 y')) ∧
  ∀ u, ‖(P.d + P.d') u‖ ^ 2 = ‖P.d u‖ ^ 2 + ‖P.d' u‖ ^ 2 ∧ ‖(P.aux_sym_2528 + P.complexDef_181) u‖ ^ 2 = ‖P.aux_sym_2528 u‖ ^ 2 + ‖P.complexDef_181 u‖ ^ 2 ∧
    ‖(P.aux_sym_310 + P.complexDef_409) u‖ ^ 2 = ‖P.aux_sym_310 u‖ ^ 2 + ‖P.complexDef_409 u‖ ^ 2 ∧
    ‖(P.d + P.d') u‖ ^ 2 = 2 * ‖(P.aux_sym_2528 + P.complexDef_181) u‖ ^ 2 ∧ ‖(P.aux_sym_310 + P.complexDef_409) u‖ = ‖(P.aux_sym_2528 + P.complexDef_181) u‖

def complexInnerProdTendstoDef : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (X : Module.End ℂ S)
  (J J' : ℕ → S →L[ℂ] S), AuxStruct17 X X → (∀ k, AuxStruct17 (aux_sym_261 (J k)) (aux_sym_261 (J' k))) → (∃ C, ∀ k, ‖J k‖ ≤ C) →
  (∀ s s', Tendsto (fun k => ⟪s', J k s⟫_ℂ) atTop (𝓝 ⟪s', s⟫_ℂ)) → (∀ k, ∃ C, ∀ u, ‖X (J k u)‖ ≤ C * ‖u‖) →
  (∃ C, ∀ k u, ‖X (J k u) - J k (X u)‖ ≤ C * ‖u‖) → ∀ u, AuxNs2332 X u → AuxNs6770 X u 0

def auxDef_59 : Prop := complexInnerProdNormDef_3 fun _ _ _ P => P.auxDef_9438 →
  (∀ u, (u ∈ P.AuxNs5091 ↔ P.tendstoNhdsFilterDef u) ∧ (u ∈ P.AuxNs5091 ↔ AuxNs2332 (P.aux_sym_2528 + P.complexDef_181) u) ∧ (u ∈ P.AuxNs5091 ↔ AuxNs2332 (P.aux_sym_310 + P.complexDef_409) u) ∧
    (u ∈ P.AuxNs5091 ↔ AuxNs2332 (P.d + P.d') u)) ∧ ∀ y ∈ P.aux_sym_299, ∀ u ∈ P.AuxNs5091, y.completion u ∈ P.AuxNs5091

def finrankComplexNormDef : Prop := complexInnerProdNormDef_3 fun S _ _ P => P.auxDef_9438 → FiniteDimensional ℂ P.AuxNs5091 ∧
  (∃ b : Fin (Module.finrank ℂ P.AuxNs5091) → Completion S, P.AuxNs564 b) ∧
  ∃ C, ∀ s : S, ∃ k ∈ P.AuxNs5091, ‖(s : Completion S) - k‖ ≤ C * ‖(P.d + P.d') s‖

def auxDef_1936 : Prop := complexInnerProdNormDef_3 fun _ _ _ P => P.auxDef_9438 → ∀ a ∈ P.AuxNs5091ᗮ,
  ∀ X ∈ [(P.d, P.d'), (P.aux_sym_310, P.complexDef_409), (P.aux_sym_2528, P.complexDef_181)], AuxNs2332 X.2 a → ∃ u ∈ P.AuxNs5091ᗮ, AuxNs6770 X.1 u a

def finrankComplexNormDef_3 : Prop := complexInnerProdNormDef_3 fun S _ _ P => P.auxDef_9438 → ∀ (r : ℕ) (b : Fin r → Completion S), P.AuxNs564 b →
  r = Module.finrank ℂ P.AuxNs5091 ∧ auxDef_10385 b 1 = 1 ∧
  (∀ y ∈ P.aux_sym_299, (∀ x, auxDef_10385 b (y * x) = auxDef_10385 b y * auxDef_10385 b x ∧ auxDef_10385 b (x * y) = auxDef_10385 b x * auxDef_10385 b y) ∧
    ∀ u, co b (y.completion u) = auxDef_10385 b y *ᵥ co b u) ∧
  (∀ x x', AuxStruct17 (aux_sym_261 x) (aux_sym_261 x') → auxDef_10385 b x' = (auxDef_10385 b x)ᴴ) ∧ finsetAevalDef_2 P.n (auxDef_10385 b P.T) ∧ auxDef_10385 b P.σ = aux_sym_178 P.n (auxDef_10385 b P.T) ∧
  AuxStruct301 (auxDef_10385 b P.L) (auxDef_10385 b P.Λ) (auxDef_10385 b P.h) ∧
  (∀ u, aux_sym_1914 (co b u) ≤ ‖u‖ ^ 2 ∧ (u ∈ P.AuxNs5091 → aux_sym_1914 (co b u) = ‖u‖ ^ 2) ∧ (co b u = 0 ↔ u ∈ P.AuxNs5091ᗮ)) ∧
  (∀ x β, aux_sym_1914 (auxDef_10385 b x *ᵥ β) ≤ ‖x‖ ^ 2 * aux_sym_1914 β) ∧
  (∀ X ∈ [P.d, P.aux_sym_310, P.aux_sym_2528], (∀ s : S, co b (X s : S) = 0) ∧ (∀ y, AuxNs3220 X y → auxDef_10385 b y = 0) ∧
    ∀ (x : S →L[ℂ] S) (s : S), Commute (aux_sym_261 x) X → X s = 0 → co b (x s : S) = auxDef_10385 b x *ᵥ co b s) ∧
  ∀ s : S, P.d s = 0 → P.T s = (P.n : ℂ) • s → (s : Completion S) ∈ P.AuxNs5091

def complexInnerProdNormDef_8 (p : ∀ (S S₀ : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀]
    [InnerProductSpace ℂ S₀] (_P : AuxNs1780 S) (h_step_10778 : AuxNs1780 S₀) (_e : S →L[ℂ] S₀) (h_step_55399 : S₀ →L[ℂ] S) (r r₀ : ℕ)
    (_b : Fin r → Completion S) (h_step_48189 : Fin r₀ → Completion S₀), Prop) : Prop :=
  complexInnerProdNormDef_3 fun S _ _ P => complexInnerProdNormDef_3 fun S₀ _ _ P₀ => ∀ e e' r r₀ b b₀, P.auxDef_9438 → P₀.auxDef_9438 → P.ComplexStruct P₀ e e' →
    P.AuxNs564 b → P₀.AuxNs564 b₀ → p S S₀ P P₀ e e' r r₀ b b₀

def auxDef_181 : Prop := complexInnerProdNormDef_8 fun S _ _ _ _ _ P P₀ e e' r r₀ b b₀ => r = r₀ ∧ matrixLinearMapComplexDef_8 b₀ b e * matrixLinearMapComplexDef_8 b b₀ e' = 1 ∧
  matrixLinearMapComplexDef_8 b b₀ e' * matrixLinearMapComplexDef_8 b₀ b e = 1 ∧ (matrixLinearMapComplexDef_8 b b₀ e')ᴴ * auxDef_10385 b P.σ * matrixLinearMapComplexDef_8 b b₀ e' = auxDef_10385 b₀ P₀.σ ∧
  (∀ s : S, P.d s = 0 → co b₀ (e s : _) = matrixLinearMapComplexDef_8 b₀ b e *ᵥ co b s) ∧
  (∀ y i j, (auxDef_10385 b₀ P₀.σ * (matrixLinearMapComplexDef_8 b₀ b e * auxDef_10385 b y * matrixLinearMapComplexDef_8 b b₀ e')) i j =
    ⟪rep b₀ b e e' i, (P₀.σ * aux_decl_454 e e' y).completion (rep b₀ b e e' j)⟫_ℂ) ∧
  (∀ j, (∃ u, AuxNs6770 P₀.d u (rep b₀ b e e' j - b₀ j)) ∧
    ∀ y ∈ P.aux_sym_299, AuxNs6770 P₀.d ((aux_decl_454 e e' y).completion (rep b₀ b e e' j)) 0) ∧
  (AuxNs3220 P₀.d (aux_decl_454 e e' P.L - P₀.L) → matrixLinearMapComplexDef_8 b₀ b e * auxDef_10385 b P.L * matrixLinearMapComplexDef_8 b b₀ e' = auxDef_10385 b₀ P₀.L ∧
    matrixLinearMapComplexDef_8 b₀ b e * auxDef_10385 b P.Λ * matrixLinearMapComplexDef_8 b b₀ e' = auxDef_10385 b₀ P₀.Λ)

def AuxNs303 : Prop := complexInnerProdNormDef_8 fun S _ _ _ _ _ P P₀ e e' _ _ b b₀ => aux_decl_454 e e' P.N = P₀.N →
  matrixLinearMapComplexDef_8 b₀ b e * auxDef_10385 b P.N * matrixLinearMapComplexDef_8 b b₀ e' = auxDef_10385 b₀ P₀.N ∧
  (∀ x, Commute (aux_sym_261 x) P.aux_sym_2528 → matrixLinearMapComplexDef_8 b₀ b e * auxDef_10385 b x * matrixLinearMapComplexDef_8 b b₀ e' = auxDef_10385 b₀ (aux_decl_454 e e' x)) ∧
  (∀ s : S, P.aux_sym_2528 s = 0 → co b₀ (e s : _) = matrixLinearMapComplexDef_8 b₀ b e *ᵥ co b s) ∧
  (AuxNs3220 P₀.d (aux_decl_454 e e' P.L - P₀.L) → matrixLinearMapComplexDef_8 b b₀ e' = (matrixLinearMapComplexDef_8 b₀ b e)ᴴ)

structure ComplexInnerProdDerivStruct {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] (O : Set B) {S : B → Type}
    [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)] (P : ∀ t, AuxNs1780 (S t))
    (x x' : ∀ t, B → S t →L[ℂ] S t) (P₀ : AuxNs1780 S₀) (e : ∀ t, S t →L[ℂ] S₀) (e' : ∀ t, S₀ →L[ℂ] S t) : Prop where
  isOpen : IsOpen O
  fld_1002 : P₀.auxDef_9438
  pack : ∀ t ∈ O, (P t).auxDef_9438
  iso : ∀ t ∈ O, (P t).ComplexStruct P₀ (e t) (e' t)
  cls : ∀ t ∈ O, AuxNs3220 P₀.d (aux_decl_454 (e t) (e' t) (P t).L - P₀.L)
  cont : ContinuousOn (fun t => aux_decl_454 (e t) (e' t) (P t).σ) O
  wt : ∀ t ∈ O, ∀ v, aux_sym_7418 (P t).N (x t v) (-2)
  adj : ∀ t ∈ O, ∀ v u w, (P t).Q (x t v u) w = (P t).Q u (x' t v w)
  deriv : ∀ s ∈ O, auxDef_12699 (fun t => aux_decl_454 (e t) (e' t) (P t).N - aux_decl_454 (e s) (e' s) (P s).N -
    (2 : ℂ) • aux_decl_454 (e s) (e' s) (x s (t - s) + x' s (t - s))) s

def complexInnerProdNormDef (p : ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B] (h_step_38973 : Set B) (S : B → Type)
    [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)] (_P : ∀ t, AuxNs1780 (S t))
    (_x : ∀ t, B → S t →L[ℂ] S t) (S₀ : Type) [NormedAddCommGroup S₀] [InnerProductSpace ℂ S₀] (h_step_10778 : AuxNs1780 S₀)
    (_e : ∀ t, S t →L[ℂ] S₀) (h_step_55399 : ∀ t, S₀ →L[ℂ] S t) (r : ℕ) (_b : ∀ t, Fin r → Completion (S t))
    (h_step_48189 : Fin r → Completion S₀), Prop) : Prop :=
  complexNormDef_35 fun B _ _ _ => complexInnerProdNormDef_3 fun S₀ _ _ P₀ => ∀ (O : Set B) (S : B → Type) [∀ t, NormedAddCommGroup (S t)]
    [∀ t, InnerProductSpace ℂ (S t)] (P : ∀ t, AuxNs1780 (S t)) (x x' : ∀ t, B → S t →L[ℂ] S t) e e' r b b₀,
    ComplexInnerProdDerivStruct O P x x' P₀ e e' → (∀ t ∈ O, (P t).AuxNs564 (b t)) → P₀.AuxNs564 b₀ → p B O S P x S₀ P₀ e e' r b b₀

def continuousDef_3 : Prop := complexInnerProdNormDef fun _ _ _ _ O _ _ _ _ _ _ _ _ _ e e' _ b b₀ =>
  ∀ j, ContinuousOn (fun t => rep b₀ (b t) (e t) (e' t) j) O

def auxDef_11474 : Prop := complexInnerProdNormDef fun B _ _ _ O _ _ _ P x _ _ _ P₀ e e' r b b₀ =>
  ∀ θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ, (∀ t ∈ O, ∀ v, θ t v = auxDef_10385 (b t) (x t v)) →
    (∀ s ∈ O, ∃ C, ∀ v, ‖x s v‖ ≤ C * ‖v‖) →
    AuxNs5872 matrixComplexNhdsDef_5 P₀.n O (fun t => auxDef_10385 (b t) (P t).T) θ (fun t => matrixLinearMapComplexDef_8 b₀ (b t) (e t)) fun t => matrixLinearMapComplexDef_8 (b t) b₀ (e' t)

end aux_sym_7646.aux_sym_8701
