import Mathlib

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace aux_sym_4033.aux_sym_8701

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

def AuxStruct17 (X Y : Module.End ℂ S) : Prop := ∀ u v, ⟪X u, v⟫_ℂ = ⟪u, Y v⟫_ℂ

theorem AuxStruct17.symm {X Y : Module.End ℂ S} (h : AuxStruct17 X Y) : AuxStruct17 Y X := fun u v => by
  rw [← inner_conj_symm, ← h v u, inner_conj_symm]

section h_step_8899
variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure ComplexStruct6 (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S) : Prop where
  adj : ∀ i, AuxStruct17 (c i) (c' i)
  comm : ∀ i j, Commute (c i) (c j)
  comm' : ∀ i j, Commute (c' i) (c' j)
  fld_115 : ∀ i j, c i * c' j - c' j * c i = if i = j then 1 else 0
  symm : ∀ k, AuxStruct17 (π k) (π k)
  idem : ∀ j k, j ≤ k → π j * π k = π j ∧ π k * π j = π j
  zero : π 0 = 0
  shift : ∀ i k, c i * π (k + 1) = π k * c i
  shift' : ∀ i k, c' i * π k = π (k + 1) * c' i

structure SubmoduleLinearMapComplexStruct (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S) : Prop where
  fin : ∀ k, FiniteDimensional ℂ (LinearMap.range (π k))
  lim : ∀ u, Tendsto (fun k => π k u) atTop (𝓝 u)
  aux_sym_10411 : ∀ (k : ℕ) u, k * ‖u - π k u‖ ^ 2 ≤ ∑ i, ‖c i u‖ ^ 2
  cyc : ∀ W : Submodule ℂ S, (∀ w, (∀ i, c i w = 0) → w ∈ W) → (∀ i, ∀ u ∈ W, c' i u ∈ W) → ∀ k u, π k u ∈ W

def complexTendstoNhdsDef_8 (c : ι → Module.End ℂ S) : Prop := ∀ u : ℕ → S, (∃ B, ∀ k, ‖u k‖ ≤ B) →
  (∀ i (j : ℕ), ∃ B, ∀ k, ‖(c i ^ j) (u k)‖ ≤ B) → ∃ (v : S) (σ : ℕ → ℕ), StrictMono σ ∧ Tendsto (u ∘ σ) atTop (𝓝 v)

structure ComplexStruct7 (e e' : ι → Module.End ℂ S) : Prop where
  adj : ∀ i, AuxStruct17 (e i) (e' i)
  anti : ∀ i j, e i * e j + e j * e i = 0
  aux_sym_3280 : ∀ i j, e' i * e' j + e' j * e' i = 0
  aux_sym_1814 : ∀ i j, e i * e' j + e' j * e i = if i = j then 1 else 0

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

structure LinearMapComplexNormStruct (co : S →ₗ[ℂ] (ι → ℕ) → V) : Prop where
  inner : ∀ u v, HasSum (fun α => ⟪co u α, co v α⟫_ℂ) ⟪u, v⟫_ℂ
  range : ∀ f, (∃ u, co u = f) ↔ ∀ j : ℕ, Summable fun α : ι → ℕ => (1 + ∑ i, (α i : ℝ)) ^ j * ‖f α‖ ^ 2

structure LinearMapComplexSqrtStruct (co : S →ₗ[ℂ] (ι → ℕ) → V) (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S) : Prop where
  down : ∀ i u α, co (c i u) α = ((Real.sqrt ((α i : ℝ) + 1) : ℝ) : ℂ) • co u (α + Pi.single i 1)
  up : ∀ i u α, co (c' i u) α = ((Real.sqrt (α i : ℝ) : ℝ) : ℂ) • co u (α - Pi.single i 1)
  cut : ∀ k u α, co (π k u) α = if ∑ i, α i < k then co u α else 0

end h_step_8899

def linearMapComplexInnerProdDef_3 : Prop := ∀ (ι V : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V],
  ∃ (S : Type) (_ : NormedAddCommGroup S) (_ : InnerProductSpace ℂ S) (co : S →ₗ[ℂ] (ι → ℕ) → V), LinearMapComplexNormStruct co

def linearMapComplexInnerProdDef_5 : Prop := ∀ (ι V S : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup S] [InnerProductSpace ℂ S] (co : S →ₗ[ℂ] (ι → ℕ) → V), LinearMapComplexNormStruct co →
  Function.Injective co ∧ (∃ c c' π, LinearMapComplexSqrtStruct co c c' π) ∧
    ∀ T : Module.End ℂ V, ∃ X : Module.End ℂ S, ∀ u α, co (X u) α = T (co u α)

def linearMapComplexInnerProdDef : Prop := ∀ (ι V S : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] (co : S →ₗ[ℂ] (ι → ℕ) → V) (c c' : ι → Module.End ℂ S)
  (π : ℕ → Module.End ℂ S), LinearMapComplexNormStruct co → LinearMapComplexSqrtStruct co c c' π → ComplexStruct6 c c' π

def linearMapComplexInnerProdDef_4 : Prop := ∀ (ι V S : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup S] [InnerProductSpace ℂ S] (co : S →ₗ[ℂ] (ι → ℕ) → V)
  (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S), LinearMapComplexNormStruct co → LinearMapComplexSqrtStruct co c c' π → SubmoduleLinearMapComplexStruct c c' π

def linearMapComplexInnerProdDef_2 : Prop := ∀ (ι V S : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup S] [InnerProductSpace ℂ S] (co : S →ₗ[ℂ] (ι → ℕ) → V)
  (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S), LinearMapComplexNormStruct co → LinearMapComplexSqrtStruct co c c' π → complexTendstoNhdsDef_8 c

def AuxNs385 : Prop := ∀ (κ V S : Type) [Fintype κ] [DecidableEq κ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] (co : S →ₗ[ℂ] (κ ⊕ κ → ℕ) → V) (c c' : κ ⊕ κ → Module.End ℂ S)
  (π : ℕ → Module.End ℂ S) (v : V), LinearMapComplexNormStruct co → LinearMapComplexSqrtStruct co c c' π → ∃ l : S →ₗ[ℂ] ℂ,
    (∀ u, HasSum (fun α : κ → ℕ => ⟪v, co u (Sum.elim α α)⟫_ℂ) (l u)) ∧ ∀ i u, l (c (.inr i) u) = l (c' (.inl i) u)

def complexInnerProdNormDef_9 : Prop := ∀ n : ℕ, ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
  (_ : FiniteDimensional ℂ V) (e e' : Fin n ⊕ Fin n → Module.End ℂ V) (v : V), ComplexStruct7 e e' ∧ ‖v‖ = 1 ∧
    ∀ i, e' (.inl i) v = 0 ∧ e (.inr i) v = 0

def complexInnerProdNormDef_7 : Prop := ∀ (ι S : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S) (Q : Module.End ℂ S) (B : Set (Module.End ℂ S)),
  ComplexStruct6 c c' π → SubmoduleLinearMapComplexStruct c c' π → complexTendstoNhdsDef_8 c → AuxStruct17 Q Q → Q ∈ B → (∀ i, c i ∈ B) →
  (∀ X ∈ B, ∀ i, c i * X - X * c i ∈ B ∧ c' i * X - X * c' i ∈ B) → (∀ X ∈ B, ∃ C, ∀ u, ‖X u‖ ≤ C * (‖u‖ + ‖Q u‖)) →
    ∃ (m : ℕ) (C : ℝ), (∀ u, ‖u‖ ≤ C * (‖Q u‖ + ‖π m u‖)) ∧ Function.Surjective (Q * Q + π m : Module.End ℂ S)

variable (S) in
structure aux_sym_3661 where
  (D D' H G : Module.End ℂ S)
  γ : ℝ
  fld_1678 : 0 ≤ γ
  adj : AuxStruct17 D D'
  sq : D * D = 0
  sq' : D' * D' = 0
  fld_2243 : AuxStruct17 H H
  fld_2085 : AuxStruct17 G G
  split : H + (D * D' + D' * D) * G = 1
  aux_sym_3495 : D * H = 0
  fld_2250 : D' * H = 0
  HD : H * D = 0
  fld_1705 : H * D' = 0
  aux_sym_4730 : H * G = 0
  comm : ∀ X, Commute X (D * D' + D' * D) → Commute X H ∧ Commute X G
  fin : FiniteDimensional ℂ (LinearMap.range H)
  aux_sym_10411 : ∀ u, ‖u - H u‖ ≤ γ * (‖D u‖ + ‖D' u‖)

def auxDef_242 : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (D D' π : Module.End ℂ S) (C : ℝ),
  AuxStruct17 D D' → D * D = 0 → AuxStruct17 π π → π * π = π → FiniteDimensional ℂ (LinearMap.range π) →
  (∀ u, ‖u‖ ≤ C * (‖(D + D') u‖ + ‖π u‖)) → Function.Surjective ((D + D') * (D + D') + π : Module.End ℂ S) →
    ∃ h : aux_sym_3661 S, h.D = D ∧ h.D' = D'

def aux_sym_7789 (D D' : Module.End ℂ S) (u : S) : ℝ := ‖u‖ + ‖D u‖ + ‖D' u‖

structure ComplexStruct4 (D D' P P' : Module.End ℂ S) : Prop where
  adj : AuxStruct17 D D'
  sq : D * D = 0
  fld_9 : AuxStruct17 P P'
  aux_sym_7316 : P * P = 0
  sq' : D' * D' = 0
  fld_197 : P' * P' = 0
  aux_sym_3815 : D * P + P * D = 0
  fld_2240 : D * P' + P' * D = 0
  fld_2213 : D' * P + P * D' = 0
  fld_895 : D' * P' + P' * D' = 0
  aux_sym_2369 : P * P' + P' * P = D * D' + D' * D

structure aux_decl_715 (D D' P P' x x' A A' : Module.End ℂ S) : Prop where
  adj : AuxStruct17 x x'
  normal : Commute x x'
  fld_1011 : AuxStruct17 A A'
  aux_sym_2727 : Commute D x
  fld_2154 : Commute D' x'
  aux_sym_703 : Commute P' x
  fld_1390 : Commute P x'
  aux_sym_7428 : A = P * x - x * P
  fld_1494 : A' = x' * P' - P' * x'
  fld_2413 : A * A = 0
  fld_1462 : A' * A' = 0

structure AuxNs894 (h h₁ : aux_sym_3661 S) (P P' x x' A A' : Module.End ℂ S) (δ : ℝ) : Prop where
  kahler : ComplexStruct4 h.D h.D' P P'
  shift : aux_decl_715 h.D h.D' P P' x x' A A'
  aux_sym_5234 : h₁.D = h.D + A
  fld_232 : h₁.D' = h.D' + A'
  nonneg : 0 ≤ δ
  small : δ ≤ 1 / 4
  bound : ∀ u, (h.γ + 1) * ‖A u‖ ≤ δ * aux_sym_7789 h.D h.D' u
  bound' : ∀ u, (h.γ + 1) * ‖A' u‖ ≤ δ * aux_sym_7789 h.D h.D' u

def aux_sym_3661.aux_sym_159 (h : aux_sym_3661 S) : aux_sym_3661 S where
  D := h.D'
  D' := h.D
  H := h.H
  G := h.G
  γ := h.γ
  fld_1678 := h.fld_1678
  adj := h.adj.symm
  sq := h.sq'
  sq' := h.sq
  fld_2243 := h.fld_2243
  fld_2085 := h.fld_2085
  split := by rw [add_comm (h.D' * h.D)]; exact h.split
  aux_sym_3495 := h.fld_2250
  fld_2250 := h.aux_sym_3495
  HD := h.fld_1705
  fld_1705 := h.HD
  aux_sym_4730 := h.aux_sym_4730
  comm := fun X hX => h.comm X (by rwa [add_comm] at hX)
  fin := h.fin
  aux_sym_10411 := fun u => by rw [add_comm]; exact h.aux_sym_10411 u

theorem AuxNs894.aux_sym_159 {h h₁ : aux_sym_3661 S} {P P' x x' A A' : Module.End ℂ S} {δ : ℝ} (N : AuxNs894 h h₁ P P' x x' A A' δ) :
    AuxNs894 h.aux_sym_159 h₁.aux_sym_159 P' P (-x') (-x) A' A δ where
  kahler := ⟨N.kahler.adj.symm, N.kahler.sq', N.kahler.fld_9.symm, N.kahler.fld_197, N.kahler.sq, N.kahler.aux_sym_7316,
    N.kahler.fld_895, N.kahler.fld_2213, N.kahler.fld_2240, N.kahler.aux_sym_3815, by
      rw [add_comm, N.kahler.aux_sym_2369, add_comm]; rfl⟩
  shift := ⟨fun u v => by simp [N.shift.adj.symm u v], N.shift.normal.symm.neg_left.neg_right, N.shift.fld_1011.symm,
    N.shift.fld_2154.neg_right, N.shift.aux_sym_2727.neg_right, N.shift.fld_1390.neg_right, N.shift.aux_sym_703.neg_right,
    by rw [N.shift.fld_1494]; noncomm_ring, by rw [N.shift.aux_sym_7428]; noncomm_ring, N.shift.fld_1462, N.shift.fld_2413⟩
  aux_sym_5234 := N.fld_232
  fld_232 := N.aux_sym_5234
  nonneg := N.nonneg
  small := N.small
  bound := fun u => by have := N.bound' u; simp only [aux_sym_7789, aux_sym_3661.aux_sym_159] at this ⊢; linarith
  bound' := fun u => by have := N.bound u; simp only [aux_sym_7789, aux_sym_3661.aux_sym_159] at this ⊢; linarith

def aux_sym_3661.term (h : aux_sym_3661 S) (A : Module.End ℂ S) (k : ℕ) : Module.End ℂ S := (-(h.D' * h.G * A)) ^ k

def AuxNs3724 (h h₁ : aux_sym_3661 S) (A : Module.End ℂ S) (β w : S) : Prop :=
  Tendsto (fun N => h₁.H (∑ k ∈ Finset.range N, h.term A k β)) atTop (𝓝 w)

def AuxNs347 : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (h h₁ : aux_sym_3661 S)
  (P P' x x' A A' : Module.End ℂ S) (δ : ℝ), AuxNs894 h h₁ P P' x x' A A' δ → ∀ β, h.H β = β →
  (∀ k, h.D (h.term A (k + 1) β) = -A (h.term A k β) ∧ h.D' (h.term A k β) = 0 ∧ h.H (h.term A (k + 1) β) = 0 ∧
    aux_sym_7789 h.D h.D' (h.term A k β) ≤ δ ^ k * ‖β‖) ∧ ‖h.term A 1 β‖ ^ 2 = ‖x β‖ ^ 2 - ‖h.H (x β)‖ ^ 2

def complexInnerProdNormDef_5 : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (h h₁ : aux_sym_3661 S)
  (P P' x x' A A' : Module.End ℂ S) (δ : ℝ), AuxNs894 h h₁ P P' x x' A A' δ →
  (∃ U : Module.End ℂ S, ∀ β, h.H β = β → AuxNs3724 h h₁ A β (U β) ∧ h₁.H (U β) = U β) ∧
    ∀ u, h₁.H u = u → h.H u = 0 → u = 0

def complexInnerProdNormDef_2 : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (h h₁ : aux_sym_3661 S)
  (P P' x x' A A' : Module.End ℂ S) (δ : ℝ), AuxNs894 h h₁ P P' x x' A A' δ → ∀ β w, h.H β = β → AuxNs3724 h h₁ A β w →
    ‖w‖ ^ 2 ≤ ‖β‖ ^ 2 + ‖h.H (x' β)‖ ^ 2 - ‖h.H (x β)‖ ^ 2 + 20 * δ ^ 3 * ‖β‖ ^ 2

def aux_sym_3864 (K A y : Module.End ℂ S) : Module.End ℂ S :=
  y - (y * K * A + A * K * y) + (y * K * A * K * A + A * K * y * K * A + A * K * A * K * y)

def complexInnerProdNormDef_6 : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (h h₁ : aux_sym_3661 S)
  (P P' x x' A A' : Module.End ℂ S) (δ : ℝ), AuxNs894 h h₁ P P' x x' A A' δ → ∀ β β' w w', h.H β = β → h.H β' = β' →
  AuxNs3724 h h₁ A β w → AuxNs3724 h.aux_sym_159 h₁.aux_sym_159 A' β' w' → ⟪w', w⟫_ℂ = ⟪β', β⟫_ℂ ∧
    ∀ (y : Module.End ℂ S) (c : ℝ), Commute y h₁.D → (∀ u v, ‖⟪v, y u⟫_ℂ‖ ≤ c * aux_sym_7789 h.D h.D' v * aux_sym_7789 h.D h.D' u) →
      ‖⟪w', y w⟫_ℂ - ⟪β', aux_sym_3864 (h.D' * h.G) A y β⟫_ℂ‖ ≤ 20 * c * δ ^ 3 * ‖β'‖ * ‖β‖

end aux_sym_4033.aux_sym_8701
