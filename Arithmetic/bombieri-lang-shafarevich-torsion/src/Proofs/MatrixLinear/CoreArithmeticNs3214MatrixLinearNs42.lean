import Mathlib

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace SmoothHypersurfaces.CoreArithmeticNs3214

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

def MatrixLinearNs42 (X Y : Module.End ℂ S) : Prop := ∀ u v, ⟪X u, v⟫_ℂ = ⟪u, Y v⟫_ℂ

theorem MatrixLinearNs42.symm {X Y : Module.End ℂ S} (h : MatrixLinearNs42 X Y) : MatrixLinearNs42 Y X := fun u v => by
  rw [← inner_conj_symm, ← h v u, inner_conj_symm]

section h_step_hyp_10108
variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure MatrixLinearStruct258 (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S) : Prop where
  adj : ∀ i, MatrixLinearNs42 (c i) (c' i)
  comm : ∀ i j, Commute (c i) (c j)
  comm' : ∀ i j, Commute (c' i) (c' j)
  prop_fld_104 : ∀ i j, c i * c' j - c' j * c i = if i = j then 1 else 0
  symm : ∀ k, MatrixLinearNs42 (π k) (π k)
  idem : ∀ j k, j ≤ k → π j * π k = π j ∧ π k * π j = π j
  zero : π 0 = 0
  shift : ∀ i k, c i * π (k + 1) = π k * c i
  shift' : ∀ i k, c' i * π k = π (k + 1) * c' i

structure SubmoduleTendstoStruct (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S) : Prop where
  fin : ∀ k, FiniteDimensional ℂ (LinearMap.range (π k))
  lim : ∀ u, Tendsto (fun k => π k u) atTop (𝓝 u)
  abelian_heights_eq_lem_3072 : ∀ (k : ℕ) u, k * ‖u - π k u‖ ^ 2 ≤ ∑ i, ‖c i u‖ ^ 2
  cyc : ∀ W : Submodule ℂ S, (∀ w, (∀ i, c i w = 0) → w ∈ W) → (∀ i, ∀ u ∈ W, c' i u ∈ W) → ∀ k u, π k u ∈ W

def IsTendstoNormExistsPred (c : ι → Module.End ℂ S) : Prop := ∀ u : ℕ → S, (∃ B, ∀ k, ‖u k‖ ≤ B) →
  (∀ i (j : ℕ), ∃ B, ∀ k, ‖(c i ^ j) (u k)‖ ≤ B) → ∃ (v : S) (σ : ℕ → ℕ), StrictMono σ ∧ Tendsto (u ∘ σ) atTop (𝓝 v)

structure MatrixLinearStruct322 (e e' : ι → Module.End ℂ S) : Prop where
  adj : ∀ i, MatrixLinearNs42 (e i) (e' i)
  anti : ∀ i j, e i * e j + e j * e i = 0
  prop_fld_626 : ∀ i j, e' i * e' j + e' j * e' i = 0
  matrix_linear_le_lem_378 : ∀ i j, e i * e' j + e' j * e i = if i = j then 1 else 0

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

structure HasSumNormStruct (co : S →ₗ[ℂ] (ι → ℕ) → V) : Prop where
  inner : ∀ u v, HasSum (fun α => ⟪co u α, co v α⟫_ℂ) ⟪u, v⟫_ℂ
  range : ∀ f, (∃ u, co u = f) ↔ ∀ j : ℕ, Summable fun α : ι → ℕ => (1 + ∑ i, (α i : ℝ)) ^ j * ‖f α‖ ^ 2

structure SqrtSumStruct (co : S →ₗ[ℂ] (ι → ℕ) → V) (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S) : Prop where
  down : ∀ i u α, co (c i u) α = ((Real.sqrt ((α i : ℝ) + 1) : ℝ) : ℂ) • co u (α + Pi.single i 1)
  up : ∀ i u α, co (c' i u) α = ((Real.sqrt (α i : ℝ) : ℝ) : ℂ) • co u (α - Pi.single i 1)
  cut : ∀ k u α, co (π k u) α = if ∑ i, α i < k then co u α else 0

end h_step_hyp_10108

def MatrixLinearStruct254 : Prop := ∀ (ι V : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V],
  ∃ (S : Type) (_ : NormedAddCommGroup S) (_ : InnerProductSpace ℂ S) (co : S →ₗ[ℂ] (ι → ℕ) → V), HasSumNormStruct co

def InjStruct68 : Prop := ∀ (ι V S : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup S] [InnerProductSpace ℂ S] (co : S →ₗ[ℂ] (ι → ℕ) → V), HasSumNormStruct co →
  Function.Injective co ∧ (∃ c c' π, SqrtSumStruct co c c' π) ∧
    ∀ T : Module.End ℂ V, ∃ X : Module.End ℂ S, ∀ u α, co (X u) α = T (co u α)

def MatrixLinearStruct124 : Prop := ∀ (ι V S : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] (co : S →ₗ[ℂ] (ι → ℕ) → V) (c c' : ι → Module.End ℂ S)
  (π : ℕ → Module.End ℂ S), HasSumNormStruct co → SqrtSumStruct co c c' π → MatrixLinearStruct258 c c' π

def MatrixLinearStruct292 : Prop := ∀ (ι V S : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup S] [InnerProductSpace ℂ S] (co : S →ₗ[ℂ] (ι → ℕ) → V)
  (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S), HasSumNormStruct co → SqrtSumStruct co c c' π → SubmoduleTendstoStruct c c' π

def MatrixLinearStruct206 : Prop := ∀ (ι V S : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup S] [InnerProductSpace ℂ S] (co : S →ₗ[ℂ] (ι → ℕ) → V)
  (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S), HasSumNormStruct co → SqrtSumStruct co c c' π → IsTendstoNormExistsPred c

def PlaquetteModels : Prop := ∀ (κ V S : Type) [Fintype κ] [DecidableEq κ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] (co : S →ₗ[ℂ] (κ ⊕ κ → ℕ) → V) (c c' : κ ⊕ κ → Module.End ℂ S)
  (π : ℕ → Module.End ℂ S) (v : V), HasSumNormStruct co → SqrtSumStruct co c c' π → ∃ l : S →ₗ[ℂ] ℂ,
    (∀ u, HasSum (fun α : κ → ℕ => ⟪v, co u (Sum.elim α α)⟫_ℂ) (l u)) ∧ ∀ i u, l (c (.inr i) u) = l (c' (.inl i) u)

def IsNormExistsPred74 : Prop := ∀ n : ℕ, ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
  (_ : FiniteDimensional ℂ V) (e e' : Fin n ⊕ Fin n → Module.End ℂ V) (v : V), MatrixLinearStruct322 e e' ∧ ‖v‖ = 1 ∧
    ∀ i, e' (.inl i) v = 0 ∧ e (.inr i) v = 0

def SurjNormStruct2 : Prop := ∀ (ι S : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S) (Q : Module.End ℂ S) (B : Set (Module.End ℂ S)),
  MatrixLinearStruct258 c c' π → SubmoduleTendstoStruct c c' π → IsTendstoNormExistsPred c → MatrixLinearNs42 Q Q → Q ∈ B → (∀ i, c i ∈ B) →
  (∀ X ∈ B, ∀ i, c i * X - X * c i ∈ B ∧ c' i * X - X * c' i ∈ B) → (∀ X ∈ B, ∃ C, ∀ u, ‖X u‖ ≤ C * (‖u‖ + ‖Q u‖)) →
    ∃ (m : ℕ) (C : ℝ), (∀ u, ‖u‖ ≤ C * (‖Q u‖ + ‖π m u‖)) ∧ Function.Surjective (Q * Q + π m : Module.End ℂ S)

variable (S) in
structure WittSubspaceLawsNs2 where
  (D D' H G : Module.End ℂ S)
  γ : ℝ
  prop_fld_1318 : 0 ≤ γ
  adj : MatrixLinearNs42 D D'
  sq : D * D = 0
  sq' : D' * D' = 0
  val_fld_5090 : MatrixLinearNs42 H H
  val_fld_4758 : MatrixLinearNs42 G G
  split : H + (D * D' + D' * D) * G = 1
  prop_fld_668 : D * H = 0
  prop_fld_1782 : D' * H = 0
  HD : H * D = 0
  prop_fld_1340 : H * D' = 0
  MatrixLinearNs1216 : H * G = 0
  comm : ∀ X, Commute X (D * D' + D' * D) → Commute X H ∧ Commute X G
  fin : FiniteDimensional ℂ (LinearMap.range H)
  abelian_heights_eq_lem_3072 : ∀ u, ‖u - H u‖ ≤ γ * (‖D u‖ + ‖D' u‖)

def SurjNormStruct : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (D D' π : Module.End ℂ S) (C : ℝ),
  MatrixLinearNs42 D D' → D * D = 0 → MatrixLinearNs42 π π → π * π = π → FiniteDimensional ℂ (LinearMap.range π) →
  (∀ u, ‖u‖ ≤ C * (‖(D + D') u‖ + ‖π u‖)) → Function.Surjective ((D + D') * (D + D') + π : Module.End ℂ S) →
    ∃ h : WittSubspaceLawsNs2 S, h.D = D ∧ h.D' = D'

def normDef_18 (D D' : Module.End ℂ S) (u : S) : ℝ := ‖u‖ + ‖D u‖ + ‖D' u‖

structure MatrixLinearStruct78 (D D' P P' : Module.End ℂ S) : Prop where
  adj : MatrixLinearNs42 D D'
  sq : D * D = 0
  val_fld_26 : MatrixLinearNs42 P P'
  prop_fld_1534 : P * P = 0
  sq' : D' * D' = 0
  prop_fld_180 : P' * P' = 0
  MvpolyPolyStruct142 : D * P + P * D = 0
  prop_fld_1774 : D * P' + P' * D = 0
  prop_fld_1752 : D' * P + P * D' = 0
  prop_fld_664 : D' * P' + P' * D' = 0
  derivDef_38 : P * P' + P' * P = D * D' + D' * D

structure IsConvexMeasureLtPred28 (D D' P P' x x' A A' : Module.End ℂ S) : Prop where
  adj : MatrixLinearNs42 x x'
  normal : Commute x x'
  val_fld_2276 : MatrixLinearNs42 A A'
  derivCoeffNatDegDef : Commute D x
  val_fld_4896 : Commute D' x'
  MvpolyPolyStruct20 : Commute P' x
  val_fld_3112 : Commute P x'
  sum_eq_lem_1748 : A = P * x - x * P
  prop_fld_1172 : A' = x' * P' - P' * x'
  prop_fld_1920 : A * A = 0
  prop_fld_1146 : A' * A' = 0

structure MatrixLinearNs300 (h h₁ : WittSubspaceLawsNs2 S) (P P' x x' A A' : Module.End ℂ S) (δ : ℝ) : Prop where
  kahler : MatrixLinearStruct78 h.D h.D' P P'
  shift : IsConvexMeasureLtPred28 h.D h.D' P P' x x' A A'
  artin_galois_eq_lem_4724 : h₁.D = h.D + A
  prop_fld_198 : h₁.D' = h.D' + A'
  nonneg : 0 ≤ δ
  small : δ ≤ 1 / 4
  bound : ∀ u, (h.γ + 1) * ‖A u‖ ≤ δ * normDef_18 h.D h.D' u
  bound' : ∀ u, (h.γ + 1) * ‖A' u‖ ≤ δ * normDef_18 h.D h.D' u

def WittSubspaceLawsNs2.matrix_lt_lem (h : WittSubspaceLawsNs2 S) : WittSubspaceLawsNs2 S where
  D := h.D'
  D' := h.D
  H := h.H
  G := h.G
  γ := h.γ
  prop_fld_1318 := h.prop_fld_1318
  adj := h.adj.symm
  sq := h.sq'
  sq' := h.sq
  val_fld_5090 := h.val_fld_5090
  val_fld_4758 := h.val_fld_4758
  split := by rw [add_comm (h.D' * h.D)]; exact h.split
  prop_fld_668 := h.prop_fld_1782
  prop_fld_1782 := h.prop_fld_668
  HD := h.prop_fld_1340
  prop_fld_1340 := h.HD
  MatrixLinearNs1216 := h.MatrixLinearNs1216
  comm := fun X hX => h.comm X (by rwa [add_comm] at hX)
  fin := h.fin
  abelian_heights_eq_lem_3072 := fun u => by rw [add_comm]; exact h.abelian_heights_eq_lem_3072 u

theorem MatrixLinearNs300.matrix_lt_lem {h h₁ : WittSubspaceLawsNs2 S} {P P' x x' A A' : Module.End ℂ S} {δ : ℝ} (N : MatrixLinearNs300 h h₁ P P' x x' A A' δ) :
    MatrixLinearNs300 h.matrix_lt_lem h₁.matrix_lt_lem P' P (-x') (-x) A' A δ where
  kahler := ⟨N.kahler.adj.symm, N.kahler.sq', N.kahler.val_fld_26.symm, N.kahler.prop_fld_180, N.kahler.sq, N.kahler.prop_fld_1534,
    N.kahler.prop_fld_664, N.kahler.prop_fld_1752, N.kahler.prop_fld_1774, N.kahler.MvpolyPolyStruct142, by
      rw [add_comm, N.kahler.derivDef_38, add_comm]; rfl⟩
  shift := ⟨fun u v => by simp [N.shift.adj.symm u v], N.shift.normal.symm.neg_left.neg_right, N.shift.val_fld_2276.symm,
    N.shift.val_fld_4896.neg_right, N.shift.derivCoeffNatDegDef.neg_right, N.shift.val_fld_3112.neg_right, N.shift.MvpolyPolyStruct20.neg_right,
    by rw [N.shift.prop_fld_1172]; noncomm_ring, by rw [N.shift.sum_eq_lem_1748]; noncomm_ring, N.shift.prop_fld_1146, N.shift.prop_fld_1920⟩
  artin_galois_eq_lem_4724 := N.prop_fld_198
  prop_fld_198 := N.artin_galois_eq_lem_4724
  nonneg := N.nonneg
  small := N.small
  bound := fun u => by have := N.bound' u; simp only [normDef_18, WittSubspaceLawsNs2.matrix_lt_lem] at this ⊢; linarith
  bound' := fun u => by have := N.bound u; simp only [normDef_18, WittSubspaceLawsNs2.matrix_lt_lem] at this ⊢; linarith

def WittSubspaceLawsNs2.term (h : WittSubspaceLawsNs2 S) (A : Module.End ℂ S) (k : ℕ) : Module.End ℂ S := (-(h.D' * h.G * A)) ^ k

def ConvexMeasureNs1172 (h h₁ : WittSubspaceLawsNs2 S) (A : Module.End ℂ S) (β w : S) : Prop :=
  Tendsto (fun N => h₁.H (∑ k ∈ Finset.range N, h.term A k β)) atTop (𝓝 w)

def WittSubspaceNs56 : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (h h₁ : WittSubspaceLawsNs2 S)
  (P P' x x' A A' : Module.End ℂ S) (δ : ℝ), MatrixLinearNs300 h h₁ P P' x x' A A' δ → ∀ β, h.H β = β →
  (∀ k, h.D (h.term A (k + 1) β) = -A (h.term A k β) ∧ h.D' (h.term A k β) = 0 ∧ h.H (h.term A (k + 1) β) = 0 ∧
    normDef_18 h.D h.D' (h.term A k β) ≤ δ ^ k * ‖β‖) ∧ ‖h.term A 1 β‖ ^ 2 = ‖x β‖ ^ 2 - ‖h.H (x β)‖ ^ 2

def MatrixLinearStruct110 : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (h h₁ : WittSubspaceLawsNs2 S)
  (P P' x x' A A' : Module.End ℂ S) (δ : ℝ), MatrixLinearNs300 h h₁ P P' x x' A A' δ →
  (∃ U : Module.End ℂ S, ∀ β, h.H β = β → ConvexMeasureNs1172 h h₁ A β (U β) ∧ h₁.H (U β) = U β) ∧
    ∀ u, h₁.H u = u → h.H u = 0 → u = 0

def NormStruct4 : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (h h₁ : WittSubspaceLawsNs2 S)
  (P P' x x' A A' : Module.End ℂ S) (δ : ℝ), MatrixLinearNs300 h h₁ P P' x x' A A' δ → ∀ β w, h.H β = β → ConvexMeasureNs1172 h h₁ A β w →
    ‖w‖ ^ 2 ≤ ‖β‖ ^ 2 + ‖h.H (x' β)‖ ^ 2 - ‖h.H (x β)‖ ^ 2 + 20 * δ ^ 3 * ‖β‖ ^ 2

def mvpoly_poly_ideal_eq_zero_lem_10 (K A y : Module.End ℂ S) : Module.End ℂ S :=
  y - (y * K * A + A * K * y) + (y * K * A * K * A + A * K * y * K * A + A * K * A * K * y)

def NormStruct22 : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (h h₁ : WittSubspaceLawsNs2 S)
  (P P' x x' A A' : Module.End ℂ S) (δ : ℝ), MatrixLinearNs300 h h₁ P P' x x' A A' δ → ∀ β β' w w', h.H β = β → h.H β' = β' →
  ConvexMeasureNs1172 h h₁ A β w → ConvexMeasureNs1172 h.matrix_lt_lem h₁.matrix_lt_lem A' β' w' → ⟪w', w⟫_ℂ = ⟪β', β⟫_ℂ ∧
    ∀ (y : Module.End ℂ S) (c : ℝ), Commute y h₁.D → (∀ u v, ‖⟪v, y u⟫_ℂ‖ ≤ c * normDef_18 h.D h.D' v * normDef_18 h.D h.D' u) →
      ‖⟪w', y w⟫_ℂ - ⟪β', mvpoly_poly_ideal_eq_zero_lem_10 (h.D' * h.G) A y β⟫_ℂ‖ ≤ 20 * c * δ ^ 3 * ‖β'‖ * ‖β‖

end SmoothHypersurfaces.CoreArithmeticNs3214
