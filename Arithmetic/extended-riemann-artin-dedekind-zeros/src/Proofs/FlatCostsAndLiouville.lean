module

public import Proofs.PlacedTensorCostsVariant2

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

variable {V : Type} {X : V → Type}

abbrev AuxNs119 := EuclideanSpace ℝ (Fin 2)

structure Flat extends AuxStruct18 AuxNs119 where
  aux_sym_8423 : ∀ p q, toAuxStruct18.d p q = dist p q

namespace Flat
variable (F : Flat)

instance : TopologicalSpace Flat := TopologicalSpace.induced (fun F => F.val) inferInstance

def AuxNs5223 : Prop := ∀ (x : AuxNs835 AuxNs119) (t : ℝ), 0 ≤ t → F.val { x with y := fun v => t • x.y v } = t * F.val x

noncomputable def aux_sym_9435 {V : Type} [Fintype V] (y : V → AuxNs119) : ℝ :=
  (∫ θ in (0 : ℝ)..2 * Real.pi, ⨆ v, (y v 0 * Real.cos θ + y v 1 * Real.sin θ)) / 2

end Flat

def HasMonotoneFlatCostWith (O : AuxNs5159) : Prop := ∃ F : Flat, F.AuxNs462 O

abbrev HasMonotoneFlatCost : Prop := HasMonotoneFlatCostWith AuxNs5159.aux_decl_103

def Flat.HasFrequentModularPowerApproximants (F : Flat) (x : AuxNs835 AuxNs119) (S : Finset ℕ) (s H c : ℝ) : Prop :=
  ∃ᶠ m : ℕ in atTop, ∃ (b : ℕ → ℕ) (y : ℕ → (∀ v, Fin m → x.X v) → ℚ),
    (∀ p ∈ S, Integral (y p) ∧ (∀ z, |(y p z : ℝ)| ≤ Real.exp (H * m)) ∧
      (∀ z, ∃ n : ℤ, aux_sym_9569 m x.T z - y p z = p ^ b p * n) ∧ (y p ≠ 0 → F.val (aux_sym_2072 (y p) x.y) ≤ s * m)) ∧
    ∀ z, |(aux_sym_9569 m x.T z : ℝ)| * Real.exp (c * m) ≤ ∏ p ∈ S, (p : ℝ) ^ b p

structure MinimalFlatLiouvilleBundle where
  K : Set Flat
  closed : IsClosed K
  aux_sym_5556 : ∀ G ∈ K, G.AuxNs5223
  F : Flat
  mem : F ∈ K
  minimal : ∀ G ∈ K, G.AuxNs1162 F.toAuxStruct18 → G = F
  liouville : ∀ (L : List (AuxNs835 AuxNs119)) (δ κ : ℝ), (∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) → 0 < δ → 0 < κ → ∃ C : ℝ,
    ∀ (x : AuxNs835 AuxNs119) (N v s H : ℝ) (S : Finset ℕ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N →
      x.AuxNs1751 N → (∀ p ∈ S, p.Prime) →
      (∀ G ∈ K, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
      F.HasFrequentModularPowerApproximants x S s H (C * N) → v - κ * N ≤ max s 0

end aux_sym_4249
