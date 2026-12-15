module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouville120Part2

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

variable {V : Type} {X : V → Type}

abbrev EuclideanPlaneR2 := EuclideanSpace ℝ (Fin 2)

structure Flat extends LogPlacedTensorCost EuclideanPlaneR2 where
  prop_fld_1792 : ∀ p q, toLogPlacedTensorCost.d p q = dist p q

namespace Flat
variable (F : Flat)

instance : TopologicalSpace Flat := TopologicalSpace.induced (fun F => F.val) inferInstance

def WittSubspaceNs908 : Prop := ∀ (x : CoreArithmeticNs444 EuclideanPlaneR2) (t : ℝ), 0 ≤ t → F.val { x with y := fun v => t • x.y v } = t * F.val x

noncomputable def PolynomialRingsNs1990 {V : Type} [Fintype V] (y : V → EuclideanPlaneR2) : ℝ :=
  (∫ θ in (0 : ℝ)..2 * Real.pi, ⨆ v, (y v 0 * Real.cos θ + y v 1 * Real.sin θ)) / 2

end Flat

def AdmitsFlatTensorRealization (O : TensorLiouvilleNs156) : Prop := ∃ F : Flat, F.TensorLiouvilleNs16 O

abbrev IsTensorLiouvilleEqPred70 : Prop := AdmitsFlatTensorRealization TensorLiouvilleNs156.tensorLiouvilleDef_2

def Flat.CoreArithmeticNs2866 (F : Flat) (x : CoreArithmeticNs444 EuclideanPlaneR2) (S : Finset ℕ) (s H c : ℝ) : Prop :=
  ∃ᶠ m : ℕ in atTop, ∃ (b : ℕ → ℕ) (y : ℕ → (∀ v, Fin m → x.X v) → ℚ),
    (∀ p ∈ S, Integral (y p) ∧ (∀ z, |(y p z : ℝ)| ≤ Real.exp (H * m)) ∧
      (∀ z, ∃ n : ℤ, tensorPower m x.T z - y p z = p ^ b p * n) ∧ (y p ≠ 0 → F.val (core_arithmetic_eq_lem_4396 (y p) x.y) ≤ s * m)) ∧
    ∀ z, |(tensorPower m x.T z : ℝ)| * Real.exp (c * m) ≤ ∏ p ∈ S, (p : ℝ) ^ b p

structure MinimalFlatLiouvilleBundle where
  K : Set Flat
  closed : IsClosed K
  IsMvpolyPolySuppLePred16 : ∀ G ∈ K, G.WittSubspaceNs908
  F : Flat
  mem : F ∈ K
  minimal : ∀ G ∈ K, G.Below F.toLogPlacedTensorCost → G = F
  liouville : ∀ (L : List (CoreArithmeticNs444 EuclideanPlaneR2)) (δ κ : ℝ), (∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) → 0 < δ → 0 < κ → ∃ C : ℝ,
    ∀ (x : CoreArithmeticNs444 EuclideanPlaneR2) (N v s H : ℝ) (S : Finset ℕ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N →
      x.CoreArithmeticNs948 N → (∀ p ∈ S, p.Prime) →
      (∀ G ∈ K, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
      F.CoreArithmeticNs2866 x S s H (C * N) → v - κ * N ≤ max s 0

end PlacedTensorLiouville
