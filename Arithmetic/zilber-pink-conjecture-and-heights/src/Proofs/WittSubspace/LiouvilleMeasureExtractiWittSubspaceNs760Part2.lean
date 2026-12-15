module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmetic3832Part2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

def WittSubspaceNs760 (ℓ : ℕ) (m : ℤ) (T : (∀ v, X v) → ℚ) : Prop :=
  ∀ x, padicNorm ℓ (T x) ≤ (ℓ : ℚ) ^ (-m)

def IsLogExpAbsExistsPred (F : LogPlacedTensorCost P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ :=
  sInf {r | ∃ (J : ℕ) (t : Fin J → (∀ v, X v) → ℚ) (m : Fin J → ℤ),
    (∀ j, t j ≠ 0 ∧ WittSubspaceNs760 ℓ (m j) (t j)) ∧
    T = ∑ j, t j ∧ r = G * Real.log (∑ j, Real.exp ((F.val (core_arithmetic_eq_lem_4396 (t j) y) - m j) / G))}

def core_arithmetic_eq_lem_154 (F : LogPlacedTensorCost P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ :=
  sInf {r | ∃ n : ℕ, 0 < n ∧ r = IsLogExpAbsExistsPred F ℓ G (tensorPower n T) y / n}

structure WittSubspaceNs78 (V : Type) where
  m : ℕ
  S : Fin m → Finset V
  n : Fin m → ℕ

def WittSubspaceNs78.sum_iff_lem_44 (z : WittSubspaceNs78 V) : (V → ∀ i, Fin (z.n i + 1)) → ℚ :=
  sum_eq_lem_390 (X := fun i _ => Fin (z.n i + 1)) fun i => core_arithmetic_prop_lem_1934 (z.S i)

def IsAbsExistsPred324 (F : LogPlacedTensorCost P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ :=
  sInf {r | ∃ z : WittSubspaceNs78 V, r = core_arithmetic_eq_lem_154 F ℓ G (tensorKronecker T z.sum_iff_lem_44) y - F.val (core_arithmetic_eq_lem_4396 z.sum_iff_lem_44 y)}

def ArtinGaloisNs2378 (F : LogPlacedTensorCost P) (ℓ : ℕ) (G : ℝ) (y : V → P) : Prop :=
  ∀ z : WittSubspaceNs78 V, F.val (core_arithmetic_eq_lem_4396 z.sum_iff_lem_44 y) ≤ core_arithmetic_eq_lem_154 F ℓ G z.sum_iff_lem_44 y

theorem WittSubspaceNs78.witt_subspace_ne_zero_lem_298 (z : WittSubspaceNs78 V) : z.sum_iff_lem_44 ≠ 0 :=
  core_arithmetic_ne_zero_lem_310 fun _ => core_arithmetic_ne_zero_lem_664 _

theorem WittSubspaceNs78.witt_subspace_eq_lem_48 (z : WittSubspaceNs78 V) : Integral z.sum_iff_lem_44 :=
  Integral.sum_eq_lem_390 fun _ => core_arithmetic_exists_lem_546 _

end PlacedTensorLiouville.LiouvilleMeasureExtraction
