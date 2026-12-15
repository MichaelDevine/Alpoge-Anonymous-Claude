import Mathlib.Computability.Partrec
import Proofs.CoreArithmetic.CountingFieldsDiscrFinrankPrime
import Proofs.CoreArithmetic.WittSubspaceNs38CoreArithmetic1748
import Mathlib.Order.CompletePartialOrder

section

namespace ExplicitBounds.CountingFieldsBounds.WittSubspaceNs38
open CountingFields _root_.NumberField Module

theorem linear_recurrence_eq_lem_46 : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem computable_eq_lem_432 {C : ℕ → ℕ} (h : Computable C) : Computable (coreArithmeticDef_922 C) :=
  h.comp (linear_recurrence_eq_lem_46.comp Primrec.succ (Primrec.const 3)).to_comp

theorem computable_eq_lem_1312 {C : ℕ → ℕ} (h : Computable C) : Computable (torsionBound C) :=
  Primrec.nat_mul.to_comp.comp
    (linear_recurrence_eq_lem_46.comp Primrec.succ (Primrec.nat_add.comp Primrec.id (Primrec.const 3))).to_comp
    (h.comp (linear_recurrence_eq_lem_46.comp Primrec.id (Primrec.const 2)).to_comp)

theorem schemes_curves_exists_lem_136 (d l : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ g : ℕ, d ≤ g ∧ l ≤ g ∧
    (1 / (g + 1) : ℝ) ≤ ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨d + l + n, by omega, by omega,
      le_trans (one_div_le_one_div_of_le (by positivity) ?_) hn.le⟩
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) l]

theorem linear_recurrence_le_lem_98 (C : ℕ) {x s t : ℝ} (hx : 1 ≤ x) (h : s ≤ t) : C * x ^ s ≤ C * x ^ t :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx h) (Nat.cast_nonneg C)

theorem linear_recurrence_eq_lem_994 {C : ℕ → ℕ} (h : UnramifiedOutsideWith C) : IsDiscrFinrankPrimeExistsPred2 :=
  fun d _ hε => by
  obtain ⟨g, hd, -, hg⟩ := schemes_curves_exists_lem_136 d 0 hε
  exact ⟨C g, fun m hm => CountingFieldsBounds.WittSubspaceNs38.core_arithmetic_prop_lem_1748 (h g d hd m hm) subset_rfl
      (linear_recurrence_le_lem_98 _ (by exact_mod_cast hm) hg)⟩

theorem linear_recurrence_prop_lem_64 {C : ℕ → ℕ} (h : DiscriminantMultiplicityWith C) :
    IsDiscrFinrankAbsExistsPred36 := fun d _ hε => by
  obtain ⟨g, hd, -, hg⟩ := schemes_curves_exists_lem_136 d 0 hε
  exact ⟨C g, fun D hD => CountingFieldsBounds.WittSubspaceNs38.core_arithmetic_prop_lem_1748 (h g d hd D hD) subset_rfl
      (linear_recurrence_le_lem_98 _ (by exact_mod_cast hD) hg)⟩

theorem linear_recurrence_eq_lem_588 {C : ℕ → ℕ} (h : NearlyLinearWith C) : CoreArithmeticNs2078 := fun d _ hε => by
  obtain ⟨g, hd, -, hg⟩ := schemes_curves_exists_lem_136 d 0 hε
  exact ⟨C g,
      fun X hX => CountingFieldsBounds.WittSubspaceNs38.core_arithmetic_prop_lem_1748 (h g d hd X hX) subset_rfl
          (linear_recurrence_le_lem_98 _ hX (by linarith))⟩

theorem linear_recurrence_eq_lem_678 {C : ℕ → ℕ} (h : MalleUpperWith C) : IsDiscrFinrankAbsExistsPred16 := fun d a ha _ hε => by
  obtain ⟨g, hd, -, hg⟩ := schemes_curves_exists_lem_136 d 0 hε
  exact ⟨C g, fun X hX => CountingFieldsBounds.WittSubspaceNs38.core_arithmetic_prop_lem_1748 (h g d a hd ha X hX) subset_rfl
      (linear_recurrence_le_lem_98 _ hX (by linarith))⟩

theorem linear_recurrence_eq_lem_358 {C : ℕ → ℕ} (h : ClassGroupTorsionWith C) : IsDiscrFinrankCardExistsPred4 :=
  fun d l hl _ hε => by
  obtain ⟨g, hd, hlg, hg⟩ := schemes_curves_exists_lem_136 d l hε
  refine ⟨C g, fun K _ _ hK => (h g l hl hlg K (hK.le.trans hd)).trans (linear_recurrence_le_lem_98 _ ?_ hg)⟩
  exact_mod_cast Int.one_le_abs (discr_ne_zero K)

end ExplicitBounds.CountingFieldsBounds.WittSubspaceNs38
