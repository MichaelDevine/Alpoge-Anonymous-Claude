module
public import Proofs.SchemesCurves.CompleteVarietiesSchemeLocalRing
public import Proofs.PolynomialRings.CompleteVarietiesLePred22

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.MatrixLinearNs1138
open Arithmetic2.CompleteVarieties Arithmetic2.CompleteVarieties.SchemesCurvesPointsNs Arithmetic2.V Module

variable {k : Type} [Field k] {V : SchemesCurvesPointsNs k}

variable (A : V.SchemesCurvesNs8)

theorem artin_galois_eq_lem_1458 (m : ℕ) : A.AbelianHeightsNs520 m 0 := fun x => by
  rw [zero_mul]
  exact (localRing x).zero_mem

theorem artin_galois_eq_lem_10286 {m : ℕ} {f g : V.K} (hf : A.AbelianHeightsNs520 m f) (hg : A.AbelianHeightsNs520 m g) : A.AbelianHeightsNs520 m (f + g) := fun x => by
  rw [add_mul]
  exact (localRing x).add_mem (hf x) (hg x)

theorem artin_galois_eq_lem_9944 {m : ℕ} (c : k) {f : V.K} (hf : A.AbelianHeightsNs520 m f) : A.AbelianHeightsNs520 m (c • f) := fun x => by
  rw [Algebra.smul_def, mul_assoc]
  exact (localRing x).mul_mem (schemes_curves_eq_lem_3922 x c) (hf x)

theorem artin_galois_prop_lem_1826 {m m' : ℕ} {f g : V.K} (hf : A.AbelianHeightsNs520 m f) (hg : A.AbelianHeightsNs520 m' g) :
    A.AbelianHeightsNs520 (m + m') (f * g) := fun x => by
  rw [pow_add, mul_mul_mul_comm]
  exact (localRing x).mul_mem (hf x) (hg x)

def submoduleDef_2 (m : ℕ) : Submodule k V.K where
  carrier := {f | A.AbelianHeightsNs520 m f}
  add_mem' := artin_galois_eq_lem_10286 A
  zero_mem' := artin_galois_eq_lem_1458 A m
  smul_mem' c _ hf := artin_galois_eq_lem_9944 A c hf

theorem submodule_abs_exists_lem_58 (m : ℕ) : Submodule.span k {f | A.AbelianHeightsNs520 m f} = submoduleDef_2 A m :=
  Submodule.span_eq (submoduleDef_2 A m)

theorem artin_galois_exists_lem_396 (hA : A.MatrixLinearNs2662) : ∃ m, 0 < m ∧ ∃ f, f ≠ 0 ∧ A.AbelianHeightsNs520 m f := by
  obtain ⟨c, hc, h_frequently_hyp⟩ := hA
  obtain ⟨m, hm, hm1⟩ := (h_frequently_hyp.and_eventually (Filter.eventually_ge_atTop 1)).exists
  have deriv_coeff_nat_deg_le_lem_6 : (1 : ℝ) ≤ (m : ℝ) ^ V.dim := one_le_pow₀ (by exact_mod_cast hm1)
  have hpos : (0 : ℝ) < finrank k (Submodule.span k {f | A.AbelianHeightsNs520 m f}) :=
    lt_of_lt_of_le (mul_pos hc (lt_of_lt_of_le one_pos deriv_coeff_nat_deg_le_lem_6)) hm
  rw [submodule_abs_exists_lem_58] at hpos
  have coeff_ne_zero_of_val_lem : submoduleDef_2 A m ≠ ⊥ := fun h => by
    rw [h, finrank_bot, Nat.cast_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨f, hf, core_arithmetic_eq_zero_lem_46⟩ := Submodule.exists_mem_ne_zero_of_ne_bot coeff_ne_zero_of_val_lem
  exact ⟨m, hm1, f, core_arithmetic_eq_zero_lem_46, hf⟩

def IsAbsExistsPred276 : IntermediateField k V.K :=
  IntermediateField.adjoin k {f | ∃ m, 0 < m ∧ ∃ s s', A.AbelianHeightsNs520 m s ∧ A.AbelianHeightsNs520 m s' ∧ s' ≠ 0 ∧ f = s / s'}

theorem artin_galois_mem_lem_94 {m : ℕ} (hm : 0 < m) {s s' : V.K} (hs : A.AbelianHeightsNs520 m s) (hs' : A.AbelianHeightsNs520 m s')
    (h0 : s' ≠ 0) : s / s' ∈ IsAbsExistsPred276 A :=
  IntermediateField.subset_adjoin _ _ ⟨m, hm, s, s', hs, hs', h0, rfl⟩

end Arithmetic2.CompleteVarieties.MatrixLinearNs1138
