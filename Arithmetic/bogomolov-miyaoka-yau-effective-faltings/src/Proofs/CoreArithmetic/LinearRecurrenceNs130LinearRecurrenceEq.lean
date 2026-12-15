import Proofs.CoreArithmetic.LinearRecurrenceNs130WittSubspaceEq

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

variable {k d g : ℕ}

theorem linear_recurrence_eq_lem_562 {u : Plane k d} {β : ℂ} {n n' : ℕ} (h : u.IsCardEventuallyPred2 β n) (h' : u.IsCardEventuallyPred2 β n') :
    n = n' :=
  let ⟨_, h₁, h₂⟩ := (h.and h').exists
  h₁.symm.trans h₂

theorem core_arithmetic_eq_zero_lem_146 {A B : Subalgebra ℂ ℂ⸨X⸩} (i : A ≤ B) {c : CoreArithmeticNs30 k → ℂ} {φ f : A} (h : coeff_tot_deg_le_of_abs_lem c φ f = 0) :
    coeff_tot_deg_le_of_abs_lem c (Subalgebra.inclusion i φ) (Subalgebra.inclusion i f) = 0 := by
  have := congrArg (Subalgebra.inclusion i) h
  simpa only [coeff_tot_deg_le_of_abs_lem, map_add, map_sub, map_pow, map_sum, map_smul, map_mul, map_zero] using this

theorem core_arithmetic_mem_lem_1282 (convexMeasureDef_662 : IsSubmoduleCoeffIffPred2) (dl : CoreArithmeticNs412) (matrix_linear_le_of_matrix_lem_2 : IsNcardEventuallyPred) {A B : Subalgebra ℂ ℂ⸨X⸩}
    (hA : CoreArithmeticEchelonNs A g) (hB : SchemesCurvesNs520 A B) (hk : 0 < k) (hd : d + 1 = 2 * g + k) {φ f : A} {u : Plane k d}
    (hu : MatrixLinearNs1476 φ f u) {β : ℂ} {n : ℕ} (h₂ : u.IsCardEventuallyPred2 β n)
    (h₃ : (coeff_le_lem_2 u.2).rootMultiplicity β + n = d + 1) :
    CoreArithmeticEchelonNs B 0 ∧ ∀ y ∈ B, ((φ - algebraMap ℂ A β) ^ g : A).1 * y ∈ A := by
  obtain ⟨i, hn, γ', hγ⟩ := hB.witt_subspace_eq_of_mvpoly_poly_lem_350 convexMeasureDef_662 hA
  obtain ⟨hφ, hf, he, hD⟩ := hu
  obtain ⟨D', η, hD', hd', hη, hmul, IsPolyCoeffNatDegLePred6, hmem⟩ := dl.nat_deg_mem_lem_6 hA hγ i hk hφ hf (deg_nat_deg_eq_lem_16 _) hD
  obtain ⟨hb, hm, -⟩ := matrix_linear_le_of_matrix_lem_2 B γ' k d _ _ u D' β hγ hk hφ hf (core_arithmetic_eq_zero_lem_146 i he) hn hd'
  have coeff_ne_zero_of_val_lem : D' * (η * η) ≠ 0 := (hD'.mul (hη.mul hη)).ne_zero
  rw [hmul, pow_two, rootMultiplicity_mul coeff_ne_zero_of_val_lem, rootMultiplicity_mul (right_ne_zero_of_mul coeff_ne_zero_of_val_lem),
    linear_recurrence_eq_lem_562 h₂ hb] at h₃
  have hdvd : (X - C β) ^ g ∣ η := by
    rw [show g = η.rootMultiplicity β by omega]
    exact pow_rootMultiplicity_dvd η β
  have hg : ((X - C β) ^ g).natDegree = g := by rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hle := natDegree_le_of_dvd hdvd hη.ne_zero
  obtain rfl : γ' = 0 := by omega
  obtain rfl := eq_of_monic_of_dvd_of_natDegree_le ((monic_X_sub_C β).pow g) hη hdvd (by omega)
  refine ⟨hγ, fun y hy => ?_⟩
  simpa using hmem y hy

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
