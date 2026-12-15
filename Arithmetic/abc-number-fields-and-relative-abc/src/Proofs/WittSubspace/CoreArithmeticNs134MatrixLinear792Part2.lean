import Proofs.CoreArithmetic.CoreArithmeticNs2226CoreArithmeticNs2960Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134
open PlacedTensorLiouville PlacedTensorLiouville.Heights NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 PlacedTensorLiouville.ConvexMeasureNs2026

namespace WittSubspaceNs1020

variable {A : ConvexMeasureReductionNs} {k : ℕ}

open Classical in
def matrixLinearDef_792 (E : A.B.WittSubspaceNs624 k) (π : A.CoreArithmeticInjNs2) : ℝ :=
  if h : ∃ E' : ConvexMeasureNs2026.Data2 (A.A₀.res π.1).M k, E.ArtinGaloisNs1788 π E' then
    ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), (ConvexMeasureNs826.matrixLinearDef_900 (h.choose.polynomialRingsDef_1168 (j + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 (j + 1)))
  else 0

def core_arithmetic_eq_lem_118 (E : A.B.WittSubspaceNs624 k) (P : Nat.Primes) (j : ℕ) : ℝ :=
  (A.B.matrixMatrixPrimeDef P (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem (CoreArithmeticFieldNs48.co E.submoduleZmodDef_2 E.R (j + 1)))
    ((⊤ : A.M.Sub (Fin (j + 1))).convex_measure_eq_lem_4092 (CoreArithmeticFieldNs48.lam E.z E.R))).toReal

def combinatorics_graph_eq_lem_2332 (E : A.B.WittSubspaceNs624 k) (P : Nat.Primes) : ℝ := ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), core_arithmetic_eq_lem_118 E P j

theorem witt_subspace_eq_lem_1248 (E : A.B.WittSubspaceNs624 k) (e : ℕ) : A.B.toConvexMeasureNs210.ConvexMeasureNs104 (E.polynomialRingsDef_1168 e) :=
  (E.matrix_linear_prop_lem_1748 (fun v => (E.fin v).2) e e).2

theorem sum_mem_lem_246 (E : A.B.WittSubspaceNs624 k) {π : A.CoreArithmeticInjNs2} (h : ∃ E' : ConvexMeasureNs2026.Data2 (A.A₀.res π.1).M k, E.ArtinGaloisNs1788 π E') :
    matrixLinearDef_792 E π = ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), (ConvexMeasureNs826.matrixLinearDef_900 (h.choose.polynomialRingsDef_1168 (j + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 (j + 1))) := by
  rw [matrixLinearDef_792, dif_pos h]

theorem tensor_liouville_le_lem_180 (length : CoreArithmeticNs2226.CoreArithmeticOverNs) (E : A.B.WittSubspaceNs624 k) (π : A.CoreArithmeticInjNs2) : 0 ≤ matrixLinearDef_792 E π := by
  by_cases h : ∃ E' : ConvexMeasureNs2026.Data2 (A.A₀.res π.1).M k, E.ArtinGaloisNs1788 π E'
  · rw [sum_mem_lem_246 E h]
    refine Finset.sum_nonneg fun j _ => sub_nonneg.2 ?_
    exact (length A E π.1 {π.2} (fun _ => h.choose) (j + 1) (by simpa using h.choose_spec)).1 π.2
      (Finset.mem_singleton_self _)
  · rw [matrixLinearDef_792, dif_neg h]

theorem prime_sum_le_lem_18 (E : A.B.WittSubspaceNs624 k) (P : Nat.Primes) : 0 ≤ combinatorics_graph_eq_lem_2332 E P :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem sum_le_of_prime_lem_28 (length : CoreArithmeticNs2226.CoreArithmeticOverNs) (E : A.B.WittSubspaceNs624 k) (P : Nat.Primes)
    (s : Finset (A.CoreArithmeticNs16 →+* WittSubspaceNs46 P)) : ∑ τ ∈ s, matrixLinearDef_792 E ⟨P, τ⟩ ≤ A.dim * combinatorics_graph_eq_lem_2332 E P := by
  classical
  set t := s.filter fun τ => ∃ E' : ConvexMeasureNs2026.Data2 (A.A₀.res P).M k, E.ArtinGaloisNs1788 ⟨P, τ⟩ E'
  have split : ∑ τ ∈ s, matrixLinearDef_792 E ⟨P, τ⟩ = ∑ τ ∈ t, matrixLinearDef_792 E ⟨P, τ⟩ := by
    refine (Finset.sum_filter_of_ne fun τ _ coeff_ne_zero_of_val_lem => ?_).symm
    by_contra h
    exact coeff_ne_zero_of_val_lem (by rw [matrixLinearDef_792, dif_neg h])
  rw [split]
  rcases t.eq_empty_or_nonempty with ht | ⟨τ₀, h_step_hyp_15398⟩
  · rw [ht, Finset.sum_empty]
    exact mul_nonneg (le_trans zero_le_one A.finrank_le_lem_336) (prime_sum_le_lem_18 E P)
  have h₀ := (Finset.mem_filter.1 h_step_hyp_15398).2
  let E' : (A.CoreArithmeticNs16 →+* WittSubspaceNs46 P) → ConvexMeasureNs2026.Data2 (A.A₀.res P).M k := fun τ =>
    if h : ∃ E' : ConvexMeasureNs2026.Data2 (A.A₀.res P).M k, E.ArtinGaloisNs1788 ⟨P, τ⟩ E' then h.choose else h₀.choose
  have red : ∀ τ ∈ t, E.ArtinGaloisNs1788 ⟨P, τ⟩ (E' τ) := fun τ hτ => by
    have h := (Finset.mem_filter.1 hτ).2
    simp only [E', dif_pos h]
    exact h.choose_spec
  have artin_galois_eq_lem_548 : ∀ τ ∈ t, matrixLinearDef_792 E ⟨P, τ⟩ =
      ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), (ConvexMeasureNs826.matrixLinearDef_900 ((E' τ).polynomialRingsDef_1168 (j + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 (j + 1))) := fun τ hτ => by
    have h := (Finset.mem_filter.1 hτ).2
    rw [sum_mem_lem_246 E h]
    simp only [E', dif_pos h]
  rw [Finset.sum_congr rfl artin_galois_eq_lem_548, Finset.sum_comm, combinatorics_graph_eq_lem_2332, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (length A E P t E' (j + 1) red).2

theorem log_sum_le_of_prime_lem_2 (artinGaloisDef_1432 : CoreArithmeticNs2226.IsLogPrimeSumLePred6) (E : A.B.WittSubspaceNs624 k) (t : Finset Nat.Primes) :
    ∑ P ∈ t, combinatorics_graph_eq_lem_2332 E P * Real.log (P : ℕ) ≤
      2 * E.PolynomialRingsNs1248 * (∑ v, A.D (E.z v) + 90 * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248)) := by
  rcases Nat.eq_zero_or_pos E.PolynomialRingsNs1248 with h0 | hpos
  · simp [combinatorics_graph_eq_lem_2332, h0]
  have artin_galois_eq_lem_548 : ∀ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), ∑ P ∈ t, Real.log (P : ℕ) * core_arithmetic_eq_lem_118 E P j ≤
      ∑ v, A.D (E.z v) + 90 * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248) := fun j hj => by
    have hj' : j + 1 ≤ 2 * E.PolynomialRingsNs1248 + 1 := by have := Finset.mem_range.1 hj; omega
    have low := artinGaloisDef_1432 A E (j + 1) t hpos hj'
    have top := A.dg.nonpos _ (witt_subspace_eq_lem_1248 E (j + 1))
    simp only [Finset.sum_neg_distrib] at low
    unfold core_arithmetic_eq_lem_118
    linarith
  calc ∑ P ∈ t, combinatorics_graph_eq_lem_2332 E P * Real.log (P : ℕ)
      = ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), ∑ P ∈ t, Real.log (P : ℕ) * core_arithmetic_eq_lem_118 E P j := by
        simp only [combinatorics_graph_eq_lem_2332, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ ∑ _j ∈ Finset.range (2 * E.PolynomialRingsNs1248), (∑ v, A.D (E.z v) + 90 * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248)) :=
        Finset.sum_le_sum artin_galois_eq_lem_548
    _ = 2 * E.PolynomialRingsNs1248 * (∑ v, A.D (E.z v) + 90 * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

theorem witt_subspace_eq_lem_3044 {R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.CoreArithmeticNs2430 k R H N z) : C.E.PolynomialRingsNs1248 = k * R := by
  simp [Data2.PolynomialRingsNs1248, C.range]

theorem witt_subspace_prop_lem_142 {R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.CoreArithmeticNs2430 k R H N z) (π : A.CoreArithmeticInjNs2)
    (E' : ConvexMeasureNs2026.Data2 (A.A₀.res π.1).M k) (hE : C.E.ArtinGaloisNs1788 π E') (s : A.CoreArithmeticNs16)
    (unit : ∀ v, IsUnit (π.2 s - (N v : WittSubspaceNs46 π.1))) : E'.MatrixLinearNs2764 (Pair.tensor_liouville_le_lem_2 π s, 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have hu := ((unit v).map (WittVector.constantCoeff (p := π.1))).ne_zero
  rw [map_sub, map_intCast] at hu
  simpa [Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, hE.1 v, C.submoduleZmodDef_2 v, CoreArithmeticNs1622.coreArithmeticDef_22, Pair.tensor_liouville_le_lem_2, sub_eq_add_neg] using hu

end WittSubspaceNs1020

open WittSubspaceNs1020 in
theorem witt_subspace_prop_lem_92 (data : CoreArithmeticNs2226.CoreArithmeticNs2960) (length : CoreArithmeticNs2226.CoreArithmeticOverNs) (fiber : CoreArithmeticNs2226.ConvexMeasureNs710)
    (coreArithmeticDef_2430 : CoreArithmeticNs2226.WittSubspaceNs812) (artinGaloisDef_1432 : CoreArithmeticNs2226.IsLogPrimeSumLePred6) : WittSubspaceNs1020 := by
  intro A k R H N z C
  have rr : (C.E.PolynomialRingsNs1248 : ℝ) = k * R := by exact_mod_cast witt_subspace_eq_lem_3044 C
  refine ⟨matrixLinearDef_792 C.E, combinatorics_graph_eq_lem_2332 C.E, ⟨tensor_liouville_le_lem_180 length C.E, sum_le_of_prime_lem_28 length C.E⟩,
    ⟨prime_sum_le_lem_18 C.E, fun t => ?_⟩, fun P s hP unit => ?_⟩
  · refine (log_sum_le_of_prime_lem_2 artinGaloisDef_1432 C.E t).trans ?_
    have hz : ∀ v, C.E.z v = z v := C.convexMeasureDef_462
    simp only [hz, C.convex_measure_eq_lem_4866, rr, logDef_84]
    have tensorKronecker : (0 : ℝ) ≤ k * R := by positivity
    have L : 0 ≤ Real.log (2 * H * (k * R)) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * R))
    have : 90 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) ≤ 2000 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) L
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * (k * R))
    nlinarith
  · obtain ⟨hex, inj⟩ := data A C P hP
    have off := witt_subspace_prop_lem_142 C P hex.choose hex.choose_spec s unit
    rw [coreArithmeticDef_2430 A C P hex.choose s hex.choose_spec inj off, sum_mem_lem_246 C.E hex, ← rr]
    exact fiber A C.E P hex.choose s hex.choose_spec off

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134
