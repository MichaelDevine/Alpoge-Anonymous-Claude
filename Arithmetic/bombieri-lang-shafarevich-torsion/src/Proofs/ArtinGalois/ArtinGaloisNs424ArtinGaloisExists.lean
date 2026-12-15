import Proofs.CoreArithmetic.WittSubspaceNs904PolynomialRingsNs2308

namespace Arithmetic2.WittSubspaceNs904.ArtinGaloisNs424

open Polynomial

variable {k L : Type} [Field k] [Field L] [Algebra k L]

private theorem artin_galois_exists_of_sum_lem_6 {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation L Γ) (s : Finset ℕ) (f : ℕ → L) (hsum : ∑ i ∈ s, f i = 0)
    (coeff_ne_zero_of_val_lem : ∃ i ∈ s, f i ≠ 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ v (f i) = v (f j) ∧ f i ≠ 0 := by
  obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image (fun i => v (f i)) (by
    obtain ⟨i, hi, _⟩ := coeff_ne_zero_of_val_lem; exact ⟨i, hi⟩)
  have hg : v (f i₀) ≠ 0 := by
    obtain ⟨i, hi, hfi⟩ := coeff_ne_zero_of_val_lem
    intro h0
    have := hmax i hi
    rw [h0, le_zero_iff, Valuation.zero_iff] at this
    exact hfi this
  by_contra hcon
  push Not at hcon
  have hlt : ∀ j ∈ s.erase i₀, v (f j) < v (f i₀) := by
    intro j hj
    obtain ⟨hji, hjs⟩ := Finset.mem_erase.1 hj
    refine lt_of_le_of_ne (hmax j hjs) ?_
    intro heq
    exact ((Valuation.ne_zero_iff v).1 hg) (hcon i₀ hi₀ j hjs (Ne.symm hji) heq.symm)
  have h_prod_mem_hyp_4 : v (∑ j ∈ s.erase i₀, f j) < v (f i₀) := v.map_sum_lt hg hlt
  have matrix_linear_le_lem_250 : v (f i₀ + ∑ j ∈ s.erase i₀, f j) = v (f i₀) :=
    v.map_add_eq_of_lt_left h_prod_mem_hyp_4
  rw [Finset.add_sum_erase s f hi₀, hsum, map_zero] at matrix_linear_le_lem_250
  exact hg matrix_linear_le_lem_250.symm

private theorem artin_galois_eq_lem_5234 {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation L Γ) {y a b : L} (hy : y ≠ 0) (hb : b ≠ 0) {i j : ℕ} (hij : i < j)
    (h : v (a * y ^ i) = v (b * y ^ j)) : v (y ^ (j - i)) = v (a / b) := by
  have hj : y ^ j = y ^ i * y ^ (j - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hij.le]
  have hvb : v b ≠ 0 := (Valuation.ne_zero_iff v).2 hb
  have h_step_hyp_31502 : v (y ^ i) ≠ 0 := (Valuation.ne_zero_iff v).2 (pow_ne_zero _ hy)
  rw [hj, map_mul, map_mul, map_mul, ← mul_assoc, mul_comm (v b) (v (y ^ i)), mul_assoc,
    mul_comm (v a), mul_comm (v (y ^ i))] at h
  have h' : v a = v b * v (y ^ (j - i)) := mul_right_cancel₀ h_step_hyp_31502 (by
    rw [mul_comm (v a), mul_comm (v b * _)]; simpa [mul_comm, mul_assoc, mul_left_comm] using h)
  rw [map_div₀, h', mul_div_cancel_left₀ _ hvb]

theorem val_exists_lem_38 {O : ValuationSubring L} {E : IntermediateField k L} {y : L} (hy : y ≠ 0)
    (h_submodule_mem_hyp_62 : IsAlgebraic E y) :
    ∃ e : ℕ, 0 < e ∧ ∃ a : L, a ∈ E ∧ a ≠ 0 ∧ O.valuation (y ^ e) = O.valuation a := by
  set P := minpoly E y with hP
  have h_step_hyp_18768 : P.Monic := minpoly.monic h_submodule_mem_hyp_62.isIntegral
  set f : ℕ → L := fun i => algebraMap E L (P.coeff i) * y ^ i with hf
  have hsum : ∑ i ∈ Finset.range (P.natDegree + 1), f i = 0 := by
    have h0 := minpoly.aeval E y
    rw [aeval_eq_sum_range] at h0
    simpa [hf, Algebra.smul_def] using h0
  have coeff_ne_zero_of_val_lem : ∃ i ∈ Finset.range (P.natDegree + 1), f i ≠ 0 := by
    refine ⟨P.natDegree, Finset.self_mem_range_succ _, ?_⟩
    simp only [hf, Polynomial.Monic.coeff_natDegree h_step_hyp_18768, map_one, one_mul]
    exact pow_ne_zero _ hy
  obtain ⟨i, -, j, -, hij, core_arithmetic_eq_lem_15176, hfi⟩ := artin_galois_exists_of_sum_lem_6 O.valuation _ f hsum coeff_ne_zero_of_val_lem
  have h_step_hyp_20038 : f j ≠ 0 := by
    intro h0
    rw [h0, map_zero, Valuation.zero_iff] at core_arithmetic_eq_lem_15176
    exact hfi core_arithmetic_eq_lem_15176
  have hci : algebraMap E L (P.coeff i) ≠ 0 := left_ne_zero_of_mul hfi
  have hcj : algebraMap E L (P.coeff j) ≠ 0 := left_ne_zero_of_mul h_step_hyp_20038
  have hmem : ∀ m n : ℕ, algebraMap E L (P.coeff m) / algebraMap E L (P.coeff n) ∈ E :=
    fun m n => E.div_mem (P.coeff m).2 (P.coeff n).2
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact ⟨j - i, Nat.sub_pos_of_lt hlt, _, hmem i j, div_ne_zero hci hcj,
      artin_galois_eq_lem_5234 O.valuation hy hcj hlt core_arithmetic_eq_lem_15176⟩
  · exact ⟨i - j, Nat.sub_pos_of_lt hlt, _, hmem j i, div_ne_zero hcj hci,
      artin_galois_eq_lem_5234 O.valuation hy hci hlt core_arithmetic_eq_lem_15176.symm⟩

end Arithmetic2.WittSubspaceNs904.ArtinGaloisNs424
