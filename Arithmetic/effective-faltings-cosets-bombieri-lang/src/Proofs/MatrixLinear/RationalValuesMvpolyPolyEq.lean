module
public import Proofs.PolynomialRings.RationalValuesDefsNoRatPairing

@[expose] public section

namespace Arithmetic2.Deduction.RationalValues

namespace MatrixLinearNs758

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] (D : Derivation R K K)

def mvpoly_poly_eq_lem_1410 {ι : Type} [Fintype ι] (φ : ι → K) (j : ℕ) (c : ι → K) : K :=
  ∑ i, c i * D^[j] (φ i)

theorem matrix_eq_lem_1248 {n : ℕ} (φ : Fin n → K) (c : Fin n → K) (j : Fin n) :
    (Matrix.of fun j i : Fin n => D^[j] (φ i)).mulVec c j = mvpoly_poly_eq_lem_1410 D φ j c := by
  simp [Matrix.mulVec, dotProduct, mvpoly_poly_eq_lem_1410, mul_comm]

theorem matrix_linear_eq_lem_11982 {ι : Type} [Fintype ι] (φ : ι → K) (j : ℕ) (c : ι → K) :
    D (mvpoly_poly_eq_lem_1410 D φ j c) =
      mvpoly_poly_eq_lem_1410 D φ j (fun i => D (c i)) + mvpoly_poly_eq_lem_1410 D φ (j + 1) c := by
  simp only [mvpoly_poly_eq_lem_1410, map_sum, Derivation.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.iterate_succ_apply']
  ring

theorem matrix_linear_eq_lem_12970 {ι : Type} [Fintype ι] (φ : ι → K) (j : ℕ) (a : K) (c : ι → K) :
    mvpoly_poly_eq_lem_1410 D φ j (fun i => a * c i) = a * mvpoly_poly_eq_lem_1410 D φ j c := by
  simp only [mvpoly_poly_eq_lem_1410, Finset.mul_sum, mul_assoc]

theorem matrix_linear_eq_lem_8700 {n : ℕ} (φ : Fin (n + 1) → K) (j : ℕ) (c : Fin (n + 1) → K) :
    mvpoly_poly_eq_lem_1410 D φ j c =
      mvpoly_poly_eq_lem_1410 D (fun i : Fin n => φ i.castSucc) j (fun i => c i.castSucc) +
      c (Fin.last n) * D^[j] (φ (Fin.last n)) := by
  simp only [mvpoly_poly_eq_lem_1410, Fin.sum_univ_castSucc]

theorem matrix_linear_eq_zero_of_sum_lem_16 {ι : Type} [Fintype ι] (φ : ι → K) (c : ι → K)
    (hc : ∀ i, D (c i) = 0)
    (h : ∑ i, c i * φ i = 0) (j : ℕ) : mvpoly_poly_eq_lem_1410 D φ j c = 0 := by
  induction j with
  | zero => simpa [mvpoly_poly_eq_lem_1410] using h
  | succ j ih =>
    have := matrix_linear_eq_lem_11982 D φ j c
    simp only [hc, ih, map_zero] at this
    simpa [mvpoly_poly_eq_lem_1410] using this.symm

theorem matrix_linear_prop_of_matrix_det_lem_40 : ∀ (n : ℕ) (φ : Fin n → K),
    (Matrix.of fun j i : Fin n => D^[j] (φ i)).det = 0 →
      ∃ c : Fin n → K, (∀ i, D (c i) = 0) ∧ ∑ i, c i * φ i = 0 ∧ c ≠ 0
  | 0, φ, h => by simp [Matrix.det_isEmpty] at h
  | n + 1, φ, h => by
    set ψ : Fin n → K := fun i => φ i.castSucc
    by_cases hψ : (Matrix.of fun j i : Fin n => D^[j] (ψ i)).det = 0
    · obtain ⟨c, hc, hsum, coeff_ne_zero_of_val_lem⟩ := matrix_linear_prop_of_matrix_det_lem_40 n ψ hψ
      refine ⟨Fin.snoc c 0, fun i => ?_, ?_, fun h0 => coeff_ne_zero_of_val_lem (funext fun i => ?_)⟩
      · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [hc]
      · simpa [Fin.sum_univ_castSucc, ψ] using hsum
      · simpa using congr_fun h0 i.castSucc
    ·
      have key : ∀ d : Fin (n + 1) → K, d (Fin.last n) = 0 →
          (∀ j < n, mvpoly_poly_eq_lem_1410 D φ j d = 0) → d = 0 := by
        intro d hl hd
        have hz : (fun i => d (Fin.castSucc i)) = 0 := by
          refine Matrix.eq_zero_of_mulVec_eq_zero hψ (funext fun j => ?_)
          rw [matrix_eq_lem_1248 D]
          simpa [matrix_linear_eq_lem_8700, hl] using hd j j.2
        funext i
        refine Fin.lastCases hl (fun i => ?_) i
        simpa using congr_fun hz i
      obtain ⟨v, abs_sum_le_lem_246, core_arithmetic_eq_lem_15176⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
      have hv' : ∀ j < n + 1, mvpoly_poly_eq_lem_1410 D φ j v = 0 := fun j hj => by
        have := congr_fun core_arithmetic_eq_lem_15176 ⟨j, hj⟩
        rwa [matrix_eq_lem_1248 D] at this
      have hlast : v (Fin.last n) ≠ 0 := fun hl =>
        abs_sum_le_lem_246 (key v hl fun j hj => hv' j (Nat.lt_succ_of_lt hj))
      set c : Fin (n + 1) → K := fun i => (v (Fin.last n))⁻¹ * v i with h_step_hyp_53444
      have hc1 : c (Fin.last n) = 1 := inv_mul_cancel₀ hlast
      have hc' : ∀ j < n + 1, mvpoly_poly_eq_lem_1410 D φ j c = 0 := fun j hj => by
        rw [h_step_hyp_53444, matrix_linear_eq_lem_12970, hv' j hj, mul_zero]
      have hdc : (fun i => D (c i)) = 0 := by
        refine key _ (by simp [hc1]) fun j hj => ?_
        have := matrix_linear_eq_lem_11982 D φ j c
        rw [hc' j (Nat.lt_succ_of_lt hj), hc' (j + 1) (Nat.succ_lt_succ hj), map_zero] at this
        simpa using this.symm
      refine ⟨c, fun i => congr_fun hdc i, by simpa [mvpoly_poly_eq_lem_1410] using hc' 0 n.succ_pos,
        fun h0 => ?_⟩
      simp [h0] at hc1

end MatrixLinearNs758

open MatrixLinearNs758 in
theorem matrix_linear_eq_lem_8932 : MatrixLinearNs758 := by
  intro K _ _ D n φ
  constructor
  · intro h diff_det_eq_of_matrix_lem_6
    obtain ⟨c, hc, hsum, coeff_ne_zero_of_val_lem⟩ := matrix_linear_prop_of_matrix_det_lem_40 D n φ diff_det_eq_of_matrix_lem_6
    exact coeff_ne_zero_of_val_lem (h c hc hsum)
  · intro diff_det_eq_of_matrix_lem_6 c hc hsum
    refine Matrix.eq_zero_of_mulVec_eq_zero diff_det_eq_of_matrix_lem_6 (funext fun j => ?_)
    rw [matrix_eq_lem_1248 D]
    exact matrix_linear_eq_zero_of_sum_lem_16 D φ c hc hsum j

end Arithmetic2.Deduction.RationalValues
