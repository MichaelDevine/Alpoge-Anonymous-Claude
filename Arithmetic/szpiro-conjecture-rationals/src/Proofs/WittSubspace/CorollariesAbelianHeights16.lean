module
public import Proofs.WittSubspace.CorollariesAbelianHeights798

namespace Corollaries

open WeierstrassCurve

private lemma abelian_heights_prop_lem_16 {A B : ℤ} (h : wittSubspaceDef_222 A B ≠ 0) :
    (abelianHeightsDef_798 A B).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  have hΔ : (abelianHeightsDef_798 A B).Δ = -16 * (wittSubspaceDef_222 A B : ℚ) := by
    simp [abelianHeightsDef_798, wittSubspaceDef_222, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hΔ]
  exact mul_ne_zero (by norm_num) (by exact_mod_cast h)

private lemma card_le_lem_758 {A B : ℤ} (h : wittSubspaceDef_222 A B ≠ 0) {P : WittSubspaceStruct44 A B}
    (hP : IsOfFinAddOrder P) :
    addOrderOf P ≤ Nat.card (AddCommGroup.torsion (WittSubspaceStruct44 A B)) := by
  have := abelian_heights_prop_lem_16 h
  have : Finite (AddCommGroup.torsion (WittSubspaceStruct44 A B)) := Affine.finite_torsion
  rw [← AddSubgroup.addOrderOf_mk P (show P ∈ AddCommGroup.torsion (WittSubspaceStruct44 A B) from hP)]
  exact addOrderOf_le_card

private lemma witt_subspace_not_of_prime_lem (h_le_hyp_4022 : IsPrimeNeZeroPred18) {A B : ℤ}
    (hd : wittSubspaceDef_222 A B ≠ 0) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {Q : WittSubspaceStruct44 A B}
    (hQ : ¬ IsAbsPropPred18 p Q) (m : ℕ) : ¬ IsAbsPropPred18 p (m • Q) := by
  have h0 : ¬ IsAbsPropPred18 p (0 : WittSubspaceStruct44 A B) := fun h => h
  have hneg : ¬ IsAbsPropPred18 p (-Q) := by
    simpa using h_le_hyp_4022 A B hd p hp h5 0 Q h0 hQ
  induction m with
  | zero => simpa using h0
  | succ m ih =>
    rw [succ_nsmul, ← sub_neg_eq_add]
    exact h_le_hyp_4022 A B hd p hp h5 _ _ ih hneg

private lemma witt_subspace_not_lem_10 (h_le_hyp_4022 : IsPrimeNeZeroPred18)
    (val_fld_5668 : IsPadicValPrimeNeZeroPred2) (hL2 : IsPrimeNeZeroPred) {A B : ℤ} (hd : wittSubspaceDef_222 A B ≠ 0)
    (hr : IsPrimeDvdPred4 A B) {p : ℕ} (hp : p ∈ IsPadicValLePred A B) (P : WittSubspaceStruct44 A B)
    (m : ℕ) : ¬ IsAbsPropPred18 p (m • (58).factorial • P) := by
  simp only [IsPadicValLePred, Finset.mem_filter, Nat.mem_primeFactors] at hp
  obtain ⟨⟨hpp, hdvd, -⟩, h5, h_le_hyp_344⟩ := hp
  have h_prod_dvd_hyp_2 : (p : ℤ) ∣ wittSubspaceDef_222 A B := Int.natCast_dvd.mpr hdvd
  by_cases hA : (p : ℤ) ∣ A
  · have h12 := hL2 A B hd p hpp h5 h_prod_dvd_hyp_2 hA (hr p hpp) P
    obtain ⟨c, hc⟩ : 12 ∣ (58).factorial := Nat.dvd_factorial (by norm_num) (by norm_num)
    have he : m • (58).factorial • P = (m * c) • (12 • P) := by
      rw [smul_smul, smul_smul, hc]
      congr 1
      ring
    rw [he]
    exact witt_subspace_not_of_prime_lem h_le_hyp_4022 hd hpp h5 h12 _
  · have hmul := val_fld_5668 A B hd p hpp h5 h_prod_dvd_hyp_2 hA P
    obtain ⟨c, hc⟩ : (padicValInt p (wittSubspaceDef_222 A B) + 2).factorial ∣ (58).factorial :=
      Nat.factorial_dvd_factorial (by omega)
    have he : m • (58).factorial • P =
        (m * c) • ((padicValInt p (wittSubspaceDef_222 A B) + 2).factorial • P) := by
      rw [smul_smul, smul_smul, hc]
      congr 1
      ring
    rw [he]
    exact witt_subspace_not_of_prime_lem h_le_hyp_4022 hd hpp h5 hmul _

private lemma witt_subspace_le_lem_1160 (c : ℕ) :
    (160 * c + 2) * (160 * c + 2) ≤ 4 ^ (160 * c + 1) := by
  have h := Nat.lt_two_pow_self (n := 160 * c + 1)
  have h4 : (4 : ℕ) ^ (160 * c + 1) = 2 ^ (160 * c + 1) * 2 ^ (160 * c + 1) := by
    rw [← mul_pow]
    norm_num
  rw [h4]
  exact Nat.mul_le_mul h h

private lemma witt_subspace_le_lem_1250 (c : ℕ) :
    160 * c * (160 * c + 2) + 2 ≤ (160 * c + 2) * (160 * c + 2) := by
  nlinarith

private lemma abs_le_lem_370 {N c j J LinearRecurrenceNs138 MatrixLinearNs730 S : ℝ} (hN : 160 * c * j + 2 ≤ N) (hc : 0 ≤ c)
    (hj : 0 ≤ j) (matrix_eq_zero_lem_168 : 0 ≤ J) (hCf : MatrixLinearNs730 ≤ c) (h_sum_hyp_258 : J / 20 - LinearRecurrenceNs138 ≤ S)
    (h_le_hyp_4502 : N * (N - 1) / 2 * S ≤ MatrixLinearNs730 * (4 * N) * j * J) : J ≤ 20 * N * |LinearRecurrenceNs138| := by
  have hcj : 0 ≤ c * j := mul_nonneg hc hj
  have hN1 : 1 ≤ N - 1 := by nlinarith
  have ha : 0 ≤ N * (N - 1) / 2 := by nlinarith
  have h_le_hyp_1950 : 0 < N := by linarith
  have h1 : N * (N - 1) / 2 * (J / 20 - LinearRecurrenceNs138) ≤ c * (4 * N) * j * J := by
    calc N * (N - 1) / 2 * (J / 20 - LinearRecurrenceNs138) ≤ N * (N - 1) / 2 * S :=
          mul_le_mul_of_nonneg_left h_sum_hyp_258 ha
      _ ≤ MatrixLinearNs730 * (4 * N) * j * J := h_le_hyp_4502
      _ ≤ c * (4 * N) * j * J := by
        have : 0 ≤ (4 * N) * j * J := by positivity
        nlinarith
  have h2 : (N - 1) / 2 * (J / 20 - LinearRecurrenceNs138) ≤ c * 4 * j * J := by
    have : N * ((N - 1) / 2 * (J / 20 - LinearRecurrenceNs138)) ≤ N * (c * 4 * j * J) := by nlinarith
    exact le_of_mul_le_mul_left this h_le_hyp_1950
  have hCs : (N - 1) / 2 * LinearRecurrenceNs138 ≤ (N - 1) / 2 * |LinearRecurrenceNs138| :=
    mul_le_mul_of_nonneg_left (le_abs_self LinearRecurrenceNs138) (by linarith)
  have h_le_hyp_5826 : 0 ≤ c * j * J := mul_nonneg hcj matrix_eq_zero_lem_168
  have h3 : J / 40 ≤ (N - 1) / 2 * |LinearRecurrenceNs138| := by nlinarith
  nlinarith [abs_nonneg LinearRecurrenceNs138]

public theorem witt_subspace_eq_lem_2026 : IsWittSubspaceEqPred1226 := by
  intro IsConvexMeasureExistsPred82 h_step_hyp_23028 h_le_hyp_4022 val_fld_5668 hL2 h_step_hyp_50372 h_step_hyp_60778
  obtain ⟨MatrixLinearNs730, hCf⟩ := h_step_hyp_23028
  obtain ⟨LinearRecurrenceNs138, hCs⟩ := h_step_hyp_50372
  set c : ℕ := ⌈|MatrixLinearNs730|⌉₊ with h_step_hyp_13634
  set j : ℕ := 160 * c + 2 with h_step_hyp_11068
  set n : ℕ := 4 ^ (j - 1) with h_step_hyp_57984
  have hj1 : j - 1 = 160 * c + 1 := by omega
  have hnj : j * j ≤ n := by rw [h_step_hyp_57984, hj1]; exact witt_subspace_le_lem_1160 c
  set J₀ : ℝ := 20 * n * |LinearRecurrenceNs138| with h_step_hyp_28692
  set R : ℕ := ⌈Real.exp J₀⌉₊ with h_step_hyp_48382
  let box : Finset (ℤ × ℤ) := Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R
  let f : ℤ × ℤ → ℕ := fun q => Nat.card (AddCommGroup.torsion (WittSubspaceStruct44 q.1 q.2))
  refine ⟨max ((58).factorial * (2 * 4 ^ j)) (box.sup f), ?_⟩
  intro A B hd hr P hP
  by_cases matrix_eq_zero_lem_168 : logAbsDef A B ≤ J₀
  ·
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans (card_le_lem_758 hd hP) ?_
    refine Finset.le_sup (f := f) (b := (A, B)) ?_
    have hmax : max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2 ≤ Real.exp J₀ := by
      rw [← Real.log_le_iff_le_exp (by positivity)]
      exact matrix_eq_zero_lem_168
    have h_step_hyp_58844 : Real.exp J₀ ≤ R := Nat.le_ceil _
    have val_fld_2980 : (|(A : ℝ)|) ≤ |(A : ℝ)| ^ 3 := by
      rcases eq_or_ne A 0 with h0 | h0
      · simp [h0]
      · have : (1 : ℝ) ≤ |(A : ℝ)| := by exact_mod_cast Int.one_le_abs h0
        exact le_self_pow₀ this (by norm_num)
    have val_fld_2436 : |(B : ℝ)| ≤ (B : ℝ) ^ 2 := by
      have := Int.le_self_sq (|B|)
      rw [sq_abs] at this
      exact_mod_cast this
    have h_step_hyp_11562 : |A| ≤ (R : ℤ) := by
      have : |(A : ℝ)| ≤ ((R : ℤ) : ℝ) := by
        push_cast
        linarith [le_max_left ((|(A : ℝ)|) ^ 3) ((B : ℝ) ^ 2),
          le_max_left (max ((|(A : ℝ)|) ^ 3) ((B : ℝ) ^ 2)) 2]
      exact_mod_cast this
    have h_discr_finrank_eq_hyp_2 : |B| ≤ (R : ℤ) := by
      have : |(B : ℝ)| ≤ ((R : ℤ) : ℝ) := by
        push_cast
        linarith [le_max_right ((|(A : ℝ)|) ^ 3) ((B : ℝ) ^ 2),
          le_max_left (max ((|(A : ℝ)|) ^ 3) ((B : ℝ) ^ 2)) 2]
      exact_mod_cast this
    simp only [box, Finset.mem_product, Finset.mem_Icc]
    exact ⟨abs_le.mp h_step_hyp_11562, abs_le.mp h_discr_finrank_eq_hyp_2⟩
  ·
    replace matrix_eq_zero_lem_168 := not_le.mp matrix_eq_zero_lem_168
    refine le_trans ?_ (le_max_left _ _)
    set Q : WittSubspaceStruct44 A B := (58).factorial • P with h_step_hyp_17932
    have hQ : IsOfFinAddOrder Q := hP.nsmul
    have h_lt_hyp_842 : 0 < addOrderOf Q := hQ.addOrderOf_pos
    have h_le_hyp_6468 : addOrderOf Q ≤ 2 * 4 ^ j := by
      by_contra hlt
      replace hlt := not_le.mp hlt
      let e := Fintype.equivFin (Fin j → Fin 4)
      have hcard : Fintype.card (Fin j → Fin 4) = 4 ^ j := by simp
      have hidx : ∀ b, (e b : ℕ) + 1 ≤ 4 ^ j := fun b => by
        have := (e b).isLt
        omega
      let matrix_linear_nonempty_lem_12 : (Fin j → Fin 4) → WittSubspaceStruct44 A B := fun b => ((e b : ℕ) + 1) • Q
      have coeff_ne_zero_of_val_lem : ∀ b, matrix_linear_nonempty_lem_12 b ≠ 0 := fun b =>
        nsmul_ne_zero_of_lt_addOrderOf (by omega) (by have := hidx b; omega)
      have hinj : Function.Injective (fun b => (matrix_linear_nonempty_lem_12 b).xRep) := by
        intro b b' hxy
        rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hxy with h | h
        · have h' : (e b : ℕ) + 1 = (e b' : ℕ) + 1 :=
            nsmul_injOn_Iio_addOrderOf (by have := hidx b; simp only [Set.mem_Iio]; omega)
              (by have := hidx b'; simp only [Set.mem_Iio]; omega) h
          exact e.injective (Fin.ext (by omega))
        · have h0 : ((e b : ℕ) + 1 + ((e b' : ℕ) + 1)) • Q = 0 := by
            rw [add_nsmul]
            exact eq_neg_iff_add_eq_zero.mp h
          have := Nat.le_of_dvd (by omega) (addOrderOf_dvd_of_nsmul_eq_zero h0)
          have := hidx b
          have := hidx b'
          omega
      have hT : ∀ p ∈ IsPadicValLePred A B, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ wittSubspaceDef_222 A B ∧
          ∀ b (i : ℕ), ¬ IsAbsPropPred18 p ((2 ^ i) • matrix_linear_nonempty_lem_12 b) := by
        intro p hp
        have hp' := hp
        simp only [IsPadicValLePred, Finset.mem_filter, Nat.mem_primeFactors] at hp'
        refine ⟨hp'.1.1, hp'.2.1, Int.natCast_dvd.mpr hp'.1.2.1, fun b i => ?_⟩
        have he : (2 ^ i) • matrix_linear_nonempty_lem_12 b = (2 ^ i * ((e b : ℕ) + 1)) • (58).factorial • P := by
          simp only [matrix_linear_nonempty_lem_12, h_step_hyp_17932, smul_smul]
          rw [mul_assoc]
        rw [he]
        exact witt_subspace_not_lem_10 h_le_hyp_4022 val_fld_5668 hL2 hd hr hp P _
      have h_le_hyp_4502 := hCf A B hd j (by omega) matrix_linear_nonempty_lem_12 coeff_ne_zero_of_val_lem hinj (IsPadicValLePred A B) hT
      have witt_subspace_eq_zero_lem_174 : ∑ b, logHeightDef_4 (matrix_linear_nonempty_lem_12 b) = 0 :=
        Finset.sum_eq_zero fun b _ => (IsConvexMeasureExistsPred82 A B hd (matrix_linear_nonempty_lem_12 b)).2 hQ.nsmul
      rw [witt_subspace_eq_zero_lem_174, mul_zero, zero_add] at h_le_hyp_4502
      have h4 : (4 : ℝ) ^ j = 4 * (n : ℝ) := by
        rw [h_step_hyp_57984]
        push_cast
        rw [← pow_succ', show j - 1 + 1 = j by omega]
      have h_eq_hyp_1048 : (4 : ℝ) ^ (j - 1) = (n : ℝ) := by rw [h_step_hyp_57984]; push_cast; rfl
      rw [h4, h_eq_hyp_1048] at h_le_hyp_4502
      have h_le_hyp_12796 : 160 * c * j + 2 ≤ n := le_trans (witt_subspace_le_lem_1250 c) hnj
      have log_le_fld_16 : 160 * (c : ℝ) * (j : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast h_le_hyp_12796
      have h_le_hyp_11884 : MatrixLinearNs730 ≤ (c : ℝ) := (le_abs_self MatrixLinearNs730).trans (Nat.le_ceil _)
      have h_lt_hyp_1466 : 0 ≤ logAbsDef A B :=
        Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
      have := abs_le_lem_370 log_le_fld_16 (Nat.cast_nonneg c) (Nat.cast_nonneg j) h_lt_hyp_1466 h_le_hyp_11884
        (hCs A B hd hr) h_le_hyp_4502
      linarith
    have hdvd : addOrderOf P ∣ (58).factorial * addOrderOf Q := by
      apply addOrderOf_dvd_of_nsmul_eq_zero
      rw [mul_comm, ← smul_smul, ← h_step_hyp_17932, addOrderOf_nsmul_eq_zero]
    exact (Nat.le_of_dvd (by positivity) hdvd).trans (Nat.mul_le_mul_left _ h_le_hyp_6468)

end Corollaries
