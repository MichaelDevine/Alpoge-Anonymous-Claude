import Proofs.CoreArithmetic.WittSubspaceNs904PolynomialRingsNs2308

namespace Arithmetic2.WittSubspaceNs904.CoreArithmeticNs1218

open Matrix

theorem core_arithmetic_ne_zero_of_sum_lem {k K : Type} [Field k] [Field K] [Algebra k K] {p : ℕ} (τ : Fin p → K)
    (D₀ : Fin p → Derivation k K K) (u : Fin p → K) (hu : ∀ i, u i ≠ 0)
    (hE : ∀ (Δ : Derivation k K K) j, Δ (u j) = ∑ a, Δ (τ a) * D₀ a (u j))
    (PolynomialRingsNs280 : Fin p → Derivation k K K) (h_step_hyp_24056 : ∀ i j, PolynomialRingsNs280 i (u j) = if i = j then u j else 0) :
    ∃ D : Fin p → Derivation k K K, (∀ a b, D a (τ b) = if a = b then 1 else 0) ∧ matrixDetDerivDef D u ≠ 0 ∧
      ∀ z, matrixDetDerivDef D z = matrixDetDerivDef D u * matrixDetDerivDef PolynomialRingsNs280 z := by
  set M : Matrix (Fin p) (Fin p) K := Matrix.of fun i b => PolynomialRingsNs280 i (τ b) with hM
  set W : Matrix (Fin p) (Fin p) K := Matrix.of fun a i => D₀ a (u i) / u i with hW
  have h_step_hyp_14360 : M * W = 1 := by
    ext i j
    simp only [hM, hW, mul_apply, of_apply, one_apply]
    have := hE (PolynomialRingsNs280 i) j
    rw [h_step_hyp_24056] at this
    simp_rw [mul_div_assoc', ← Finset.sum_div, ← this]
    split_ifs with h
    · subst h; exact div_self (hu i)
    · simp
  have val_fld_3796 : W * M = 1 := _root_.mul_eq_one_comm.mp h_step_hyp_14360
  have hsum : ∀ (c : Fin p → K) x, (∑ i, c i • PolynomialRingsNs280 i : Derivation k K K) x = ∑ i, c i * PolynomialRingsNs280 i x := by
    intro c x
    rw [show ((∑ i, c i • PolynomialRingsNs280 i : Derivation k K K) : K → K) = ∑ i, c i • (PolynomialRingsNs280 i : K → K) from
      (map_sum (Derivation.coeFnAddMonoidHom : Derivation k K K →+ (K → K)) _ _).trans (by simp [Derivation.coe_smul])]
    simp [Finset.sum_apply]
  have h_step_hyp_5298 : ∀ z, matrixDetDerivDef (fun a => ∑ i, W a i • PolynomialRingsNs280 i) z = W.det * matrixDetDerivDef PolynomialRingsNs280 z := by
    intro z
    rw [matrixDetDerivDef, matrixDetDerivDef, ← det_mul]
    congr 1
    ext a j
    simp only [of_apply, hsum, mul_apply, Finset.sum_div, mul_div_assoc]
  have h_det_hyp_52 : W.det ≠ 0 := by
    intro h
    have := congrArg det val_fld_3796
    rw [det_mul, h, zero_mul, det_one] at this
    exact zero_ne_one this
  have h_step_hyp_53842 : matrixDetDerivDef PolynomialRingsNs280 u = 1 := by
    rw [matrixDetDerivDef]
    convert det_one (n := Fin p) (R := K)
    ext i j
    simp only [of_apply, h_step_hyp_24056, one_apply]
    split_ifs with h
    · subst h; exact div_self (hu i)
    · simp
  refine ⟨fun a => ∑ i, W a i • PolynomialRingsNs280 i, ?_, ?_, ?_⟩
  · intro a b
    have := congrFun (congrFun val_fld_3796 a) b
    simp only [mul_apply, one_apply, hM, of_apply] at this
    simp only [hsum]
    exact this
  · rw [h_step_hyp_5298, h_step_hyp_53842, mul_one]; exact h_det_hyp_52
  · intro z
    rw [h_step_hyp_5298, h_step_hyp_5298, h_step_hyp_53842, mul_one]

theorem sum_mem_of_matrix_det_lem_6 {L : Type} [Field L] (h_step_hyp_46056 : ValuationSubring L) {p : ℕ} (Y : Finset L)
    (g : L → Fin p → L) (h : ∃ u : Fin p → L, (∀ i, u i ∈ Y) ∧ (Matrix.of fun a i => g (u i) a).det ≠ 0) :
    ∃ u : Fin p → L, (∀ i, u i ∈ Y) ∧ (Matrix.of fun a i => g (u i) a).det ≠ 0 ∧
      ∀ y ∈ Y, ∃ e : Fin p → L, (∀ i, e i ∈ h_step_hyp_46056) ∧ g y = ∑ i, e i • g (u i) := by
  classical
  set G : (Fin p → L) → L := fun u => (Matrix.of fun a i => g (u i) a).det with hG
  set U := (Fintype.piFinset fun _ : Fin p => Y).filter fun u => G u ≠ 0 with hU
  have coeff_ne_zero_of_val_lem : U.Nonempty := by
    obtain ⟨u, hu, hd⟩ := h
    exact ⟨u, by simp [hU, Fintype.mem_piFinset, hu, hG, hd]⟩
  obtain ⟨u, h_eq_hyp_4496, hmax⟩ := U.exists_max_image (fun u => h_step_hyp_46056.valuation (G u)) coeff_ne_zero_of_val_lem
  simp only [hU, Finset.mem_filter, Fintype.mem_piFinset] at h_eq_hyp_4496
  obtain ⟨h_le_hyp_5066, hu0⟩ := h_eq_hyp_4496
  refine ⟨u, h_le_hyp_5066, hu0, fun y hy => ?_⟩
  set A : Matrix (Fin p) (Fin p) L := Matrix.of fun a i => g (u i) a with hA
  refine ⟨fun i => A.cramer (g y) i / A.det, fun i => ?_, ?_⟩
  · rw [← h_step_hyp_46056.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (by simpa [hG] using hu0)))]
    have hc : A.cramer (g y) i = G (Function.update u i y) := by
      rw [cramer_apply, hG]
      congr 1
      ext a j
      by_cases hj : j = i
      · subst hj; simp [hA]
      · simp [hA, updateCol_ne hj, Function.update_of_ne hj]
    rw [hc]
    by_cases h0 : G (Function.update u i y) = 0
    · rw [h0, map_zero]; exact zero_le
    · apply hmax
      simp only [hU, Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun j => ?_, h0⟩
      by_cases hj : j = i
      · subst hj; simpa using hy
      · simpa [Function.update_of_ne hj] using h_le_hyp_5066 j
  · have h_cont_hyp_126 := mulVec_cramer A (g y)
    ext a
    have := congrFun h_cont_hyp_126 a
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hA, of_apply] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hd : A.det ≠ 0 := by simpa [hG] using hu0
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, eq_div_iff hd, mul_comm]
    rw [hA] at hd ⊢
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem det_val_lt_of_matrix_lem {K : Type} [Field K] [CharZero K] (O : ValuationSubring K) (hQ : ∀ q : ℚ, (q : K) ∈ O) {p : ℕ}
    (A : Matrix (Fin p) (Fin p) K) (hA : ∀ i j, A i j ∈ O) (q : Fin p → ℚ) (hq : q ≠ 0)
    (h : ∀ j, O.valuation (∑ i, (q i : K) * A i j) < 1) : O.valuation A.det < 1 := by
  classical
  set π := IsLocalRing.residue O
  set A' : Matrix (Fin p) (Fin p) O := Matrix.of fun i j => ⟨A i j, hA i j⟩ with hA'
  have diff_det_eq_of_matrix_lem_6 : (A'.det : K) = A.det := by
    rw [show A = A'.map (O.subtype) by ext i j; simp [hA']]
    simpa using (RingHom.map_det O.subtype A')
  set q' : Fin p → IsLocalRing.ResidueField O := fun i => π ⟨q i, hQ (q i)⟩ with hq'
  have polynomial_rings_eq_lem_1442 : q' ≠ 0 := by
    intro h0
    apply hq
    ext i
    have h1 := congrFun h0 i
    simp only [hq', Pi.zero_apply] at h1
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h1
    by_contra hi
    have hi' : (q i : K) ≠ 0 := Rat.cast_ne_zero.mpr hi
    apply h1
    refine IsUnit.of_mul_eq_one (⟨((q i)⁻¹ : ℚ), hQ _⟩ : O) ?_
    ext
    show (q i : K) * (((q i)⁻¹ : ℚ) : K) = 1
    rw [Rat.cast_inv, mul_inv_cancel₀ hi']
  have hB : q' ᵥ* A'.map π = 0 := by
    ext j
    simp only [vecMul, dotProduct, map_apply, Pi.zero_apply, hq']
    simp_rw [← map_mul]
    rw [← map_sum, IsLocalRing.residue_eq_zero_iff]
    rw [ValuationSubring.valuation_lt_one_iff]
    convert h j using 2
    simp [hA']
  have hd : (A'.map π).det = 0 := Matrix.exists_vecMul_eq_zero_iff.mp ⟨q', polynomial_rings_eq_lem_1442, hB⟩
  have h0 : π A'.det = 0 := by rw [RingHom.map_det]; exact hd
  rw [IsLocalRing.residue_eq_zero_iff] at h0
  rw [← diff_det_eq_of_matrix_lem_6]
  exact (ValuationSubring.valuation_lt_one_iff O _).mp h0

theorem det_card_mem_of_submodule_matrix_lem {K : Type} [Field K] (O : ValuationSubring K) {p : ℕ} (A : Matrix (Fin p) (Fin p) K)
    (hA : ∀ i j, A i j ∈ O) : A.det ∈ O := by
  set A' : Matrix (Fin p) (Fin p) O := Matrix.of fun i j => ⟨A i j, hA i j⟩ with hA'
  have : A = A'.map O.subtype := by ext i j; simp [hA']
  rw [this, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (A'.det).2

end Arithmetic2.WittSubspaceNs904.CoreArithmeticNs1218
