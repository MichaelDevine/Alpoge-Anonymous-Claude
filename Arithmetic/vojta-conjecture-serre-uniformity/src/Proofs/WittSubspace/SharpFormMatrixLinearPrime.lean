module
public import Proofs.WittSubspace.SharpFormWittSubspaceNs514

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open Matrix Arithmetic2.One Arithmetic2.V.MatrixLinearNs1664

namespace WittSubspaceNs350

theorem matrix_linear_prop_of_prime_lem_24 {ι ι' : Type} {w : Option Nat.Primes} {ε : ℝ} {x u : ι' → ℚ} (j : ι → ι')
    (h : WittSubspaceNs514 w ε x u) : WittSubspaceNs514 w ε (x ∘ j) (u ∘ j) := by
  cases w with
  | none => exact fun l => h (j l)
  | some q =>
    obtain ⟨c, hc, hl⟩ := h
    exact ⟨c, hc, fun l => hl (j l)⟩

theorem padic_norm_prime_abs_eq_lem (witt_subspace_eq_of_mvpoly_poly_lem_350 : MatrixLinearNs12.WittSubspaceNs188) (w : Option Nat.Primes) (a b : ℚ) :
    padicNormAbsPrimeDef w (a * b) = padicNormAbsPrimeDef w a * padicNormAbsPrimeDef w b := by
  rw [← witt_subspace_eq_of_mvpoly_poly_lem_350.1, ← witt_subspace_eq_of_mvpoly_poly_lem_350.1, ← witt_subspace_eq_of_mvpoly_poly_lem_350.1, map_mul]

theorem prime_abs_lt_lem_8 (witt_subspace_eq_of_mvpoly_poly_lem_350 : MatrixLinearNs12.WittSubspaceNs188) (w : Option Nat.Primes) {a : ℚ} (ha : a ≠ 0) : 0 < padicNormAbsPrimeDef w a := by
  rw [← witt_subspace_eq_of_mvpoly_poly_lem_350.1]
  exact (MatrixLinearNs12.norm_iff_lem w).pos ha

theorem padic_norm_prime_abs_lt_lem (w : Option Nat.Primes) : padicNormAbsPrimeDef w 1 = 1 := by
  cases w <;> simp [padicNormAbsPrimeDef]

theorem witt_subspace_prop_of_matrix_det_lem_10 (witt_subspace_eq_of_mvpoly_poly_lem_350 : MatrixLinearNs12.WittSubspaceNs188) {ι ι' κ κ' β β' : Type} [Fintype κ] [Fintype κ'] [Fintype β]
    [Fintype β'] [DecidableEq β] [DecidableEq β'] (x' : ι' → ℚ) (j : ι → ι') (V : Matrix κ ι ℚ)
    (U : Matrix β ι ℚ) (V' : Matrix κ' ι' ℚ) (U' : Matrix β' ι' ℚ) (P : Matrix κ' κ ℚ) (Q : Matrix β' κ ℚ)
    (R : Matrix β' β' ℚ) (e : β' ≃ β) {G G' : ℝ} (hG : G' ≤ G) (hV : V'.submatrix id j = P * V)
    (hU : U'.submatrix id j = Q * V + R * U.submatrix e id) (hR : R.det ≠ 0) (h : MatrixLinearAlgebraNs2 (x' ∘ j) V U G) :
    MatrixLinearAlgebraNs2 x' V' U' G' := by
  obtain ⟨o, ho, h_ne_zero_hyp_1506, hC⟩ := h
  obtain ⟨hfin, hsum, -⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350.2.2 R.det hR
  refine ⟨fun w => o w + Real.log (padicNormAbsPrimeDef w R.det), (ho.union hfin).subset (Function.support_add _ _), ?_, ?_⟩
  · rw [finsum_add_distrib ho hfin, hsum, add_zero]
    linarith
  intro w C' C hball
  have hM : (C' * V' + C * U').submatrix id j = (C' * P + C * Q) * V + (C * R) * U.submatrix e id := by
    have h1 : (C' * V' + C * U').submatrix id j = C' * V'.submatrix id j + C * U'.submatrix id j := rfl
    rw [h1, hV, hU]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  have hE : (C * R).submatrix e.symm e.symm * U = ((C * R) * U.submatrix e id).submatrix e.symm id := by
    rw [← submatrix_mul_equiv (C * R) (U.submatrix e id) e.symm e.symm id]
    congr 1
    ext b l
    simp
  have key : ∀ b, WittSubspaceNs514 w 1 (x' ∘ j)
      (((C' * P + C * Q).submatrix e.symm id * V + (C * R).submatrix e.symm e.symm * U) b) := by
    intro b
    have hb := matrix_linear_prop_of_prime_lem_24 j (hball (e.symm b))
    have artin_galois_le_lem_3434 : ((C' * P + C * Q).submatrix e.symm id * V + (C * R).submatrix e.symm e.symm * U) b =
        (C' * V' + C * U') (e.symm b) ∘ j := by
      rw [hE]
      change (((C' * P + C * Q) * V + (C * R) * U.submatrix e id).submatrix e.symm id) b = _
      rw [← hM]
      rfl
    rw [artin_galois_le_lem_3434]
    exact hb
  have diff_det_eq_of_matrix_lem_6 := hC w _ _ key
  rw [det_submatrix_equiv_self, det_mul, padic_norm_prime_abs_eq_lem witt_subspace_eq_of_mvpoly_poly_lem_350] at diff_det_eq_of_matrix_lem_6
  have hpos := prime_abs_lt_lem_8 witt_subspace_eq_of_mvpoly_poly_lem_350 w hR
  rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hpos, ← div_eq_mul_inv, le_div_iff₀ hpos]
  exact diff_det_eq_of_matrix_lem_6

theorem witt_subspace_iff_of_matrix_lem {ι κ : Type} [Fintype κ] [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (G : ℝ) :
    MatrixLinearAlgebraNs2 x V (matrixDef_270 ι) G ↔ G ≤ 0 := by
  constructor
  · rintro ⟨o, ho, hG, hC⟩
    have hle : ∀ w, o w ≤ 0 := fun w => by
      have h1 := hC w 0 1 (fun a => a.elim)
      rw [det_isEmpty, padic_norm_prime_abs_lt_lem, Real.one_le_exp_iff] at h1
      linarith
    rw [finsum_eq_sum_of_support_subset o ho.coe_toFinset.symm.subset] at hG
    exact hG.trans (Finset.sum_nonpos fun w _ => hle w)
  · intro hG
    refine ⟨0, by simp, by simpa using hG, fun w C' C _ => ?_⟩
    rw [det_isEmpty, padic_norm_prime_abs_lt_lem]
    simp

theorem witt_subspace_prop_of_matrix_lem_26 {ι κ : Type} [Fintype κ] [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (G : ℝ)
    (h : MatrixLinearAlgebraNs2 x (matrixDef_270 ι) V G) : IsInfPlaceFinPlaceFinrankExistsPred4 x V G := by
  obtain ⟨o, ho, hG, hC⟩ := h
  have hfin : (Function.support fun q : Nat.Primes => o (some q)).Finite :=
    ho.preimage (Option.some_injective _).injOn
  have diff_on_diff_exists_lem_8 : ∀ q : Nat.Primes, 0 < Real.log (q : ℕ) := fun q =>
    Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hrows : ∀ (C : Matrix κ κ ℚ) a, ((0 : Matrix κ Empty ℚ) * matrixDef_270 ι + C * V) a = (C * V) a := by
    intro C a
    simp
  refine ⟨hfin.toFinset, fun q => o (some q) / Real.log (q : ℕ), o none, fun q hq => ?_, ?_,
    fun C val_fld_5594 => ⟨fun q hq => ?_, fun hq => ?_⟩⟩
  · simp only [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hq
    simp [hq]
  · rw [finsum_option hfin] at hG
    rw [Finset.sum_congr rfl fun q _ => div_mul_cancel₀ _ (diff_on_diff_exists_lem_8 q).ne',
      ← finsum_eq_sum_of_support_subset _ hfin.coe_toFinset.symm.subset]
    linarith
  · have : Fact (q : ℕ).Prime := ⟨q.2⟩
    have h1 := hC (some q) 0 C fun a => by rw [hrows]; exact hq a
    change ((padicNorm q C.det : ℚ) : ℝ) ≤ _ at h1
    rw [padicNorm.eq_zpow_of_nonzero val_fld_5594, Rat.cast_zpow, Rat.cast_natCast] at h1
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
    have h2 := Real.log_le_log (zpow_pos polynomial_rings_eq_lem_1442 _) h1
    rw [Real.log_zpow, Real.log_exp] at h2
    rw [div_le_iff₀ (diff_on_diff_exists_lem_8 q)]
    push_cast at h2
    linarith
  · have h1 := hC none 0 C fun a l => by
      rw [hrows]
      change |(((C * V) a l / x l : ℚ) : ℝ)| ≤ 1
      exact_mod_cast hq a l
    change |((C.det : ℚ) : ℝ)| ≤ _ at h1
    have hpos : 0 < |((C.det : ℚ) : ℝ)| := abs_pos.2 (by exact_mod_cast val_fld_5594)
    have h2 := Real.log_le_log hpos h1
    rw [Real.log_exp] at h2
    linarith

end WittSubspaceNs350

open WittSubspaceNs350 in
theorem witt_subspace_eq_lem_3218 : WittSubspaceNs350 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350
  refine ⟨?_, fun ι κ _ _ x V G => ⟨witt_subspace_iff_of_matrix_lem x V G, witt_subspace_prop_of_matrix_lem_26 x V G⟩⟩
  intro ι ι' κ κ' β β' _ _ _ _ _ _ x' j V U V' U' P Q R e G G' hG hV hU hR h
  exact witt_subspace_prop_of_matrix_det_lem_10 witt_subspace_eq_of_mvpoly_poly_lem_350 x' j V U V' U' P Q R e hG hV hU hR h

end Arithmetic2.V.SharpForm
