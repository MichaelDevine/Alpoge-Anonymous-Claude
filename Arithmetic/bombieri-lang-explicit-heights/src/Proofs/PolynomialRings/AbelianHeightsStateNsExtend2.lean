import Proofs.AbelianHeights.AbelianHeightsStateNsStateSubmoduleMem284

namespace Arithmetic2.AbelianHeightsStateNs

open MvPolynomial WittSubspaceNs424

namespace PolynomialRingsNs2122

variable {τ F : Type} [Fintype τ] [DecidableEq τ] [Field F]

def extend_2 (D : Finset τ) (u : D → F) (l : τ) : F := if h : l ∈ D then u ⟨l, h⟩ else 0

theorem matrix_eq_of_mvpoly_poly_lem_4 (x : τ → F) (D : Finset τ) (P : τ → MvPolynomial τ ℤ) (u : D → F) (i : D) :
    (Matrix.mulVec (Matrix.of fun i j : D => aeval x (pderiv j.1 (P i.1))) u) i =
      ∑ l, aeval x (pderiv l (P i.1)) * extend_2 D u l := by
  rw [← Finset.sum_subset (Finset.subset_univ D) (fun l _ hl => by simp [extend_2, hl]),
    ← Finset.sum_coe_sort D]
  simp [Matrix.mulVec, dotProduct, extend_2]

theorem matrix_det_ne_zero_of_mvpoly_poly_lem_8 (x : τ → F) (D : Finset τ) (P : τ → MvPolynomial τ ℤ)
    (h : ∀ w : τ → F, (∀ l ∉ D, w l = 0) → (∀ i ∈ D, ∑ l, aeval x (pderiv l (P i)) * w l = 0) → w = 0) :
    (Matrix.of fun i j : D => aeval x (pderiv j.1 (P i.1))).det ≠ 0 := by
  intro diff_det_eq_of_matrix_lem_6
  obtain ⟨u, hu, h_det_hyp_42⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr diff_det_eq_of_matrix_lem_6
  apply hu
  have hw := h (extend_2 D u) (fun l hl => by simp [extend_2, hl]) (fun i hi => by
    rw [← matrix_eq_of_mvpoly_poly_lem_4 x D P u ⟨i, hi⟩, h_det_hyp_42]; rfl)
  funext j
  simpa [extend_2] using congrFun hw j.1

theorem core_arithmetic_eq_zero_of_det_deg_lem (x : τ → F) (D : Finset τ) (P : τ → MvPolynomial τ ℤ)
    (diff_det_eq_of_matrix_lem_6 : (Matrix.of fun i j : D => aeval x (pderiv j.1 (P i.1))).det ≠ 0) (w : τ → F)
    (hw0 : ∀ l ∉ D, w l = 0) (artin_galois_le_lem_3434 : ∀ i ∈ D, ∑ l, aeval x (pderiv l (P i)) * w l = 0) : w = 0 := by
  have schemes_curves_eq_lem_3492 : extend_2 D (fun j => w j.1) = w := by
    funext l
    by_cases hl : l ∈ D <;> simp [extend_2, hl, hw0]
  have hM : Matrix.mulVec (Matrix.of fun i j : D => aeval x (pderiv j.1 (P i.1))) (fun j : D => w j.1) = 0 := by
    funext i
    rw [matrix_eq_of_mvpoly_poly_lem_4, schemes_curves_eq_lem_3492]
    exact artin_galois_le_lem_3434 i.1 i.2
  by_contra coeff_ne_zero_of_val_lem
  apply diff_det_eq_of_matrix_lem_6
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun j => w j.1, fun h0 => coeff_ne_zero_of_val_lem ?_, hM⟩
  rw [← schemes_curves_eq_lem_3492, h0]
  funext l
  simp [extend_2]

omit [Fintype τ] [DecidableEq τ] in
theorem core_arithmetic_le_lem_6308 {β : τ → Bool} {n n' : ℕ} {G : MvPolynomial τ ℤ} (h : ConvexMeasurePermNs β n G) (hn : n ≤ n') :
    ConvexMeasurePermNs β n' G :=
  ⟨h.1, h.2.1.trans hn, fun α => (h.2.2 α).trans hn⟩

end PolynomialRingsNs2122

open PolynomialRingsNs2122 in
theorem deriv_eq_lem_842 : PolynomialRingsNs2122 := by
  intro τ F _ _ _ β x n n' S v H s core_arithmetic_eq_lem_15176 hn hH hx hs hderiv hbase
  have hvs := core_arithmetic_eq_lem_15176 s hs
  have coeff_ne_zero_of_val_lem : ∀ l ∈ S.D, l ≠ s := fun l hl h => hs (h ▸ hl)
  refine ⟨⟨insert s S.D, Function.update S.R s H, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · simpa using hH
    · rw [Function.update_of_ne (coeff_ne_zero_of_val_lem l hl)]
      exact core_arithmetic_le_lem_6308 (S.small l hl) hn
  · intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · simpa using hx
    · rw [Function.update_of_ne (coeff_ne_zero_of_val_lem l hl)]
      exact S.zero l hl
  · apply matrix_det_ne_zero_of_mvpoly_poly_lem_8
    intro w hw0 artin_galois_le_lem_3434
    have hw' : (fun l => w l - w s * v s l) = 0 := by
      refine core_arithmetic_eq_zero_of_det_deg_lem x S.D S.R S.jacobian _ (fun l hl => ?_) (fun i hi => ?_)
      · by_cases hls : l = s
        · subst hls
          simp [hvs.1 l hs]
        · have hl' : l ∉ insert s S.D := by simp [hls, hl]
          simp [hw0 l hl', hvs.1 l hl, Ne.symm hls]
      · have h1 := artin_galois_le_lem_3434 i (Finset.mem_insert_of_mem hi)
        rw [Function.update_of_ne (coeff_ne_zero_of_val_lem i hi)] at h1
        have h2 := hvs.2 i hi
        simp only [mul_sub, Finset.sum_sub_distrib, h1, zero_sub, neg_eq_zero]
        rw [show ∑ l, aeval x (pderiv l (S.R i)) * (w s * v s l) =
            w s * ∑ l, v s l * aeval x (pderiv l (S.R i)) by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring, h2, mul_zero]
    have hw : ∀ l, w l = w s * v s l := fun l => sub_eq_zero.mp (congrFun hw' l)
    have hs0 : w s = 0 := by
      have h1 := artin_galois_le_lem_3434 s (Finset.mem_insert_self s S.D)
      simp only [Function.update_self] at h1
      have h2 : w s * ∑ l, v s l * aeval x (pderiv l H) = 0 := by
        rw [← h1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [hw l]; ring
      exact (mul_eq_zero.mp h2).resolve_right hderiv
    funext l
    rw [hw l, hs0, zero_mul]
    rfl
  · intro l hl hβ l' hl'
    rcases Finset.mem_insert.mp hl with rfl | hl
    · simp only [Function.update_self] at hl'
      exact hbase hβ l' hl'
    · rw [Function.update_of_ne (coeff_ne_zero_of_val_lem l hl)] at hl'
      exact S.base l hl hβ l' hl'

end Arithmetic2.AbelianHeightsStateNs
