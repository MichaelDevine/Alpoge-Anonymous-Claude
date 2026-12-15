import Proofs.MatrixLinear.LMvpolyPolyCoeff
import Proofs.TensorLiouville.NMatrixLinearLe

set_option autoImplicit false
noncomputable section
namespace PureShimura.L
open Matrix Finset
variable {n : ℕ} {L : MatrixMatrixSumStruct n}

theorem polynomial_rings_eq_lem_3104 {R : Type} [CommRing R] {k u v : Fin n → R} {a b : R} (h : ad L R k *ᵥ u = a • u) (h' : ad L R k *ᵥ v = b • v) :
    ad L R k *ᵥ ad L R u *ᵥ v = (a + b) • ad L R u *ᵥ v := by
  rw [matrix_linear_eq_lem_128, h, h', matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, add_smul]

section
variable {e f k : Fin n → ℝ} (h0 : ad L ℝ e *ᵥ f = k) (h2 : ad L ℝ k *ᵥ f = (2 : ℝ)⁻¹ • f) (c2 : ad L ℝ f ^ 3 = 0)
include h0 h2 c2
theorem deriv_val_exists_of_mvpoly_poly_lem {v : Fin n → ℝ} {ν : ℝ} (v0 : v ≠ 0) (a : ad L ℝ e *ᵥ v = 0) (b : ad L ℝ k *ᵥ v = ν • v) :
    ∃ z : ℤ, (0 : ℝ) ≤ z ∧ (z : ℝ) ≤ 2 ∧ -4 * ν = z := by
  have t1 := polynomial_rings_eq_lem_3104 h2 b
  have t2 := polynomial_rings_eq_lem_3104 h2 t1
  have s1 : ad L ℝ e *ᵥ ad L ℝ f *ᵥ v = ν • v := by rw [matrix_linear_eq_lem_128, h0, a, b, mulVec_zero, add_zero]
  have s2 : ad L ℝ e *ᵥ ad L ℝ f *ᵥ ad L ℝ f *ᵥ v = (2⁻¹ + ν + ν) • ad L ℝ f *ᵥ v := by
    rw [matrix_linear_eq_lem_128, h0, s1, t1, mulVec_smul, ← add_smul]
  have witt_subspace_eq_lem_2272 : ad L ℝ e *ᵥ ad L ℝ f *ᵥ ad L ℝ f *ᵥ ad L ℝ f *ᵥ v =
      (2⁻¹ + (2⁻¹ + ν) + (2⁻¹ + ν + ν)) • ad L ℝ f *ᵥ ad L ℝ f *ᵥ v := by
    rw [matrix_linear_eq_lem_128, h0, s2, t2, mulVec_smul, ← add_smul]
  have z : ad L ℝ f *ᵥ ad L ℝ f *ᵥ ad L ℝ f *ᵥ v = 0 := by
    rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', c2, zero_mulVec]
  have := congrArg (fun u => ad L ℝ e *ᵥ ad L ℝ e *ᵥ u) witt_subspace_eq_lem_2272
  simp only [z, mulVec_zero, mulVec_smul, s2, s1] at this
  rcases smul_eq_zero.1 this.symm with h | h
  · exact ⟨2, by norm_num, by norm_num, by push_cast; linarith⟩
  rcases smul_eq_zero.1 h with h | h
  · exact ⟨1, by norm_num, by norm_num, by push_cast; linarith⟩
  · exact ⟨0, by norm_num, by norm_num, by rw [(smul_eq_zero.1 h).resolve_right v0]; simp⟩
theorem core_arithmetic_exists_lem_1350 (h1 : ad L ℝ k *ᵥ e = -(2 : ℝ)⁻¹ • e) (c1 : ad L ℝ e ^ 3 = 0) {x : Fin n → ℝ} {m : ℝ} (x0 : x ≠ 0)
    (b : ad L ℝ k *ᵥ x = (-m / 4) • x) : m ≤ 2 ∧ (∃ z : ℤ, m = z) ∧ (m < 0 → ad L ℝ e *ᵥ x ≠ 0) := by
  by_cases a1 : ad L ℝ e *ᵥ x = 0
  · obtain ⟨z, z0, matrix_linear_ne_zero_lem_38, h⟩ := deriv_val_exists_of_mvpoly_poly_lem h0 h2 c2 x0 a1 b
    exact ⟨by linarith, ⟨z, by linarith⟩, fun _ _ => by linarith⟩
  refine And.imp_right (fun h => ⟨h, fun _ => a1⟩) ?_
  by_cases a2 : ad L ℝ e *ᵥ ad L ℝ e *ᵥ x = 0
  · obtain ⟨z, z0, matrix_linear_ne_zero_lem_38, h⟩ := deriv_val_exists_of_mvpoly_poly_lem h0 h2 c2 a1 a2 (polynomial_rings_eq_lem_3104 h1 b)
    exact ⟨by linarith, z - 2, by push_cast; linarith⟩
  · obtain ⟨z, z0, matrix_linear_ne_zero_lem_38, h⟩ := deriv_val_exists_of_mvpoly_poly_lem h0 h2 c2 a2 (by rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', c1, zero_mulVec])
      (polynomial_rings_eq_lem_3104 h1 (polynomial_rings_eq_lem_3104 h1 b))
    exact ⟨by linarith, z - 4, by push_cast; linarith⟩
end

theorem sum_eq_lem_2168 {ι : Type} [Fintype ι] {u w : ι → Fin n → ℝ} (h : ∀ i j, i ≠ j → ad L ℝ (u i) *ᵥ w j = 0) :
    ad L ℝ (∑ i, u i) *ᵥ ∑ j, w j = ∑ i, ad L ℝ (u i) *ᵥ w i := by
  rw [sum_mem_lem_2116, sum_mulVec]
  refine sum_congr rfl fun i _ => ?_
  rw [mulVec_sum]
  exact sum_eq_single i (fun j _ m => h i j m.symm) fun m => (m (mem_univ i)).elim
theorem matrix_linear_exists_lem_1500 {u w z : Fin n → ℝ} (h : ad L ℝ u *ᵥ z = 0) (h' : ad L ℝ w *ᵥ z = 0) : ad L ℝ (ad L ℝ u *ᵥ w) *ᵥ z = 0 := by
  have := matrix_linear_eq_lem_128 (L := L) u w z
  rwa [h, h', mulVec_zero, mulVec_zero, add_zero, eq_comm] at this

theorem core_arithmetic_eq_lem_13940 : N.IsAbsSumExistsPred12 := by
  classical
  intro D ι _ e y hy o m x x0 hm
  have matrix_linear_eq_lem_2250 : ad D.L ℝ y ^ 3 = -ad D.L ℝ y := (connectedComponentIn_subset _ _ hy).1
  have hθ : MatrixLinearNs2814 D.L (N.mvpolyPolyDef_720 D y) := matrix_linear_eq_lem_8440 matrix_linear_eq_lem_2250
  have sq : ∀ v, N.mvpolyPolyDef_720 D y *ᵥ N.mvpolyPolyDef_720 D y *ᵥ v = v := fun v => by
    rw [mulVec_mulVec, show N.mvpolyPolyDef_720 D y * N.mvpolyPolyDef_720 D y = 1 from matrix_linear_eq_lem_4560 matrix_linear_eq_lem_2250, one_mulVec]
  obtain ⟨matrix_linear_le_lem_2040, -, core_arithmetic_le_lem_1400, core_arithmetic_le_lem_2942⟩ := o
  simp only [N.matrix_linear_le_of_matrix_lem_2] at matrix_linear_le_lem_2040 core_arithmetic_le_lem_1400 hm
  generalize N.mvpolyPolyDef_720 D y = θ at *
  have artin_galois_prop_of_ideal_lem_22 : ∀ i j, ad D.L ℝ (θ *ᵥ e i) *ᵥ θ *ᵥ e j = 0 := fun i j => by rw [← hθ.matrix_linear_le_of_matrix_lem_2, (matrix_linear_le_lem_2040 i j).1, mulVec_zero]
  have matrix_det_deriv_eq_lem_18 : ∀ i j, i ≠ j → ad D.L ℝ (θ *ᵥ e i) *ᵥ e j = 0 := fun i j h => by rw [matrix_eq_lem_1910, (matrix_linear_le_lem_2040 j i).2 h.symm, neg_zero]
  have kf' : ∀ i, ad D.L ℝ (ad D.L ℝ (θ *ᵥ e i) *ᵥ e i) *ᵥ θ *ᵥ e i = -(2 : ℝ)⁻¹ • θ *ᵥ e i := fun i => by
    rw [← mulVec_smul, ← core_arithmetic_le_lem_1400, hθ.matrix_linear_le_of_matrix_lem_2, hθ.matrix_linear_le_of_matrix_lem_2, sq]
  have matrix_linear_eq_lem_8260 : ∀ u w z : Fin D.n → ℝ, ad D.L ℝ (ad D.L ℝ u *ᵥ w) *ᵥ z = -(ad D.L ℝ (ad D.L ℝ w *ᵥ u) *ᵥ z) := fun u w z => by
    rw [matrix_eq_lem_1910 u w, matrix_linear_eq_lem_11984, neg_mulVec]
  have kf : ∀ i, ad D.L ℝ (ad D.L ℝ (e i) *ᵥ θ *ᵥ e i) *ᵥ θ *ᵥ e i = (2 : ℝ)⁻¹ • θ *ᵥ e i := fun i => by
    rw [matrix_linear_eq_lem_8260, kf', neg_smul, neg_neg]
  have h_step_hyp_7686 : ∀ i, ad D.L ℝ (ad D.L ℝ (θ *ᵥ e i) *ᵥ e i) *ᵥ e i = (2 : ℝ)⁻¹ • e i := fun i => by
    rw [matrix_linear_eq_lem_8260, core_arithmetic_le_lem_1400, neg_smul, neg_neg]
  have card_le_lem_444 : ∀ i, ad D.L ℝ (ad D.L ℝ (e i) *ᵥ θ *ᵥ e i) *ᵥ x = (-m i / 4) • x := fun i => by
    have := hm i
    rw [matrix_linear_eq_zero_lem_1314, smul_mulVec] at this
    linear_combination (norm := module) (-(4 : ℝ)⁻¹) • this
  refine ⟨?_, fun i => (core_arithmetic_exists_lem_1350 rfl (kf i) (by simpa only [sum_empty, sum_singleton, zero_add] using core_arithmetic_le_lem_2942 ∅ {i} (by simp))
    (core_arithmetic_le_lem_1400 i) (by simpa only [sum_empty, sum_singleton, add_zero] using core_arithmetic_le_lem_2942 {i} ∅ (by simp)) x0 (card_le_lem_444 i)).2⟩
  let u : ι → Fin D.n → ℝ := fun i => if 0 ≤ m i then e i else θ *ᵥ e i
  let w : ι → Fin D.n → ℝ := fun i => if 0 ≤ m i then θ *ᵥ e i else e i
  have z : ∀ i j, i ≠ j → (ad D.L ℝ (u i) *ᵥ u j = 0 ∧ ad D.L ℝ (w i) *ᵥ u j = 0) ∧
      ad D.L ℝ (u i) *ᵥ w j = 0 ∧ ad D.L ℝ (w i) *ᵥ w j = 0 := fun i j h => by
    simp only [u, w]
    split_ifs <;> simp only [(matrix_linear_le_lem_2040 i j).1, (matrix_linear_le_lem_2040 i j).2 h, artin_galois_prop_of_ideal_lem_22 i j, matrix_det_deriv_eq_lem_18 i j h, and_self]
  have d := disjoint_filter_filter_not univ univ fun i => 0 ≤ m i
  refine (core_arithmetic_exists_lem_1350 (e := ∑ i, u i) (f := ∑ i, w i) (sum_eq_lem_2168 fun i j h => (z i j h).2.1) ?_ ?_ ?_ ?_ x0 ?_).1
  · rw [sum_eq_lem_2168 fun i j h => matrix_linear_exists_lem_1500 (z i j h).2.1 (z i j h).2.2, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [u, w]
    split_ifs
    exacts [kf i, h_step_hyp_7686 i]
  · rw [sum_ite, add_comm]; exact core_arithmetic_le_lem_2942 _ _ d.symm
  · rw [sum_eq_lem_2168 fun i j h => matrix_linear_exists_lem_1500 (z i j h).1.1 (z i j h).1.2, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [u, w]
    split_ifs
    exacts [core_arithmetic_le_lem_1400 i, kf' i]
  · rw [sum_ite]; exact core_arithmetic_le_lem_2942 _ _ d
  · rw [sum_mem_lem_2116, sum_mulVec, ← sum_neg_distrib, sum_div, sum_smul]
    refine sum_congr rfl fun i _ => ?_
    simp only [u, w]
    split_ifs with h
    · rw [abs_of_nonneg h, card_le_lem_444]
    · rw [abs_of_neg (not_le.1 h), matrix_linear_eq_lem_8260, card_le_lem_444, ← neg_smul, neg_div 4 (-m i)]

end PureShimura.L
