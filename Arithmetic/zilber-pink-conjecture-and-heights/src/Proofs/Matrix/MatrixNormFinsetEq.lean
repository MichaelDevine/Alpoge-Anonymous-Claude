import Proofs.Matrix.MatrixDetTraceEq3
import Proofs.Matrix.MatrixDetComplex32

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.L
open Matrix Finset
variable {n : ℕ} {L : MatrixSumStruct n}

theorem aux_lem_14003 {R : Type} [CommRing R] {k u v : Fin n → R} {a b : R} (h : ad L R k *ᵥ u = a • u) (h' : ad L R k *ᵥ v = b • v) :
    ad L R k *ᵥ ad L R u *ᵥ v = (a + b) • ad L R u *ᵥ v := by
  rw [aux_sym_211, h, h', aux_sym_8511, smul_mulVec, mulVec_smul, add_smul]

section
variable {e f k : Fin n → ℝ} (h0 : ad L ℝ e *ᵥ f = k) (h2 : ad L ℝ k *ᵥ f = (2 : ℝ)⁻¹ • f) (c2 : ad L ℝ f ^ 3 = 0)
include h0 h2 c2
theorem aux_sym_168 {v : Fin n → ℝ} {ν : ℝ} (v0 : v ≠ 0) (a : ad L ℝ e *ᵥ v = 0) (b : ad L ℝ k *ᵥ v = ν • v) :
    ∃ z : ℤ, (0 : ℝ) ≤ z ∧ (z : ℝ) ≤ 2 ∧ -4 * ν = z := by
  have t1 := aux_lem_14003 h2 b
  have t2 := aux_lem_14003 h2 t1
  have s1 : ad L ℝ e *ᵥ ad L ℝ f *ᵥ v = ν • v := by rw [aux_sym_211, h0, a, b, mulVec_zero, add_zero]
  have s2 : ad L ℝ e *ᵥ ad L ℝ f *ᵥ ad L ℝ f *ᵥ v = (2⁻¹ + ν + ν) • ad L ℝ f *ᵥ v := by
    rw [aux_sym_211, h0, s1, t1, mulVec_smul, ← add_smul]
  have aux_sym_7098 : ad L ℝ e *ᵥ ad L ℝ f *ᵥ ad L ℝ f *ᵥ ad L ℝ f *ᵥ v =
      (2⁻¹ + (2⁻¹ + ν) + (2⁻¹ + ν + ν)) • ad L ℝ f *ᵥ ad L ℝ f *ᵥ v := by
    rw [aux_sym_211, h0, s2, t2, mulVec_smul, ← add_smul]
  have z : ad L ℝ f *ᵥ ad L ℝ f *ᵥ ad L ℝ f *ᵥ v = 0 := by
    rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', c2, zero_mulVec]
  have := congrArg (fun u => ad L ℝ e *ᵥ ad L ℝ e *ᵥ u) aux_sym_7098
  simp only [z, mulVec_zero, mulVec_smul, s2, s1] at this
  rcases smul_eq_zero.1 this.symm with h | h
  · exact ⟨2, by norm_num, by norm_num, by push_cast; linarith⟩
  rcases smul_eq_zero.1 h with h | h
  · exact ⟨1, by norm_num, by norm_num, by push_cast; linarith⟩
  · exact ⟨0, by norm_num, by norm_num, by rw [(smul_eq_zero.1 h).resolve_right v0]; simp⟩
theorem aux_ne_zero_lem_1155 (h1 : ad L ℝ k *ᵥ e = -(2 : ℝ)⁻¹ • e) (c1 : ad L ℝ e ^ 3 = 0) {x : Fin n → ℝ} {m : ℝ} (x0 : x ≠ 0)
    (b : ad L ℝ k *ᵥ x = (-m / 4) • x) : m ≤ 2 ∧ (∃ z : ℤ, m = z) ∧ (m < 0 → ad L ℝ e *ᵥ x ≠ 0) := by
  by_cases a1 : ad L ℝ e *ᵥ x = 0
  · obtain ⟨z, z0, aux_sym_619, h⟩ := aux_sym_168 h0 h2 c2 x0 a1 b
    exact ⟨by linarith, ⟨z, by linarith⟩, fun _ _ => by linarith⟩
  refine And.imp_right (fun h => ⟨h, fun _ => a1⟩) ?_
  by_cases a2 : ad L ℝ e *ᵥ ad L ℝ e *ᵥ x = 0
  · obtain ⟨z, z0, aux_sym_619, h⟩ := aux_sym_168 h0 h2 c2 a1 a2 (aux_lem_14003 h1 b)
    exact ⟨by linarith, z - 2, by push_cast; linarith⟩
  · obtain ⟨z, z0, aux_sym_619, h⟩ := aux_sym_168 h0 h2 c2 a2 (by rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', c1, zero_mulVec])
      (aux_lem_14003 h1 (aux_lem_14003 h1 b))
    exact ⟨by linarith, z - 4, by push_cast; linarith⟩
end

theorem sum_eq_lem_772 {ι : Type} [Fintype ι] {u w : ι → Fin n → ℝ} (h : ∀ i j, i ≠ j → ad L ℝ (u i) *ᵥ w j = 0) :
    ad L ℝ (∑ i, u i) *ᵥ ∑ j, w j = ∑ i, ad L ℝ (u i) *ᵥ w i := by
  rw [sum_eq_of_finset_lem_161, sum_mulVec]
  refine sum_congr rfl fun i _ => ?_
  rw [mulVec_sum]
  exact sum_eq_single i (fun j _ m => h i j m.symm) fun m => (m (mem_univ i)).elim
theorem aux_lem_33066 {u w z : Fin n → ℝ} (h : ad L ℝ u *ᵥ z = 0) (h' : ad L ℝ w *ᵥ z = 0) : ad L ℝ (ad L ℝ u *ᵥ w) *ᵥ z = 0 := by
  have := aux_sym_211 (L := L) u w z
  rwa [h, h', mulVec_zero, mulVec_zero, add_zero, eq_comm] at this

theorem aux_lem_18016 : N.sumDef_87 := by
  classical
  intro D ι _ e y hy o m x x0 hm
  have aux_sym_1945 : ad D.L ℝ y ^ 3 = -ad D.L ℝ y := (connectedComponentIn_subset _ _ hy).1
  have hθ : aux_sym_10576 D.L (N.aux_sym_5344 D y) := aux_lem_19859 aux_sym_1945
  have sq : ∀ v, N.aux_sym_5344 D y *ᵥ N.aux_sym_5344 D y *ᵥ v = v := fun v => by
    rw [mulVec_mulVec, show N.aux_sym_5344 D y * N.aux_sym_5344 D y = 1 from aux_eq_lem_5418 aux_sym_1945, one_mulVec]
  obtain ⟨aux_sym_9003, -, aux_sym_2337, aux_sym_4882⟩ := o
  simp only [N.aux_sym_1028] at aux_sym_9003 aux_sym_2337 hm
  generalize N.aux_sym_5344 D y = θ at *
  have aux_sym_5926 : ∀ i j, ad D.L ℝ (θ *ᵥ e i) *ᵥ θ *ᵥ e j = 0 := fun i j => by rw [← hθ.aux_sym_1028, (aux_sym_9003 i j).1, mulVec_zero]
  have aux_sym_7073 : ∀ i j, i ≠ j → ad D.L ℝ (θ *ᵥ e i) *ᵥ e j = 0 := fun i j h => by rw [aux_eq_lem_10312, (aux_sym_9003 j i).2 h.symm, neg_zero]
  have kf' : ∀ i, ad D.L ℝ (ad D.L ℝ (θ *ᵥ e i) *ᵥ e i) *ᵥ θ *ᵥ e i = -(2 : ℝ)⁻¹ • θ *ᵥ e i := fun i => by
    rw [← mulVec_smul, ← aux_sym_2337, hθ.aux_sym_1028, hθ.aux_sym_1028, sq]
  have aux_sym_6568 : ∀ u w z : Fin D.n → ℝ, ad D.L ℝ (ad D.L ℝ u *ᵥ w) *ᵥ z = -(ad D.L ℝ (ad D.L ℝ w *ᵥ u) *ᵥ z) := fun u w z => by
    rw [aux_eq_lem_10312 u w, aux_eq_lem_14178, neg_mulVec]
  have kf : ∀ i, ad D.L ℝ (ad D.L ℝ (e i) *ᵥ θ *ᵥ e i) *ᵥ θ *ᵥ e i = (2 : ℝ)⁻¹ • θ *ᵥ e i := fun i => by
    rw [aux_sym_6568, kf', neg_smul, neg_neg]
  have h_step_6752 : ∀ i, ad D.L ℝ (ad D.L ℝ (θ *ᵥ e i) *ᵥ e i) *ᵥ e i = (2 : ℝ)⁻¹ • e i := fun i => by
    rw [aux_sym_6568, aux_sym_2337, neg_smul, neg_neg]
  have aux_sym_4128 : ∀ i, ad D.L ℝ (ad D.L ℝ (e i) *ᵥ θ *ᵥ e i) *ᵥ x = (-m i / 4) • x := fun i => by
    have := hm i
    rw [aux_sym_8511, smul_mulVec] at this
    linear_combination (norm := module) (-(4 : ℝ)⁻¹) • this
  refine ⟨?_, fun i => (aux_ne_zero_lem_1155 rfl (kf i) (by simpa only [sum_empty, sum_singleton, zero_add] using aux_sym_4882 ∅ {i} (by simp))
    (aux_sym_2337 i) (by simpa only [sum_empty, sum_singleton, add_zero] using aux_sym_4882 {i} ∅ (by simp)) x0 (aux_sym_4128 i)).2⟩
  let u : ι → Fin D.n → ℝ := fun i => if 0 ≤ m i then e i else θ *ᵥ e i
  let w : ι → Fin D.n → ℝ := fun i => if 0 ≤ m i then θ *ᵥ e i else e i
  have z : ∀ i j, i ≠ j → (ad D.L ℝ (u i) *ᵥ u j = 0 ∧ ad D.L ℝ (w i) *ᵥ u j = 0) ∧
      ad D.L ℝ (u i) *ᵥ w j = 0 ∧ ad D.L ℝ (w i) *ᵥ w j = 0 := fun i j h => by
    simp only [u, w]
    split_ifs <;> simp only [(aux_sym_9003 i j).1, (aux_sym_9003 i j).2 h, aux_sym_5926 i j, aux_sym_7073 i j h, and_self]
  have d := disjoint_filter_filter_not univ univ fun i => 0 ≤ m i
  refine (aux_ne_zero_lem_1155 (e := ∑ i, u i) (f := ∑ i, w i) (sum_eq_lem_772 fun i j h => (z i j h).2.1) ?_ ?_ ?_ ?_ x0 ?_).1
  · rw [sum_eq_lem_772 fun i j h => aux_lem_33066 (z i j h).2.1 (z i j h).2.2, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [u, w]
    split_ifs
    exacts [kf i, h_step_6752 i]
  · rw [sum_ite, add_comm]; exact aux_sym_4882 _ _ d.symm
  · rw [sum_eq_lem_772 fun i j h => aux_lem_33066 (z i j h).1.1 (z i j h).1.2, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [u, w]
    split_ifs
    exacts [aux_sym_2337 i, kf' i]
  · rw [sum_ite]; exact aux_sym_4882 _ _ d
  · rw [sum_eq_of_finset_lem_161, sum_mulVec, ← sum_neg_distrib, sum_div, sum_smul]
    refine sum_congr rfl fun i _ => ?_
    simp only [u, w]
    split_ifs with h
    · rw [abs_of_nonneg h, aux_sym_4128]
    · rw [abs_of_neg (not_le.1 h), aux_sym_6568, aux_sym_4128, ← neg_smul, neg_div 4 (-m i)]

end aux_sym_6671.L
