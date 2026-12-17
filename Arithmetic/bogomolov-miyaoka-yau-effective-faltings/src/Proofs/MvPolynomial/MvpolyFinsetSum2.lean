import Proofs.MvPolynomial.MvpolyFinsetCoeff15

open scoped BigOperators
namespace aux_sym_5167.Flat.AuxNs21
open MvPolynomial AuxNs4990

theorem aux_lem_21388 : AuxNs4990 := by
  intro r T k f hT hk
  obtain ⟨M, h_step_14710⟩ : ∃ M, (r + 1) ^ 3 = M := ⟨_, rfl⟩
  have hM : 1 ≤ M := h_step_14710 ▸ Nat.one_le_pow _ _ (Nat.succ_pos r)
  have aux_sym_4289 : auxDef_11620 r = 8 * M := by rw [← h_step_14710]; rfl
  have hN : 50 * (T * auxDef_11620 r) ≤ k := by rw [← mul_assoc]; exact hk
  rw [aux_sym_4289] at hk
  have h_step_42571 : 400 * (T * M) ≤ k := by linarith
  have h_step_9608 : M ≤ T * M := Nat.le_mul_of_pos_left M hT
  have h_step_24474 : 400 * M ≤ k := by linarith
  have wall : ∀ (g : aux_sym_371 r) (i : Fin 5), 0 < g.aux_sym_257 i ∧ g.aux_sym_257 i ≤ 41 * M := fun g i => by
    rw [← h_step_14710]; exact aux_le_lem_5391 g i
  have aux_sym_8032 : ∀ s, f.auxDef_5871 s ≤ 41 * M := fun s => by rw [← h_step_14710]; exact aux_le_lem_5338 f s
  have aux_sym_8077 : f.e ≤ M := by rw [← h_step_14710]; exact (aux_le_lem_5699 f).2
  have h_step_7435 : f.k ≤ M := by rw [← h_step_14710]; exact aux_le_lem_806 f
  have aux_sym_2416 := wall f 2
  obtain ⟨u1, aux_sym_8753, aux_sym_10939⟩ := aux_lem_12170 f
  obtain ⟨s1, s2, aux_sym_7098⟩ := mvpoly_le_lem_310 f
  obtain ⟨t1, t2, aux_sym_9222⟩ := mvpoly_le_lem_81 f
  obtain ⟨aux_sym_2778, y2, h_step_28263⟩ := mvpoly_le_lem_208 f 0
  obtain ⟨aux_sym_10280, E2, aux_sym_2639⟩ := mvpoly_le_lem_208 f 1
  obtain ⟨n1, aux_sym_6544, aux_sym_1186⟩ := mvpoly_le_lem_208 f 2
  have h_step_47905 : (if f.shift then 8 else 1) ≤ 8 := by split_ifs <;> norm_num
  have h_step_3248 : 400 * (T * M) * (400 * (T * M)) ≤ k * k := Nat.mul_le_mul h_step_42571 h_step_42571
  have h_step_44157 : T * M * M ≤ T * M * (T * M) := Nat.mul_le_mul_left (T * M) h_step_9608
  refine ⟨?_, ?_, ?_, fun s => ⟨(mvpoly_le_lem_307 f s).1, (mvpoly_le_lem_307 f s).2.2⟩, ?_⟩
  · rintro (l | ⟨g, i⟩)
    · exact ⟨Nat.one_pos, show 1 ≤ k by omega⟩
    · exact ⟨(wall g i).1, (wall g i).2.trans (by omega)⟩
  · refine ⟨f.e * (f.aux_sym_257 2 + if f.shift then 8 else 1), ?_, ?_, ?_, ?_⟩
    · unfold aux_sym_371.aux_sym_282
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (mvpoly_le_lem_296 (mvpoly_le_lem_206 n1 t1) f.e).trans (by omega)
      · exact (mvpoly_le_lem_206 (mvpoly_le_lem_296 aux_sym_2778 f.k)
          (mvpoly_le_lem_296 (mvpoly_le_lem_206 aux_sym_10280 (mvpoly_le_lem_206 u1 s1)) f.e)).trans (by omega)
    · intro a
      refine (coeff_le_lem_30 _ a).trans ?_
      unfold aux_sym_371.aux_sym_282
      refine (le_of_mvpoly_lem_160 _ _).trans ?_
      have h1 := le_of_mvpoly_lem_56 (le_of_mvpoly_lem_14 aux_sym_6544 t2) f.e
      have h2 := le_of_mvpoly_lem_14 (le_of_mvpoly_lem_56 y2 f.k)
        (le_of_mvpoly_lem_56 (le_of_mvpoly_lem_14 E2 (le_of_mvpoly_lem_14 aux_sym_8753 s2)) f.e)
      simp only [one_mul, one_pow, mul_one] at h1 h2
      have h3 := aux_le_lem_6622 (n := f.e) (k := k) (by omega)
      linarith
    · unfold aux_sym_371.aux_sym_282
      have hL := (aux_sym_1186.mul aux_sym_9222).pow f.e
      have hR := (h_step_28263.pow f.k).mul ((aux_sym_2639.mul (aux_sym_10939.mul aux_sym_7098)).pow f.e)
      simp only [smul_eq_mul] at hL hR
      rw [aux_lem_12836] at hR
      exact hL.sub hR
    · have h1 : f.e * (f.aux_sym_257 2 + if f.shift then 8 else 1) ≤ M * (49 * M) :=
        Nat.mul_le_mul aux_sym_8077 (by omega)
      have h2 : 400 * M * (400 * M) ≤ k * k := Nat.mul_le_mul h_step_24474 h_step_24474
      have h0 : 0 ≤ M * M := Nat.zero_le _
      rw [sq]
      linarith
  · have hlead : f.lead = f.aux_sym_303 ^ 2 * f.aux_sym_2394 2 ^ f.e * f.top ^ (f.e - 1) := rfl
    have hw := (aux_lem_27546 f).pow T
    rw [hlead] at hw ⊢
    have hd := mvpoly_le_lem_206 (mvpoly_le_lem_206 (mvpoly_le_lem_296 u1 2)
      (mvpoly_le_lem_296 n1 f.e)) (mvpoly_le_lem_296 t1 (f.e - 1))
    have hc := le_of_mvpoly_lem_14 (le_of_mvpoly_lem_14 (le_of_mvpoly_lem_56 aux_sym_8753 2) (le_of_mvpoly_lem_56 aux_sym_6544 f.e))
      (le_of_mvpoly_lem_56 t2 (f.e - 1))
    simp only [one_pow, one_mul] at hc
    have hc' := hc.trans (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) (Nat.sub_le f.e 1))
    have hfw : f.auxDef_5871 2 ≤ 8 := h_step_47905
    have h_step_45958 : f.auxDef_488 ≤ 63 * (M * M) := by
      have h1 : f.e * f.aux_sym_257 2 ≤ M * (41 * M) := Nat.mul_le_mul aux_sym_8077 aux_sym_2416.2
      have h2 : (f.e - 1) * f.auxDef_5871 2 ≤ M * 8 := Nat.mul_le_mul (by omega) hfw
      have h3 : 14 ≤ 14 * (M * M) := Nat.le_mul_of_pos_right 14 (Nat.mul_pos hM hM)
      have h4 : M * 8 ≤ 8 * (M * M) := by rw [mul_comm M 8]; exact Nat.mul_le_mul_left 8 (Nat.le_mul_of_pos_left M hM)
      have h5 : (if f.shift then 14 else 0) ≤ 14 := by split_ifs <;> norm_num
      have h_step_45035 : f.auxDef_488 = (if f.shift then 14 else 0) + f.e * f.aux_sym_257 2 + (f.e - 1) * f.auxDef_5871 2 := rfl
      rw [h_step_45035]
      linarith
    refine ⟨(mvpoly_le_lem_296 hd T).trans ?_, fun a => (coeff_le_lem_30 _ a).trans ?_, ?_, ?_⟩
    · have h1 : 2 * 1 + f.e * 1 + (f.e - 1) * 2 ≤ 5 * M := by omega
      have h2 := Nat.mul_le_mul_left T h1
      linarith
    · refine (le_of_mvpoly_lem_56 hc' T).trans ?_
      rw [← pow_mul]
      have h1 := Nat.mul_le_mul_right T aux_sym_8077
      exact aux_le_lem_6996 (n := f.e * T) (k := k) (by linarith)
    · simpa only [smul_eq_mul] using hw
    · have h1 := Nat.mul_le_mul_left T h_step_45958
      have h0 : 0 ≤ T * M * (T * M) := Nat.zero_le _
      rw [sq]
      linarith
  · intro ψ
    have hψ : ∀ s, (ψ s : ℕ) ≤ T * auxDef_11620 r := fun s => Nat.lt_succ_iff.mp (ψ s).isLt
    have hS : ∑ s, (ψ s : ℕ) ≤ 6 * (T * auxDef_11620 r) := by
      calc ∑ s, (ψ s : ℕ) ≤ ∑ _s : Fin 6, T * auxDef_11620 r := Finset.sum_le_sum fun s _ => hψ s
        _ = 6 * (T * auxDef_11620 r) := by simp
    refine ⟨(totalDegree_finsetProd _ _).trans ?_, fun a => (coeff_le_lem_30 _ a).trans ?_, ?_, ?_⟩
    · calc ∑ s, (f.aux_sym_198 s ^ (ψ s : ℕ)).totalDegree ≤ ∑ s, (ψ s : ℕ) * 2 :=
            Finset.sum_le_sum fun s _ => mvpoly_le_lem_296 (mvpoly_le_lem_307 f s).1 _
        _ = 2 * ∑ s, (ψ s : ℕ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => mul_comm _ _
        _ ≤ k := by linarith
    · refine (prod_le_of_mvpoly_finset_lem_5 _ _).trans ?_
      calc ∏ s, coeffSumDef_11 (f.aux_sym_198 s ^ (ψ s : ℕ)) ≤ ∏ s, (3 : ℤ) ^ (ψ s : ℕ) :=
            Finset.prod_le_prod₀ (fun s _ => aux_le_lem_2965 _) fun s _ => le_of_mvpoly_lem_56 (mvpoly_le_lem_307 f s).2.1 _
        _ = 3 ^ ∑ s, (ψ s : ℕ) := by rw [Finset.prod_pow_eq_pow_sum]
        _ ≤ 2 ^ k := aux_le_lem_6996 (by linarith)
    · have h := IsWeightedHomogeneous.prod Finset.univ (fun s => f.aux_sym_198 s ^ (ψ s : ℕ))
        (fun s => (ψ s : ℕ) • f.auxDef_5871 s) fun s _ => (mvpoly_le_lem_307 f s).2.2.pow _
      simpa only [smul_eq_mul] using h
    · calc ∑ s, (ψ s : ℕ) * f.auxDef_5871 s ≤ ∑ s, (ψ s : ℕ) * (41 * M) :=
            Finset.sum_le_sum fun s _ => Nat.mul_le_mul_left _ (aux_sym_8032 s)
        _ = (∑ s, (ψ s : ℕ)) * (41 * M) := (Finset.sum_mul _ _ _).symm
        _ ≤ k ^ 2 := by
            have h1 := Nat.mul_le_mul_right (41 * M) hS
            have h2 := Nat.mul_le_mul hN h_step_24474
            have h0 : 0 ≤ T * auxDef_11620 r * M := Nat.zero_le _
            rw [sq]
            linarith

end aux_sym_5167.Flat.AuxNs21
