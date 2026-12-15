import Proofs.WittSubspace.CoreArithmeticNs6MvpolyPolySupp

open scoped BigOperators
namespace Arithmetic2.Flat.CoreArithmeticNs6
open MvPolynomial WittSubspaceNs872

theorem witt_subspace_exists_lem_132 : WittSubspaceNs872 := by
  intro r T k f hT hk
  obtain ⟨M, h_exp_hyp_50⟩ : ∃ M, (r + 1) ^ 3 = M := ⟨_, rfl⟩
  have hM : 1 ≤ M := h_exp_hyp_50 ▸ Nat.one_le_pow _ _ (Nat.succ_pos r)
  have artin_galois_eq_lem_3870 : wittSubspaceDef_864 r = 8 * M := by rw [← h_exp_hyp_50]; rfl
  have hN : 50 * (T * wittSubspaceDef_864 r) ≤ k := by rw [← mul_assoc]; exact hk
  rw [artin_galois_eq_lem_3870] at hk
  have h_step_hyp_48122 : 400 * (T * M) ≤ k := by linarith
  have h_step_hyp_10942 : M ≤ T * M := Nat.le_mul_of_pos_left M hT
  have h_abs_le_hyp_130 : 400 * M ≤ k := by linarith
  have wall : ∀ (g : WittSubspaceNs76 r) (i : Fin 5), 0 < g.mvpolyPolyIdealDef i ∧ g.mvpolyPolyIdealDef i ≤ 41 * M := fun g i => by
    rw [← h_exp_hyp_50]; exact witt_subspace_le_lem_672 g i
  have core_arithmetic_prop_lem_2824 : ∀ s, f.polynomialRingsDef_520 s ≤ 41 * M := fun s => by rw [← h_exp_hyp_50]; exact witt_subspace_le_lem_660 f s
  have core_arithmetic_le_lem_5014 : f.e ≤ M := by rw [← h_exp_hyp_50]; exact (witt_subspace_le_lem_716 f).2
  have h_le_hyp_2014 : f.k ≤ M := by rw [← h_exp_hyp_50]; exact witt_subspace_le_lem_78 f
  have complexAnalyticDef_38 := wall f 2
  obtain ⟨u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := log_norm_abs_exists_lem_2 f
  obtain ⟨s1, s2, witt_subspace_eq_lem_2272⟩ := weighted_homog_tot_deg_le_lem_8 f
  obtain ⟨t1, t2, matrix_linear_le_lem_2088⟩ := weighted_homog_tot_deg_le_lem f
  obtain ⟨core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := weighted_homog_tot_deg_le_lem_4 f 0
  obtain ⟨CoreArithmeticNs3744, E2, PolynomialRingsNs606⟩ := weighted_homog_tot_deg_le_lem_4 f 1
  obtain ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := weighted_homog_tot_deg_le_lem_4 f 2
  have h_le_hyp_13284 : (if f.shift then 8 else 1) ≤ 8 := by split_ifs <;> norm_num
  have h_le_hyp_916 : 400 * (T * M) * (400 * (T * M)) ≤ k * k := Nat.mul_le_mul h_step_hyp_48122 h_step_hyp_48122
  have h_le_hyp_12284 : T * M * M ≤ T * M * (T * M) := Nat.mul_le_mul_left (T * M) h_step_hyp_10942
  refine ⟨?_, ?_, ?_, fun s => ⟨(weighted_homog_tot_deg_le_lem_6 f s).1, (weighted_homog_tot_deg_le_lem_6 f s).2.2⟩, ?_⟩
  · rintro (l | ⟨g, i⟩)
    · exact ⟨Nat.one_pos, show 1 ≤ k by omega⟩
    · exact ⟨(wall g i).1, (wall g i).2.trans (by omega)⟩
  · refine ⟨f.e * (f.mvpolyPolyIdealDef 2 + if f.shift then 8 else 1), ?_, ?_, ?_, ?_⟩
    · unfold WittSubspaceNs76.mvpolyPolyAbsDef_2
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (tot_deg_le_of_mvpoly_poly_lem_310 (tot_deg_le_of_mvpoly_poly_lem_216 n1 t1) f.e).trans (by omega)
      · exact (tot_deg_le_of_mvpoly_poly_lem_216 (tot_deg_le_of_mvpoly_poly_lem_310 core_arithmetic_le_lem_1694 f.k)
          (tot_deg_le_of_mvpoly_poly_lem_310 (tot_deg_le_of_mvpoly_poly_lem_216 CoreArithmeticNs3744 (tot_deg_le_of_mvpoly_poly_lem_216 u1 s1)) f.e)).trans (by omega)
    · intro a
      refine (mvpoly_poly_coeff_le_lem_82 _ a).trans ?_
      unfold WittSubspaceNs76.mvpolyPolyAbsDef_2
      refine (supp_coeff_le_of_mvpoly_poly_lem_102 _ _).trans ?_
      have h1 := witt_subspace_le_of_mvpoly_poly_lem_26 (witt_subspace_le_of_mvpoly_poly_lem_6 polynomial_rings_not_lem_24 t2) f.e
      have h2 := witt_subspace_le_of_mvpoly_poly_lem_6 (witt_subspace_le_of_mvpoly_poly_lem_26 y2 f.k)
        (witt_subspace_le_of_mvpoly_poly_lem_26 (witt_subspace_le_of_mvpoly_poly_lem_6 E2 (witt_subspace_le_of_mvpoly_poly_lem_6 core_arithmetic_eq_lem_20322 s2)) f.e)
      simp only [one_mul, one_pow, mul_one] at h1 h2
      have h3 := witt_subspace_le_lem_848 (n := f.e) (k := k) (by omega)
      linarith
    · unfold WittSubspaceNs76.mvpolyPolyAbsDef_2
      have hL := (convexMeasureDef_106.mul matrix_linear_le_lem_2088).pow f.e
      have hR := (h_val_hyp_172.pow f.k).mul ((PolynomialRingsNs606.mul (wittMvpolyPolyDef_84.mul witt_subspace_eq_lem_2272)).pow f.e)
      simp only [smul_eq_mul] at hL hR
      rw [witt_subspace_eq_lem_1344] at hR
      exact hL.sub hR
    · have h1 : f.e * (f.mvpolyPolyIdealDef 2 + if f.shift then 8 else 1) ≤ M * (49 * M) :=
        Nat.mul_le_mul core_arithmetic_le_lem_5014 (by omega)
      have h2 : 400 * M * (400 * M) ≤ k * k := Nat.mul_le_mul h_abs_le_hyp_130 h_abs_le_hyp_130
      have h0 : 0 ≤ M * M := Nat.zero_le _
      rw [sq]
      linarith
  · have hlead : f.lead = f.tensor_liouville_prop_lem_2 ^ 2 * f.coreArithmeticDef_646 2 ^ f.e * f.top ^ (f.e - 1) := rfl
    have hw := (weighted_homog_eq_lem_28 f).pow T
    rw [hlead] at hw ⊢
    have hd := tot_deg_le_of_mvpoly_poly_lem_216 (tot_deg_le_of_mvpoly_poly_lem_216 (tot_deg_le_of_mvpoly_poly_lem_310 u1 2)
      (tot_deg_le_of_mvpoly_poly_lem_310 n1 f.e)) (tot_deg_le_of_mvpoly_poly_lem_310 t1 (f.e - 1))
    have hc := witt_subspace_le_of_mvpoly_poly_lem_6 (witt_subspace_le_of_mvpoly_poly_lem_6 (witt_subspace_le_of_mvpoly_poly_lem_26 core_arithmetic_eq_lem_20322 2) (witt_subspace_le_of_mvpoly_poly_lem_26 polynomial_rings_not_lem_24 f.e))
      (witt_subspace_le_of_mvpoly_poly_lem_26 t2 (f.e - 1))
    simp only [one_pow, one_mul] at hc
    have hc' := hc.trans (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) (Nat.sub_le f.e 1))
    have hfw : f.polynomialRingsDef_520 2 ≤ 8 := h_le_hyp_13284
    have h_log_height_eq_hyp_10 : f.wittSubspaceDef_44 ≤ 63 * (M * M) := by
      have h1 : f.e * f.mvpolyPolyIdealDef 2 ≤ M * (41 * M) := Nat.mul_le_mul core_arithmetic_le_lem_5014 complexAnalyticDef_38.2
      have h2 : (f.e - 1) * f.polynomialRingsDef_520 2 ≤ M * 8 := Nat.mul_le_mul (by omega) hfw
      have h3 : 14 ≤ 14 * (M * M) := Nat.le_mul_of_pos_right 14 (Nat.mul_pos hM hM)
      have h4 : M * 8 ≤ 8 * (M * M) := by rw [mul_comm M 8]; exact Nat.mul_le_mul_left 8 (Nat.le_mul_of_pos_left M hM)
      have h5 : (if f.shift then 14 else 0) ≤ 14 := by split_ifs <;> norm_num
      have h_step_hyp_50860 : f.wittSubspaceDef_44 = (if f.shift then 14 else 0) + f.e * f.mvpolyPolyIdealDef 2 + (f.e - 1) * f.polynomialRingsDef_520 2 := rfl
      rw [h_step_hyp_50860]
      linarith
    refine ⟨(tot_deg_le_of_mvpoly_poly_lem_310 hd T).trans ?_, fun a => (mvpoly_poly_coeff_le_lem_82 _ a).trans ?_, ?_, ?_⟩
    · have h1 : 2 * 1 + f.e * 1 + (f.e - 1) * 2 ≤ 5 * M := by omega
      have h2 := Nat.mul_le_mul_left T h1
      linarith
    · refine (witt_subspace_le_of_mvpoly_poly_lem_26 hc' T).trans ?_
      rw [← pow_mul]
      have h1 := Nat.mul_le_mul_right T core_arithmetic_le_lem_5014
      exact combinatorics_graph_le_lem_2052 (n := f.e * T) (k := k) (by linarith)
    · simpa only [smul_eq_mul] using hw
    · have h1 := Nat.mul_le_mul_left T h_log_height_eq_hyp_10
      have h0 : 0 ≤ T * M * (T * M) := Nat.zero_le _
      rw [sq]
      linarith
  · intro ψ
    have hψ : ∀ s, (ψ s : ℕ) ≤ T * wittSubspaceDef_864 r := fun s => Nat.lt_succ_iff.mp (ψ s).isLt
    have hS : ∑ s, (ψ s : ℕ) ≤ 6 * (T * wittSubspaceDef_864 r) := by
      calc ∑ s, (ψ s : ℕ) ≤ ∑ _s : Fin 6, T * wittSubspaceDef_864 r := Finset.sum_le_sum fun s _ => hψ s
        _ = 6 * (T * wittSubspaceDef_864 r) := by simp
    refine ⟨(totalDegree_finsetProd _ _).trans ?_, fun a => (mvpoly_poly_coeff_le_lem_82 _ a).trans ?_, ?_, ?_⟩
    · calc ∑ s, (f.sum_eq_lem_32 s ^ (ψ s : ℕ)).totalDegree ≤ ∑ s, (ψ s : ℕ) * 2 :=
            Finset.sum_le_sum fun s _ => tot_deg_le_of_mvpoly_poly_lem_310 (weighted_homog_tot_deg_le_lem_6 f s).1 _
        _ = 2 * ∑ s, (ψ s : ℕ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => mul_comm _ _
        _ ≤ k := by linarith
    · refine (prod_le_of_mvpoly_poly_lem_10 _ _).trans ?_
      calc ∏ s, mvpolyPolySuppDef_64 (f.sum_eq_lem_32 s ^ (ψ s : ℕ)) ≤ ∏ s, (3 : ℤ) ^ (ψ s : ℕ) :=
            Finset.prod_le_prod₀ (fun s _ => mvpoly_poly_norm_le_lem_2 _) fun s _ => witt_subspace_le_of_mvpoly_poly_lem_26 (weighted_homog_tot_deg_le_lem_6 f s).2.1 _
        _ = 3 ^ ∑ s, (ψ s : ℕ) := by rw [Finset.prod_pow_eq_pow_sum]
        _ ≤ 2 ^ k := combinatorics_graph_le_lem_2052 (by linarith)
    · have h := IsWeightedHomogeneous.prod Finset.univ (fun s => f.sum_eq_lem_32 s ^ (ψ s : ℕ))
        (fun s => (ψ s : ℕ) • f.polynomialRingsDef_520 s) fun s _ => (weighted_homog_tot_deg_le_lem_6 f s).2.2.pow _
      simpa only [smul_eq_mul] using h
    · calc ∑ s, (ψ s : ℕ) * f.polynomialRingsDef_520 s ≤ ∑ s, (ψ s : ℕ) * (41 * M) :=
            Finset.sum_le_sum fun s _ => Nat.mul_le_mul_left _ (core_arithmetic_prop_lem_2824 s)
        _ = (∑ s, (ψ s : ℕ)) * (41 * M) := (Finset.sum_mul _ _ _).symm
        _ ≤ k ^ 2 := by
            have h1 := Nat.mul_le_mul_right (41 * M) hS
            have h2 := Nat.mul_le_mul hN h_abs_le_hyp_130
            have h0 : 0 ≤ T * wittSubspaceDef_864 r * M := Nat.zero_le _
            rw [sq]
            linarith

end Arithmetic2.Flat.CoreArithmeticNs6
