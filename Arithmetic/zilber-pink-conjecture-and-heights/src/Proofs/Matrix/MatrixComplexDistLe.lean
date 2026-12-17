import Proofs.Polynomial.PolyMatrixComplexLe2

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_3388.aux_sym_7910
open aux_sym_6671 aux_sym_6671.AuxStruct54 Matrix Complex Metric K Function
open aux_sym_10665 (aux_decl_156 aux_sym_364)
open H (aux_sym_192)
variable {F : ℕ → ℕ} {S : aux_sym_10109} (aux_sym_1524 : N.auxDef_11238) (cn : aux_sym_10665.auxDef_10560) (aux_sym_6249 : aux_sym_10665.aux_sym_4547) (g : AuxStruct114 F)

theorem norm_le_lem_215 {D : AuxStruct54} {C : D.AuxNs171} {i} (h : {i} ∈ C.𝒯 3) (y) : ‖C.θ 3 y i‖ ≤ aux_sym_7311 C y * ‖C.θ 3 y‖ := by
  have := Finset.single_le_sum (f := fun T => ∏ i ∈ T, ‖C.θ 3 y i‖ / ‖C.θ 3 y‖) (fun T _ => by positivity) h
  rw [Finset.prod_singleton] at this
  rcases (norm_nonneg (C.θ 3 y)).eq_or_lt with e | e
  · exact (norm_le_pi_norm _ i).trans_eq (by rw [← e, mul_zero])
  · exact (div_le_iff₀ e).1 this
include aux_sym_1524 cn aux_sym_6249 g

theorem up (aux_sym_10091 : aux_sym_10665.auxDef_9742) (p1 : Z.auxDef_1268) (nm : AuxNs3439 F S) (aux_sym_1945 : AuxNs1785 F) (cN : aux_sym_2962 F) (nu : aux_sym_3030 F S) : AuxStruct134 (aux_sym_8270 F) S := fun D R b s l y hy => by
  obtain ⟨γ, i, a, aux_sym_741, q⟩ := aux_sym_1945.at g s 0 1 (by omega) y hy
  have n := cN.at g s 1 2 (by omega) a aux_sym_741
  obtain ⟨r1, ⟨k, aux_sym_5336, -, aux_sym_5270, aux_sym_4243, -⟩, one, -⟩ := nm.nm D 3 R s ⟨three_pos, dvd_rfl, aux_sym_6 g s 0⟩
  have u : normDef_40 (F^[2] R) (S.C D) := nu.at g s 0 2
  generalize S.C D = C at *
  have hb := (C.base 3 three_pos dvd_rfl).1
  have : aux_sym_2733 (aux_sym_6872 g s.1) k 1 := ⟨aux_sym_5336⟩
  have : aux_sym_2733 (aux_sym_6872 g s.1) (C.r 3) 1 := ⟨r1⟩
  refine ⟨γ, i, a, aux_lem_1425 aux_sym_741 (aux_le_lem_3286 g l), q, (Z.aux_sym_4567.eq_of_complex_finset_lem hb hy i).ge.trans ?_⟩
  generalize aux_sym_47 γ y = y at q ⊢
  obtain ⟨t, t0, x, hx, tr⟩ := q
  have im : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
  obtain ⟨E, hE⟩ := p1 D _ _ _ k hb aux_sym_4243 1
  have aux_sym_2778 := (n.ht x hx t t0 _ tr).1
  have p := @aux_lt_lem_489 (F^[2] R) _ _ y
  have key : ∀ T ∈ C.𝒯 3, ∏ i ∈ T, ‖C.θ 3 y i‖ / ‖C.θ 3 y‖ ≤ (F^[12] R : ℕ) * Real.exp (-‖t‖) * aux_sym_68 (F^[7] R) t := fun T hT => by
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (one T hT)
    obtain ⟨Θ, d, aux_sym_2926, e⟩ := aux_sym_6377 aux_sym_1524 cn aux_sym_6249 n (aux_sym_6 g s 2) (aux_sym_6 g s 6) hx (aux_sym_4243 i) fun y v =>
      (norm_le_pi_norm _ i).trans ((u y v.1).1.trans (aux_lem_31275 v.2 (aux_sym_6 g s 9)))
    have w : ((F^[9] R : ℕ) : ℝ) * (F^[6] R : ℕ) ^ k ≤ (F^[12] R : ℕ) := by exact_mod_cast aux_sym_6 g s 12
    have z := aux_sym_10091 D k _ aux_sym_5270 (show aux_sym_10665.aux_sym_5701 D k (C.θ 3 · i) from ⟨E ^ 2, fun y v => by
      obtain ⟨γ, -, a⟩ := hE y v
      have a1 := pow_le_pow_left₀ (norm_nonneg _) (norm_le_lem_215 hT y) 2
      have a0 : 0 ≤ aux_decl_156 D y := norm_nonneg _
      have a2 := pow_nonneg a0 k
      have a3 : 0 ≤ aux_sym_7311 C y := Finset.sum_nonneg fun _ _ => by positivity
      have aux_sym_6438 : 0 ≤ ‖C.θ 3 y‖ ^ 2 * aux_decl_156 D y ^ k := by positivity
      refine (mul_le_mul_of_nonneg_right a1 a2).trans (le_trans ?_ (pow_le_pow_left₀ (by positivity) a 2))
      rw [mul_pow, mul_assoc, mul_pow, pow_one]
      have aux_sym_6135 := le_mul_of_one_le_left (add_nonneg zero_le_one aux_sym_6438) (le_add_of_nonneg_right (norm_nonneg (aux_sym_47 γ y)) : (1 : ℝ) ≤ _)
      exact mul_le_mul_of_nonneg_left (((le_add_of_nonneg_left zero_le_one).trans aux_sym_6135).trans
        (le_self_pow₀ ((le_add_of_nonneg_right aux_sym_6438).trans aux_sym_6135) two_ne_zero)) (sq_nonneg _)⟩)
    have m := complex_dist_mem_lem_10 (b := F^[2] R) im
    have r : (1 : ℝ) < 1 + 1 / (F^[2] R : ℕ) := lt_add_of_pos_right _ (one_div_pos.2 (Nat.cast_pos.2 (aux_sym_6 g s 2 : 1 ≤ _)))
    have A := norm_exp_le_lem_6 t0 ((aux_sym_2926 _ m).1.trans w) fun j => by
      have v : ‖aux_sym_6386 (fun j => I * t j) j‖ ≤ Real.exp (-t j) := (norm_exp_eq_of_complex_lem_5 _ j).trans_le (Real.exp_le_exp.2 (by
        rw [I_mul_im, ofReal_re]; nlinarith [t0 j, Real.pi_gt_three]))
      have z0 := (aux_sym_2926 _ (AuxNs399.aux_sym_2698 m j (mem_closedBall_self (zero_le_one.trans r.le)))).2 z ⟨j, update_self ..⟩
      have := dist_le_div_mul_dist_of_mapsTo_ball ((AuxNs399.aux_decl_659 d m j).mono ball_subset_closedBall) (R₂ := (F^[12] R : ℕ)) (fun w' v' => by
        beta_reduce; rw [z0, mem_closedBall_zero_iff]; exact (aux_sym_2926 _ (AuxNs399.aux_sym_2698 m j (ball_subset_closedBall v'))).1.trans w)
        (mem_ball_zero_iff.2 ((v.trans (Real.exp_le_one_iff.2 (neg_nonpos.2 (t0 j)))).trans_lt r))
      beta_reduce at this
      rw [z0, update_eq_self, dist_zero_right, dist_zero_right] at this
      exact this.trans (mul_le_mul (div_le_self (Nat.cast_nonneg _) r.le) v (norm_nonneg _) (Nat.cast_nonneg _))
    have B := (pow_le_pow_left₀ (norm_nonneg _) ((aux_sym_4731 n hx im).1.trans (le_of_norm_lem_23 (norm_le_lem_281 t))) k).trans (aux_le_lem_637 (aux_sym_6 g s 4))
    rw [Finset.prod_singleton, div_eq_mul_inv, e _ _ im tr, mul_assoc]
    exact mul_le_mul A ((mul_le_mul B (((one_div _).ge.trans (div_le_of_le_mul₀ (norm_nonneg _) p.le (u y tr.1).2)).trans
      (le_of_norm_lem_14 (aux_sym_2778.trans (norm_le_lem_228 (aux_sym_6 g s 2))) (aux_sym_6 g s 6))) (by positivity) aux_lt_lem_489.le).trans (aux_lem_1213 (aux_sym_6 g s 7))) (by positivity) (by positivity)
  have c : (C.𝒯 3).card ≤ 2 ^ C.r 3 := (Finset.card_le_univ _).trans_eq (by simp)
  have aux_sym_8407 : ((2 * F^[2] R : ℕ) : ℝ) ≤ b := Nat.cast_le.2 ((aux_sym_6 g s 3).trans (aux_le_lem_3286 g l))
  have aux_sym_3389 : (0 : ℝ) < b := Nat.cast_pos.2 ((aux_sym_6 g s 0 : 1 ≤ _).trans (aux_le_lem_3286 g l))
  have v : ‖y‖ / b ≤ (1 + ‖t‖) / 2 := by
    rw [div_le_iff₀ aux_sym_3389]
    push_cast at aux_sym_8407
    nlinarith [norm_nonneg t]
  calc _ ≤ _ := Finset.sum_le_card_nsmul _ _ _ key
    _ ≤ (2 ^ C.r 3 : ℕ) * ((F^[12] R : ℕ) * Real.exp (-‖t‖) * (((2 * F^[7] R * F^[7] R) ^ F^[7] R : ℕ) * Real.exp ((1 + ‖t‖) / 2))) := by
      have := @aux_lt_lem_489 (F^[7] R) _ _ t
      rw [nsmul_eq_mul]
      exact mul_le_mul (Nat.cast_le.2 c) (mul_le_mul_of_nonneg_left (norm_exp_le_lem_5 (aux_sym_6 g s 7)) (by positivity)) (by positivity) (by positivity)
    _ = (2 ^ C.r 3 * F^[12] R * (2 * F^[7] R * F^[7] R) ^ F^[7] R : ℕ) * Real.exp 1 * Real.exp (-((1 + ‖t‖) / 2)) := by
      rw [mul_assoc _ (Real.exp 1), ← Real.exp_add, show 1 + -((1 + ‖t‖) / 2) = -‖t‖ + (1 + ‖t‖) / 2 by ring, Real.exp_add,
        Nat.cast_mul, Nat.cast_mul]
      ring
    _ ≤ _ := mul_le_mul ((mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le (Nat.cast_nonneg _)).trans
      (by norm_cast; exact (aux_sym_6 g s 15).trans (aux_le_lem_3286 g l))) (Real.exp_le_exp.2 (neg_le_neg v)) (by positivity) aux_sym_3389.le

end aux_sym_4729.aux_sym_3388.aux_sym_7910
