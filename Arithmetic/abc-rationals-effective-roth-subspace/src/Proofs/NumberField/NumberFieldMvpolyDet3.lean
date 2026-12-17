import Proofs.NumberField.NumberFieldPlaceMvpoly131

noncomputable section
namespace aux_sym_4781.AuxNs4098.AuxNs2724
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open _root_.NumberField aux_sym_5167 MvPolynomial AuxNs3117 AuxNs4098.AuxNs3117

theorem aux_lem_26325 : auxDef_752 := by
  intro aux_sym_2016 cN aux_sym_6792 aux_sym_10283 aux_sym_7634 h_step_14264 h_step_53254 h_step_12695 h_step_3066 N q d t u hN F _ _ hd B aux_sym_6395 T h_step_14247 aux_sym_5389 y hli c a
      J hc1 aux_sym_514
    aux_sym_10077 aux_sym_10464 h_step_48054 h_step_26621 hinf hfin hvol aux_sym_5952 h_step_14040 ξ hξ h_step_44324 h_step_18890
  have aux_sym_1538 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hlH : 0 ≤ Real.log (matrixISupDef_3 B) := Real.log_nonneg (le_of_matrix_lem_15 B)
  have h_step_23650 : 1 ≤ matrixLogDef_2 B := by unfold matrixLogDef_2; linarith
  have h_step_12701 : Real.log (matrixISupDef_3 B) ≤ matrixLogDef_2 B - 1 := by unfold matrixLogDef_2; linarith
  have hY : aux_sym_2016 N q d t u + cN N q d t u + aux_sym_6792 N q d t u + 1 ≤ auxDef_10797 aux_sym_2016 cN aux_sym_6792 N q d t u := by
    unfold auxDef_10797; exact Nat.le_mul_of_pos_left _ (by positivity)
  have aux_sym_6735 : 4 ≤ auxDef_10797 aux_sym_2016 cN aux_sym_6792 N q d t u := by
    unfold auxDef_10797
    exact le_trans (by omega : 4 ≤ 4 * 1) (Nat.mul_le_mul (by omega) (by omega))
  have hcF : ∀ k : ℕ, k ≤ auxDef_10797 aux_sym_2016 cN aux_sym_6792 N q d t u → (k : ℝ) * matrixLogDef_2 B ≤ J := fun k hk =>
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by linarith)) aux_sym_5952
  have aux_sym_10873 : 4 ≤ J := by
    have h_step_14080 : (4 : ℝ) ≤ auxDef_10797 aux_sym_2016 cN aux_sym_6792 N q d t u := by exact_mod_cast aux_sym_6735
    nlinarith
  have h_step_35628 : 0 ≤ J := by linarith
  obtain ⟨num, ε, θ, hI⟩ := aux_sym_10283 N q d t u hN F hd B aux_sym_6395 h_step_14247 y hli c J hc1 aux_sym_514 hinf
      (hcF _ (by omega))
  obtain ⟨aux_sym_10153, y', A, M, hF⟩ :=
    aux_sym_7634 N q d t u hN F hd B aux_sym_6395 T aux_sym_5389 y hli a J aux_sym_10077 aux_sym_10464 h_step_48054 h_step_26621 hfin hI.fld_1445
        (hcF _ (by omega)) h_step_14040
  obtain ⟨j₁, j₂, aux_sym_4775, M₀, a', cc, gg, s₀, t₀, h', hP⟩ :=
    h_step_14264 N q d t u hN F hd B y hli J hI.fld_1445 (hcF _ (by omega)) ξ hξ h_step_44324 h_step_18890
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have aux_sym_6142 : 0 < ((u : ℝ) + 1) * ((N : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  have h_step_13041 : 0 ≤ h' := by
    by_contra hneg
    push_neg at hneg
    have := mul_nonpos_of_nonneg_of_nonpos aux_sym_6142.le hneg.le
    linarith [hP.h_pos]
  have h_step_7475 : aux_sym_5167.aux_sym_17 M ≤ J := hF.fld_2186.trans (hcF _ (by omega))
  have h_step_48520 : aux_sym_5167.aux_sym_17 M₀ ≤ J := hP.fld_147.trans (hcF _ (by omega))
  have hsize := le_of_place_matrix_lem_10 hN aux_sym_1538 h_step_35628 hI hF hP
  refine ⟨matrixSumProdDef (t := t) B (placeDef_16 num h_step_14247) y ε θ aux_sym_10153 y' A a' cc gg s₀ t₀,
      placeDef_16 num h_step_14247, M, M₀, aux_sym_4775, j₁, j₂,
    placeDef_33 num c, h', ?_⟩
  refine
    { rel := ?_
      coeff := ?_
      size := hsize
      weight := ?_
      aux_sym_3044 := le_of_place_lem_44 num hc1 aux_sym_514
      hb := h_step_13041
      aux_sym_9365 := hP.aux_sym_9365
      aux_sym_9316 := hP.aux_sym_9316
      aux_sym_734 := ?_
      ne := ?_
      small := ?_ }
  · exact eval_eq_zero_of_matrix_finset_lem_2 (t := t) B (placeDef_16 num h_step_14247) y ε θ aux_sym_10153 y' A a' cc gg s₀ t₀ M M₀ aux_sym_4775
        j₁ j₂ hF.sum_fld_7 hF.finset_sum_fld
      hP.aux_sym_9384 hP.aux_sym_8888 hP.aux_sym_4609
  · intro x m
    refine aux_le_lem_2355 _ (mul_nonneg (Nat.cast_nonneg _) (by linarith)) ?_
    exact (coeff_le_of_mvpoly_lem_23 _ m).trans ((le_of_matrix_lem_80 hN B
        (placeDef_16 num h_step_14247) M M₀ aux_sym_4775 hP.aux_sym_9365 j₁ j₂ x).trans
      ((exp_log_le_of_matrix_lem (by omega) B M M₀).trans (Real.exp_le_exp.2
        (aux_le_lem_5529 aux_sym_2016 cN aux_sym_6792 (by omega) h_step_23650 h_step_12701 hF.fld_2186 hP.fld_147))))
  · exact aux_le_lem_1359 hN aux_sym_1538 (le_of_place_lem_44 num hc1 aux_sym_514) h_step_13041 hP.h_le
  · have h_step_53081 : ∀ n : ℕ, n ≤ aux_sym_825 N q d t u → (n : ℝ) * J ≤ aux_sym_825 N q d t u * J := fun n hn =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) h_step_35628
    obtain ⟨hNB, -, h_step_33835, -, -, hwB, h_step_42554⟩ := aux_le_lem_3547 N q d t u
    have h_step_54001 : d * aux_sym_10959 N q d t ≤ aux_sym_825 N q d t u := by
      have := aux_le_lem_2628 N q d t u
      have h2 : d * aux_sym_10959 N q d t ≤ auxDef_932 N q d t u * auxDef_932 N q d t u := Nat.mul_le_mul h_step_33835 hwB
      have h3 : auxDef_932 N q d t u * auxDef_932 N q d t u ≤ auxDef_932 N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    have h_step_27621 : 2 * d * N ≤ aux_sym_825 N q d t u := by
      have := aux_le_lem_2628 N q d t u
      have h2 : d * N ≤ auxDef_932 N q d t u * auxDef_932 N q d t u := Nat.mul_le_mul h_step_33835 hNB
      have h3 : auxDef_932 N q d t u * auxDef_932 N q d t u ≤ auxDef_932 N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      have : 2 * d * N = 2 * (d * N) := by ring
      omega
    intro j hj
    cases j with
    | zero =>
      have hz : matrixSumProdDef (t := t) B (placeDef_16 num h_step_14247) y ε θ aux_sym_10153 y' A a' cc gg s₀ t₀ (auxDef_5413 0) =
          (∑ ρ, ε ρ) ^ aux_sym_1682 N q d t * θ * ∏ g, aux_sym_10153 g ^ aux_sym_10916 N q t := rfl
      rw [hz]
      have hφ : aux_sym_349.aux_sym_2211 ((∑ ρ, ε ρ) ^ aux_sym_1682 N q d t * θ * ∏ g, aux_sym_10153 g ^ aux_sym_10916 N q t) ≤
          (aux_sym_10959 N q d t : ℝ) * J :=
        hsize (AuxNs2444.aux_decl_26)
      have h_step_43690 : Algebra.norm ℤ ((∑ ρ, ε ρ) ^ aux_sym_1682 N q d t * θ) ≠ 0 :=
          Algebra.norm_ne_zero_iff.2 hI.aux_sym_5824
      have hu0 : ∀ g, Algebra.norm ℤ (aux_sym_10153 g) ≠ 0 := fun g => Algebra.norm_ne_zero_iff.2 (hF.aux_sym_436 g)
      have hnorm : (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ aux_sym_1682 N q d t * θ * ∏ g, aux_sym_10153 g ^ aux_sym_10916 N q t) : ℝ) =
          (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ aux_sym_1682 N q d t * θ) : ℝ) *
            ∏ g, ((Algebra.norm ℤ (aux_sym_10153 g) : ℤ) : ℝ) ^ aux_sym_10916 N q t := by
        simp only [map_mul, map_prod, map_pow]
        push_cast
        ring
      have hsum : Real.log |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ aux_sym_1682 N q d t * θ) : ℝ)| +
          ∑ g, (aux_sym_10916 N q t : ℝ) * Real.log |(Algebra.norm ℤ (aux_sym_10153 g) : ℝ)| ≤
          aux_sym_5167.aux_sym_17 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ aux_sym_1682 N q d t * θ * ∏ g, aux_sym_10153 g ^ aux_sym_10916 N q t)) := by
        refine le_trans (le_of_eq ?_) (log_le_lem_803 _)
        rw [hnorm]
        simp only [Real.log_abs]
        rw [Real.log_mul (by exact_mod_cast h_step_43690)
          (Finset.prod_ne_zero_iff.2 fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g)),
          Real.log_prod (fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g))]
        simp only [Real.log_pow]
      refine ⟨?_, h_step_53254 N q d t u _ _ _ _ _ J hN aux_sym_1538 (by linarith) hvol hI.fld_345 hF.aux_sym_5421 hsum⟩
      calc aux_sym_5167.aux_sym_17 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ aux_sym_1682 N q d t * θ * ∏ g, aux_sym_10153 g ^ aux_sym_10916 N q t))
          ≤ d * aux_sym_349.aux_sym_2211 ((∑ ρ, ε ρ) ^ aux_sym_1682 N q d t * θ * ∏ g, aux_sym_10153 g ^ aux_sym_10916 N q t) := (h_step_3066 d F hd _).1
        _ ≤ d * ((aux_sym_10959 N q d t : ℝ) * J) := mul_le_mul_of_nonneg_left hφ (Nat.cast_nonneg _)
        _ = ((d * aux_sym_10959 N q d t : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := h_step_53081 _ h_step_54001
    | succ j =>
      have hz : matrixSumProdDef (t := t) B (placeDef_16 num h_step_14247) y ε θ aux_sym_10153 y' A a' cc gg s₀ t₀
          (auxDef_5413 (j + 1)) = cc := rfl
      rw [hz]
      have h_step_37600 : Algebra.norm ℤ cc ≠ 0 := Algebra.norm_ne_zero_iff.2 hP.fld_27
      refine ⟨?_, h_step_12695 N q d t u h' _ J hN aux_sym_1538 (by linarith) hP.h_pos hP.h_le
        (hP.norm.trans (log_le_lem_803 _)) (j + 1) (by omega) hj⟩
      have h_step_44819 : (1 : ℝ) ≤ d := by exact_mod_cast aux_sym_1538
      have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have hcc : (1 + 1 / (4 * (d : ℝ))) * h' * J ≤ 2 * N * J :=
        mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) h_step_35628
      calc aux_sym_5167.aux_sym_17 (Algebra.norm ℤ cc) ≤ d * aux_sym_349.aux_sym_2211 cc := (h_step_3066 d F hd _).1
        _ ≤ d * (2 * N * J) := mul_le_mul_of_nonneg_left (hP.fld_836.trans hcc) (Nat.cast_nonneg _)
        _ = ((2 * d * N : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := h_step_53081 _ h_step_27621
  · show Algebra.norm ℤ ((∑ ρ, ε ρ) ^ aux_sym_1682 N q d t * θ) * Algebra.norm ℤ gg * Algebra.norm ℤ
        cc * M * M₀ *
      ∏ f, Algebra.norm ℤ (B f).det ≠ 0
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) hF.fld_2721)
        hP.fld_1589) ?_
    · exact Algebra.norm_ne_zero_iff.2 hI.aux_sym_5824
    · exact Algebra.norm_ne_zero_iff.2 hP.fld_1928
    · exact Algebra.norm_ne_zero_iff.2 hP.fld_27
    · exact Finset.prod_ne_zero_iff.2 fun f _ => Algebra.norm_ne_zero_iff.2 (aux_sym_6395 f)
  · show aux_sym_5167.aux_sym_17 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ aux_sym_1682 N q d t * θ) * Algebra.norm ℤ gg * Algebra.norm ℤ
        cc * M * M₀ *
      ∏ f, Algebra.norm ℤ (B f).det) ≤ aux_sym_825 N q d t u * J
    have h1 := AuxNs4098.AuxNs3117.aux_le_lem_3195
        (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ aux_sym_1682 N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc * M * M₀) (∏ f, Algebra.norm ℤ (B f).det)
    have h2 := AuxNs4098.AuxNs3117.aux_le_lem_3195
        (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ aux_sym_1682 N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc * M) M₀
    have h3 := AuxNs4098.AuxNs3117.aux_le_lem_3195
        (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ aux_sym_1682 N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc) M
    have h4 := AuxNs4098.AuxNs3117.aux_le_lem_3195
        (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ aux_sym_1682 N q d t * θ) * Algebra.norm ℤ gg) (Algebra.norm ℤ cc)
    have h5 := AuxNs4098.AuxNs3117.aux_le_lem_3195 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ aux_sym_1682 N q d t * θ))
        (Algebra.norm ℤ gg)
    have aux_sym_10106 := AuxNs4098.AuxNs3117.sum_prod_le_of_finset_lem_13 Finset.univ (fun f => Algebra.norm ℤ (B f).det)
    have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have h_step_44819 : (1 : ℝ) ≤ d := by exact_mod_cast aux_sym_1538
    obtain ⟨-, -, t2⟩ := aux_le_lem_7256 N q d t
    have aux_sym_8407 : aux_sym_5167.aux_sym_17 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ aux_sym_1682 N q d t * θ)) ≤
        d * ((2 * aux_sym_5748 N q d t * aux_sym_1682 N q d t + 1 + 2 * aux_sym_5748 N q d t) * J) := by
      refine (h_step_3066 d F hd _).1.trans (mul_le_mul_of_nonneg_left (hI.sum_fld_3.trans ?_) aux_sym_6653)
      refine mul_le_mul_of_nonneg_right ?_ h_step_35628
      nlinarith
    have aux_sym_6691 : aux_sym_5167.aux_sym_17 (Algebra.norm ℤ gg) ≤ d * (N * J) :=
      (h_step_3066 d F hd _).1.trans (mul_le_mul_of_nonneg_left hP.fld_1745 aux_sym_6653)
    have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have aux_sym_5404 : aux_sym_5167.aux_sym_17 (Algebra.norm ℤ cc) ≤ d * (2 * N * J) :=
      (h_step_3066 d F hd _).1.trans (mul_le_mul_of_nonneg_left (hP.fld_836.trans
        (mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) h_step_35628)) aux_sym_6653)
    have h_step_3617 : Real.log (matrixISupDef_3 B) ≤ J := by
      have := hcF 1 (by omega)
      push_cast at this
      linarith
    have aux_sym_4226 : ∑ f, aux_sym_5167.aux_sym_17 (Algebra.norm ℤ (B f).det) ≤ q * (d * ((N : ℝ) * N + N * J)) := by
      calc ∑ f, aux_sym_5167.aux_sym_17 (Algebra.norm ℤ (B f).det) ≤ ∑ _f : Fin q, d * ((N : ℝ) * N + N * J) :=
            Finset.sum_le_sum fun f _ => (h_step_3066 d F hd _).1.trans (mul_le_mul_of_nonneg_left
              ((det_le_of_matrix_lem_3 B f).trans (by
                have := mul_le_mul_of_nonneg_left h_step_3617 (Nat.cast_nonneg (α := ℝ) N)
                linarith only [this])) aux_sym_6653)
        _ = _ := by simp
    have h_step_11496 : (d : ℝ) * (2 * aux_sym_5748 N q d t * aux_sym_1682 N q d t + 1 + 2 * aux_sym_5748 N q d t) + 3 * d * N + 2 +
        q * d * (N * N + N) ≤ aux_sym_825 N q d t u := by
      have h := (Nat.cast_le (α := ℝ)).2 (aux_le_lem_6049 N q d t u)
      have e : ((d * (2 * aux_sym_5748 N q d t * aux_sym_1682 N q d t + 1 + 2 * aux_sym_5748 N q d t) + 3 * d * N + 2 +
          q * d * (N * N + N) : ℕ) : ℝ) = (d :
              ℝ) * (2 * aux_sym_5748 N q d t * aux_sym_1682 N q d t + 1 + 2 * aux_sym_5748 N q d t) +
          3 * d * N + 2 + q * d * (N * N + N) := by push_cast; ring
      rw [e] at h
      exact h
    have hJ1 : (1 : ℝ) ≤ J := by linarith
    have aux_sym_2439 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have e1 : (q : ℝ) * (d * ((N : ℝ) * N + N * J)) ≤ q * d * (N * N + N) * J := by
      have h := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ N * N) hJ1
      have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ q * d)
      linarith only [h']
    have e2 := mul_le_mul_of_nonneg_right h_step_11496 h_step_35628
    linarith only [h1, h2, h3, h4, h5, aux_sym_10106, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_4226, h_step_7475, h_step_48520, e1, e2]

end aux_sym_4781.AuxNs4098.AuxNs2724
