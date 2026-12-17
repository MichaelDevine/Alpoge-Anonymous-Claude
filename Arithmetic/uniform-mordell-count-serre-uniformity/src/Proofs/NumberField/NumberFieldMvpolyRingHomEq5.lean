module
public import Proofs.MvPolynomial.MvpolyIdealSubalgebra
public import Proofs.NumberField.NumberFieldMvpolySubmodule4
public import Proofs.IntermediateField.IntermediateFieldMvpolyRingHom7

@[expose] public section

namespace aux_sym_5167.V.AuxNs1561

open MvPolynomial aux_sym_4157 NumberField Height

variable {k : ℕ}

theorem aeval_eq_of_mvpoly_lem_114 {n e : ℕ} {G : MvPolynomial (Fin n) ℤ} (hG : G.IsHomogeneous e) (r : ℚ)
    (y : Fin n → ℚ) : aeval (r • y) G = r ^ e * aeval y G := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i, d i = e := by
    rw [← Finsupp.degree_eq_sum]
    by_contra h
    exact (mem_support_iff.mp hd) (hG.coeff_eq_zero h)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

theorem aeval_eval_eq_of_mvpoly_lem_60 {n : ℕ} (G : MvPolynomial (Fin n) ℤ) (a : Fin n → ℤ) :
    aeval (fun i => (a i : ℚ)) G = ((eval a G : ℤ) : ℚ) := by
  rw [aeval_def, show algebraMap ℤ ℚ = (Int.castRingHom ℚ).comp (RingHom.id ℤ) from RingHom.ext_int _ _]
  exact (eval₂_comp_left (Int.castRingHom ℚ) (RingHom.id ℤ) a G).symm

theorem aeval_eq_zero_of_mvpoly_lem_45 (p : MvPolynomial (Fin (k + 2)) ℚ) (hp : aeval (mvpolyAlgHomDef_12 k) p = 0)
    (c : Fin k → ℚ) : aeval (fun i => aeval c (mvpolySumDef_15 k i)) p = 0 := by
  have h2 : algebraMap (MvPolynomial (Fin k) ℚ) (mvpolyLocalizationDef_6 k) (aeval (mvpolySumDef_15 k) p) = 0 := by
    rw [← MvPolynomial.aeval_algebraMap_apply]
    exact hp
  have hp' : aeval (mvpolySumDef_15 k) p = 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin k) ℚ) (mvpolyLocalizationDef_6 k))).1 h2
  rw [← comp_aeval_apply, hp', map_zero]

theorem of_sum_lem_11 (a : Fin (k + 2) → ℤ) (ha0 : a 0 ≠ 0) (hsum : ∑ i, a i = 0) :
    aux_sym_5167.V.AuxNs6103.mvpolyAevalDef_25 (finsetDef_20 k) (fun i : Fin (k + 2) => (a i : ℚ) / a 0) := by
  intro e p _ hp
  have h_step_27332 : (a 0 : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha0
  have hy : ∀ i, aeval (fun j : Fin k => (a j.castSucc.succ : ℚ) / a 0) (mvpolySumDef_15 k i) =
      (a i : ℚ) / a 0 := by
    intro i
    induction i using Fin.cases with
    | zero => rw [aux_eq_lem_12846, map_one, div_self h_step_27332]
    | succ j =>
      induction j using Fin.lastCases with
      | last =>
        rw [Fin.succ_last, sum_eq_lem_947]
        simp only [map_neg, map_add, map_one, map_sum, aeval_X]
        have hs : ((a 0 : ℤ) : ℚ) + ∑ j : Fin k, (a j.castSucc.succ : ℚ) + a (Fin.last (k + 1)) = 0 := by
          have h := hsum
          rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.succ_last] at h
          have h' := congrArg (fun z : ℤ => (z : ℚ)) h
          push_cast at h'
          linarith
        rw [← Finset.sum_div]
        field_simp
        linear_combination -hs
      | cast j => rw [aux_eq_lem_8678, aeval_X]
  have h := aeval_eq_zero_of_mvpoly_lem_45 p hp (fun j : Fin k => (a j.castSucc.succ : ℚ) / a 0)
  rw [funext hy] at h
  exact h

theorem prod_eq_lem_97 (i : Fin (k + 2)) :
    prodDef_75 i * ∏ j, mvpolyAlgHomDef_12 k j = mvpolyAlgHomDef_12 k i :=
  div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun j _ => aux_ne_zero_lem_79 k j)

theorem prod_of_alg_hom_subalgebra_lem {A : Subalgebra ℚ (finsetDef_20 k).K}
    (hx : ∀ b, (finsetDef_20 k).x b ∈ A) (hf : ∀ i, prodDef_75 i ∈ A) (φ : A →ₐ[ℚ] ℚ) (i : Fin (k + 2)) :
    φ ⟨prodDef_75 i, hf i⟩ * ∏ j : Fin (k + 2), φ ⟨(finsetDef_20 k).x j, hx j⟩ =
      φ ⟨(finsetDef_20 k).x i, hx i⟩ := by
  rw [← map_prod, ← map_mul]
  congr 1
  apply Subtype.ext
  rw [Subalgebra.coe_mul, SubmonoidClass.coe_finset_prod]
  exact prod_eq_lem_97 i

theorem aeval_ne_zero_of_mvpoly_eval_lem {e : ℕ} {G : MvPolynomial (Fin (k + 2)) ℤ} (hG : G.IsHomogeneous e) (a : Fin (k + 2) → ℤ)
    (ha0 : a 0 ≠ 0) (h_step_16401 : eval a G ≠ 0) : aeval (fun i => (a i : ℚ) / a 0) G ≠ 0 := by
  have h_step_27332 : ((a 0 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha0
  have hy : (fun i => (a i : ℚ) / a 0) = (a 0 : ℚ)⁻¹ • fun i => (a i : ℚ) :=
    funext fun i => by simp [div_eq_inv_mul]
  rw [hy, aeval_eq_of_mvpoly_lem_114 hG, aeval_eval_eq_of_mvpoly_lem_60]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h_step_27332)) (Int.cast_ne_zero.2 h_step_16401)

theorem mvpoly_aeval_eq_zero_lem_5 :
    aeval (mvpolyAlgHomDef_12 k) (∑ i, X i : MvPolynomial (Fin (k + 2)) ℤ) = 0 := by
  simp only [map_sum, aeval_X]
  exact sum_eq_zero_lem_21 k

theorem aux_le_lem_6782 (m : ℕ) : 1 ≤ aux_sym_9553 m :=
  Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem aux_lem_1205 (h_step_31441 : aux_sym_5167.V.AuxNs6103.mvpolyAlgHomSubalgebraDef)
    (hV : auxDef_7018) : mvpolyFinsetEvalDef_7 := by
  intro n hn ε hε
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have h_step_13643 : 0 < 1 + ε := by linarith
  have hε' : 0 < ε / (1 + ε) := div_pos hε h_step_13643
  obtain ⟨U, C, hU⟩ := hV (finsetDef_20 k) 1 0 (k + 2) (fun i => prodDef_75 i)
    (fun i => aux_lem_13542 i) 1 (ε / (1 + ε)) hε'
  obtain ⟨e, G, h_step_52989, h_step_48548, h_step_24783⟩ := h_step_31441 (finsetDef_20 k) U.A U.aux_sym_6316 U.fg
  refine ⟨G, e, Real.exp ((1 + ε) * C), h_step_52989, ?_, ?_⟩
  · rintro ⟨H, hH⟩
    apply h_step_48548
    have h0 : aeval (mvpolyAlgHomDef_12 k) G = 0 := by
      rw [hH, map_mul, mvpoly_aeval_eq_zero_lem_5, zero_mul]
    exact h0
  intro a hsum hgcd ha h_step_16401 i
  have ha0 : ((a 0 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (ha 0)
  set y : Fin (k + 2) → ℚ := fun i => (a i : ℚ) / a 0 with hy
  have hy' : y = (a 0 : ℚ)⁻¹ • fun i => (a i : ℚ) := funext fun i => by simp [hy, div_eq_inv_mul]
  have hy0 : y 0 = 1 := div_self ha0
  have h_step_48803 : ∀ i, y i ≠ 0 := fun i => div_ne_zero (Int.cast_ne_zero.2 (ha i)) ha0
  have h_step_17485 := aeval_ne_zero_of_mvpoly_eval_lem h_step_52989 a (ha 0) h_step_16401
  obtain ⟨φ, hφ⟩ := h_step_24783 ℚ y hy0 (of_sum_lem_11 a (ha 0) hsum) h_step_17485
  have h := hU ℚ (Module.finrank_self ℚ) φ
  have hxφ : (fun i => φ ⟨(finsetDef_20 k).x i, U.aux_sym_6316 i⟩) = y := funext fun i => hφ i
  have hfφ : (fun i => φ ⟨prodDef_75 i, U.aux_sym_4011 i⟩) = (∏ j, y j)⁻¹ • y := by
    funext i
    have hm := prod_of_alg_hom_subalgebra_lem U.aux_sym_6316 U.aux_sym_4011 φ i
    have h_step_8584 : ∏ j : Fin (k + 2), φ ⟨(finsetDef_20 k).x j, U.aux_sym_6316 j⟩ = ∏ j, y j :=
      Finset.prod_congr rfl fun j _ => hφ j
    have hm' : φ ⟨prodDef_75 i, U.aux_sym_4011 i⟩ * ∏ j, y j = y i := by
      rw [← h_step_8584, ← hφ i]
      exact hm
    have aux_sym_8200 : ∏ j, y j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => h_step_48803 j
    rw [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, eq_div_iff aux_sym_8200]
    exact hm'
  rw [hxφ] at h
  change logHeight (fun i => φ ⟨prodDef_75 i, U.aux_sym_4011 i⟩) / ((1 : ℕ) : ℝ) ≤ _ at h
  rw [hfφ] at h
  have aux_sym_8200 : ∏ j, y j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => h_step_48803 j
  have hhf : logHeight ((∏ j, y j)⁻¹ • y) = logHeight y := by
    rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_smul_eq_mulHeight _ (inv_ne_zero aux_sym_8200)]
  have hhy : logHeight y = Real.log ((⨆ j, |a j| : ℤ) : ℝ) := by
    rw [hy', logHeight_eq_log_mulHeight, mulHeight_smul_eq_mulHeight _ (inv_ne_zero ha0)]
    exact Rat.logHeight_eq_max_abs_of_gcd_eq_one hgcd
  have hdisc : Real.log |((discr ℚ : ℤ) : ℝ)| = 0 := by rw [discr_rat]; simp
  rw [hhf, hdisc] at h
  simp only [Nat.cast_one, div_one, one_mul, Nat.cast_zero, zero_add, add_zero, mul_one] at h
  set M : ℝ := ((⨆ j, |a j| : ℤ) : ℝ) with hM
  set R : ℝ := (aux_sym_9553 (∏ j, a j).natAbs : ℝ) with hR
  have hT : (finsetDef_20 k).logSumDef_13 (F := ℚ) y ≤ Real.log R := log_prod_le_lem a ha
  have h_step_12408 : 0 < R := by rw [hR]; exact_mod_cast aux_le_lem_6782 _
  have hai : |(a i : ℝ)| ≤ M := by
    rw [hM, ← Int.cast_abs]
    exact_mod_cast le_ciSup (Set.finite_range fun j => |a j|).bddAbove i
  have hM1 : 1 ≤ M := by
    have h0 : |(a 0 : ℝ)| ≤ M := by
      rw [hM, ← Int.cast_abs]
      exact_mod_cast le_ciSup (Set.finite_range fun j => |a j|).bddAbove 0
    have : (1 : ℝ) ≤ |(a 0 : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (ha 0)
    linarith
  have hL : Real.log M ≤ Real.log R + ε / (1 + ε) * Real.log M + C := by
    rw [hhy, show logHeight (ι := Fin ((finsetDef_20 k).M + 1)) y = Real.log M from hhy] at h
    calc Real.log M ≤ (finsetDef_20 k).logSumDef_13 (F := ℚ) y + ε / (1 + ε) * Real.log M + C := h
      _ ≤ Real.log R + ε / (1 + ε) * Real.log M + C := by linarith
  have hL' : Real.log M ≤ (1 + ε) * Real.log R + (1 + ε) * C := by
    have hmul := mul_le_mul_of_nonneg_left hL h_step_13643.le
    have hee : (1 + ε) * (ε / (1 + ε)) = ε := by field_simp
    have aux_sym_4200 : (1 + ε) * (Real.log R + ε / (1 + ε) * Real.log M + C) =
        (1 + ε) * Real.log R + ε * Real.log M + (1 + ε) * C := by
      rw [mul_add, mul_add, ← mul_assoc, hee]
    linarith
  calc |(a i : ℝ)| ≤ M := hai
    _ = Real.exp (Real.log M) := (Real.exp_log (by linarith)).symm
    _ ≤ Real.exp ((1 + ε) * C + Real.log R * (1 + ε)) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp ((1 + ε) * C) * R ^ (1 + ε) := by rw [Real.exp_add, Real.rpow_def_of_pos h_step_12408]

end aux_sym_5167.V.AuxNs1561

namespace aux_sym_4157

theorem aux_lem_8058 : auxDef_7018 → mvpolyFinsetEvalDef_7 :=
  aux_sym_5167.V.AuxNs1561.aux_lem_1205 aux_sym_5167.V.AuxNs6103.aux_lem_18376

end aux_sym_4157
