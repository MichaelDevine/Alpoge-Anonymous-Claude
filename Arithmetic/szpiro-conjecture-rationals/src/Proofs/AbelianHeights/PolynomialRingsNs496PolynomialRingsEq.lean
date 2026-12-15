module
public import Proofs.PolynomialRings.PolynomialRingsNs496Prod154
public import Proofs.AbelianHeights.PolynomialRingsNs496IdealIffPred8
public import Proofs.ArtinGalois.WittSubspaceNs1084HomogenizeMvpolyPolySum

@[expose] public section

namespace Arithmetic2.V.PolynomialRingsNs496

open MvPolynomial AbcStatement NumberField Height

variable {k : ℕ}

theorem polynomial_rings_eq_of_mvpoly_poly_lem_662 {n e : ℕ} {G : MvPolynomial (Fin n) ℤ} (hG : G.IsHomogeneous e) (r : ℚ)
    (y : Fin n → ℚ) : aeval (r • y) G = r ^ e * aeval y G := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i, d i = e := by
    rw [← Finsupp.degree_eq_sum]
    by_contra h
    exact (mem_support_iff.mp hd) (hG.coeff_eq_zero h)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

theorem abelian_heights_eq_of_mvpoly_poly_lem_68 {n : ℕ} (G : MvPolynomial (Fin n) ℤ) (a : Fin n → ℤ) :
    aeval (fun i => (a i : ℚ)) G = ((eval a G : ℤ) : ℚ) := by
  rw [aeval_def, show algebraMap ℤ ℚ = (Int.castRingHom ℚ).comp (RingHom.id ℤ) from RingHom.ext_int _ _]
  exact (eval₂_comp_left (Int.castRingHom ℚ) (RingHom.id ℤ) a G).symm

theorem polynomial_rings_prop_of_mvpoly_poly_lem_948 (p : MvPolynomial (Fin (k + 2)) ℚ) (hp : aeval (mvpolyPolyDef_540 k) p = 0)
    (c : Fin k → ℚ) : aeval (fun i => aeval c (mvpolyPolyDef_376 k i)) p = 0 := by
  have h2 : algebraMap (MvPolynomial (Fin k) ℚ) (MvpolyPolyStruct318 k) (aeval (mvpolyPolyDef_376 k) p) = 0 := by
    rw [← MvPolynomial.aeval_algebraMap_apply]
    exact hp
  have hp' : aeval (mvpolyPolyDef_376 k) p = 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin k) ℚ) (MvpolyPolyStruct318 k))).1 h2
  rw [← comp_aeval_apply, hp', map_zero]

theorem abelian_heights_eq_of_sum_lem_2 (a : Fin (k + 2) → ℤ) (ha0 : a 0 ≠ 0) (hsum : ∑ i, a i = 0) :
    Arithmetic2.V.WittSubspaceNs1084.IsMvpolyPolyEqZeroPred18 (artinGaloisDef_110 k) (fun i : Fin (k + 2) => (a i : ℚ) / a 0) := by
  intro e p _ hp
  have h_ne_zero_hyp_982 : (a 0 : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha0
  have hy : ∀ i, aeval (fun j : Fin k => (a j.castSucc.succ : ℚ) / a 0) (mvpolyPolyDef_376 k i) =
      (a i : ℚ) / a 0 := by
    intro i
    induction i using Fin.cases with
    | zero => rw [artin_galois_eq_lem_8132, map_one, div_self h_ne_zero_hyp_982]
    | succ j =>
      induction j using Fin.lastCases with
      | last =>
        rw [Fin.succ_last, sum_eq_zero_lem_280]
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
      | cast j => rw [sum_eq_lem_1366, aeval_X]
  have h := polynomial_rings_prop_of_mvpoly_poly_lem_948 p hp (fun j : Fin k => (a j.castSucc.succ : ℚ) / a 0)
  rw [funext hy] at h
  exact h

theorem prod_eq_lem_312 (i : Fin (k + 2)) :
    prodDef_154 i * ∏ j, mvpolyPolyDef_540 k j = mvpolyPolyDef_540 k i :=
  div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun j _ => sum_ne_zero_lem_6 k j)

theorem abelian_heights_eq_of_prod_lem_2 {A : Subalgebra ℚ (artinGaloisDef_110 k).K}
    (hx : ∀ b, (artinGaloisDef_110 k).x b ∈ A) (hf : ∀ i, prodDef_154 i ∈ A) (φ : A →ₐ[ℚ] ℚ) (i : Fin (k + 2)) :
    φ ⟨prodDef_154 i, hf i⟩ * ∏ j : Fin (k + 2), φ ⟨(artinGaloisDef_110 k).x j, hx j⟩ =
      φ ⟨(artinGaloisDef_110 k).x i, hx i⟩ := by
  rw [← map_prod, ← map_mul]
  congr 1
  apply Subtype.ext
  rw [Subalgebra.coe_mul, SubmonoidClass.coe_finset_prod]
  exact prod_eq_lem_312 i

theorem abelian_heights_ne_zero_of_mvpoly_poly_lem_2 {e : ℕ} {G : MvPolynomial (Fin (k + 2)) ℤ} (hG : G.IsHomogeneous e) (a : Fin (k + 2) → ℤ)
    (ha0 : a 0 ≠ 0) (h_le_hyp_4510 : eval a G ≠ 0) : aeval (fun i => (a i : ℚ) / a 0) G ≠ 0 := by
  have h_ne_zero_hyp_982 : ((a 0 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha0
  have hy : (fun i => (a i : ℚ) / a 0) = (a 0 : ℚ)⁻¹ • fun i => (a i : ℚ) :=
    funext fun i => by simp [div_eq_inv_mul]
  rw [hy, polynomial_rings_eq_of_mvpoly_poly_lem_662 hG, abelian_heights_eq_of_mvpoly_poly_lem_68]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h_ne_zero_hyp_982)) (Int.cast_ne_zero.2 h_le_hyp_4510)

theorem mvpoly_poly_sum_eq_zero_lem_2 :
    aeval (mvpolyPolyDef_540 k) (∑ i, X i : MvPolynomial (Fin (k + 2)) ℤ) = 0 := by
  simp only [map_sum, aeval_X]
  exact mvpoly_poly_sum_eq_zero_lem_4 k

theorem exp_le_lem_430 (m : ℕ) : 1 ≤ naturalRadical m :=
  Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem abelian_heights_prop_lem_18 (h_mem_hyp_2430 : Arithmetic2.V.WittSubspaceNs1084.IsMvpolyPolyExistsPred268)
    (hV : IsAbelianHeightsExistsPred142) : IsMvpolyPolyAbsExistsPred42 := by
  intro n hn ε hε
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have h_le_hyp_3760 : 0 < 1 + ε := by linarith
  have hε' : 0 < ε / (1 + ε) := div_pos hε h_le_hyp_3760
  obtain ⟨U, C, hU⟩ := hV (artinGaloisDef_110 k) 1 0 (k + 2) (fun i => prodDef_154 i)
    (fun i => polynomial_rings_prop_lem_858 i) 1 (ε / (1 + ε)) hε'
  obtain ⟨e, G, h_step_hyp_59874, h_ne_zero_hyp_1812, h_step_hyp_28036⟩ := h_mem_hyp_2430 (artinGaloisDef_110 k) U.A U.matrix_linear_mem_lem_1556 U.fg
  refine ⟨G, e, Real.exp ((1 + ε) * C), h_step_hyp_59874, ?_, ?_⟩
  · rintro ⟨H, hH⟩
    apply h_ne_zero_hyp_1812
    have h0 : aeval (mvpolyPolyDef_540 k) G = 0 := by
      rw [hH, map_mul, mvpoly_poly_sum_eq_zero_lem_2, zero_mul]
    exact h0
  intro a hsum hgcd ha h_le_hyp_4510 i
  have ha0 : ((a 0 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (ha 0)
  set y : Fin (k + 2) → ℚ := fun i => (a i : ℚ) / a 0 with hy
  have hy' : y = (a 0 : ℚ)⁻¹ • fun i => (a i : ℚ) := funext fun i => by simp [hy, div_eq_inv_mul]
  have hy0 : y 0 = 1 := div_self ha0
  have h_ne_zero_hyp_1830 : ∀ i, y i ≠ 0 := fun i => div_ne_zero (Int.cast_ne_zero.2 (ha i)) ha0
  have h_tendsto_hyp_40 := abelian_heights_ne_zero_of_mvpoly_poly_lem_2 h_step_hyp_59874 a (ha 0) h_le_hyp_4510
  obtain ⟨φ, hφ⟩ := h_step_hyp_28036 ℚ y hy0 (abelian_heights_eq_of_sum_lem_2 a (ha 0) hsum) h_tendsto_hyp_40
  have h := hU ℚ (Module.finrank_self ℚ) φ
  have hxφ : (fun i => φ ⟨(artinGaloisDef_110 k).x i, U.matrix_linear_mem_lem_1556 i⟩) = y := funext fun i => hφ i
  have hfφ : (fun i => φ ⟨prodDef_154 i, U.artin_galois_mem_lem_482 i⟩) = (∏ j, y j)⁻¹ • y := by
    funext i
    have hm := abelian_heights_eq_of_prod_lem_2 U.matrix_linear_mem_lem_1556 U.artin_galois_mem_lem_482 φ i
    have h_prod_hyp : ∏ j : Fin (k + 2), φ ⟨(artinGaloisDef_110 k).x j, U.matrix_linear_mem_lem_1556 j⟩ = ∏ j, y j :=
      Finset.prod_congr rfl fun j _ => hφ j
    have hm' : φ ⟨prodDef_154 i, U.artin_galois_mem_lem_482 i⟩ * ∏ j, y j = y i := by
      rw [← h_prod_hyp, ← hφ i]
      exact hm
    have mvpoly_poly_tot_deg_le_lem_206 : ∏ j, y j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => h_ne_zero_hyp_1830 j
    rw [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, eq_div_iff mvpoly_poly_tot_deg_le_lem_206]
    exact hm'
  rw [hxφ] at h
  change logHeight (fun i => φ ⟨prodDef_154 i, U.artin_galois_mem_lem_482 i⟩) / ((1 : ℕ) : ℝ) ≤ _ at h
  rw [hfφ] at h
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ j, y j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => h_ne_zero_hyp_1830 j
  have hhf : logHeight ((∏ j, y j)⁻¹ • y) = logHeight y := by
    rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_smul_eq_mulHeight _ (inv_ne_zero mvpoly_poly_tot_deg_le_lem_206)]
  have hhy : logHeight y = Real.log ((⨆ j, |a j| : ℤ) : ℝ) := by
    rw [hy', logHeight_eq_log_mulHeight, mulHeight_smul_eq_mulHeight _ (inv_ne_zero ha0)]
    exact Rat.logHeight_eq_max_abs_of_gcd_eq_one hgcd
  have hdisc : Real.log |((discr ℚ : ℤ) : ℝ)| = 0 := by rw [discr_rat]; simp
  rw [hhf, hdisc] at h
  simp only [Nat.cast_one, div_one, one_mul, Nat.cast_zero, zero_add, add_zero, mul_one] at h
  set M : ℝ := ((⨆ j, |a j| : ℤ) : ℝ) with hM
  set R : ℝ := (naturalRadical (∏ j, a j).natAbs : ℝ) with hR
  have hT : (artinGaloisDef_110 k).IsPrimeSpectrumIdealNormIdealLtPred4 (F := ℚ) y ≤ Real.log R := abelian_heights_prop_lem_548 a ha
  have h_step_hyp_14068 : 0 < R := by rw [hR]; exact_mod_cast exp_le_lem_430 _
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
    rw [hhy, show logHeight (ι := Fin ((artinGaloisDef_110 k).M + 1)) y = Real.log M from hhy] at h
    calc Real.log M ≤ (artinGaloisDef_110 k).IsPrimeSpectrumIdealNormIdealLtPred4 (F := ℚ) y + ε / (1 + ε) * Real.log M + C := h
      _ ≤ Real.log R + ε / (1 + ε) * Real.log M + C := by linarith
  have hL' : Real.log M ≤ (1 + ε) * Real.log R + (1 + ε) * C := by
    have hmul := mul_le_mul_of_nonneg_left hL h_le_hyp_3760.le
    have hee : (1 + ε) * (ε / (1 + ε)) = ε := by field_simp
    have matrix_linear_eq_lem_5150 : (1 + ε) * (Real.log R + ε / (1 + ε) * Real.log M + C) =
        (1 + ε) * Real.log R + ε * Real.log M + (1 + ε) * C := by
      rw [mul_add, mul_add, ← mul_assoc, hee]
    linarith
  calc |(a i : ℝ)| ≤ M := hai
    _ = Real.exp (Real.log M) := (Real.exp_log (by linarith)).symm
    _ ≤ Real.exp ((1 + ε) * C + Real.log R * (1 + ε)) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp ((1 + ε) * C) * R ^ (1 + ε) := by rw [Real.exp_add, Real.rpow_def_of_pos h_step_hyp_14068]

end Arithmetic2.V.PolynomialRingsNs496

namespace AbcStatement

theorem abelian_heights_eq_lem_780 : IsAbelianHeightsExistsPred142 → IsMvpolyPolyAbsExistsPred42 :=
  Arithmetic2.V.PolynomialRingsNs496.abelian_heights_prop_lem_18 Arithmetic2.V.WittSubspaceNs1084.artin_galois_eq_lem_5744

end AbcStatement
