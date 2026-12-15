module

public import Proofs.CoreArithmetic.AbelianHeightsNs156PolynomialRingsNs942
public import Proofs.PolynomialRings.MatrixLinearNs1572IrredDegEq
public import Proofs.CoreArithmetic.CorollariesDiscrCardLe
public import Proofs.WittSubspace.CorollariesWittSubspaceEq
public import Proofs.WittSubspace.CorollariesFinrankLt70

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open NumberField Module AbcStatement Arithmetic2.V.EffectiveForm

private theorem abelian_heights_prop_lem_178 {e e' : ℕ} {σ R : Type} [CommRing R] {t : σ → R}
    (h : Exceptional e t) (he : e ≤ e') : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans he, hb.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, hz⟩

private theorem artin_galois_eq_of_inj_lem {F : Type} [Field F] [CharZero F] {j : F} (hj : j ^ 2 = -1) :
    Function.Injective fun P : ℚ × ℚ => (P.1 : F) + j * P.2 := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only at h
  have supp_coeff_le_of_mvpoly_poly_lem_80 : b = d := by
    by_contra coeff_ne_zero_of_val_lem
    have hsub : ((b - d : ℚ) : F) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr coeff_ne_zero_of_val_lem
    have h_le_hyp_10940 : j = ((c - a) / (b - d) : ℚ) := by
      push_cast at hsub ⊢
      field_simp
      linear_combination h
    rw [h_le_hyp_10940] at hj
    have hq : ((c - a) / (b - d)) ^ 2 = (-1 : ℚ) := by exact_mod_cast hj
    nlinarith [sq_nonneg ((c - a) / (b - d))]
  subst supp_coeff_le_of_mvpoly_poly_lem_80
  simp only [add_left_inj, Rat.cast_inj] at h
  rw [h]

private theorem artin_galois_eq_lem_5948 {F : Type} [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) {j : F}
    (hj : j ^ 2 = -1) (hτ : τ j = -j) (u v : ℚ) :
    ((u : F) + j * v) * τ ((u : F) + j * v) = ((u ^ 2 + v ^ 2 : ℚ) : F) := by
  rw [map_add, map_mul, map_ratCast, map_ratCast, hτ]
  push_cast
  linear_combination (-(v : F) ^ 2) * hj

private theorem discr_le_of_finrank_lem {F : Type} [Field F] [NumberField F] (hd : finrank ℚ F = 2)
    {j : F} (hj : j ^ 2 = -1) : (discr F).natAbs ≤ 4 := by
  have hint : IsIntegral ℤ j := ⟨Polynomial.X ^ 2 + Polynomial.C 1,
    Polynomial.monic_X_pow_add_C _ two_ne_zero, by simp [hj]⟩
  have hbot : IntermediateField.adjoin ℚ ({j} : Set F) ≠ ⊥ := by
    rw [Ne, IntermediateField.adjoin_simple_eq_bot_iff, IntermediateField.mem_bot]
    rintro ⟨q, hq⟩
    have h : ((q ^ 2 : ℚ) : F) = ((-1 : ℚ) : F) := by push_cast; rw [← hj, ← hq]; rfl
    have := Rat.cast_injective h
    nlinarith [sq_nonneg q]
  have htop : IntermediateField.adjoin ℚ ({j} : Set F) = ⊤ := by
    refine IntermediateField.eq_of_le_of_finrank_le le_top ?_
    rw [IntermediateField.finrank_top', hd]
    have h1 : finrank ℚ (IntermediateField.adjoin ℚ ({j} : Set F)) ≠ 1 :=
      fun h => hbot (IntermediateField.finrank_eq_one_iff.1 h)
    have h0 : 0 < finrank ℚ (IntermediateField.adjoin ℚ ({j} : Set F)) := finrank_pos
    omega
  have hnorm (ψ : F →+* ℂ) : ‖ψ j‖ ≤ 1 := by
    have h2 : ‖ψ j‖ ^ 2 = 1 := by rw [← norm_pow, ← map_pow, hj, map_neg, map_one, norm_neg,
      norm_one]
    nlinarith [norm_nonneg (ψ j)]
  have hdisc := core_arithmetic_eq_lem_13104 F j 1 le_rfl hint htop hnorm
  have hpos : (0 : ℝ) < |(discr F : ℝ)| := by exact_mod_cast abs_pos.2 (discr_ne_zero F)
  rw [hd, show ((2 : ℕ) : ℝ) * ((2 : ℕ) - 1) * Real.log (2 * 1) = Real.log 4 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num] at hdisc
  have := (Real.log_le_log_iff hpos (by norm_num)).1 hdisc
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at this
  exact_mod_cast this

private theorem log_le_lem_392 {F : Type} [Field F] [NumberField F] (n : ℕ) : ht (n : F) ≤ n := by
  have h := Corollaries.log_abs_le_lem_132 (F := F) n
  push_cast at h
  rw [h]
  have hm : (1 : ℝ) ≤ max |(n : ℝ)| 1 := le_max_right _ _
  have hl := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < max |(n : ℝ)| 1)
  have hn : max |(n : ℝ)| 1 ≤ n + 1 := max_le (by rw [abs_of_nonneg (Nat.cast_nonneg n)]; linarith)
    (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  linarith

private theorem artin_galois_le_lem_2774 {g : ℕ} {q : ℚ} (hq : AbelianHeightsFieldNs6 g q) : -(g : ℚ) ≤ q := by
  have hnum : (-(g : ℤ)) ≤ q.num := by
    have := hq.1
    omega
  have hden : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  have hmul : q * q.den = q.num := Rat.mul_den_eq_num q
  have h_mem_hyp_3568 : -(g : ℚ) ≤ q.num := by exact_mod_cast hnum
  by_contra h
  have h' := not_le.mp h
  have hg : (0 : ℚ) ≤ g := Nat.cast_nonneg g
  nlinarith

private theorem artin_galois_prop_lem_346 {R : ℕ} {q : ℚ} (hq : AbelianHeightsFieldNs6 R q) (y : ℚ) :
    Exceptional (2 * R) ![q, y] := by
  classical
  set H : MvPolynomial (Fin 2) ℤ :=
    MvPolynomial.monomial (Finsupp.single 0 1) (q.den : ℤ) - MvPolynomial.monomial 0 q.num with hH
  have coeff_ne_zero_of_val_lem : Finsupp.single (0 : Fin 2) 1 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  have hc1 : H.coeff (Finsupp.single 0 1) = q.den := by
    simp only [hH, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, coeff_ne_zero_of_val_lem.symm, ↓reduceIte,
      sub_zero]
  have hc0 : H.coeff 0 = -q.num := by
    simp only [hH, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, coeff_ne_zero_of_val_lem, ↓reduceIte,
      zero_sub]
  have hden : 1 ≤ R := q.den_pos.trans_le hq.2
  refine ⟨H, fun h => ?_, ⟨?_, ?_⟩, ?_⟩
  · have h0 : (q.den : ℤ) = 0 := by rw [← hc1, h]; simp
    exact q.den_ne_zero (by exact_mod_cast h0)
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp; omega)
    · exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
  · have hsupp : H.support ⊆ {Finsupp.single 0 1, 0} := by
      refine (MvPolynomial.support_sub _ _ _).trans (Finset.union_subset ?_ ?_)
      · exact (MvPolynomial.support_monomial_subset).trans (by simp)
      · exact (MvPolynomial.support_monomial_subset).trans (by simp)
    calc ∑ a ∈ H.support, (H.coeff a).natAbs
        ≤ ∑ a ∈ ({Finsupp.single 0 1, 0} : Finset (Fin 2 →₀ ℕ)), (H.coeff a).natAbs :=
          Finset.sum_le_sum_of_subset hsupp
      _ = q.den + q.num.natAbs := by rw [Finset.sum_pair coeff_ne_zero_of_val_lem, hc1, hc0]; simp
      _ ≤ 2 * R := by have := hq.1; have := hq.2; omega
      _ ≤ 2 ^ (2 * R) := (Nat.lt_two_pow_self).le
  · simp [hH, MvPolynomial.aeval_monomial]

theorem artin_galois_eq_lem_7564 : IsCoreArithmeticEqPred1404 := by
  intro G G' hL hR h_step_hyp_12104 hCE g P hP hPb x y hdist
  have hG := hL.1
  obtain ⟨F, _, _, hd, τ, j, hj, hτ⟩ := Corollaries.MatrixLinearNs1572.polynomial_rings_eq_lem_2090
  set c : ℕ := g + 1 with hc
  set g1 : ℕ := 3 * g + 4 with hg1
  have h_le_hyp_2626 : g1 ≤ G^[2] g := by
    have h := hG.tensor_liouville_le_lem_8 (i := 1) (hG.witt_subspace_le_lem_236 g) (hG.witt_subspace_le_lem_236 g)
    exact le_trans (by nlinarith) h
  have hb : G g1 ≤ G^[3] g := hG.abelian_heights_le_lem_2 h_le_hyp_2626
  have h_le_hyp_4496 : g1 + 2 ≤ G g1 := hG.witt_subspace_le_lem_236 g1
  have h_step_hyp_59622 : ht j = 0 := by
    have h := Corollaries.finrank_ne_zero_lem_20 j 4
    rw [show j ^ 4 = 1 by rw [show j ^ 4 = (j ^ 2) ^ 2 by ring, hj]; norm_num,
      Corollaries.log_height_log_eq_zero_lem_2] at h
    push_cast at h
    linarith
  have h_le_hyp_8566 (q : ℚ) (hq : AbelianHeightsFieldNs6 g q) : ht (q : F) ≤ g := (hR F q g).1 hq
  set p : Fin 4 → F := fun i => ((P i).1 : F) + (c : F) + j * (P i).2 with hp
  have hpq (i : Fin 4) : p i = (((P i).1 + c : ℚ) : F) + j * (((P i).2 : ℚ) : F) := by
    simp only [hp]; push_cast; ring
  have hpos (i : Fin 4) : (P i).1 + c ≠ 0 := by
    have := artin_galois_le_lem_2774 (hPb i).1
    rw [hc]; push_cast
    intro h; linarith
  have hinj : Function.Injective p := by
    intro i k hik
    rw [hpq, hpq] at hik
    have := artin_galois_eq_of_inj_lem hj (a₁ := ((P i).1 + c, (P i).2)) (a₂ := ((P k).1 + c, (P k).2)) hik
    simp only [Prod.mk.injEq, add_left_inj] at this
    exact hP (Prod.ext this.1 this.2)
  have coeff_ne_zero_of_val_lem (i : Fin 4) : p i ≠ 0 := by
    intro h0
    have h : (((P i).1 + c : ℚ) : F) + j * (((P i).2 : ℚ) : F) =
        ((0 : ℚ) : F) + j * ((0 : ℚ) : F) := by
      rw [← hpq, h0]; simp
    have := artin_galois_eq_of_inj_lem hj (a₁ := ((P i).1 + c, (P i).2)) (a₂ := (0, 0)) h
    exact hpos i (Prod.mk.injEq _ _ _ _ ▸ this).1
  have diff_on_diff_exists_lem_8 := Real.log_two_lt_d9
  have h_le_hyp_11060 : ht (c : F) ≤ g + 1 := by
    exact (log_le_lem_392 c).trans_eq (by rw [hc]; push_cast; ring)
  have hph (i : Fin 4) : ht (p i) ≤ g1 := by
    have h1 := Corollaries.log_le_lem_156 ((P i).1 : F) (c : F)
    have h2 := Corollaries.log_height_le_lem_132 j (((P i).2 : ℚ) : F)
    have h3 := Corollaries.log_le_lem_156 (((P i).1 : F) + (c : F)) (j * (((P i).2 : ℚ) : F))
    have ha := h_le_hyp_8566 _ (hPb i).1
    have hb' := h_le_hyp_8566 _ (hPb i).2
    rw [hg1]; push_cast
    simp only [hp]
    linarith
  have hF : AbelianHeightsFieldNs2 g1 F := ⟨by omega, (discr_le_of_finrank_lem hd hj).trans (by omega)⟩
  set z : F := (x : F) + (c : F) + j * y with hz
  have h_eq_hyp_4402 : τ z = (x : F) + (c : F) - j * y := by
    rw [hz, map_add, map_add, map_mul, map_ratCast, map_natCast, map_ratCast, hτ]; ring
  have hsq (i : Fin 4) : ∃ r : F, (z - p i) * τ (z - p i) = r ^ 2 := by
    obtain ⟨t, ht⟩ := hdist i
    refine ⟨t, ?_⟩
    have hsub : z - p i = ((x - (P i).1 : ℚ) : F) + j * ((y - (P i).2 : ℚ) : F) := by
      simp only [hz, hp]; push_cast; ring
    rw [hsub, artin_galois_eq_lem_5948 τ hj hτ, ht]
    push_cast; ring
  rcases h_step_hyp_12104 g1 F τ p hF hinj coeff_ne_zero_of_val_lem hph z hsq with hex | h_step_hyp_22656
  ·
    rw [h_eq_hyp_4402] at hex
    have h := hCE (G g1) c F τ j hd hj hτ (by omega) x y hex
    exact abelian_heights_prop_lem_178 h (hL.le (hG.abelian_heights_le_lem_2 hb) (by norm_num))
  ·
    set b : ℕ := G g1 with h_step_hyp_54758
    have hxz : (x : F) = (z + τ z) / 2 - c := by rw [h_eq_hyp_4402, hz]; field_simp; ring
    have h2 : ht (2 : F) ≤ Real.log 2 := by
      have := Corollaries.log_le_lem_156 (1 : F) 1
      rw [one_add_one_eq_two, Corollaries.log_height_log_eq_zero_lem_2] at this; linarith
    have hxh : ht (x : F) ≤ ((3 * b : ℕ) : ℝ) := by
      have h1 := Corollaries.abelian_heights_le_lem_870 ((z + τ z) / 2) (c : F)
      have h3 := Corollaries.log_height_le_lem_150 (z + τ z) 2
      have h4 := Corollaries.log_le_lem_156 z (τ z)
      rw [witt_subspace_eq_lem_2014 F τ] at h4
      have hgb : (g : ℝ) + 4 ≤ b := by exact_mod_cast (by omega : g + 4 ≤ b)
      rw [hxz]; push_cast
      linarith
    have hxR := (hR F x (3 * b)).2 hxh
    refine abelian_heights_prop_lem_178 (artin_galois_prop_lem_346 hxR y) (hL.le (i := 6) ?_ (by norm_num))
    have h3 : 3 ≤ G^[3] g := hG.up ((by norm_num : 3 ≤ 1000).trans (hG.core_arithmetic_le_lem_2840 g)) (by norm_num)
    have h_step_hyp_14808 : 3 * b ≤ G^[4] g := hG.tensor_liouville_le_lem_8 h3 hb
    have hR' : 3 ^ (3 * b) ≤ G^[5] g := hG.artin_galois_le_of_nat_deg_lem (hG.up h3 (by norm_num)) h_step_hyp_14808
    exact hG.tensor_liouville_le_lem_8 (hG.up ((by norm_num : 2 ≤ 1000).trans (hG.core_arithmetic_le_lem_2840 g)) (by norm_num)) hR'

end Corollaries.AbelianHeightsNs156
