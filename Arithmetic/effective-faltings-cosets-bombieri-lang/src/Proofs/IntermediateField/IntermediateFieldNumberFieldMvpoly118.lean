module

public import Proofs.NumberField.NumberFieldFinrankAlgHom8
public import Proofs.NumberField.NumberFieldPolyFinrank22
public import Proofs.NumberField.NumberFieldMatrixDetEq9
public import Proofs.NumberField.NumberFieldPlaceIdealEq9
public import Proofs.NumberField.NumberFieldPlaceFinrankLt5

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs1893

open NumberField Module aux_sym_4157 aux_sym_5167.V.aux_sym_7037

private theorem aux_lem_7501 {e e' : ℕ} {σ R : Type} [CommRing R] {t : σ → R}
    (h : aux_sym_6190 e t) (he : e ≤ e') : aux_sym_6190 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans he, hb.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, hz⟩

private theorem aux_injective_lem_18 {F : Type} [Field F] [CharZero F] {j : F} (hj : j ^ 2 = -1) :
    Function.Injective fun P : ℚ × ℚ => (P.1 : F) + j * P.2 := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only at h
  have aux_sym_7917 : b = d := by
    by_contra aux_sym_8036
    have hsub : ((b - d : ℚ) : F) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr aux_sym_8036
    have h_step_39101 : j = ((c - a) / (b - d) : ℚ) := by
      push_cast at hsub ⊢
      field_simp
      linear_combination h
    rw [h_step_39101] at hj
    have hq : ((c - a) / (b - d)) ^ 2 = (-1 : ℚ) := by exact_mod_cast hj
    nlinarith [sq_nonneg ((c - a) / (b - d))]
  subst aux_sym_7917
  simp only [add_left_inj, Rat.cast_inj] at h
  rw [h]

private theorem eq_of_number_field_alg_hom_lem_7 {F : Type} [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) {j : F}
    (hj : j ^ 2 = -1) (hτ : τ j = -j) (u v : ℚ) :
    ((u : F) + j * v) * τ ((u : F) + j * v) = ((u ^ 2 + v ^ 2 : ℚ) : F) := by
  rw [map_add, map_mul, map_ratCast, map_ratCast, hτ]
  push_cast
  linear_combination (-(v : F) ^ 2) * hj

private theorem le_of_number_field_finrank_lem_3 {F : Type} [Field F] [NumberField F] (hd : finrank ℚ F = 2)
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
  have hdisc := aux_lem_16943 F j 1 le_rfl hint htop hnorm
  have hpos : (0 : ℝ) < |(discr F : ℝ)| := by exact_mod_cast abs_pos.2 (discr_ne_zero F)
  rw [hd, show ((2 : ℕ) : ℝ) * ((2 : ℕ) - 1) * Real.log (2 * 1) = Real.log 4 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num] at hdisc
  have := (Real.log_le_log_iff hpos (by norm_num)).1 hdisc
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at this
  exact_mod_cast this

private theorem aux_sym_2843 {F : Type} [Field F] [NumberField F] (n : ℕ) : ht (n : F) ≤ n := by
  have h := AuxNs3019.log_lem_44 (F := F) n
  push_cast at h
  rw [h]
  have hm : (1 : ℝ) ≤ max |(n : ℝ)| 1 := le_max_right _ _
  have hl := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < max |(n : ℝ)| 1)
  have hn : max |(n : ℝ)| 1 ≤ n + 1 := max_le (by rw [abs_of_nonneg (Nat.cast_nonneg n)]; linarith)
    (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  linarith

private theorem aux_le_lem_7786 {g : ℕ} {q : ℚ} (hq : AuxNs4904 g q) : -(g : ℚ) ≤ q := by
  have hnum : (-(g : ℤ)) ≤ q.num := by
    have := hq.1
    omega
  have hden : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  have hmul : q * q.den = q.num := Rat.mul_den_eq_num q
  have h_step_45989 : -(g : ℚ) ≤ q.num := by exact_mod_cast hnum
  by_contra h
  have h' := not_le.mp h
  have hg : (0 : ℚ) ≤ g := Nat.cast_nonneg g
  nlinarith

private theorem aux_lem_3776 {R : ℕ} {q : ℚ} (hq : AuxNs4904 R q) (y : ℚ) :
    aux_sym_6190 (2 * R) ![q, y] := by
  classical
  set H : MvPolynomial (Fin 2) ℤ :=
    MvPolynomial.monomial (Finsupp.single 0 1) (q.den : ℤ) - MvPolynomial.monomial 0 q.num with hH
  have aux_sym_8036 : Finsupp.single (0 : Fin 2) 1 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  have hc1 : H.coeff (Finsupp.single 0 1) = q.den := by
    simp only [hH, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, aux_sym_8036.symm, ↓reduceIte,
      sub_zero]
  have hc0 : H.coeff 0 = -q.num := by
    simp only [hH, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, aux_sym_8036, ↓reduceIte,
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
      _ = q.den + q.num.natAbs := by rw [Finset.sum_pair aux_sym_8036, hc1, hc0]; simp
      _ ≤ 2 * R := by have := hq.1; have := hq.2; omega
      _ ≤ 2 ^ (2 * R) := (Nat.lt_two_pow_self).le
  · simp [hH, MvPolynomial.aeval_monomial]

theorem aux_lem_24166 : auxDef_6655 := by
  intro G G' hL hR h_step_10666 hCE g P hP hPb x y hdist
  have hG := hL.1
  obtain ⟨F, _, _, hd, τ, j, hj, hτ⟩ := AuxNs3019.AuxNs3904.aux_lem_9549
  set c : ℕ := g + 1 with hc
  set g1 : ℕ := 3 * g + 4 with hg1
  have h_step_9725 : g1 ≤ G^[2] g := by
    have h := hG.aux_sym_351 (i := 1) (hG.aux_le_lem_2123 g) (hG.aux_le_lem_2123 g)
    exact le_trans (by nlinarith) h
  have hb : G g1 ≤ G^[3] g := hG.aux_le_lem_6 h_step_9725
  have h_step_16354 : g1 + 2 ≤ G g1 := hG.aux_le_lem_2123 g1
  have h_step_52762 : ht j = 0 := by
    have h := AuxNs3019.aux_eq_lem_12976 j 4
    rw [show j ^ 4 = 1 by rw [show j ^ 4 = (j ^ 2) ^ 2 by ring, hj]; norm_num,
      AuxNs3019.aux_sym_7452] at h
    push_cast at h
    linarith
  have h_step_30729 (q : ℚ) (hq : AuxNs4904 g q) : ht (q : F) ≤ g := (hR F q g).1 hq
  set p : Fin 4 → F := fun i => ((P i).1 : F) + (c : F) + j * (P i).2 with hp
  have hpq (i : Fin 4) : p i = (((P i).1 + c : ℚ) : F) + j * (((P i).2 : ℚ) : F) := by
    simp only [hp]; push_cast; ring
  have hpos (i : Fin 4) : (P i).1 + c ≠ 0 := by
    have := aux_le_lem_7786 (hPb i).1
    rw [hc]; push_cast
    intro h; linarith
  have hinj : Function.Injective p := by
    intro i k hik
    rw [hpq, hpq] at hik
    have := aux_injective_lem_18 hj (a₁ := ((P i).1 + c, (P i).2)) (a₂ := ((P k).1 + c, (P k).2)) hik
    simp only [Prod.mk.injEq, add_left_inj] at this
    exact hP (Prod.ext this.1 this.2)
  have aux_sym_8036 (i : Fin 4) : p i ≠ 0 := by
    intro h0
    have h : (((P i).1 + c : ℚ) : F) + j * (((P i).2 : ℚ) : F) =
        ((0 : ℚ) : F) + j * ((0 : ℚ) : F) := by
      rw [← hpq, h0]; simp
    have := aux_injective_lem_18 hj (a₁ := ((P i).1 + c, (P i).2)) (a₂ := (0, 0)) h
    exact hpos i (Prod.mk.injEq _ _ _ _ ▸ this).1
  have aux_sym_5417 := Real.log_two_lt_d9
  have h_step_39626 : ht (c : F) ≤ g + 1 := by
    exact (aux_sym_2843 c).trans_eq (by rw [hc]; push_cast; ring)
  have hph (i : Fin 4) : ht (p i) ≤ g1 := by
    have h1 := AuxNs3019.aux_le_lem_992 ((P i).1 : F) (c : F)
    have h2 := AuxNs3019.aux_sym_8418 j (((P i).2 : ℚ) : F)
    have h3 := AuxNs3019.aux_le_lem_992 (((P i).1 : F) + (c : F)) (j * (((P i).2 : ℚ) : F))
    have ha := h_step_30729 _ (hPb i).1
    have hb' := h_step_30729 _ (hPb i).2
    rw [hg1]; push_cast
    simp only [hp]
    linarith
  have hF : AuxNs3331 g1 F := ⟨by omega, (le_of_number_field_finrank_lem_3 hd hj).trans (by omega)⟩
  set z : F := (x : F) + (c : F) + j * y with hz
  have h_step_25136 : τ z = (x : F) + (c : F) - j * y := by
    rw [hz, map_add, map_add, map_mul, map_ratCast, map_natCast, map_ratCast, hτ]; ring
  have hsq (i : Fin 4) : ∃ r : F, (z - p i) * τ (z - p i) = r ^ 2 := by
    obtain ⟨t, ht⟩ := hdist i
    refine ⟨t, ?_⟩
    have hsub : z - p i = ((x - (P i).1 : ℚ) : F) + j * ((y - (P i).2 : ℚ) : F) := by
      simp only [hz, hp]; push_cast; ring
    rw [hsub, eq_of_number_field_alg_hom_lem_7 τ hj hτ, ht]
    push_cast; ring
  rcases h_step_10666 g1 F τ p hF hinj aux_sym_8036 hph z hsq with hex | h_step_20032
  ·
    rw [h_step_25136] at hex
    have h := hCE (G g1) c F τ j hd hj hτ (by omega) x y hex
    exact aux_lem_7501 h (hL.le (hG.aux_le_lem_6 hb) (by norm_num))
  ·
    set b : ℕ := G g1 with h_step_48490
    have hxz : (x : F) = (z + τ z) / 2 - c := by rw [h_step_25136, hz]; field_simp; ring
    have h2 : ht (2 : F) ≤ Real.log 2 := by
      have := AuxNs3019.aux_le_lem_992 (1 : F) 1
      rw [one_add_one_eq_two, AuxNs3019.aux_sym_7452] at this; linarith
    have hxh : ht (x : F) ≤ ((3 * b : ℕ) : ℝ) := by
      have h1 := AuxNs3019.log_le_lem_657 ((z + τ z) / 2) (c : F)
      have h3 := AuxNs3019.aux_le_lem_9477 (z + τ z) 2
      have h4 := AuxNs3019.aux_le_lem_992 z (τ z)
      rw [aux_sym_6345 F τ] at h4
      have hgb : (g : ℝ) + 4 ≤ b := by exact_mod_cast (by omega : g + 4 ≤ b)
      rw [hxz]; push_cast
      linarith
    have hxR := (hR F x (3 * b)).2 hxh
    refine aux_lem_7501 (aux_lem_3776 hxR y) (hL.le (i := 6) ?_ (by norm_num))
    have h3 : 3 ≤ G^[3] g := hG.up ((by norm_num : 3 ≤ 1000).trans (hG.aux_le_lem_4309 g)) (by norm_num)
    have h_step_13057 : 3 * b ≤ G^[4] g := hG.aux_sym_351 h3 hb
    have hR' : 3 ^ (3 * b) ≤ G^[5] g := hG.aux_sym_32 (hG.up h3 (by norm_num)) h_step_13057
    exact hG.aux_sym_351 (hG.up ((by norm_num : 2 ≤ 1000).trans (hG.aux_le_lem_4309 g)) (by norm_num)) hR'

end AuxNs3019.AuxNs1893
