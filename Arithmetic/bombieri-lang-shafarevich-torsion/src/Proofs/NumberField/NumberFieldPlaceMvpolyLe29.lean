import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldDerivation
import Proofs.Derivation.DerivationMvpolyAlgHomEq4
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq14

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace aux_sym_8266.aux_sym_6392.AuxNs1963

open aux_sym_8266.aux_sym_6392 aux_sym_8266.aux_sym_6392.A aux_sym_8266.G MvPolynomial NumberField

noncomputable section

lemma log_le_lem_511 (y : ℝ) : Real.log y ≤ Real.posLog y := by
  rw [Real.posLog]; exact le_max_right _ _

lemma aux_lem_14 {K1 : Type} [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (x : K1) :
    -Height.logHeight₁ x ≤ Real.log ‖ι x‖ := by
  have h := NumberField.logHeight₁_eq (x⁻¹)
  rw [Height.logHeight₁_inv] at h
  set w := InfinitePlace.mk ι
  have hw : w (x⁻¹) = ‖ι x‖⁻¹ := by rw [InfinitePlace.apply, map_inv₀, norm_inv]
  have h1 : 0 ≤ ∑ᶠ v : FinitePlace K1, Real.posLog (v x⁻¹) :=
    finsum_nonneg fun v => Real.posLog_nonneg
  have h2 : (w.mult : ℝ) * Real.posLog (w x⁻¹) ≤ ∑ v : InfinitePlace K1, (v.mult : ℝ) * Real.posLog (v x⁻¹) :=
    Finset.single_le_sum (f := fun v : InfinitePlace K1 => (v.mult : ℝ) * Real.posLog (v x⁻¹))
      (fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w)
  have h3 : Real.posLog (w x⁻¹) ≤ (w.mult : ℝ) * Real.posLog (w x⁻¹) :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  have h4 := log_le_lem_511 (w x⁻¹)
  have h5 : Real.log (w x⁻¹) = -Real.log ‖ι x‖ := by rw [hw, Real.log_inv]
  linarith

lemma option_eq_lem_18 {K1 : Type} [Field K1] (l1 : K1) (r : Fin 3 → K1) :
    optionDef_69 (aux_sym_7047 l1 r) = aux_sym_7047 l1 r ∘ (fun o : Option (Fin 9) => o.elim 0 id) := by
  funext o
  cases o with
  | none => simp [optionDef_69, aux_sym_7047]
  | some j => rfl

lemma aux_le_lem_4115 {K1 : Type} [Field K1] [NumberField K1] (l1 : K1) (r : Fin 3 → K1)
    (G : MvPolynomial (Fin 9) ℤ) :
    Height.logHeight₁ (aeval (aux_sym_7047 l1 r) G) ≤
      G.totalDegree * Height.logHeight (aux_sym_7047 l1 r) + Module.finrank ℚ K1 * Real.log (aux_sym_1060 G) := by
  have h := aux_sym_8266.G.aux_lem_2061 K1 (Fin 9) G (aux_sym_7047 l1 r)
  have h2 : Height.logHeight (optionDef_69 (aux_sym_7047 l1 r)) ≤ Height.logHeight (aux_sym_7047 l1 r) := by
    rw [option_eq_lem_18]; exact Height.logHeight_comp_le _ _
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) G.totalDegree)
  linarith

lemma aux_sym_2120 {l : ℂ} (Λ : AuxNs420 l) : 1 ≤ Λ.N := by
  unfold AuxNs420.N
  have hind := (LinearIndependent.pair_iff).1 Λ.L1.indep
  by_contra hN
  have hd : Λ.M.det = 0 := by omega
  rw [Matrix.det_fin_two] at hd
  have hd' : ((Λ.M 0 0 : ℂ) * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0) = 0 := by exact_mod_cast hd
  have e1 : ((Λ.M 1 1 : ℝ) : ℂ) * Λ.L1.ω₁ + ((-(Λ.M 0 1 : ℝ) : ℝ) : ℂ) * Λ.L1.ω₂ = 0 := by
    rw [Λ.aux_sym_7333, Λ.hM1]; push_cast; linear_combination Λ.L2.ω₁ * hd'
  have e2 : ((Λ.M 1 0 : ℝ) : ℂ) * Λ.L1.ω₁ + ((-(Λ.M 0 0 : ℝ) : ℝ) : ℂ) * Λ.L1.ω₂ = 0 := by
    rw [Λ.aux_sym_7333, Λ.hM1]; push_cast; linear_combination -Λ.L2.ω₂ * hd'
  have r1 := hind (Λ.M 1 1 : ℝ) (-(Λ.M 0 1 : ℝ)) (by simpa [Complex.real_smul] using e1)
  have r2 := hind (Λ.M 1 0 : ℝ) (-(Λ.M 0 0 : ℝ)) (by simpa [Complex.real_smul] using e2)
  have aux_sym_669 : Λ.M 0 0 = 0 := by have := r2.2; exact_mod_cast neg_eq_zero.mp this
  have h_step_35356 : Λ.M 0 1 = 0 := by have := r1.2; exact_mod_cast neg_eq_zero.mp this
  have hw : Λ.L1.ω₁ = 0 := by rw [Λ.aux_sym_7333, aux_sym_669, h_step_35356]; simp
  have := (hind 1 0 (by simp [hw])).1
  exact one_ne_zero this

lemma aux_le_lem_7207 {K1 : Type} [Field K1] [NumberField K1] (x : K1) : 0 ≤ aux_sym_8266.aux_decl_372 x := by
  have h := aux_sym_8266.G.number_field_finrank_eq_lem K1 x
  have h0 := Height.zero_le_logHeight₁ x
  have hd : (0 : ℝ) < Module.finrank ℚ K1 := by exact_mod_cast Module.finrank_pos
  rw [h] at h0
  by_contra hneg
  have := mul_neg_of_pos_of_neg hd (not_le.mp hneg)
  linarith

lemma aux_sym_9480 (L d h aux_sym_9989 lL T : ℝ) (aux_sym_1538 : 1 ≤ d) (h_step_53698 : 1000 * d * h ≤ L) (hh : 26 ≤ h)
    (h_step_8977 : 26 * aux_sym_9989 ≤ h) (h_step_16352 : 0 ≤ aux_sym_9989) (h_step_40477 : lL ≤ L) (h_step_25820 : 0 ≤ lL) (hT : 0 < T)
    (hL : 46000 ≤ L) :
    3 * T * (d * h) + d * (T * aux_sym_9989 + 119 * T * lL) < L ^ 2 * T / 4 := by
  have aux_sym_6653 : 0 < d := by linarith
  have e1 : d * h ≤ L / 1000 := by linarith
  have e2 : 26 * d ≤ L / 1000 := by nlinarith
  have aux_sym_7858 : d * aux_sym_9989 ≤ L / 26000 := by nlinarith
  have aux_sym_755 : d * lL ≤ d * L := mul_le_mul_of_nonneg_left h_step_40477 aux_sym_6653.le
  have aux_sym_6595 : d * L ≤ L * L / 26000 := by nlinarith
  have aux_sym_8197 : 3 * T * (d * h) ≤ 3 * T * (L / 1000) := by nlinarith
  have h_step_33036 : d * (T * aux_sym_9989 + 119 * T * lL) = T * (d * aux_sym_9989) + 119 * T * (d * lL) := by ring
  have aux_sym_8291 : T * (d * aux_sym_9989) ≤ T * (L / 26000) := by nlinarith
  have aux_sym_1340 : 119 * T * (d * lL) ≤ 119 * T * (L * L / 26000) := by nlinarith
  have aux_sym_10327 : 3 * T * (L / 1000) + T * (L / 26000) + 119 * T * (L * L / 26000) < L ^ 2 * T / 4 := by
    have h_step_43054 : 0 < T * L := by nlinarith
    nlinarith
  linarith

lemma aux_le_lem_4701 (ℓ : ℕ) (aux_sym_464 : 46000 ≤ ℓ) :
    4 * aux_sym_4818 ℓ ≤ aux_sym_5232 ℓ ∧ aux_sym_5232 ℓ ≤ ℓ ^ 30 ∧ 1 ≤ aux_sym_5232 ℓ := by
  have h1 : 1 ≤ ℓ ^ 14 := Nat.one_le_pow _ _ (by omega)
  have h2 : 2 * 10 ^ 5 ≤ ℓ ^ 2 := by nlinarith
  unfold aux_sym_5232 aux_sym_4818
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [Nat.one_le_pow 14 ℓ (by omega)]
  · calc 2 * 10 ^ 5 * (ℓ ^ 14) ^ 2 ≤ ℓ ^ 2 * (ℓ ^ 14) ^ 2 := Nat.mul_le_mul_right _ h2
      _ = ℓ ^ 30 := by ring
  · nlinarith

lemma sum_le_of_complex_lem {l : ℂ} (Λ : AuxNs420 l) (ℓ a T : ℕ) (hM : ∀ i j : Fin 2, (Λ.M i j).natAbs ≤ 2 * Λ.N * ℓ)
    (ha : a ≤ T) (hT : 1 ≤ T) (hN : 1 ≤ Λ.N) (hℓ : 1 ≤ ℓ) :
    ∑ i, (aux_sym_6534 Λ a i).natAbs ≤ 10 * Λ.N * ℓ * T := by
  have e : ∑ i, (aux_sym_6534 Λ a i).natAbs = (Λ.M 0 0 + a * Λ.M 0 1).natAbs +
      (Λ.M 1 0 + a * Λ.M 1 1).natAbs + 1 + a := by
    simp [aux_sym_6534, Fin.sum_univ_four, Matrix.vecHead, Matrix.vecTail]
  rw [e]
  have a1 : (Λ.M 0 0 + a * Λ.M 0 1).natAbs ≤ (Λ.M 0 0).natAbs + a * (Λ.M 0 1).natAbs := by
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have a2 : (Λ.M 1 0 + a * Λ.M 1 1).natAbs ≤ (Λ.M 1 0).natAbs + a * (Λ.M 1 1).natAbs := by
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have aux_sym_8407 := Nat.mul_le_mul_left a (hM 0 1)
  have aux_sym_6691 := Nat.mul_le_mul_left a (hM 1 1)
  have c1 := hM 0 0
  have c2 := hM 1 0
  have h_step_13391 : 1 ≤ Λ.N * ℓ := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have : a * (2 * Λ.N * ℓ) ≤ T * (2 * Λ.N * ℓ) := Nat.mul_le_mul_right _ ha
  have h1 : Λ.N * ℓ ≤ Λ.N * ℓ * T := Nat.le_mul_of_pos_right _ hT
  have h2 : T ≤ Λ.N * ℓ * T := Nat.le_mul_of_pos_left _ h_step_13391
  nlinarith

lemma aux_le_lem_1369 (ℓ N T k S : ℕ) (aux_sym_464 : 46000 ≤ ℓ) (hN : 1 ≤ N) (hk : k ≤ T)
    (hS : S ≤ 10 * N * ℓ * T) (hD : 4 * aux_sym_4818 ℓ ≤ T) (h_step_54424 : T ≤ ℓ ^ 30) (aux_sym_9572 : 1 ≤ T) :
    aux_sym_4818 ℓ ^ 4 * 2 ^ T * (8 * S * (4 * aux_sym_4818 ℓ + 2 * k)) ^ k ≤ N ^ T * ℓ ^ (119 * T) := by
  have h_step_47870 : 1 ≤ ℓ := by omega
  have base : 8 * S * (4 * aux_sym_4818 ℓ + 2 * k) ≤ N * ℓ ^ 62 := by
    have s1 : 8 * S * (4 * aux_sym_4818 ℓ + 2 * k) ≤ 8 * (10 * N * ℓ * T) * (3 * T) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hS) (by omega)
    have s2 : 8 * (10 * N * ℓ * T) * (3 * T) = 240 * N * ℓ * (T * T) := by ring
    have aux_sym_7098 : T * T ≤ ℓ ^ 30 * ℓ ^ 30 := Nat.mul_le_mul h_step_54424 h_step_54424
    have aux_sym_9858 : 240 * N * ℓ * (T * T) ≤ ℓ * N * ℓ * (ℓ ^ 30 * ℓ ^ 30) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) le_rfl) aux_sym_7098
    have aux_sym_4813 : ℓ * N * ℓ * (ℓ ^ 30 * ℓ ^ 30) = N * ℓ ^ 62 := by ring
    omega
  have hb1 : 1 ≤ N * ℓ ^ 62 := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega)))
  have p1 : (8 * S * (4 * aux_sym_4818 ℓ + 2 * k)) ^ k ≤ (N * ℓ ^ 62) ^ T :=
    (Nat.pow_le_pow_left base k).trans (Nat.pow_le_pow_right hb1 hk)
  have p2 : aux_sym_4818 ℓ ^ 4 ≤ ℓ ^ (56 * T) := by
    unfold aux_sym_4818
    rw [← pow_mul]
    exact Nat.pow_le_pow_right h_step_47870 (by omega)
  have aux_sym_838 : 2 ^ T ≤ ℓ ^ T := Nat.pow_le_pow_left (by omega) T
  calc aux_sym_4818 ℓ ^ 4 * 2 ^ T * (8 * S * (4 * aux_sym_4818 ℓ + 2 * k)) ^ k
      ≤ ℓ ^ (56 * T) * ℓ ^ T * (N * ℓ ^ 62) ^ T := Nat.mul_le_mul (Nat.mul_le_mul p2 aux_sym_838) p1
    _ = N ^ T * ℓ ^ (119 * T) := by ring

lemma log_le_lem_492 (N : ℕ) (hN : 1 ≤ N) : 1 ≤ Real.log (6 * N) := by
  have aux_sym_10106 : (1 : ℝ) ≤ Real.log 6 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have : Real.log 6 ≤ Real.log (6 * N) := Real.log_le_log (by norm_num) (by nlinarith)
  linarith

theorem aux_lem_14923 (h2g : numberFieldRingHomComplexDef_7) : numberFieldMvpolyRingHomDef_9 := by
  intro l Λ ℓ K1 _ _ ι l1 r H F aux_sym_8921 hc a ha k hk h_step_41736
  obtain ⟨lam, hl, hγ⟩ := aux_eq_lem_12113 H F a k
  set G := bind₁ lam ((⇑(derivationSumDef_10 (aux_sym_6534 Λ a)))^[k] (rename auxDef_3839 F)) with hG
  by_contra aux_sym_8036
  have hL := aux_lem_14 ι (aeval (aux_sym_7047 l1 r) G)
  rw [← hγ] at hL
  have hpos : 0 < ‖aux_sym_9676 Λ F a k‖ := norm_pos_iff.mpr aux_sym_8036
  have aux_sym_10764 : Real.log ‖aux_sym_9676 Λ F a k‖ ≤ -(aux_sym_7793 ℓ * aux_sym_5232 ℓ / 4) := by
    have := Real.log_le_log hpos h_step_41736
    rwa [Real.log_exp] at this
  have hN := aux_sym_2120 Λ
  obtain ⟨hD, h_step_54424, aux_sym_9572⟩ := aux_le_lem_4701 ℓ H.aux_sym_464
  have hM : ∀ i j : Fin 2, (Λ.M i j).natAbs ≤ 2 * Λ.N * ℓ := by
    intro i j
    have h1 := h2g l Λ ℓ K1 ι l1 r H i j
    have h2 : ((Λ.M i j).natAbs : ℝ) = |(Λ.M i j : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have h3 : ((Λ.M i j).natAbs : ℝ) ≤ ((2 * Λ.N * ℓ : ℕ) : ℝ) := by
      rw [h2]; push_cast; exact h1
    exact_mod_cast h3
  have hS := sum_le_of_complex_lem Λ ℓ a (aux_sym_5232 ℓ) hM ha aux_sym_9572 hN (by have := H.aux_sym_464; omega)
  obtain ⟨h_step_5335, h_step_44225⟩ := mvpoly_sum_le_of_coeff_lem (aux_sym_4818 ℓ) (aux_sym_5232 ℓ) k F aux_sym_8921 hc (aux_sym_6534 Λ a) lam hl
  have hB := aux_le_lem_1369 ℓ Λ.N (aux_sym_5232 ℓ) k _ H.aux_sym_464 hN hk.le hS hD h_step_54424 aux_sym_9572
  have hnorm : aux_sym_1060 G ≤ Λ.N ^ aux_sym_5232 ℓ * ℓ ^ (119 * aux_sym_5232 ℓ) := h_step_44225.trans hB
  have h_step_43670 := aux_le_lem_4115 l1 r G
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast hN
  have h_step_47870 : (1 : ℝ) ≤ ℓ := by have := H.aux_sym_464; exact_mod_cast (show 1 ≤ ℓ by omega)
  have h_step_2706 : 0 ≤ Real.log Λ.N := Real.log_nonneg hN1
  have h_step_25820 : 0 ≤ Real.log ℓ := Real.log_nonneg h_step_47870
  have aux_sym_5417 : Real.log (aux_sym_1060 G) ≤ aux_sym_5232 ℓ * Real.log Λ.N + 119 * aux_sym_5232 ℓ * Real.log ℓ := by
    rcases Nat.eq_zero_or_pos (aux_sym_1060 G) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
    · have h1 : (aux_sym_1060 G : ℝ) ≤ (Λ.N : ℝ) ^ aux_sym_5232 ℓ * (ℓ : ℝ) ^ (119 * aux_sym_5232 ℓ) := by
        exact_mod_cast hnorm
      have h2 := Real.log_le_log (by exact_mod_cast h0) h1
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h2
      push_cast at h2
      linarith
  set d := (Module.finrank ℚ K1 : ℝ) with hd
  have aux_sym_1538 : 1 ≤ d := by
    have : 0 < Module.finrank ℚ K1 := Module.finrank_pos
    rw [hd]; exact_mod_cast this
  have h_step_29782 : Height.logHeight (aux_sym_7047 l1 r) ≤ d * aux_sym_284 l1 Λ.N := by
    have := H.hh
    rw [div_le_iff₀ (by linarith)] at this
    linarith
  have h_step_16256 := Height.logHeight_nonneg (aux_sym_7047 l1 r)
  have h_step_8766 : 26 * Real.log (6 * Λ.N) ≤ aux_sym_284 l1 Λ.N := by
    unfold aux_sym_284; have := aux_le_lem_7207 l1; linarith
  have h_step_33788 := log_le_lem_492 Λ.N hN
  have h_step_8977 : Real.log Λ.N ≤ Real.log (6 * Λ.N) := Real.log_le_log (by linarith) (by linarith)
  have h_step_40477 : Real.log ℓ ≤ ℓ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_step_47574 : (G.totalDegree : ℝ) ≤ 3 * aux_sym_5232 ℓ := by
    have : G.totalDegree ≤ 3 * aux_sym_5232 ℓ := h_step_5335.trans (by omega)
    exact_mod_cast this
  have aux_sym_4786 : (0 : ℝ) < aux_sym_5232 ℓ := by exact_mod_cast aux_sym_9572
  have key := aux_sym_9480 (ℓ : ℝ) d (aux_sym_284 l1 Λ.N) (Real.log Λ.N) (Real.log ℓ) (aux_sym_5232 ℓ) aux_sym_1538 H.hd
    (by linarith) (by linarith) h_step_2706 h_step_40477 h_step_25820 aux_sym_4786 (by exact_mod_cast H.aux_sym_464)
  have c1 : (G.totalDegree : ℝ) * Height.logHeight (aux_sym_7047 l1 r) ≤ 3 * aux_sym_5232 ℓ * (d * aux_sym_284 l1 Λ.N) :=
    mul_le_mul h_step_47574 h_step_29782 h_step_16256 (by positivity)
  have c2 : d * Real.log (aux_sym_1060 G) ≤ d * (aux_sym_5232 ℓ * Real.log Λ.N + 119 * aux_sym_5232 ℓ * Real.log ℓ) :=
    mul_le_mul_of_nonneg_left aux_sym_5417 (by linarith)
  have e : aux_sym_7793 ℓ * aux_sym_5232 ℓ / 4 = (ℓ : ℝ) ^ 2 * aux_sym_5232 ℓ / 4 := by simp [aux_sym_7793]
  linarith

end

end aux_sym_8266.aux_sym_6392.AuxNs1963
