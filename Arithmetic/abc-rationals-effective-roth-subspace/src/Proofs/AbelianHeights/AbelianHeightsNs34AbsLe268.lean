import Proofs.PolynomialRings.TowerConstantsMvpolyPolyAbs

section

noncomputable section

namespace ExplicitBounds.CountingFieldsBounds.TowerConstants.AbelianHeightsNs34
open Arithmetic2 Arithmetic2.V Arithmetic2.V.WittSubspaceNs878 MvPolynomial NumberField _root_.AbcStatement Arithmetic2.V.EffectiveForm
open Fintype (card)

theorem abs_le_lem_268 (x : ℕ) : x < 2 ^ x := by
  induction x with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

theorem abelian_heights_le_lem_772 {a : ℕ} (ha : 1 ≤ a) : 2 ^ a + 1 ≤ 2 ^ (81 * a ^ 3) := by
  have h3 : a ≤ a ^ 3 := Nat.le_self_pow (by norm_num) a
  have hp := Nat.two_pow_pos a
  calc 2 ^ a + 1 ≤ 2 ^ (a + 1) := by rw [pow_succ]; omega
    _ ≤ 2 ^ (81 * a ^ 3) := Nat.pow_le_pow_right (by norm_num)
        (by generalize a ^ 3 = b at h3 ⊢; omega)

theorem abelian_heights_le_lem_850 {a c : ℕ} (ha : 1 ≤ a) (hc : c ≤ tower 2 a) :
    (9 * (c + 1) * (81 * a ^ 3 + 1)) ^ (8 * a ^ 2) ≤ 2 ^ IsCoreArithmeticLtPred80 (243 * a ^ 3 + 2) := by
  have hT : tower 2 a = 2 ^ 2 ^ a := rfl
  have hP : IsCoreArithmeticLtPred80 (243 * a ^ 3 + 2) = 2 ^ 2 ^ 2 ^ (100 * (243 * a ^ 3 + 2 + 1) ^ 2) := rfl
  rw [hP]
  rw [hT] at hc
  have h_step_hyp_5936 := abs_le_lem_268 a
  have hc1 : c + 1 ≤ 2 ^ (2 ^ a + 1) := by
    rw [pow_succ]; have := Nat.two_pow_pos (2 ^ a); generalize 2 ^ 2 ^ a = W at hc this ⊢; omega
  have polynomial_rings_eq_lem_5864 : 81 * a ^ 3 + 1 ≤ 2 ^ (3 * a + 7) := by
    have h : a ^ 3 ≤ 2 ^ (3 * a) := by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left h_step_hyp_5936.le 3
    have h7 : 2 ^ (3 * a + 7) = 2 ^ (3 * a) * 128 := by rw [pow_add]; norm_num
    rw [h7]; have := Nat.two_pow_pos (3 * a)
    generalize a ^ 3 = Z at h ⊢; generalize 2 ^ (3 * a) = W at h this ⊢; omega
  have hbase : 9 * (c + 1) * (81 * a ^ 3 + 1) ≤ 2 ^ 2 ^ (a + 4) := by
    calc 9 * (c + 1) * (81 * a ^ 3 + 1) ≤ 2 ^ 4 * 2 ^ (2 ^ a + 1) * 2 ^ (3 * a + 7) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hc1) polynomial_rings_eq_lem_5864
      _ = 2 ^ (4 + (2 ^ a + 1) + (3 * a + 7)) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ 2 ^ (a + 4) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have h_norm_lt_hyp_22 : 2 ^ (a + 4) = 2 ^ a * 16 := by rw [pow_add]; norm_num
        rw [h_norm_lt_hyp_22]; generalize 2 ^ a = X at h_step_hyp_5936 ⊢; omega
  have matrix_linear_eq_lem_5150 : 2 ^ (a + 4) * (8 * a ^ 2) ≤ 2 ^ (3 * a + 7) := by
    have h2 : a ^ 2 ≤ 2 ^ (2 * a) := by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left h_step_hyp_5936.le 2
    calc 2 ^ (a + 4) * (8 * a ^ 2) ≤ 2 ^ (a + 4) * (2 ^ 3 * 2 ^ (2 * a)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (by norm_num) h2)
      _ = 2 ^ (3 * a + 7) := by rw [← pow_add, ← pow_add, show a + 4 + (3 + 2 * a) =
                                  3 * a + 7 by omega]
  generalize hN : 100 * (243 * a ^ 3 + 2 + 1) ^ 2 = N
  have haN : 3 * a + 7 ≤ N := by
    have h1 : a ≤ a ^ 3 := Nat.le_self_pow (by norm_num) a
    have h2 : 243 * a ^ 3 + 2 + 1 ≤ (243 * a ^ 3 + 2 + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    rw [← hN]; generalize (243 * a ^ 3 + 2 + 1) ^ 2 = Y at h2 ⊢; generalize a ^ 3 =
        Z at h1 h2; omega
  have hN1 := abs_le_lem_268 N
  have h_le_hyp_4398 : 3 * a + 7 ≤ 2 ^ 2 ^ N :=
    haN.trans (hN1.le.trans (Nat.pow_le_pow_right (by norm_num) hN1.le))
  calc (9 * (c + 1) * (81 * a ^ 3 + 1)) ^ (8 * a ^ 2) ≤ (2 ^ 2 ^ (a + 4)) ^ (8 * a ^ 2) :=
        Nat.pow_le_pow_left hbase _
    _ = 2 ^ (2 ^ (a + 4) * (8 * a ^ 2)) := (pow_mul 2 _ _).symm
    _ ≤ 2 ^ 2 ^ (3 * a + 7) := Nat.pow_le_pow_right (by norm_num) matrix_linear_eq_lem_5150
    _ ≤ 2 ^ 2 ^ 2 ^ 2 ^ N := Nat.pow_le_pow_right (by norm_num)
        (Nat.pow_le_pow_right (by norm_num) h_le_hyp_4398)

theorem log_height_finrank_log_le_lem_4 {n : ℤ} {L : ℝ} (hL : 0 ≤ L) (hn : |(n : ℝ)| ≤ Real.exp L) :
    Height.logHeight₁ (n : ℚ) ≤ L := by
  rw [Rat.logHeight₁_eq_log_max, Rat.num_intCast, Rat.den_intCast, Nat.cast_max, Nat.cast_natAbs,
    Int.cast_abs, Nat.cast_one]
  calc Real.log (max |(n : ℝ)| 1) ≤ Real.log (Real.exp L) :=
        Real.log_le_log (lt_max_of_lt_right one_pos) (max_le hn (Real.one_le_exp hL))
    _ = L := Real.log_exp L

theorem exp_le_lem_190 {c₁ A ρ u J a : ℝ} (hc : 1 ≤ c₁) (hA : 1 ≤ A) (hρ : ρ ≤ 2 * Real.exp u)
    (hB : 9 * c₁ * A ≤ Real.exp u) (matrix_eq_zero_lem_168 : J / (4 * a ^ 2) = 2 * u) :
    4 * c₁ * (A * ρ) * Real.exp (-(J / (4 * a ^ 2))) ≤ 1 := by
  rw [matrix_eq_zero_lem_168]
  have hw : Real.exp (-(2 * u)) * (Real.exp u * Real.exp u) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, show -(2 * u) + (u + u) = 0 by ring, Real.exp_zero]
  have hw0 := (Real.exp_pos (-(2 * u))).le
  have h_step_hyp_4904 := (Real.exp_pos u).le
  have h_step_hyp_61688 : 0 ≤ c₁ * A := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.2 hρ) (mul_nonneg h_step_hyp_61688 hw0),
    mul_nonneg (sub_nonneg.2 hB) (mul_nonneg h_step_hyp_4904 hw0), mul_nonneg (mul_nonneg h_step_hyp_61688 h_step_hyp_4904) hw0]

theorem exp_le_lem_320 {c₁ A ρ u J a : ℝ} (ha : 1 ≤ a) (hc : 1 ≤ c₁) (hA : 1 ≤ A)
    (hρ : ρ ≤ 2 * Real.exp u)
    (hB : 9 * c₁ * A ≤ Real.exp u) (h_supp_ne_hyp : J = 8 * a ^ 2 * u) (hu : 0 < u) : 4 * (A * ρ) ≤
        Real.exp (J / 2) := by
  have h_step_hyp_4904 := (Real.exp_pos u).le
  have h_eq_hyp_32 : 9 * A ≤ Real.exp u := le_trans (by nlinarith) hB
  have hsq : Real.exp u * Real.exp u ≤ Real.exp (J / 2) := by
    rw [← Real.exp_add, Real.exp_le_exp, h_supp_ne_hyp]
    nlinarith [mul_nonneg (sub_nonneg.2 ha) hu.le,
        mul_nonneg (mul_nonneg (sub_nonneg.2 ha) hu.le) (by linarith : (0 : ℝ) ≤ a)]
  nlinarith [mul_nonneg (sub_nonneg.2 hρ) (by linarith : (0 : ℝ) ≤ A),
      mul_nonneg (sub_nonneg.2 h_eq_hyp_32) h_step_hyp_4904,
    mul_nonneg h_step_hyp_4904 h_step_hyp_4904]

theorem exp_lt_lem_40 {a f : ℕ} {c₁ A ρ M J u : ℝ} (ha : 1 ≤ a) (hf : f ≤ a) (hc : 1 ≤ c₁)
    (hA : 1 ≤ A)
    (prop_fld_1538 : 0 ≤ M) (hM : M ≤ Real.exp J) (h_supp_ne_hyp : J = 8 * (a : ℝ) ^ 2 * u) (hu : 0 < u)
    (hρ : Real.exp u ≤ ρ)
    (hB : 9 * c₁ * A ≤ Real.exp u) :
    (8 * c₁ * (A * ρ) + 1) ^ f * (4 * (A * ρ) + 1) * M * Real.exp (2 * J) < ρ ^ (40 * a ^ 2) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have val_fld_2826 : 1 ≤ Real.exp u := Real.one_le_exp hu.le
  have h_le_hyp_10326 : 1 ≤ ρ := val_fld_2826.trans hρ
  have h_le_hyp_9232 : 1 ≤ A * ρ := by nlinarith
  have hb1 : 1 ≤ 9 * c₁ * A * ρ := by nlinarith
  have h1 : 8 * c₁ * (A * ρ) + 1 ≤ 9 * c₁ * A * ρ := by nlinarith
  have h2 : 4 * (A * ρ) + 1 ≤ 9 * c₁ * A * ρ := by nlinarith
  have deriv_coeff_nat_deg_le_lem_6 : (8 * c₁ * (A * ρ) + 1) ^ f ≤ (9 * c₁ * A * ρ) ^ a :=
    (pow_le_pow_left₀ (by nlinarith) h1 f).trans (pow_le_pow_right₀ hb1 hf)
  have h_eq_hyp_322 : Real.exp u ^ (a + 1) * Real.exp (3 * J) < Real.exp u ^ (38 * a ^ 2) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_lt_exp]
    push_cast
    rw [h_supp_ne_hyp]
    nlinarith [mul_nonneg (sub_nonneg.2 ha') hu.le,
      mul_nonneg (mul_nonneg (sub_nonneg.2 ha') hu.le) (by linarith : (0 : ℝ) ≤ a)]
  have matrix_linear_eq_lem_5150 : (a + 1) + 38 * a ^ 2 ≤ 40 * a ^ 2 := by nlinarith
  have h_lt_hyp_1652 : (0 : ℝ) < ρ ^ (a + 1) := pow_pos (by linarith) _
  have h0 : 0 ≤ (9 * c₁ * A * ρ) ^ a := pow_nonneg (by linarith) _
  calc (8 * c₁ * (A * ρ) + 1) ^ f * (4 * (A * ρ) + 1) * M * Real.exp (2 * J)
      ≤ (9 * c₁ * A * ρ) ^ a * (9 * c₁ * A * ρ) * Real.exp J * Real.exp (2 * J) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul deriv_coeff_nat_deg_le_lem_6 h2 (by linarith) h0) hM prop_fld_1538
          (mul_nonneg h0 (by linarith))) (Real.exp_pos _).le
    _ = (9 * c₁ * A) ^ (a + 1) * ρ ^ (a + 1) * Real.exp (3 * J) := by
        rw [show (3 : ℝ) * J = J + 2 * J by ring, Real.exp_add]; ring
    _ ≤ Real.exp u ^ (a + 1) * ρ ^ (a + 1) * Real.exp (3 * J) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by nlinarith) hB _) h_lt_hyp_1652.le)
          (Real.exp_pos _).le
    _ = ρ ^ (a + 1) * (Real.exp u ^ (a + 1) * Real.exp (3 * J)) := by ring
    _ < ρ ^ (a + 1) * Real.exp u ^ (38 * a ^ 2) := mul_lt_mul_of_pos_left h_eq_hyp_322 h_lt_hyp_1652
    _ ≤ ρ ^ (a + 1) * ρ ^ (38 * a ^ 2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hρ _) h_lt_hyp_1652.le
    _ = ρ ^ ((a + 1) + 38 * a ^ 2) := (pow_add _ _ _).symm
    _ ≤ ρ ^ (40 * a ^ 2) := pow_le_pow_right₀ h_le_hyp_10326 matrix_linear_eq_lem_5150

theorem abelian_heights_prop_of_mvpoly_poly_lem_92 (hL : CombinatoricsGraphNs518) {k g g' : ℕ} {σ Φ : Type}
    {ξ : Φ → MvPolynomial σ ℤ}
    (hξ : ∀ i, Bounded2 g (ξ i)) (hg : g + 1 ≤ g') (p : Option (Fin k) × Φ ⊕ Fin k × Φ) :
    Bounded2 g' (mvpolyPolyMvpolyDef_124 k ξ p) := by
  have mono : ∀ {h : ℕ} {P : MvPolynomial (Option (Fin k) × σ) ℤ}, h ≤ g' → Bounded2 h P →
      Bounded2 g' P :=
    fun hh hP => (hL _ σ _ _ _ 0).1 hh hP
  have core_arithmetic_eq_lem_22754 : ∀ (q : Option (Fin k)) (P : MvPolynomial σ ℤ), Bounded2 g P →
      Bounded2 g (rename (Prod.mk q) P) :=
    fun q P hP => (hL σ (Option (Fin k) × σ) g 0 P 0).2.2.2.2.2.2.2.2.2.1 hP _
  rcases p with p | p
  · exact mono (by omega) (core_arithmetic_eq_lem_22754 _ _ (hξ p.2))
  · show Bounded2 g' (rename (Prod.mk (some p.1)) (ξ p.2) - rename (Prod.mk none) (ξ p.2))
    rw [sub_eq_add_neg]
    have hneg := (hL (Option (Fin k) × σ) σ g 0 (rename (Prod.mk none) (ξ p.2)) 0).2.2.2.2.1
        (core_arithmetic_eq_lem_22754 _ _ (hξ p.2))
    exact mono hg ((hL (Option (Fin k) × σ) σ g 0 _ _).2.2.2.2.2.1 (core_arithmetic_eq_lem_22754 _ _ (hξ p.2)) hneg)

theorem abelian_heights_le_lem_704 {a s f : ℕ} (h : s + f ≤ a) :
    (40 * a ^ 2 + 1) * s + ((40 * a ^ 2 + 1) * f + 40 * a ^ 2 * f) ≤ 81 * a ^ 3 := by
  have h3 : a ≤ a ^ 3 := Nat.le_self_pow (by norm_num) a
  have matrix_linear_eq_lem_9940 : (80 * a ^ 2 + 1) * a = 80 * a ^ 3 + a := by ring
  calc (40 * a ^ 2 + 1) * s + ((40 * a ^ 2 + 1) * f + 40 * a ^ 2 * f) ≤
        (80 * a ^ 2 + 1) * (s + f) := by
        nlinarith [Nat.zero_le (a ^ 2 * s)]
    _ ≤ (80 * a ^ 2 + 1) * a := Nat.mul_le_mul_left _ h
    _ ≤ 81 * a ^ 3 := by rw [matrix_linear_eq_lem_9940]; linarith

end ExplicitBounds.CountingFieldsBounds.TowerConstants.AbelianHeightsNs34

namespace ExplicitBounds.CountingFieldsBounds.TowerConstants
open Arithmetic2 Arithmetic2.V Arithmetic2.V.WittSubspaceNs878 MvPolynomial NumberField _root_.AbcStatement Arithmetic2.V.EffectiveForm
  CountingFieldsBounds.TowerConstants.AbelianHeightsNs34
open Fintype (card)

theorem abelian_heights_le_lem_536 : AbelianHeightsNs34 := by
  intro hL h_step_hyp_10226 h_ne_zero_hyp_828 a c M m σ Φ _ _ ξ i J e hcard hξ hc hM h_matrix_hyp_10 matrix_eq_zero_lem_168 he h_step_hyp_19934 h_step_hyp_47996
  have ha : 1 ≤ a := by
    have : 0 < card σ := Fintype.card_pos_iff.mpr ⟨i⟩
    omega
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h_le_hyp_8136 : (9 * ((c : ℝ) + 1) * (81 * (a : ℝ) ^ 3 + 1)) ^ (8 * a ^ 2) ≤ J := by
    have h1 : (9 * (c + 1) * (81 * a ^ 3 + 1)) ^ (8 * a ^ 2) ≤
        (m + 2) ^ IsCoreArithmeticLtPred80 (243 * a ^ 3 + 2) :=
      (AbelianHeightsNs34.abelian_heights_le_lem_850 ha hc).trans (Nat.pow_le_pow_left (by omega) _)
    have h2 : (((9 * (c + 1) * (81 * a ^ 3 + 1)) ^ (8 * a ^ 2) : ℕ) : ℝ) ≤ J :=
        (Nat.cast_le.mpr h1).trans matrix_eq_zero_lem_168
    exact_mod_cast h2
  have hc1 : (1 : ℝ) ≤ (c : ℝ) + 1 := by linarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  have hA1 : (1 : ℝ) ≤ 81 * (a : ℝ) ^ 3 + 1 := by
    linarith [pow_nonneg (Nat.cast_nonneg a : (0 : ℝ) ≤ a) 3]
  have hb1 : (1 : ℝ) ≤ 9 * ((c : ℝ) + 1) * (81 * (a : ℝ) ^ 3 + 1) := by nlinarith
  have matrix_linear_eq_lem_2406 : 0 < a ^ 2 := pow_pos (by omega) 2
  have hn : 8 * a ^ 2 ≠ 0 := by omega
  have hJB : 9 * ((c : ℝ) + 1) * (81 * (a : ℝ) ^ 3 + 1) ≤ J := (le_self_pow₀ hb1 hn).trans h_le_hyp_8136
  have h_lt_hyp_1466 : 0 < J := by linarith
  have ha0 : (a : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < a).ne'
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = J / (8 * (a : ℝ) ^ 2) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; exact div_pos h_lt_hyp_1466 (by positivity)
  have h_supp_ne_hyp : J = 8 * (a : ℝ) ^ 2 * u := by rw [hu]; field_simp
  have h_ne_zero_hyp_2002 : 9 * ((c : ℝ) + 1) * (81 * (a : ℝ) ^ 3 + 1) ≤ Real.exp u := by
    refine (pow_le_pow_iff_left₀ (by linarith) (Real.exp_pos u).le hn).mp ?_
    rw [← Real.exp_nat_mul]
    push_cast
    rw [← h_supp_ne_hyp]
    linarith [Real.add_one_le_exp J]
  have val_fld_6672 : J / (4 * (a : ℝ) ^ 2) = 2 * u := by rw [hu]; field_simp; ring
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, ρ = ⌈Real.exp u⌉₊ := ⟨_, rfl⟩
  have h_le_hyp_10326 : Real.exp u ≤ ρ := hρ ▸ Nat.le_ceil _
  have h_le_hyp_5268 : (ρ : ℝ) ≤ 2 * Real.exp u := by
    have := Nat.ceil_lt_add_one (Real.exp_pos u).le
    rw [hρ]; linarith [Real.one_le_exp hu0.le]
  have h_lt_hyp_184 : 0 < ρ := Nat.one_le_cast.mp ((Real.one_le_exp hu0.le).trans h_le_hyp_10326)
  have h_step_hyp_17608 : ∀ j, IsMvpolyPolyAbsEqZeroPred16 ξ (c + 1) M fun l => (e j l : ℚ) := by
    intro j v core_arithmetic_eq_lem_15176
    refine h_step_hyp_19934 j v fun p => ⟨?_, (core_arithmetic_eq_lem_15176 p).2⟩
    have h := (core_arithmetic_eq_lem_15176 p).1
    have h0 := abs_nonneg (mvpolyPolyDerivDef_50 (fun l => (e j l : ℚ)) v (ξ p))
    push_cast at h
    nlinarith
  have hη : 4 * ((c + 1 : ℕ) : ℝ) * (((81 * a ^ 3 + 1) * ρ : ℕ) : ℝ) * Real.exp
      (-(J / (4 * a ^ 2))) ≤ 1 := by
    push_cast
    exact AbelianHeightsNs34.exp_le_lem_190 hc1 hA1 h_le_hyp_5268 h_ne_zero_hyp_2002 val_fld_6672
  obtain ⟨abs_eq_lem_500, hcol⟩ := h_ne_zero_hyp_828 (c + 1) M (40 * a ^ 2) ((81 * a ^ 3 + 1) * ρ) σ Φ ξ _
      (fun j l => (e j l : ℚ))
    (Nat.succ_pos c) (Nat.mul_pos (Nat.succ_pos _) h_lt_hyp_184) hη h_step_hyp_17608 h_step_hyp_47996
  have h_step_hyp_32316 : card (Option (Fin (40 * a ^ 2)) × σ) + card
      (Option (Fin (40 * a ^ 2)) × Φ ⊕ Fin (40 * a ^ 2) × Φ)
      ≤ 81 * a ^ 3 := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    exact AbelianHeightsNs34.abelian_heights_le_lem_704 hcard
  have hbdd : ∀ p, Bounded2 (2 ^ (81 * a ^ 3)) (mvpolyPolyMvpolyDef_124 (40 * a ^ 2) ξ p) :=
    AbelianHeightsNs34.abelian_heights_prop_of_mvpoly_poly_lem_92 hL hξ (AbelianHeightsNs34.abelian_heights_le_lem_772 ha)
  have h_le_hyp_12114 : (a : ℝ) ≤ 2 ^ (81 * a ^ 3) := by
    exact_mod_cast (AbelianHeightsNs34.abs_le_lem_268 a).le.trans ((Nat.le_succ _).trans
        (AbelianHeightsNs34.abelian_heights_le_lem_772 ha))
  have h_eq_hyp_7622 : ∀ l : Option (Fin (40 * a ^ 2)) × σ, Height.logHeight₁ ((e l.1 l.2 : ℤ) : ℚ) ≤
      2 ^ (81 * a ^ 3) * J :=
    fun l => (AbelianHeightsNs34.log_height_finrank_log_le_lem_4 (mul_nonneg (Nat.cast_nonneg a) h_lt_hyp_1466.le)
        (he l.1 l.2)).trans
      (mul_le_mul_of_nonneg_right h_le_hyp_12114 h_lt_hyp_1466.le)
  have hJ' : ((m + 2) ^ IsCoreArithmeticLtPred80 (3 * (81 * a ^ 3) + 2) : ℕ) ≤ J := by
    rw [show 3 * (81 * a ^ 3) + 2 = 243 * a ^ 3 + 2 by ring]; exact matrix_eq_zero_lem_168
  have abelianHeightsDef_556 := h_step_hyp_10226 (81 * a ^ 3) m (40 * a ^ 2) M ρ _ (Option (Fin (40 * a ^ 2)) × σ)
    (Option (Fin (40 * a ^ 2)) × Φ ⊕ Fin (40 * a ^ 2) × Φ) (fun l => (e l.1 l.2 : ℚ))
        (mvpolyPolyMvpolyDef_124 (40 * a ^ 2) ξ)
    ⟨fun j => (some j, i), fun j j' h => Option.some_injective _ (congrArg Prod.fst h)⟩ J
        abs_eq_lem_500 h_step_hyp_32316
    (by omega) hM hbdd h_eq_hyp_7622 hJ'
    (by push_cast; exact AbelianHeightsNs34.exp_le_lem_320 ha' hc1 hA1 h_le_hyp_5268 h_ne_zero_hyp_2002 h_supp_ne_hyp hu0)
    (by push_cast; exact AbelianHeightsNs34.exp_lt_lem_40 ha (by omega) hc1 hA1
          (Nat.cast_nonneg M) h_matrix_hyp_10 h_supp_ne_hyp hu0 h_le_hyp_10326 h_ne_zero_hyp_2002)
  rcases abelianHeightsDef_556 with h | h
  · rw [show 3 * (81 * a ^ 3) + 2 = 243 * a ^ 3 + 2 by ring] at h
    exact h
  · exact absurd h hcol

end ExplicitBounds.CountingFieldsBounds.TowerConstants
