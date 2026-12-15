import Proofs.AbelianHeights.TowerConstantsMvpolyPolyPred112
import Proofs.PolynomialRings.ChoicePolynomialRings638

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds.TowerConstants.PolynomialRingsNs1174
open MvPolynomial Finset

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_74 {k : ℕ} {P : MvPolynomial (Fin k) ℤ} (hP : P ≠ 0) (T : Finset ℚ)
    (hT : T.Nonempty) :
    #{t ∈ Fintype.piFinset fun _ : Fin k => T | aeval t P = 0} * #T ≤ P.totalDegree * #T ^ k := by
  classical
  set Q : MvPolynomial (Fin k) ℚ := map (algebraMap ℤ ℚ) P with hQ
  have h_ne_zero_hyp_604 : Q ≠ 0 := by
    intro h
    apply hP
    apply map_injective (algebraMap ℤ ℚ) (RingHom.injective_int (algebraMap ℤ ℚ))
    rw [← hQ, h, map_zero]
  have IsPolyCoeffNatDegLePred6 : Q.totalDegree ≤ P.totalDegree := Finset.sup_mono (support_map_subset _ _)
  have h_sum_mem_hyp_82 : ({t ∈ Fintype.piFinset fun _ : Fin k => T | aeval t P = 0} : Finset (Fin k → ℚ)) =
      {t ∈ Fintype.piFinset fun _ : Fin k => T | eval t Q = 0} := by
    refine Finset.filter_congr fun t _ => ?_
    rw [hQ, eval_map, aeval_def]
  rw [h_sum_mem_hyp_82]
  have log_height_finrank_log_le_lem_8 := schwartz_zippel_totalDegree h_ne_zero_hyp_604 T
  have h_lt_hyp_1728 : (0 : ℚ≥0) < #T := by exact_mod_cast hT.card_pos
  have h_mem_hyp_2734 : (0 : ℚ≥0) < (#T : ℚ≥0) ^ k := pow_pos h_lt_hyp_1728 k
  rw [div_le_div_iff₀ h_mem_hyp_2734 h_lt_hyp_1728] at log_height_finrank_log_le_lem_8
  have : (#{t ∈ Fintype.piFinset fun _ : Fin k => T | eval t Q = 0} * #T : ℚ≥0) ≤
      (P.totalDegree * #T ^ k : ℚ≥0) :=
    log_height_finrank_log_le_lem_8.trans (by gcongr)
  exact_mod_cast this

theorem coeff_le_of_mvpoly_poly_lem_10 {σ : Type} (P : MvPolynomial σ ℤ) (s : σ →₀ ℕ) :
    (P.coeff s).natAbs ≤ mvpolyPolySuppDef_48 P := by
  unfold mvpolyPolySuppDef_48
  by_cases h : P.coeff s = 0
  · simp [h]
  · exact Finset.single_le_sum (f := fun s => (P.coeff s).natAbs) (fun _ _ => Nat.zero_le _)
      (MvPolynomial.mem_support_iff.mpr h)

def cardSuppSumDef (m E : ℕ) (J : ℝ) : ℤ := ⌊Real.exp (E * J / m)⌋

theorem tot_deg_exists_lem_8 {m E k : ℕ} {J : ℝ} (hm : 0 < m) {t : Fin k → ℚ}
    (h : IsMvpolyPolyLogExistsPred18 m E J t) :
    ∃ P ∈ ArtinGaloisNs1054.Choice.IsMvpolyPolySumLePred2 k E (cardSuppSumDef m E J), P ≠ 0 ∧ P.totalDegree ≤ E ∧ aeval
        t P = 0 := by
  obtain ⟨X, hX, diff_on_diff_exists_lem_8, H, h_ne_zero_hyp_280, ⟨IsPolyCoeffNatDegLePred6, val_fld_1682⟩, witt_subspace_eq_zero_lem_174⟩ := h
  refine ⟨H, ArtinGaloisNs1054.Choice.polynomial_rings_mem_of_mvpoly_poly_lem_96 IsPolyCoeffNatDegLePred6 fun s => ?_, h_ne_zero_hyp_280, IsPolyCoeffNatDegLePred6, witt_subspace_eq_zero_lem_174⟩
  have h_step_hyp_61424 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have h_abs_hyp_162 : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : |H.coeff s| ≤ ((X ^ E : ℕ) : ℤ) := by
    have := (coeff_le_of_mvpoly_poly_lem_10 H s).trans val_fld_1682
    rw [Int.abs_eq_natAbs]
    exact_mod_cast this
  have hcR : ((|H.coeff s| : ℤ) : ℝ) ≤ (X : ℝ) ^ E := by exact_mod_cast hc
  have h_log_le_hyp_386 : Real.log X ≤ J / m := by
    rw [le_div_iff₀ h_abs_hyp_162]
    linarith
  have hXE : (X : ℝ) ^ E ≤ Real.exp (E * J / m) := by
    calc (X : ℝ) ^ E = Real.exp (E * Real.log X) := by rw [Real.exp_nat_mul, Real.exp_log h_step_hyp_61424]
      _ ≤ Real.exp (E * (J / m)) := Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_left h_log_le_hyp_386 (Nat.cast_nonneg _))
      _ = Real.exp (E * J / m) := by rw [mul_div_assoc]
  unfold cardSuppSumDef
  rw [Int.le_floor]
  exact hcR.trans hXE

theorem exp_le_lem_96 {m E k : ℕ} {J : ℝ} (matrix_eq_zero_lem_168 : 0 ≤ J) :
    (#(ArtinGaloisNs1054.Choice.IsMvpolyPolySumLePred2 k E (cardSuppSumDef m E J)) : ℝ) ≤
        3 ^ ((E + 1) ^ k) * Real.exp ((E + 1) ^ k * E * J / m) := by
  have hnn : 0 ≤ (E : ℝ) * J / m := div_nonneg (mul_nonneg (Nat.cast_nonneg _) matrix_eq_zero_lem_168)
      (Nat.cast_nonneg _)
  have hH : 1 ≤ Real.exp (E * J / m) := Real.one_le_exp hnn
  have deriv_coeff_nat_deg_le_lem_6 : Real.exp (E * J / m) ^ ((E + 1) ^ k) = Real.exp ((E + 1) ^ k * E * J / m) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hB0 : 0 ≤ cardSuppSumDef m E J := Int.floor_nonneg.2 (by linarith)
  have h_lt_hyp_1598 : ((cardSuppSumDef m E J : ℤ) : ℝ) ≤ Real.exp (E * J / m) := Int.floor_le _
  have h_card_eq_hyp_50 : (#(Icc (-cardSuppSumDef m E J) (cardSuppSumDef m E J)) : ℝ) ≤ 3 * Real.exp (E * J / m) := by
    have h1 := Int.card_Icc_of_le (a := -cardSuppSumDef m E J) (b := cardSuppSumDef m E J) (by linarith)
    have h2 : (#(Icc (-cardSuppSumDef m E J) (cardSuppSumDef m E J)) : ℝ) =
        (((cardSuppSumDef m E J + 1 - -cardSuppSumDef m E J : ℤ)) : ℝ) := by
      rw [← h1]; norm_cast
    rw [h2]; push_cast; linarith
  calc (#(ArtinGaloisNs1054.Choice.IsMvpolyPolySumLePred2 k E (cardSuppSumDef m E J)) : ℝ)
      ≤ ((#(Icc (-cardSuppSumDef m E J) (cardSuppSumDef m E J)) ^ ((E + 1) ^ k) : ℕ) : ℝ) := by
        exact_mod_cast ArtinGaloisNs1054.Choice.mvpoly_poly_coeff_le_lem_140 k E _
    _ = (#(Icc (-cardSuppSumDef m E J) (cardSuppSumDef m E J)) : ℝ) ^ ((E + 1) ^ k) := by push_cast; rfl
    _ ≤ (3 * Real.exp (E * J / m)) ^ ((E + 1) ^ k) := by gcongr
    _ = 3 ^ ((E + 1) ^ k) * Real.exp ((E + 1) ^ k * E * J / m) := by rw [mul_pow, deriv_coeff_nat_deg_le_lem_6]

theorem exp_lt_lem_42 {a k E m : ℕ} {J : ℝ} (ha : 0 < a)
    (h_step_hyp_43500 : 4 * a * (E + 2) ^ (k + 1) = m)
    (matrix_eq_zero_lem_168 : (m : ℝ) ≤ J) : (#(ArtinGaloisNs1054.Choice.IsMvpolyPolySumLePred2 k E (cardSuppSumDef m E J)) : ℝ) * E <
             Real.exp (J / a) := by
  have h_mem_hyp_1580 : (0 : ℝ) < a := by exact_mod_cast ha
  have h_eq_hyp_6470 : (m : ℝ) = 4 * a * ((E : ℝ) + 2) ^ (k + 1) := by rw [← h_step_hyp_43500]; push_cast; ring
  have hN1 : (1 : ℝ) ≤ ((E : ℝ) + 2) ^ (k + 1) :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg E : (0 : ℝ) ≤ E)])
  have h_abs_hyp_162 : (0 : ℝ) < m := by rw [h_eq_hyp_6470]; positivity
  have h_lt_hyp_1466 : 0 ≤ J := by linarith
  have hL : ((E : ℝ) + 2) ^ (k + 1) ≤ J / (4 * a) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h_step_hyp_49208 : ((E : ℝ) + 1) ^ k * E ≤ ((E : ℝ) + 2) ^ (k + 1) := by
    rw [pow_succ]
    have h1 : ((E : ℝ) + 1) ^ k ≤ ((E : ℝ) + 2) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith) k
    exact mul_le_mul h1 (by linarith) (Nat.cast_nonneg _) (by positivity)
  have matrix_linear_eq_lem_5150 : ((E : ℝ) + 1) ^ k * E * J / m ≤ J / (4 * a) := by
    calc ((E : ℝ) + 1) ^ k * E * J / m ≤ ((E : ℝ) + 2) ^ (k + 1) * J / m := by
          rw [div_le_div_iff_of_pos_right h_abs_hyp_162]
          exact mul_le_mul_of_nonneg_right h_step_hyp_49208 h_lt_hyp_1466
      _ = J / (4 * a) := by
          rw [h_eq_hyp_6470]
          field_simp
  have prod_prop_lem := exp_le_lem_96 (m := m) (E := E) (k := k) h_lt_hyp_1466
  have hcast : ((((E + 1) ^ k : ℕ)) : ℝ) = ((E : ℝ) + 1) ^ k := by push_cast; ring
  have val_fld_2138 : (E : ℝ) ≤ 3 ^ E := by exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 3)).le
  have log_height_abs_le_lem : E + (E + 1) ^ k ≤ (E + 2) ^ (k + 1) := by
    have h1 : (E + 1) ^ k ≤ (E + 2) ^ k := Nat.pow_le_pow_left (by omega) k
    have h2 : 1 ≤ (E + 1) ^ k := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    nlinarith
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have h_step_hyp_5782 : (3 : ℝ) ^ (E + (E + 1) ^ k) ≤ Real.exp (2 * ((E : ℝ) + 2) ^ (k + 1)) := by
    calc (3 : ℝ) ^ (E + (E + 1) ^ k) ≤ 3 ^ ((E + 2) ^ (k + 1)) :=
          pow_le_pow_right₀ (by norm_num) log_height_abs_le_lem
      _ ≤ Real.exp 2 ^ ((E + 2) ^ (k + 1)) := pow_le_pow_left₀ (by norm_num) h3 _
      _ = Real.exp (2 * ((E : ℝ) + 2) ^ (k + 1)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
  have h_eq_hyp_914 : 4 * (J / (4 * a)) = J / a := by field_simp
  calc (#(ArtinGaloisNs1054.Choice.IsMvpolyPolySumLePred2 k E (cardSuppSumDef m E J)) : ℝ) * E
      ≤ (3 ^ ((E + 1) ^ k) * Real.exp ((E + 1) ^ k * E * J / m)) * 3 ^ E :=
        mul_le_mul prod_prop_lem val_fld_2138 (Nat.cast_nonneg _) (by positivity)
    _ = 3 ^ (E + (E + 1) ^ k) * Real.exp ((E + 1) ^ k * E * J / m) := by rw [pow_add]; ring
    _ ≤ Real.exp (2 * ((E : ℝ) + 2) ^ (k + 1)) * Real.exp (J / (4 * a)) := by
        refine mul_le_mul h_step_hyp_5782 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (Real.exp_pos _).le
        exact_mod_cast matrix_linear_eq_lem_5150
    _ = Real.exp (2 * ((E : ℝ) + 2) ^ (k + 1) + J / (4 * a)) := by rw [Real.exp_add]
    _ < Real.exp (J / a) := by
        rw [Real.exp_lt_exp, ← h_eq_hyp_914]
        linarith

theorem mvpoly_poly_ne_zero_lem_8 {a k E m : ℕ} {J : ℝ} {T : Finset ℚ} (ha : 0 < a)
    (h_step_hyp_43500 : 4 * a * (E + 2) ^ (k + 1) = m)
    (matrix_eq_zero_lem_168 : (m : ℝ) ≤ J) (hT : Real.exp (J / a) ≤ #T) :
    ∃ t : Fin k → ℚ, (∀ j, t j ∈ T) ∧ ¬ IsMvpolyPolyLogExistsPred18 m E J t := by
  classical
  have hm0 : 0 < m := by rw [← h_step_hyp_43500]; positivity
  let Qs : Finset (MvPolynomial (Fin k) ℤ) :=
    (ArtinGaloisNs1054.Choice.IsMvpolyPolySumLePred2 k E (cardSuppSumDef m E J)).filter
        fun P => P ≠ 0 ∧ P.totalDegree ≤ E
  let ArtinGaloisNs2700 : Finset (Fin k → ℚ) := Qs.biUnion fun P =>
      {t ∈ Fintype.piFinset fun _ : Fin k => T | aeval t P = 0}
  have h_lt_hyp_1728 : 0 < #T := by
    have : (0 : ℝ) < #T := lt_of_lt_of_le (Real.exp_pos _) hT
    exact_mod_cast this
  have h_ne_zero_hyp_318 : T.Nonempty := card_pos.1 h_lt_hyp_1728
  have h_eq_hyp_1326 := (exp_lt_lem_42 ha h_step_hyp_43500 matrix_eq_zero_lem_168).trans_le hT
  have log_height_abs_le_lem : #(ArtinGaloisNs1054.Choice.IsMvpolyPolySumLePred2 k E (cardSuppSumDef m E J)) * E < #T :=
      by exact_mod_cast h_eq_hyp_1326
  have h_step_hyp_61488 : #ArtinGaloisNs2700 * #T ≤ #(ArtinGaloisNs1054.Choice.IsMvpolyPolySumLePred2 k E (cardSuppSumDef m E J)) * E * #T ^ k :=
      by
    calc #ArtinGaloisNs2700 * #T ≤ (∑ P ∈ Qs, #{t ∈ Fintype.piFinset fun _ : Fin k => T | aeval t P = 0}) * #T :=
          Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ P ∈ Qs, #{t ∈ Fintype.piFinset fun _ : Fin k => T | aeval t P = 0} * #T := sum_mul _ _ _
      _ ≤ ∑ P ∈ Qs, E * #T ^ k := sum_le_sum fun P hP => by
          obtain ⟨-, h0, hd⟩ := mem_filter.1 hP
          exact (polynomial_rings_eq_zero_of_mvpoly_poly_lem_74 h0 T h_ne_zero_hyp_318).trans (Nat.mul_le_mul_right _ hd)
      _ = #Qs * (E * #T ^ k) := by rw [sum_const, smul_eq_mul]
      _ ≤ #(ArtinGaloisNs1054.Choice.IsMvpolyPolySumLePred2 k E (cardSuppSumDef m E J)) * (E * #T ^ k) :=
          Nat.mul_le_mul_right _ (card_filter_le _ _)
      _ = #(ArtinGaloisNs1054.Choice.IsMvpolyPolySumLePred2 k E (cardSuppSumDef m E J)) * E * #T ^ k := by ring
  have h_mem_hyp_2734 : 0 < #T ^ k := pow_pos h_lt_hyp_1728 k
  have hlt : #ArtinGaloisNs2700 < #T ^ k := by
    by_contra hc
    rw [not_lt] at hc
    have h1 : #T ^ k * #T ≤ #ArtinGaloisNs2700 * #T := Nat.mul_le_mul_right _ hc
    have h2 : #(ArtinGaloisNs1054.Choice.IsMvpolyPolySumLePred2 k E (cardSuppSumDef m E J)) * E * #T ^ k < #T * #T ^
        k :=
        Nat.mul_lt_mul_of_pos_right log_height_abs_le_lem h_mem_hyp_2734
    nlinarith
  obtain ⟨t, ht, h_step_hyp_23630⟩ := exists_mem_notMem_of_card_lt_card (s := ArtinGaloisNs2700)
      (t := Fintype.piFinset fun _ : Fin k => T)
    (by rw [Fintype.card_piFinset_const]; exact hlt)
  refine ⟨t, fun j => Fintype.mem_piFinset.1 ht j, fun h => h_step_hyp_23630 ?_⟩
  obtain ⟨P, h_step_hyp_23600, hP0, h_eq_hyp_4996, hPz⟩ := tot_deg_exists_lem_8 hm0 h
  exact mem_biUnion.2 ⟨P, mem_filter.2 ⟨h_step_hyp_23600, hP0, h_eq_hyp_4996⟩, mem_filter.2 ⟨ht, hPz⟩⟩

end ExplicitBounds.CountingFieldsBounds.TowerConstants.PolynomialRingsNs1174

namespace ExplicitBounds.CountingFieldsBounds.TowerConstants

theorem polynomial_rings_eq_lem_1394 : PolynomialRingsNs1174 := by
  intro a k E J T ha matrix_eq_zero_lem_168 hT
  exact PolynomialRingsNs1174.mvpoly_poly_ne_zero_lem_8 ha rfl matrix_eq_zero_lem_168 hT

end ExplicitBounds.CountingFieldsBounds.TowerConstants
