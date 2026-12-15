import Proofs.PolynomialRings.PolynomialRingsNs1664ArtinGaloisEqPart2
import Proofs.PolynomialRings.PolynomialRingsNs1664MvpolyPolyEqPart4
import Proofs.PolynomialRings.PolynomialRingsNs1664ConvexMeasureNs1494Part2
import Proofs.CombinatoricsGraph.PolynomialRingsNs1664HelpersSumMem1360Part2
import Proofs.CombinatoricsGraph.PolynomialRingsNs1664CombinatoricsGraphLePart2
import Proofs.PolynomialRings.ExplicitBoundsMvpolyPoly462

noncomputable section
namespace ExplicitBounds.CurveHeights.PolynomialRingsNs1664
open Arithmetic2
open D Polynomial

variable {F : Type} [Field F]

section Heights
variable [NumberField F]

private theorem log_height_le_lem_16 (x : F) : 0 ≤ AbcStatement.ht x := by
  unfold AbcStatement.ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem log_height_eq_zero_lem_24 : AbcStatement.ht (1 : F) = 0 := by
  unfold AbcStatement.ht; rw [Height.logHeight₁_one, zero_div]

private theorem log_height_log_eq_zero_lem : AbcStatement.ht (0 : F) = 0 := by
  unfold AbcStatement.ht; rw [Height.logHeight₁_zero, zero_div]

private theorem finrank_log_le_lem_12 (x y : F) : AbcStatement.ht (x + y) ≤
    Real.log 2 + AbcStatement.ht x + AbcStatement.ht y := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_add_le x y
  rw [show ((Height.totalWeight F : ℕ) : ℝ) = Module.finrank ℚ F by
    exact_mod_cast NumberField.totalWeight_eq_finrank F] at h
  unfold AbcStatement.ht
  rw [show Real.log 2 = Module.finrank ℚ F * Real.log 2 / Module.finrank ℚ F from
    (mul_div_cancel_left₀ (Real.log 2) hd.ne').symm, ← add_div, ← add_div]
  gcongr

private theorem log_height_le_lem_94 (x y : F) : AbcStatement.ht (x * y) ≤ AbcStatement.ht x + AbcStatement.ht y := by
  unfold AbcStatement.ht
  rw [← add_div]
  gcongr
  exact Height.logHeight₁_mul_le x y

private theorem log_height_le_lem_124 (x : F) : AbcStatement.ht x⁻¹ = AbcStatement.ht x := by
  unfold AbcStatement.ht; rw [Height.logHeight₁_inv]

private theorem abelian_heights_le_lem_970 (x y : F) : AbcStatement.ht (x / y) ≤ AbcStatement.ht x + AbcStatement.ht y := by
  rw [div_eq_mul_inv]
  have h := log_height_le_lem_94 x y⁻¹
  rwa [log_height_le_lem_124] at h

private theorem log_le_lem_1130 : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private theorem log_le_lem_758 {n N : ℕ} (hn : n ≤ N) : AbcStatement.ht (n : F) ≤ N := by
  have h : AbcStatement.ht (n : F) ≤ n * Real.log 2 := by
    induction n with
    | zero => simp only [Nat.cast_zero, zero_mul, log_height_log_eq_zero_lem, le_refl]
    | succ n ih =>
      push_cast
      have h := finrank_log_le_lem_12 (n : F) 1
      rw [log_height_eq_zero_lem_24] at h
      have := ih (by omega)
      linarith
  have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn
  have h2 := log_le_lem_1130
  have h0 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  nlinarith

private theorem abelian_heights_ne_zero_lem_242 (H : (ArtinGaloisNs1316 F)[X]) : 0 ≤ suppCoeffSumDef H := by
  unfold suppCoeffSumDef hP_2
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => log_height_le_lem_16 _

private theorem abelian_heights_le_lem_358 {P c : Fin 3 → F} {a : F} (hP : ∀ k, P k = a * c k) (ha : a ≠ 0)
    {i j : Fin 3} (hi : P i ≠ 0) {B : Fin 3 → ℝ} (hB : ∀ k, AbcStatement.ht (c k) ≤ B k) {M : ℝ}
    (hM : 0 ≤ M)
    (h_step_hyp_18170 : ∀ k l, k ≠ l → B k + B l ≤ M) : AbcStatement.ht (P j / P i) ≤ M := by
  have hci : c i ≠ 0 := by
    intro h; apply hi; rw [hP i, h, mul_zero]
  rw [hP j, hP i, mul_div_mul_left _ _ ha]
  by_cases hij : j = i
  · subst hij; rw [div_self hci, log_height_eq_zero_lem_24]; exact hM
  · exact (abelian_heights_le_lem_970 _ _).trans ((add_le_add (hB j) (hB i)).trans (h_step_hyp_18170 j i hij))

end Heights

private theorem mvpoly_poly_eq_lem_336 {N : ℕ} {G : MvPolynomial (Fin 3) F}
    (hH : G.IsHomogeneous N)
    (a : F) (c : Fin 3 → F) : MvPolynomial.eval (fun k => a * c k) G =
        a ^ N * MvPolynomial.eval c G := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have IsPolyCoeffNatDegLePred6 := hH.degree_eq_sum_deg_support hm
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← IsPolyCoeffNatDegLePred6]
  ring

private theorem mvpoly_poly_eq_lem_2428 (H : (ArtinGaloisNs1316 F)[X]) : lift F H = H := by
  have e : (MvPolynomial.map (algebraMap F F) : ArtinGaloisNs1316 F →+* ArtinGaloisNs1316 F) = RingHom.id _ :=
    RingHom.ext fun p => by rw [Algebra.algebraMap_self, MvPolynomial.map_id]; rfl
  simp only [lift, e, Polynomial.map_id]
theorem abelian_heights_eq_zero_of_mvpoly_poly_lem [NumberField F] {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N)
    {u v : ℕ}
    (hu : u ≤ N) (core_arithmetic_eq_lem_15176 : v ≤ N) (hc : MvPolynomial.eval ![(u : F), 1, (v : F)] G ≠ 0) {P : Fin 3 → F}
    (hPG : MvPolynomial.eval P G = 0) {i j : Fin 3} (hi : P i ≠ 0) :
    AbcStatement.ht (P j / P i) ≤ 2 * suppCoeffSumDef (IsSumEqZeroPred6 G u v) + 3 * (N + 1) ^ 2 ∨
      ∃ s t : F, value_2 (IsSumEqZeroPred6 G u v) 1 s t = 0 ∧
        AbcStatement.ht (P j / P i) ≤ 2 * suppCoeffSumDef (IsSumEqZeroPred6 G u v) + 3 * (N + 1) ^ 3 * (1 + AbcStatement.ht t) := by
  have hF : PolynomialRingsNs232 1 N (IsSumEqZeroPred6 G (u : F) (v : F)) := polynomial_rings_prop_of_mvpoly_poly_lem_720 hH hc
  have h_step_hyp_55716 : 0 ≤ suppCoeffSumDef (IsSumEqZeroPred6 G (u : F) (v : F)) := abelian_heights_ne_zero_lem_242 _
  have hu' : AbcStatement.ht (u : F) ≤ N := log_le_lem_758 hu
  have hv' : AbcStatement.ht (v : F) ≤ N := log_le_lem_758 core_arithmetic_eq_lem_15176
  have diff_on_diff_exists_lem_8 := log_le_lem_1130
  have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have zmodDef_48 : ∀ a b d : F, value_2 (IsSumEqZeroPred6 G (u : F) (v : F)) a b d =
      (MvPolynomial.eval ![(u : F), 1, (v : F)] G)⁻¹ * MvPolynomial.eval
          ![a + u * b, b, d + v * b] G := by
    intro a b d
    have h := mvpoly_poly_eq_lem_190 F G (u : F) (v : F) a b d
    simp only [mvpoly_poly_eq_lem_2428, Algebra.algebraMap_self, RingHom.id_apply] at h
    exact h
  obtain ⟨x, hx0⟩ : ∃ x : F, P 0 = x + u * P 1 := ⟨P 0 - u * P 1, by ring⟩
  obtain ⟨z, hz2⟩ : ∃ z : F, P 2 = z + v * P 1 := ⟨P 2 - v * P 1, by ring⟩
  have h_step_hyp_60906 : ![x + u * P 1, P 1, z + v * P 1] = P := by
    ext k; fin_cases k <;> simp [hx0, hz2]
  by_cases hx : x = 0
  ·
    subst hx
    left
    have hM : (0 : ℝ) ≤ 2 * suppCoeffSumDef (IsSumEqZeroPred6 G (u : F) (v : F)) + 3 * (N + 1) ^ 2 := by positivity
    by_cases hy : P 1 = 0
    · have hP0 : P 0 = 0 := by rw [hx0, hy, mul_zero, add_zero]
      have ha : P 2 ≠ 0 := by
        intro h2; apply hi; fin_cases i <;> simp [hP0, hy, h2]
      refine abelian_heights_le_lem_358 (c         := ![0, 0, 1]) (a := P 2) (B := fun _ => 0) ?_ ha hi ?_ hM ?_
      · intro k; fin_cases k <;> simp [hP0, hy]
      · intro k; fin_cases k <;> simp [log_height_log_eq_zero_lem, log_height_eq_zero_lem_24]
      · intro k l _
        show (0 : ℝ) + 0 ≤ _
        linarith
    · have h_step_hyp_8582 : value_2 (IsSumEqZeroPred6 G (u : F) (v : F)) 0 (P 1) z = 0 := by
        rw [zmodDef_48, h_step_hyp_60906, hPG, mul_zero]
      have hzy : AbcStatement.ht (z / P 1) ≤ suppCoeffSumDef (IsSumEqZeroPred6 G (u : F) (v : F)) + (N + 1) ^ 2 := by
        by_cases hz : z = 0
        · rw [hz, zero_div, log_height_log_eq_zero_lem]; positivity
        · rw [← inv_div, log_height_le_lem_124]
          exact combinatorics_graph_le_lem_2716 hF hz h_step_hyp_8582
      have h2 : AbcStatement.ht (z / P 1 + v) ≤ 1 + (suppCoeffSumDef (IsSumEqZeroPred6 G (u : F) (v : F)) + (N + 1) ^ 2) + N := by
        have := finrank_log_le_lem_12 (z / P 1) (v : F)
        linarith
      refine abelian_heights_le_lem_358 (c := ![(u : F), 1, z / P 1 + v]) (a := P 1)
        (B := ![(N : ℝ), 0, 1 + (suppCoeffSumDef (IsSumEqZeroPred6 G (u : F) (v : F)) + (N + 1) ^ 2) + N]) ?_ hy hi ?_ hM ?_
      · intro k; fin_cases k
        · simp [hx0, mul_comm]
        · simp
        · simp only [Fin.reduceFinMk, Matrix.cons_val, hz2]
          field_simp
      · intro k; fin_cases k
        · simpa using hu'
        · simp [log_height_eq_zero_lem_24]
        · simpa using h2
      · have hsq : 2 * (N : ℝ) + 1 ≤ (N + 1) ^ 2 := by nlinarith
        intro k l artin_galois_exists_lem_838
        fin_cases k <;> fin_cases l <;> simp at artin_galois_exists_lem_838 ⊢ <;> nlinarith
  ·
    right
    have hN : N ≠ 0 := by
      rintro rfl
      have h0 : G.totalDegree = 0 := Nat.le_zero.mp hH.totalDegree_le
      have hC : G = MvPolynomial.C (G.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      apply hc
      rw [hC, MvPolynomial.eval_C]
      rw [hC, MvPolynomial.eval_C] at hPG
      exact hPG
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
    set s := P 1 / x with hs
    set t := z / x with ht
    have hPc : ∀ k, P k = x * ![1 + u * s, s, t + v * s] k := by
      intro k; fin_cases k
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, hx0, hs]
        field_simp
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, hs]
        field_simp
      · simp only [Fin.reduceFinMk, Matrix.cons_val, hz2, hs, ht]
        field_simp
    have hst : value_2 (IsSumEqZeroPred6 G (u : F) (v : F)) 1 s t = 0 := by
      rw [zmodDef_48]
      have h := mvpoly_poly_eq_lem_336 hH x ![1 + u * s, s, t + v * s]
      rw [show (fun k => x * ![1 + u * s, s, t + v * s] k) = P from (funext hPc).symm, hPG] at h
      have h' : MvPolynomial.eval ![1 + u * s, s, t + v * s] G = 0 := by
        rcases mul_eq_zero.mp h.symm with h1 | h1
        · exact absurd (pow_eq_zero_iff hN |>.mp h1) hx
        · exact h1
      rw [h', mul_zero]
    refine ⟨s, t, hst, ?_⟩
    have finrank_le_lem_260 := coeff_sum_le_of_poly_nat_deg_lem hF hst
    have core_arithmetic_eq_lem_4152 := log_height_le_lem_16 t
    have hsn := log_height_le_lem_16 s
    have h0 : AbcStatement.ht (1 + u * s) ≤ 1 + N + AbcStatement.ht s := by
      have h1 := finrank_log_le_lem_12 (1 : F) (u * s)
      have h2 := log_height_le_lem_94 (u : F) s
      rw [log_height_eq_zero_lem_24] at h1
      linarith
    have h2 : AbcStatement.ht (t + v * s) ≤ 1 + N + AbcStatement.ht t + AbcStatement.ht s := by
      have h1 := finrank_log_le_lem_12 t (v * s)
      have h2 := log_height_le_lem_94 (v : F) s
      linarith
    have prop_fld_212 : (1 : ℝ) ≤ (N + 1) ^ 3 := by nlinarith
    have h_step_hyp_36490 : 2 * ((N : ℝ) + 1) + 2 * (N + 1) ^ 2 ≤ 3 * (N + 1) ^ 3 := by nlinarith
    have hmt : AbcStatement.ht t ≤ (N + 1) ^ 3 * AbcStatement.ht t := by nlinarith
    have hM : (0 : ℝ) ≤ 2 * suppCoeffSumDef (IsSumEqZeroPred6 G (u : F) (v : F)) + 3 * (N + 1) ^ 3 * (1 + AbcStatement.ht t) := by
      have : (0 : ℝ) ≤ 3 * (N + 1) ^ 3 * (1 + AbcStatement.ht t) :=
          mul_nonneg (by positivity) (by linarith)
      linarith
    refine abelian_heights_le_lem_358 hPc hx hi
      (B := ![1 + N + AbcStatement.ht s, AbcStatement.ht s, 1 + N + AbcStatement.ht t + AbcStatement.ht s]) ?_ hM ?_
    · intro k; fin_cases k
      · simpa using h0
      · exact le_rfl
      · simpa using h2
    · intro k l artin_galois_exists_lem_838
      fin_cases k <;> fin_cases l <;> simp at artin_galois_exists_lem_838 ⊢ <;> nlinarith

end ExplicitBounds.CurveHeights.PolynomialRingsNs1664
