module
public import Proofs.MatrixLinear.SharpFormSize
public import Proofs.PolynomialRings.ArtinGaloisNs2960PolynomialRingsLePart3

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open MvPolynomial
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs MatrixLinearNs2674 mvpolyPolySuppDef_48)
open Fintype (card)

namespace AbelianHeightsNs454

theorem log_height_finrank_log_le_lem_22 (x : ℚ) : AbcStatement.ht x = Real.log ((max x.num.natAbs x.den : ℕ) : ℝ) := by
  rw [AbcStatement.ht, Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max]

theorem exp_le_lem_600 (q : ℚ) {H : ℝ} (h : AbcStatement.ht q ≤ H) :
    (q.num.natAbs : ℝ) ≤ Real.exp H ∧ (q.den : ℝ) ≤ Real.exp H := by
  have hpos : (0 : ℝ) < ((max q.num.natAbs q.den : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le q.den_pos (le_max_right _ _)
  have hm : ((max q.num.natAbs q.den : ℕ) : ℝ) ≤ Real.exp H := by
    rw [← Real.exp_log hpos, ← log_height_finrank_log_le_lem_22]
    exact Real.exp_le_exp.mpr h
  exact ⟨le_trans (by exact_mod_cast le_max_left _ _) hm, le_trans (by exact_mod_cast le_max_right _ _) hm⟩

theorem card_supp_le_of_mvpoly_poly_lem_30 {ι R : Type} [Fintype ι] [CommSemiring R] (W : MvPolynomial ι R) {D : ℕ}
    (hW : W.totalDegree ≤ D) : W.support.card ≤ (D + 1) ^ card ι := by
  classical
  have hle : ∀ α ∈ W.support, ∀ i, α i < D + 1 := fun α hα i =>
    Nat.lt_succ_of_le (((Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.polynomial_rings_le_lem_1352 α i).trans (le_totalDegree hα)).trans hW)
  calc W.support.card ≤ (Finset.univ : Finset (ι → Fin (D + 1))).card := by
        refine Finset.card_le_card_of_injOn (fun α i => if h : α i < D + 1 then ⟨α i, h⟩ else 0)
          (fun _ _ => Finset.mem_univ _) ?_
        intro α hα β hβ hαβ
        ext i
        have := congrFun hαβ i
        simp only [hle α hα i, hle β hβ i, ↓reduceDIte, Fin.mk.injEq] at this
        exact this
    _ = (D + 1) ^ card ι := by simp

theorem log_height_finrank_le_of_abs_lem_2 (n : ℤ) (B : ℕ) (hB : 1 ≤ B) (hn : n.natAbs ≤ B) : AbcStatement.ht (n : ℚ) ≤ Real.log B := by
  rw [log_height_finrank_log_le_lem_22, Rat.num_intCast, Rat.den_intCast]
  have hmax : max n.natAbs 1 ≤ B := max_le hn hB
  have hpos : (0 : ℝ) < ((max n.natAbs 1 : ℕ) : ℝ) := by exact_mod_cast lt_of_lt_of_le one_pos (le_max_right _ _)
  exact Real.log_le_log hpos (by exact_mod_cast hmax)

theorem mvpoly_poly_exp_exists_lem {ι : Type} [Fintype ι] (W : MvPolynomial ι ℚ) (n D : ℕ) (H : ℝ) (hH : 0 ≤ H)
    (hι : card ι ≤ n) (hW : W.totalDegree ≤ D) (h_eq_hyp_7622 : ∀ α, AbcStatement.ht (W.coeff α) ≤ H) :
    ∃ (N : ℕ) (complex_analytic_eq_lem_662 : MvPolynomial ι ℤ), 0 < N ∧ MvPolynomial.map (Int.castRingHom ℚ) complex_analytic_eq_lem_662 = C (N : ℚ) * W ∧
      complex_analytic_eq_lem_662.totalDegree ≤ D ∧ (mvpolyPolySuppDef_48 complex_analytic_eq_lem_662 : ℝ) ≤ Real.exp (((D + 1) ^ n + 1) * (H + 1)) := by
  classical
  set N : ℕ := ∏ α ∈ W.support, (W.coeff α).den with hN
  have h_le_hyp_1950 : 0 < N := Finset.prod_pos fun α _ => (W.coeff α).den_pos
  have hdvd : ∀ α ∈ W.support, (W.coeff α).den ∣ N := fun α hα => Finset.dvd_prod_of_mem _ hα
  set c : (ι →₀ ℕ) → ℤ := fun α => ((N / (W.coeff α).den : ℕ) : ℤ) * (W.coeff α).num with h_step_hyp_53444
  have hc : ∀ α ∈ W.support, (c α : ℚ) = N * W.coeff α := by
    intro α hα
    simp only [h_step_hyp_53444]
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div (hdvd α hα) (by exact_mod_cast (W.coeff α).den_nz)]
    conv_rhs => rw [← Rat.num_div_den (W.coeff α)]
    ring
  have h_supp_mem_hyp_48 : ∀ α ∈ W.support, ((c α).natAbs : ℝ) ≤ N * Real.exp H := by
    intro α hα
    have h1 : (c α).natAbs ≤ N * (W.coeff α).num.natAbs := by
      simp only [h_step_hyp_53444, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
    calc ((c α).natAbs : ℝ) ≤ ((N * (W.coeff α).num.natAbs : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ N * Real.exp H := by
        push_cast
        exact mul_le_mul_of_nonneg_left (exp_le_lem_600 _ (h_eq_hyp_7622 α)).1 (Nat.cast_nonneg _)
  set S := W.support.card with hS
  have h_abs_le_hyp_192 : (N : ℝ) ≤ Real.exp (S * H) := by
    rw [hN, Nat.cast_prod, Real.exp_nat_mul, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun α _ => (exp_le_lem_600 _ (h_eq_hyp_7622 α)).2
  have hSP : (S : ℝ) ≤ ((D : ℝ) + 1) ^ n := by
    have h1 : S ≤ (D + 1) ^ n :=
      (card_supp_le_of_mvpoly_poly_lem_30 W hW).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hι)
    exact_mod_cast h1
  refine ⟨N, ∑ α ∈ W.support, monomial α (c α), h_le_hyp_1950, ?_, ?_, ?_⟩
  · rw [map_sum]
    conv_rhs => rw [W.as_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [map_monomial, C_mul_monomial, eq_intCast, hc α hα]
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
    exact (totalDegree_monomial_le _ _).trans ((le_totalDegree hα).trans hW)
  · have val_fld_1682 : (mvpolyPolySuppDef_48 (∑ α ∈ W.support, monomial α (c α)) : ℝ) ≤ ∑ α ∈ W.support, ((c α).natAbs : ℝ) := by
      have := Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.sum_le_of_mvpoly_poly_lem_54 W.support fun α => monomial α (c α)
      simp only [Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpoly_poly_supp_eq_zero_lem_6] at this
      exact_mod_cast this
    set P : ℝ := ((D : ℝ) + 1) ^ n with hP
    calc (mvpolyPolySuppDef_48 (∑ α ∈ W.support, monomial α (c α)) : ℝ) ≤ ∑ α ∈ W.support, ((c α).natAbs : ℝ) := val_fld_1682
      _ ≤ ∑ α ∈ W.support, (N : ℝ) * Real.exp H := Finset.sum_le_sum h_supp_mem_hyp_48
      _ = S * (N * Real.exp H) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.exp P * (Real.exp (P * H) * Real.exp H) := by
        have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
        have h1 : (S : ℝ) ≤ Real.exp P := hSP.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp P))
        have h2 : (N : ℝ) ≤ Real.exp (P * H) :=
          h_abs_le_hyp_192.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hSP hH))
        gcongr
      _ = Real.exp (P + P * H + H) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp ((P + 1) * (H + 1)) := by
        apply Real.exp_le_exp.mpr
        nlinarith

theorem exp_le_of_log_lem_6 {X : ℕ} (hX : 2 ≤ X) (S g D : ℕ) (H : ℝ) (hH : H ≤ g * (1 + D * Real.log X)) :
    Real.exp ((S + 1) * (H + 1)) ≤ X ^ ((S + 1) * (g + 1) * (D + 2)) := by
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have h_norm_lt_hyp_42 : (0 : ℝ) < X := by linarith
  set l := Real.log (X : ℝ) with hl
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ l := Real.log_le_log (by norm_num) hX'
  have val_fld_1682 : (1 : ℝ) ≤ 2 * l := by linarith [Real.log_two_gt_d9]
  have h_ne_zero_hyp_608 : (0 : ℝ) ≤ l := by linarith
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have h_eq_hyp_322 : H + 1 ≤ ((g : ℝ) + 1) * ((D : ℝ) + 2) * l := by
    have h1 : (g : ℝ) * (1 + D * l) ≤ g * (2 * l + D * l) := by
      apply mul_le_mul_of_nonneg_left _ hg; linarith
    nlinarith
  have hS : (0 : ℝ) ≤ (S : ℝ) + 1 := by positivity
  calc Real.exp ((S + 1) * (H + 1)) ≤ Real.exp ((((S + 1) * (g + 1) * (D + 2) : ℕ) : ℝ) * l) := by
        apply Real.exp_le_exp.mpr
        push_cast
        calc ((S : ℝ) + 1) * (H + 1) ≤ ((S : ℝ) + 1) * (((g : ℝ) + 1) * ((D : ℝ) + 2) * l) :=
              mul_le_mul_of_nonneg_left h_eq_hyp_322 hS
          _ = _ := by ring
    _ = (X : ℝ) ^ ((S + 1) * (g + 1) * (D + 2)) := by
        rw [Real.exp_nat_mul, hl, Real.exp_log h_norm_lt_hyp_42]

theorem abs_le_lem_356 (n : ℕ) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have : 1 ≤ k := hk
      have h2 : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) this
      rw [pow_succ]; omega

theorem abelian_heights_eq_lem_2474 (a : ℕ) : 1000 * (a + 1) = sumDef_256 a 1 ∧ sumDef_256 a 2 = sumDef_256 a 1 * sumDef_256 a 1 ∧
    sumDef_256 a 3 = sumDef_256 a 1 * sumDef_256 a 2 := by
  refine ⟨by simp [sumDef_256], by simp [sumDef_256, pow_two], by simp [sumDef_256, pow_succ]; ring⟩

theorem abelian_heights_le_lem_236 {k L : ℕ} (h : k ≤ 2 ^ L) : 2 ^ k ≤ size L :=
  Nat.pow_le_pow_right (by norm_num) h

theorem abelian_heights_le_lem_252 {a L X n : ℕ} (hX : 2 ≤ X) (hn : n ≤ a) :
    n * (size (L + sumDef_256 a 2 + sumDef_256 a 1 + sumDef_256 a 1) + 1) ^ n ≤ X ^ size (L + sumDef_256 a 2) := by
  obtain ⟨hc1, norm_le_lem_26, -⟩ := abelian_heights_eq_lem_2474 a
  set c1 := sumDef_256 a 1
  set c2 := sumDef_256 a 2
  set h_eq_hyp_7516 := L + c2
  set U := 2 ^ (h_eq_hyp_7516 + c1 + c1) with hU
  have val_fld_4958 : 2 ≤ U := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ U := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : size (h_eq_hyp_7516 + c1 + c1) + 1 ≤ 2 ^ (U + 1) := by
    show 2 ^ U + 1 ≤ 2 ^ (U + 1)
    rw [pow_succ]; have h0 := @Nat.one_le_two_pow U; omega
  have h2 : n * (size (h_eq_hyp_7516 + c1 + c1) + 1) ^ n ≤ 2 ^ n * (2 ^ (U + 1)) ^ n :=
    Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left h1 n)
  have h3 : 2 ^ n * (2 ^ (U + 1)) ^ n = 2 ^ ((U + 2) * n) := by
    rw [← pow_mul, ← pow_add, show n + (U + 1) * n = (U + 2) * n by ring]
  have polynomial_rings_le_lem_644 : U + 2 ≤ 2 ^ (h_eq_hyp_7516 + c1 + c1 + 1) := by rw [pow_succ]; omega
  have h4 : (U + 2) * n ≤ 2 ^ (h_eq_hyp_7516 + c1 + c1 + 1 + a) := by
    rw [pow_add]; exact Nat.mul_le_mul polynomial_rings_le_lem_644 (hn.trans Nat.lt_two_pow_self.le)
  have h_le_hyp_4022 : h_eq_hyp_7516 + c1 + c1 + 1 + a ≤ 2 ^ h_eq_hyp_7516 := by
    have h5 := abs_le_lem_356 h_eq_hyp_7516
    have : c1 + c1 + 1 + a ≤ c2 := by rw [norm_le_lem_26]; nlinarith
    omega
  calc n * (size (h_eq_hyp_7516 + c1 + c1) + 1) ^ n ≤ 2 ^ ((U + 2) * n) := h2.trans_eq h3
    _ ≤ 2 ^ size h_eq_hyp_7516 := Nat.pow_le_pow_right (by norm_num)
        (h4.trans (abelian_heights_le_lem_236 h_le_hyp_4022))
    _ ≤ X ^ size h_eq_hyp_7516 := Nat.pow_le_pow_left hX (size h_eq_hyp_7516)

theorem abelian_heights_le_lem_394 {x k : ℕ} (h : x ≤ 2 ^ k) : x + 1 ≤ 2 ^ (k + 1) := by
  rw [pow_succ]; have := @Nat.one_le_two_pow k; omega

theorem exp_le_lem_402 {a L : ℕ} (G : ℕ → ℕ) (h_lt_hyp_154 : a ≤ L) (hG : ∀ b, G b ≤ (a + b + 2) ^ (a + 11) ^ (2 * 81)) :
    let D := size (L + sumDef_256 a 2 + sumDef_256 a 1 + sumDef_256 a 1)
    let e := ((D + 1) ^ (a + 1) + 1) * (G D + 1) * (D + 2)
    D ≤ e ∧ e + e * size (L + sumDef_256 a 2) ≤ size (L + sumDef_256 a 3) := by
  intro D e
  obtain ⟨hc1, norm_le_lem_26, hc3⟩ := abelian_heights_eq_lem_2474 a
  set c1 := sumDef_256 a 1
  set c2 := sumDef_256 a 2
  set matrix_linear_eq_lem_12938 := sumDef_256 a 3
  set h_eq_hyp_7516 := L + c2
  generalize h_step_hyp_46612 : (a + 11) ^ (2 * 81) = E at hG
  set U := 2 ^ (h_eq_hyp_7516 + c1 + c1) with hU
  have h_step_hyp_40914 : D = 2 ^ U := rfl
  have h_step_hyp_53834 : h_eq_hyp_7516 + c1 + c1 ≤ U := Nat.lt_two_pow_self.le
  have polynomial_rings_le_lem_644 : 2 ≤ U := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ U := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h_le_hyp_14798 : U ≤ D := h_step_hyp_40914 ▸ Nat.lt_two_pow_self.le
  have hD1 : D + 2 ≤ 2 ^ (U + 1) := by
    rw [h_step_hyp_40914, pow_succ]
    have : 2 ≤ 2 ^ U := h_step_hyp_40914 ▸ (polynomial_rings_le_lem_644.trans h_le_hyp_14798)
    omega
  have val_fld_1424 : (D + 1) ^ (a + 1) + 1 ≤ 2 ^ ((U + 1) * (a + 1) + 1) := by
    refine abelian_heights_le_lem_394 ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by omega) _
  have hE : a + D + 2 ≤ 2 ^ (U + 1) := by
    rw [h_step_hyp_40914, pow_succ]
    have : a + 2 ≤ 2 ^ U := h_step_hyp_40914 ▸ (by omega : a + 2 ≤ D)
    omega
  have val_fld_2760 : G D + 1 ≤ 2 ^ ((U + 1) * E + 1) := by
    refine abelian_heights_le_lem_394 ((hG D).trans ?_)
    rw [pow_mul]
    exact Nat.pow_le_pow_left hE _
  have hS : 1 + size h_eq_hyp_7516 ≤ 2 ^ (U + 1) := by
    rw [add_comm]
    refine abelian_heights_le_lem_394 (Nat.pow_le_pow_right (by norm_num) ?_)
    exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hU.ge
  have h_le_hyp_11556 : a + E + 5 ≤ 2 ^ (162 * (a + 11) + 1) := by
    have h1 : E ≤ 2 ^ (162 * (a + 11)) := by
      rw [← h_step_hyp_46612]
      calc (a + 11) ^ (2 * 81) ≤ (2 ^ (a + 11)) ^ (2 * 81) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
        _ = 2 ^ (162 * (a + 11)) := by rw [← pow_mul, show (a + 11) * (2 * 81) = 162 * (a + 11) by ring]
    clear h_step_hyp_46612
    have h2 : a + 5 ≤ 2 ^ (162 * (a + 11)) := by
      refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) (by omega : a + 11 ≤ 162 * (a + 11)))
      exact (by omega : a + 5 ≤ a + 11).trans Nat.lt_two_pow_self.le
    rw [pow_succ]; omega
  have hQ : (U + 1) * (a + E + 5) ≤ 2 ^ (L + matrix_linear_eq_lem_12938) := by
    have h1 : U + 1 ≤ 2 ^ (h_eq_hyp_7516 + c1 + c1 + 1) := abelian_heights_le_lem_394 hU.le
    have h2 : h_eq_hyp_7516 + c1 + c1 + 1 + (162 * (a + 11) + 1) ≤ L + matrix_linear_eq_lem_12938 := by
      have : c2 + c1 + c1 + 1 + (162 * (a + 11) + 1) ≤ matrix_linear_eq_lem_12938 := by
        rw [hc3, norm_le_lem_26]; nlinarith
      simp only [h_eq_hyp_7516]; linarith
    calc (U + 1) * (a + E + 5) ≤ 2 ^ (h_eq_hyp_7516 + c1 + c1 + 1) * 2 ^ (162 * (a + 11) + 1) := Nat.mul_le_mul h1 h_le_hyp_11556
      _ = 2 ^ (h_eq_hyp_7516 + c1 + c1 + 1 + (162 * (a + 11) + 1)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (L + matrix_linear_eq_lem_12938) := Nat.pow_le_pow_right (by norm_num) h2
  have he : e ≤ 2 ^ ((U + 1) * (a + 1) + 1) * 2 ^ ((U + 1) * E + 1) * 2 ^ (U + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul val_fld_1424 val_fld_2760) hD1
  refine ⟨?_, ?_⟩
  · have h1 : 1 ≤ (D + 1) ^ (a + 1) + 1 := by omega
    have h2 : 1 ≤ G D + 1 := by omega
    calc D ≤ 1 * 1 * (D + 2) := by omega
      _ ≤ e := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) le_rfl
  · calc e + e * size h_eq_hyp_7516 = e * (1 + size h_eq_hyp_7516) := by ring
      _ ≤ 2 ^ ((U + 1) * (a + 1) + 1) * 2 ^ ((U + 1)          * E + 1) * 2 ^ (U + 1) * 2 ^ (U + 1) :=
          Nat.mul_le_mul he hS
      _ = 2 ^ ((U + 1) * (a + E + 3) + 2) := by
          ring
      _ ≤ 2 ^ (2 ^ (L + matrix_linear_eq_lem_12938)) := Nat.pow_le_pow_right     (by norm_num) (by nlinarith)
      _ = size (L + matrix_linear_eq_lem_12938) := rfl

end AbelianHeightsNs454

end Arithmetic2.V.SharpForm
