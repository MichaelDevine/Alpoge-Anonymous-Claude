module
public import Proofs.Derivation.DerivationMvpolyPoly27
public import Proofs.MvPolynomial.MvpolyFinsetCoeffLe2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open MvPolynomial
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270 AuxNs6277 mvpolyCoeffSumDef_18)
open Fintype (card)

namespace MvpolyExpNs

theorem aux_eq_lem_9136 (x : ℚ) : aux_sym_4157.ht x = Real.log ((max x.num.natAbs x.den : ℕ) : ℝ) := by
  rw [aux_sym_4157.ht, Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max]

theorem exp_le_lem_310 (q : ℚ) {H : ℝ} (h : aux_sym_4157.ht q ≤ H) :
    (q.num.natAbs : ℝ) ≤ Real.exp H ∧ (q.den : ℝ) ≤ Real.exp H := by
  have hpos : (0 : ℝ) < ((max q.num.natAbs q.den : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le q.den_pos (le_max_right _ _)
  have hm : ((max q.num.natAbs q.den : ℕ) : ℝ) ≤ Real.exp H := by
    rw [← Real.exp_log hpos, ← aux_eq_lem_9136]
    exact Real.exp_le_exp.mpr h
  exact ⟨le_trans (by exact_mod_cast le_max_left _ _) hm, le_trans (by exact_mod_cast le_max_right _ _) hm⟩

theorem aux_le_lem_8643 {ι R : Type} [Fintype ι] [CommSemiring R] (W : MvPolynomial ι R) {D : ℕ}
    (hW : W.totalDegree ≤ D) : W.support.card ≤ (D + 1) ^ card ι := by
  classical
  have hle : ∀ α ∈ W.support, ∀ i, α i < D + 1 := fun α hα i =>
    Nat.lt_succ_of_le (((aux_sym_5167.aux_sym_10678.AuxNs6472.sum_le_lem_311 α i).trans (le_totalDegree hα)).trans hW)
  calc W.support.card ≤ (Finset.univ : Finset (ι → Fin (D + 1))).card := by
        refine Finset.card_le_card_of_injOn (fun α i => if h : α i < D + 1 then ⟨α i, h⟩ else 0)
          (fun _ _ => Finset.mem_univ _) ?_
        intro α hα β hβ hαβ
        ext i
        have := congrFun hαβ i
        simp only [hle α hα i, hle β hβ i, ↓reduceDIte, Fin.mk.injEq] at this
        exact this
    _ = (D + 1) ^ card ι := by simp

theorem aux_le_lem_4174 (n : ℤ) (B : ℕ) (hB : 1 ≤ B) (hn : n.natAbs ≤ B) : aux_sym_4157.ht (n : ℚ) ≤ Real.log B := by
  rw [aux_eq_lem_9136, Rat.num_intCast, Rat.den_intCast]
  have hmax : max n.natAbs 1 ≤ B := max_le hn hB
  have hpos : (0 : ℝ) < ((max n.natAbs 1 : ℕ) : ℝ) := by exact_mod_cast lt_of_lt_of_le one_pos (le_max_right _ _)
  exact Real.log_le_log hpos (by exact_mod_cast hmax)

theorem mvpoly_lem {ι : Type} [Fintype ι] (W : MvPolynomial ι ℚ) (n D : ℕ) (H : ℝ) (hH : 0 ≤ H)
    (hι : card ι ≤ n) (hW : W.totalDegree ≤ D) (h_step_43670 : ∀ α, aux_sym_4157.ht (W.coeff α) ≤ H) :
    ∃ (N : ℕ) (aux_sym_7093 : MvPolynomial ι ℤ), 0 < N ∧ MvPolynomial.map (Int.castRingHom ℚ) aux_sym_7093 = C (N : ℚ) * W ∧
      aux_sym_7093.totalDegree ≤ D ∧ (mvpolyCoeffSumDef_18 aux_sym_7093 : ℝ) ≤ Real.exp (((D + 1) ^ n + 1) * (H + 1)) := by
  classical
  set N : ℕ := ∏ α ∈ W.support, (W.coeff α).den with hN
  have h_step_7190 : 0 < N := Finset.prod_pos fun α _ => (W.coeff α).den_pos
  have hdvd : ∀ α ∈ W.support, (W.coeff α).den ∣ N := fun α hα => Finset.dvd_prod_of_mem _ hα
  set c : (ι →₀ ℕ) → ℤ := fun α => ((N / (W.coeff α).den : ℕ) : ℤ) * (W.coeff α).num with h_step_47321
  have hc : ∀ α ∈ W.support, (c α : ℚ) = N * W.coeff α := by
    intro α hα
    simp only [h_step_47321]
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div (hdvd α hα) (by exact_mod_cast (W.coeff α).den_nz)]
    conv_rhs => rw [← Rat.num_div_den (W.coeff α)]
    ring
  have h_step_29570 : ∀ α ∈ W.support, ((c α).natAbs : ℝ) ≤ N * Real.exp H := by
    intro α hα
    have h1 : (c α).natAbs ≤ N * (W.coeff α).num.natAbs := by
      simp only [h_step_47321, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
    calc ((c α).natAbs : ℝ) ≤ ((N * (W.coeff α).num.natAbs : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ N * Real.exp H := by
        push_cast
        exact mul_le_mul_of_nonneg_left (exp_le_lem_310 _ (h_step_43670 α)).1 (Nat.cast_nonneg _)
  set S := W.support.card with hS
  have h_step_41110 : (N : ℝ) ≤ Real.exp (S * H) := by
    rw [hN, Nat.cast_prod, Real.exp_nat_mul, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun α _ => (exp_le_lem_310 _ (h_step_43670 α)).2
  have hSP : (S : ℝ) ≤ ((D : ℝ) + 1) ^ n := by
    have h1 : S ≤ (D + 1) ^ n :=
      (aux_le_lem_8643 W hW).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hι)
    exact_mod_cast h1
  refine ⟨N, ∑ α ∈ W.support, monomial α (c α), h_step_7190, ?_, ?_, ?_⟩
  · rw [map_sum]
    conv_rhs => rw [W.as_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [map_monomial, C_mul_monomial, eq_intCast, hc α hα]
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
    exact (totalDegree_monomial_le _ _).trans ((le_totalDegree hα).trans hW)
  · have aux_sym_2961 : (mvpolyCoeffSumDef_18 (∑ α ∈ W.support, monomial α (c α)) : ℝ) ≤ ∑ α ∈ W.support, ((c α).natAbs : ℝ) := by
      have := aux_sym_5167.aux_sym_10678.AuxNs6472.sum_le_of_mvpoly_finset_lem_16 W.support fun α => monomial α (c α)
      simp only [aux_sym_5167.aux_sym_10678.AuxNs6472.aux_lem_10125] at this
      exact_mod_cast this
    set P : ℝ := ((D : ℝ) + 1) ^ n with hP
    calc (mvpolyCoeffSumDef_18 (∑ α ∈ W.support, monomial α (c α)) : ℝ) ≤ ∑ α ∈ W.support, ((c α).natAbs : ℝ) := aux_sym_2961
      _ ≤ ∑ α ∈ W.support, (N : ℝ) * Real.exp H := Finset.sum_le_sum h_step_29570
      _ = S * (N * Real.exp H) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.exp P * (Real.exp (P * H) * Real.exp H) := by
        have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
        have h1 : (S : ℝ) ≤ Real.exp P := hSP.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp P))
        have h2 : (N : ℝ) ≤ Real.exp (P * H) :=
          h_step_41110.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hSP hH))
        gcongr
      _ = Real.exp (P + P * H + H) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp ((P + 1) * (H + 1)) := by
        apply Real.exp_le_exp.mpr
        nlinarith

theorem exp_le_of_log_lem_4 {X : ℕ} (hX : 2 ≤ X) (S g D : ℕ) (H : ℝ) (hH : H ≤ g * (1 + D * Real.log X)) :
    Real.exp ((S + 1) * (H + 1)) ≤ X ^ ((S + 1) * (g + 1) * (D + 2)) := by
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have h_step_24650 : (0 : ℝ) < X := by linarith
  set l := Real.log (X : ℝ) with hl
  have aux_sym_7560 : Real.log 2 ≤ l := Real.log_le_log (by norm_num) hX'
  have aux_sym_2961 : (1 : ℝ) ≤ 2 * l := by linarith [Real.log_two_gt_d9]
  have h_step_17229 : (0 : ℝ) ≤ l := by linarith
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have h_step_2030 : H + 1 ≤ ((g : ℝ) + 1) * ((D : ℝ) + 2) * l := by
    have h1 : (g : ℝ) * (1 + D * l) ≤ g * (2 * l + D * l) := by
      apply mul_le_mul_of_nonneg_left _ hg; linarith
    nlinarith
  have hS : (0 : ℝ) ≤ (S : ℝ) + 1 := by positivity
  calc Real.exp ((S + 1) * (H + 1)) ≤ Real.exp ((((S + 1) * (g + 1) * (D + 2) : ℕ) : ℝ) * l) := by
        apply Real.exp_le_exp.mpr
        push_cast
        calc ((S : ℝ) + 1) * (H + 1) ≤ ((S : ℝ) + 1) * (((g : ℝ) + 1) * ((D : ℝ) + 2) * l) :=
              mul_le_mul_of_nonneg_left h_step_2030 hS
          _ = _ := by ring
    _ = (X : ℝ) ^ ((S + 1) * (g + 1) * (D + 2)) := by
        rw [Real.exp_nat_mul, hl, Real.exp_log h_step_24650]

theorem aux_le_lem_1571 (n : ℕ) : 2 * n ≤ 2 ^ n := by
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

theorem aux_eq_lem_12728 (a : ℕ) : 1000 * (a + 1) = aux_sym_4185 a 1 ∧ aux_sym_4185 a 2 = aux_sym_4185 a 1 * aux_sym_4185 a 1 ∧
    aux_sym_4185 a 3 = aux_sym_4185 a 1 * aux_sym_4185 a 2 := by
  refine ⟨by simp [aux_sym_4185], by simp [aux_sym_4185, pow_two], by simp [aux_sym_4185, pow_succ]; ring⟩

theorem aux_le_lem_1844 {k L : ℕ} (h : k ≤ 2 ^ L) : 2 ^ k ≤ size L :=
  Nat.pow_le_pow_right (by norm_num) h

theorem aux_le_lem_1954 {a L X n : ℕ} (hX : 2 ≤ X) (hn : n ≤ a) :
    n * (size (L + aux_sym_4185 a 2 + aux_sym_4185 a 1 + aux_sym_4185 a 1) + 1) ^ n ≤ X ^ size (L + aux_sym_4185 a 2) := by
  obtain ⟨hc1, aux_sym_514, -⟩ := aux_eq_lem_12728 a
  set c1 := aux_sym_4185 a 1
  set c2 := aux_sym_4185 a 2
  set h_step_43083 := L + c2
  set U := 2 ^ (h_step_43083 + c1 + c1) with hU
  have aux_sym_8118 : 2 ≤ U := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ U := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : size (h_step_43083 + c1 + c1) + 1 ≤ 2 ^ (U + 1) := by
    show 2 ^ U + 1 ≤ 2 ^ (U + 1)
    rw [pow_succ]; have h0 := @Nat.one_le_two_pow U; omega
  have h2 : n * (size (h_step_43083 + c1 + c1) + 1) ^ n ≤ 2 ^ n * (2 ^ (U + 1)) ^ n :=
    Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left h1 n)
  have h3 : 2 ^ n * (2 ^ (U + 1)) ^ n = 2 ^ ((U + 2) * n) := by
    rw [← pow_mul, ← pow_add, show n + (U + 1) * n = (U + 2) * n by ring]
  have aux_sym_3777 : U + 2 ≤ 2 ^ (h_step_43083 + c1 + c1 + 1) := by rw [pow_succ]; omega
  have h4 : (U + 2) * n ≤ 2 ^ (h_step_43083 + c1 + c1 + 1 + a) := by
    rw [pow_add]; exact Nat.mul_le_mul aux_sym_3777 (hn.trans Nat.lt_two_pow_self.le)
  have h_step_14704 : h_step_43083 + c1 + c1 + 1 + a ≤ 2 ^ h_step_43083 := by
    have h5 := aux_le_lem_1571 h_step_43083
    have : c1 + c1 + 1 + a ≤ c2 := by rw [aux_sym_514]; nlinarith
    omega
  calc n * (size (h_step_43083 + c1 + c1) + 1) ^ n ≤ 2 ^ ((U + 2) * n) := h2.trans_eq h3
    _ ≤ 2 ^ size h_step_43083 := Nat.pow_le_pow_right (by norm_num)
        (h4.trans (aux_le_lem_1844 h_step_14704))
    _ ≤ X ^ size h_step_43083 := Nat.pow_le_pow_left hX (size h_step_43083)

theorem aux_le_lem_3147 {x k : ℕ} (h : x ≤ 2 ^ k) : x + 1 ≤ 2 ^ (k + 1) := by
  rw [pow_succ]; have := @Nat.one_le_two_pow k; omega

theorem aux_lem_19674 {a L : ℕ} (G : ℕ → ℕ) (h_step_4123 : a ≤ L) (hG : ∀ b, G b ≤ (a + b + 2) ^ (a + 11) ^ (2 * 81)) :
    let D := size (L + aux_sym_4185 a 2 + aux_sym_4185 a 1 + aux_sym_4185 a 1)
    let e := ((D + 1) ^ (a + 1) + 1) * (G D + 1) * (D + 2)
    D ≤ e ∧ e + e * size (L + aux_sym_4185 a 2) ≤ size (L + aux_sym_4185 a 3) := by
  intro D e
  obtain ⟨hc1, aux_sym_514, hc3⟩ := aux_eq_lem_12728 a
  set c1 := aux_sym_4185 a 1
  set c2 := aux_sym_4185 a 2
  set aux_sym_10146 := aux_sym_4185 a 3
  set h_step_43083 := L + c2
  generalize h_step_41183 : (a + 11) ^ (2 * 81) = E at hG
  set U := 2 ^ (h_step_43083 + c1 + c1) with hU
  have h_step_36136 : D = 2 ^ U := rfl
  have h_step_47652 : h_step_43083 + c1 + c1 ≤ U := Nat.lt_two_pow_self.le
  have aux_sym_3777 : 2 ≤ U := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ U := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h_step_53664 : U ≤ D := h_step_36136 ▸ Nat.lt_two_pow_self.le
  have hD1 : D + 2 ≤ 2 ^ (U + 1) := by
    rw [h_step_36136, pow_succ]
    have : 2 ≤ 2 ^ U := h_step_36136 ▸ (aux_sym_3777.trans h_step_53664)
    omega
  have aux_sym_2568 : (D + 1) ^ (a + 1) + 1 ≤ 2 ^ ((U + 1) * (a + 1) + 1) := by
    refine aux_le_lem_3147 ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by omega) _
  have hE : a + D + 2 ≤ 2 ^ (U + 1) := by
    rw [h_step_36136, pow_succ]
    have : a + 2 ≤ 2 ^ U := h_step_36136 ▸ (by omega : a + 2 ≤ D)
    omega
  have aux_sym_4641 : G D + 1 ≤ 2 ^ ((U + 1) * E + 1) := by
    refine aux_le_lem_3147 ((hG D).trans ?_)
    rw [pow_mul]
    exact Nat.pow_le_pow_left hE _
  have hS : 1 + size h_step_43083 ≤ 2 ^ (U + 1) := by
    rw [add_comm]
    refine aux_le_lem_3147 (Nat.pow_le_pow_right (by norm_num) ?_)
    exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hU.ge
  have h_step_41553 : a + E + 5 ≤ 2 ^ (162 * (a + 11) + 1) := by
    have h1 : E ≤ 2 ^ (162 * (a + 11)) := by
      rw [← h_step_41183]
      calc (a + 11) ^ (2 * 81) ≤ (2 ^ (a + 11)) ^ (2 * 81) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
        _ = 2 ^ (162 * (a + 11)) := by rw [← pow_mul, show (a + 11) * (2 * 81) = 162 * (a + 11) by ring]
    clear h_step_41183
    have h2 : a + 5 ≤ 2 ^ (162 * (a + 11)) := by
      refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) (by omega : a + 11 ≤ 162 * (a + 11)))
      exact (by omega : a + 5 ≤ a + 11).trans Nat.lt_two_pow_self.le
    rw [pow_succ]; omega
  have hQ : (U + 1) * (a + E + 5) ≤ 2 ^ (L + aux_sym_10146) := by
    have h1 : U + 1 ≤ 2 ^ (h_step_43083 + c1 + c1 + 1) := aux_le_lem_3147 hU.le
    have h2 : h_step_43083 + c1 + c1 + 1 + (162 * (a + 11) + 1) ≤ L + aux_sym_10146 := by
      have : c2 + c1 + c1 + 1 + (162 * (a + 11) + 1) ≤ aux_sym_10146 := by
        rw [hc3, aux_sym_514]; nlinarith
      simp only [h_step_43083]; linarith
    calc (U + 1) * (a + E + 5) ≤ 2 ^ (h_step_43083 + c1 + c1 + 1) * 2 ^ (162 * (a + 11) + 1) := Nat.mul_le_mul h1 h_step_41553
      _ = 2 ^ (h_step_43083 + c1 + c1 + 1 + (162 * (a + 11) + 1)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (L + aux_sym_10146) := Nat.pow_le_pow_right (by norm_num) h2
  have he : e ≤ 2 ^ ((U + 1) * (a + 1) + 1) * 2 ^ ((U + 1) * E + 1) * 2 ^ (U + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul aux_sym_2568 aux_sym_4641) hD1
  refine ⟨?_, ?_⟩
  · have h1 : 1 ≤ (D + 1) ^ (a + 1) + 1 := by omega
    have h2 : 1 ≤ G D + 1 := by omega
    calc D ≤ 1 * 1 * (D + 2) := by omega
      _ ≤ e := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) le_rfl
  · calc e + e * size h_step_43083 = e * (1 + size h_step_43083) := by ring
      _ ≤ 2 ^ ((U + 1) * (a + 1) + 1) * 2 ^ ((U + 1)          * E + 1) * 2 ^ (U + 1) * 2 ^ (U + 1) :=
          Nat.mul_le_mul he hS
      _ = 2 ^ ((U + 1) * (a + E + 3) + 2) := by
          ring
      _ ≤ 2 ^ (2 ^ (L + aux_sym_10146)) := Nat.pow_le_pow_right     (by norm_num) (by nlinarith)
      _ = size (L + aux_sym_10146) := rfl

end MvpolyExpNs

end aux_sym_5167.V.AuxNs1303
