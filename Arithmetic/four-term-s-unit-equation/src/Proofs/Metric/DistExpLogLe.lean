import Proofs.General.LogNnrealCardDefs
import Proofs.General.CardLe6

open scoped NNReal
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs124

theorem dist_nnreal_le_lem_20 {A : aux_sym_279} (q : Nat.Primes) (m : ℕ) (x y : A.M.F) :
    dist ((A.pl q).aux_sym_344 ((m : ℝ≥0) • x)) ((A.pl q).aux_sym_344 ((m : ℝ≥0) • y)) ≤ m * dist x y := by
  refine ((A.pl q).dist_nnreal_eq_zero_lem _ _).1.trans ?_
  rw [aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (aux_sym_6440.dist_le_lem_184 (A.pl q).aux_sym_1852 x y) (Nat.cast_nonneg m)

theorem dist_nnreal_eq_lem_5 {A : aux_sym_279} {k : ℕ} (hk : k ≠ 0) (x z : A.M.F) :
    dist x ((k : ℝ≥0)⁻¹ • z) = (k : ℝ)⁻¹ * dist ((k : ℝ≥0) • x) z := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  conv_lhs => rw [← one_smul ℝ≥0 x, ← inv_mul_cancel₀ hk', mul_smul]
  rw [aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_inv, NNReal.coe_natCast]

theorem dist_nnreal_le_lem_15 {A : aux_sym_279} {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 1 ≤ e) {x z : A.M.F}
    (h : dist ((k : ℝ≥0) • x) z ≤ k * e + k * (2 * e) + 1) : dist x ((k : ℝ≥0)⁻¹ • z) ≤ 4 * e := by
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [dist_nnreal_eq_lem_5 (by omega) x z, inv_mul_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul aux_sym_6640 he zero_le_one (by linarith : (0 : ℝ) ≤ k)]

theorem aux_lem_9498 : auxDef_12264 := by
  intro aux_sym_8572 aux_sym_9045 aux_sym_7849 aux_sym_4745 A d n K hK σ _ _ Z z α γ a y hc
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h_step_3230, aux_sym_1163⟩ := aux_sym_8572.var
  have hN := hK.num
  obtain ⟨h, h_step_26370, h_step_49001⟩ := hK.step Z z α γ a y hc
  obtain ⟨B, hB, h_step_49001⟩ := h_step_49001
  refine ⟨B, hB, fun q hqW h_step_40234 m aux_sym_3898 aux_sym_5952 => ?_⟩
  have aux_sym_5024 := h_step_49001 q hqW h_step_40234 m
  have hq : (1 : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt
  have h_step_28394 : (((q : ℕ) ^ m : ℕ) : ℝ) = Real.exp (m * Real.log (q : ℕ)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith), Nat.cast_pow]
  set u : ℕ := (q : ℕ) ^ m with hu
  have h_step_41736 : 2 * |((u : ℤ) : ℝ)| * Real.exp (z γ - z α) ≤ K.π / (K.Q : ℝ) ^ 20 := by
    have h1 : |((u : ℤ) : ℝ)| * Real.exp (z γ - z α) ≤ Real.exp (-K.aux_sym_10236) := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), h_step_28394, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-K.aux_sym_10236) ≤ K.π / (K.Q : ℝ) ^ 60 := by
      rw [le_div_iff₀ (hN.aux_lt_lem_883 60), mul_comm]
      exact hN.aux_sym_10912.2.1
    have h3 := hN.aux_le_lem_17 hN.aux_sym_10912.1.le (show 20 < 60 by norm_num)
    have h4 : 0 ≤ K.π / (K.Q : ℝ) ^ 60 := div_nonneg hN.aux_sym_10912.1.le (hN.aux_lt_lem_883 60).le
    rw [mul_assoc]
    linarith
  have h_step_36678 := hc.aux_sym_662
  have h_step_15399 := h_step_3230 Z z 0 h_step_36678 α γ hc.ne (u : ℤ)
  obtain ⟨g, hg⟩ := aux_sym_1163 Z (aux_sym_6009 Z α γ 1 (u : ℤ)) z 0 _ h_step_36678 h_step_15399
  have aux_sym_5603 : aux_sym_10349 (auxDef_1178 g Z) (aux_sym_6009 Z α γ 1 (u : ℤ)) (K.π / (K.Q : ℝ) ^ 20) := by
    unfold aux_sym_10349 at hg ⊢
    linarith
  have hπ : K.π / (K.Q : ℝ) ^ 20 ≤ K.π := div_le_self hN.aux_sym_10912.1.le (hN.aux_le_lem_73 20)
  have h_step_17971 : aux_sym_10349 (auxDef_1178 g Z) (aux_sym_6009 Z α γ 1 (u : ℤ)) K.π := by
    unfold aux_sym_10349 at aux_sym_5603 ⊢
    linarith
  have happ : aux_sym_387 (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ)) Z = aux_sym_6009 Z α γ 1 (u : ℤ) := by
    funext β ω
    by_cases hβ : β = α
    · subst hβ
      simp [aux_sym_387, aux_sym_6009, hu]
    · simp [aux_sym_387, aux_sym_6009, hβ]
  refine ⟨g, happ ▸ aux_sym_5603, ?_⟩
  have aux_sym_6640 : 1 ≤ K.k := le_trans (by norm_num) hN.nodes.1
  have he1 : 1 ≤ K.aux_sym_5656 60 := hN.aux_le_lem_8983 le_rfl
  have hL := aux_sym_9045 K hN σ
  have aux_sym_10797 := aux_sym_7849 K hN Z (aux_sym_6009 Z α γ 1 (u : ℤ)) z g h_step_36678 hc.aux_sym_7269 hc.card
  have hcc : 1 + 2 ≤ K.Q ^ 59 := le_trans (by norm_num) (hN.fld_374.trans (Nat.le_self_pow (by norm_num) _))
  have hy : K.aux_sym_8586 Z ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * K.aux_sym_5656 60) 100 1 :=
    hL.aux_sym_5339 Z a y (K.aux_sym_5656 60) 100 hc.aux_sym_5339 hc.aux_sym_5381
  have h_step_25113 : aux_sym_6009 Z α γ 1 ((0 : ℕ) : ℤ) = Z := by
    funext β ω
    by_cases hβ : β = α
    · subst hβ
      simp [aux_sym_6009]
    · simp [aux_sym_6009, hβ]
  have h0 : K.aux_sym_8586 Z ((K.k : ℝ≥0) • a) (h 0) (K.k * (2 * K.aux_sym_5656 60)) 98 2 := by
    have := h_step_26370 0 (by simpa using (Real.exp_pos K.J).le)
    rwa [h_step_25113] at this
  have d0 := aux_sym_4745 K hN Z _ _ _ _ _ _ 100 98 1 2 aux_sym_10797.2.1 hy h0 (by norm_num) (by norm_num) hcc
  have aux_sym_2105 : dist y ((K.k : ℝ≥0)⁻¹ • h 0) ≤ 4 * K.aux_sym_5656 60 := by
    refine dist_nnreal_le_lem_15 aux_sym_6640 he1 ?_
    have := d0.1
    rw [d0.2.2.2.2, sub_zero] at this
    exact (le_abs_self _).trans this
  have hu_le : (u : ℝ) ≤ Real.exp K.J := by
    rw [h_step_28394]
    exact Real.exp_le_exp.2 aux_sym_5952
  have hU := h_step_26370 u hu_le
  have hgy : K.aux_sym_8586 (aux_sym_6009 Z α γ 1 (u : ℤ)) ((K.k : ℝ≥0) • a) (g • ((K.k : ℝ≥0) • y)) (K.k * K.aux_sym_5656 60) 99 1 :=
    hL.off _ _ _ _ _ _ _ h_step_17971 (hL.mv Z _ _ _ _ _ g h_step_36678.1 hy)
  have d1 := aux_sym_4745 K hN (aux_sym_6009 Z α γ 1 (u : ℤ)) _ _ _ _ _ _ 99 98 1 2 (aux_sym_10797.2.2 h_step_17971) hgy hU
    (by norm_num) (by norm_num) hcc
  have hcomm : g • ((K.k : ℝ≥0) • y) = (K.k : ℝ≥0) • (g • y) := A.eq_of_nnreal_lem_290 g _ y
  have A1 : dist (g • y) ((K.k : ℝ≥0)⁻¹ • h u) ≤ 4 * K.aux_sym_5656 60 := by
    refine dist_nnreal_le_lem_15 aux_sym_6640 he1 ?_
    have := d1.1
    rw [d1.2.2.2.2, sub_zero, hcomm] at this
    exact (le_abs_self _).trans this
  have h_step_13830 : g • (A.pl q).aux_sym_344 ((m : ℝ≥0) • y) = (A.pl q).aux_sym_344 ((m : ℝ≥0) • (g • y)) := by
    rw [← (A.aux_eq_lem_8588 q g ((m : ℝ≥0) • y) 0 ((A.pl q).aux_sym_344 0)).1]
    exact congrArg _ (A.eq_of_nnreal_lem_290 g _ y)
  have e1 := (dist_nnreal_le_lem_20 q m (g • y) ((K.k : ℝ≥0)⁻¹ • h u)).trans
    (mul_le_mul_of_nonneg_left A1 (Nat.cast_nonneg m))
  have aux_sym_7858 := (dist_nnreal_le_lem_20 q m y ((K.k : ℝ≥0)⁻¹ • h 0)).trans
    (mul_le_mul_of_nonneg_left aux_sym_2105 (Nat.cast_nonneg m))
  rw [dist_comm] at aux_sym_7858 aux_sym_5024
  have h_step_34948 := mul_le_mul_of_nonneg_left (hN.aux_le_lem_760 (show 59 < 60 by norm_num)) (Nat.cast_nonneg (α := ℝ) m)
  have h_step_2717 : 0 ≤ (m : ℝ) * K.aux_sym_5656 60 := mul_nonneg (Nat.cast_nonneg m) (hN.aux_lt_lem_457 60).le
  rw [h_step_13830]
  calc _ ≤ _ := dist_triangle4 _ ((A.pl q).aux_sym_344 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h u))
        ((A.pl q).aux_sym_344 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h 0)) _
    _ ≤ m * (4 * K.aux_sym_5656 60) + m * K.aux_sym_5656 60 + m * (4 * K.aux_sym_5656 60) := add_le_add (add_le_add e1 aux_sym_5024) aux_sym_7858
    _ ≤ m * K.aux_sym_5656 59 := by linarith

end aux_sym_5167.E.AuxStruct286
