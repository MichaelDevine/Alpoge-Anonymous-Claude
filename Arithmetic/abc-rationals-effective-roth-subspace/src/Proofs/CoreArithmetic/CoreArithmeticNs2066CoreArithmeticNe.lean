import Proofs.CoreArithmetic.CoreArithmeticNs2066CoreArithmeticNePart2
import Proofs.WittSubspace.CoreArithmeticNs2066LogPrimeSum
import Proofs.CoreArithmetic.CoreArithmeticNs3958CoreArithmeticEqPart2

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs2066

open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 ExplicitBounds.CoreArithmeticNs3958

def IsCoreArithmeticNePred4 : Prop :=
  ∀ {A : MatrixLinearNs110} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → convexMeasureDef_228} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : MatrixLinearNs2816 Z α γ y ρ k N H π') {d : ConvexMeasureNs62 A} {n : ℕ}
        (S : CoreArithmeticNs1672 d n) (b C : ℕ) (J t : ℝ) (a : σ × Fin n → ℝ≥0) (e p m : ℝ) (s : ℤ × ℤ),
    CardStruct30 S b J t → LogStruct44 n b C S.schemesCurvesDef_788 J t → 0 < n → α ≠ γ → (∀ δ, Loc (Z δ))
        → A.ConvexMeasureReductionNs2 y →
        CoreArithmeticNs2784 S Z a y e p m →
    ∑ x, (a x : ℝ) ≤ t ^ 3 → IsConvexMeasureLePred8 (fun j => a (α, j)) (fun j => a (γ, j)) →
    0 < k ∧ (k : ℝ) ≤ t ^ 9 → (H : ℝ) ≤ t ^ 10 → (ρ : ℝ) ≤ t ^ (b + 16) →
    d.D y ≤ J ^ (5 / 4 : ℝ) → F.MatrixLinearNs106 s → ht s ≤ J ^ (3 / 2 : ℝ) →
    F.matrixLinearDef_434 S ≤ J ^ (3 / 2 : ℝ) ∧ d.D (F.IsAbsExistsPred8 s) ≤ J ^ 2 ∧
        ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) ∧
      CoreArithmeticNs2784 S (convexMeasureDef_582 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.IsAbsExistsPred8 s) (e + 1 + S.lam *
          √(n / k))
          (p - π') (m + J ^ 5)

private lemma core_arithmetic_eq_lem_8386 {J : ℝ} (matrix_eq_zero_lem_168 : 0 ≤ J) (j : ℕ) :
    J ^ ((j : ℝ) / 20) = (J ^ (1 / 20 : ℝ)) ^ j := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul matrix_eq_zero_lem_168]
  ring_nf

private lemma witt_subspace_le_lem_1034 {k D c P L u : ℝ} (hu : 20 ≤ u) (core_arithmetic_exists_lem_758 : 0 ≤ k) (hk : k ≤ u)
    (hD : D ≤ u ^ 25) (hc : c ≤ u) (hP0 : 0 ≤ P) (hP : P ≤ u ^ 2) (h_le_hyp_4022 : 0 ≤ L)
    (hL : L ≤ 2 * u * u ^ 2) : k * D + c * P ^ 2 * L ≤ u ^ 30 := by
  have h1 : k * D ≤ u ^ 26 := calc
    k * D ≤ k * u ^ 25 := by gcongr
    _ ≤ u * u ^ 25 := by gcongr
    _ = u ^ 26 := by ring
  have h2 : c * P ^ 2 * L ≤ 2 * u ^ 8 := calc
    c * P ^ 2 * L ≤ u * (u ^ 2) ^ 2 * (2 * u * u ^ 2) := by gcongr
    _ = 2 * u ^ 8 := by ring
  have h3 : 3 * u ^ 29 ≤ u ^ 30 := by rw [pow_succ' u 29]; gcongr; linarith
  have h4 : u ^ 26 ≤ u ^ 29 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h5 : u ^ 8 ≤ u ^ 29 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

private lemma deriv_abs_ne_zero_lem_2 {T P h u : ℝ} (hu : 20 ≤ u) (hT : T ≤ u ^ 30) (hP0 : 0 ≤ P)
    (hP : P ≤ u ^ 2) (hh : h ≤ u ^ 30) : T + P ^ 2 * h ≤ u ^ 40 := by
  have h1 : P ^ 2 * h ≤ u ^ 34 := calc
    P ^ 2 * h ≤ P ^ 2 * u ^ 30 := by gcongr
    _ ≤ (u ^ 2) ^ 2 * u ^ 30 := by gcongr
    _ = u ^ 34 := by ring
  have h2 : 2 * u ^ 39 ≤ u ^ 40 := by rw [pow_succ' u 39]; gcongr; linarith
  have h3 : u ^ 30 ≤ u ^ 39 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h4 : u ^ 34 ≤ u ^ 39 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

private lemma core_arithmetic_le_lem_5932 {k P T η u : ℝ} (hu : 20 ≤ u) (hk : k ≤ u) (hP0 : 0 ≤ P)
    (hP : P ≤ u ^ 2) (hT : T ≤ u ^ 30) (hη : η = (u ^ 40)⁻¹) :
    4 * P * T / η + 2 * (k + 1) * (2 * u ^ 30) ≤ u ^ 100 := by
  have hu0 : 0 ≤ u := by linarith
  have h1 : 4 * P * T / η ≤ 4 * u ^ 72 := by
    rw [hη, div_inv_eq_mul]
    calc 4 * P * T * u ^ 40 ≤ 4 * P * u ^ 30 * u ^ 40 := by gcongr
      _ ≤ 4 * u ^ 2 * u ^ 30 * u ^ 40 := by gcongr
      _ = 4 * u ^ 72 := by ring
  have h2 : 2 * (k + 1) * (2 * u ^ 30) ≤ 8 * u ^ 31 := calc
    2 * (k + 1) * (2 * u ^ 30) ≤ (4 * u) * (2 * u ^ 30) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 8 * u ^ 31 := by ring
  have h3 : 12 * u ^ 99 ≤ u ^ 100 := by rw [pow_succ' u 99]; gcongr; linarith
  have h4 : u ^ 72 ≤ u ^ 99 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h5 : u ^ 31 ≤ u ^ 99 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

private lemma combinatorics_graph_le_lem_848 {k e r μ lam n : ℝ} (hk : 1 ≤ k) (hr : r ≤ 1) (val_fld_4140 : 0 ≤ lam)
    (hμ : 2 * μ ≤ lam ^ 2 * n) : (k * e + √r) / k + √(2 * μ / k) ≤ e + 1 + lam * √(n / k) := by
  have core_arithmetic_exists_lem_758 : 0 < k := by linarith
  have h1 : (k * e + √r) / k ≤ e + 1 := by
    rw [div_le_iff₀ core_arithmetic_exists_lem_758]
    nlinarith [Real.sqrt_le_one.mpr hr]
  have h2 : √(2 * μ / k) ≤ lam * √(n / k) := calc
    √(2 * μ / k) ≤ √(lam ^ 2 * (n / k)) := by rw [← mul_div_assoc]; gcongr
    _ = lam * √(n / k) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq val_fld_4140]
  linarith

theorem core_arithmetic_eq_lem_8016 : IsCoreArithmeticNePred4 := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S b C J t a e p m s hN hB hn hαγ hL hy hR ha hI hk hH hρ
    hD hs primeSpectrumIdealPrimeDef
  obtain ⟨core_arithmetic_exists_lem_758, core_arithmetic_eq_lem_17526⟩ := hk
  have h_lt_hyp_1466 : (0 : ℝ) ≤ J := by linarith [hB.prop_fld_718]
  have h_le_hyp_9176 : (20 : ℝ) ≤ t := by linarith [hB.prop_fld_2310.2.1, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have core_arithmetic_eq_lem_1284 : (1 : ℝ) ≤ t := by linarith
  set u : ℝ := J ^ (1 / 20 : ℝ)
  have hu0 : 0 ≤ u := Real.rpow_nonneg h_lt_hyp_1466 _
  have deriv_coeff_nat_deg_le_lem_6 (j : ℕ) : J ^ ((j : ℝ) / 20) = u ^ j := core_arithmetic_eq_lem_8386 h_lt_hyp_1466 j
  have h_supp_ne_hyp : J = u ^ 20 := by rw [← deriv_coeff_nat_deg_le_lem_6]; norm_num
  have h_eq_hyp_6070 : (t ^ (b + 30)) ^ 10 ≤ (u ^ 2) ^ 10 := by
    rw [← pow_mul, ← pow_mul, mul_comm, ← h_supp_ne_hyp]; exact hB.prop_fld_2026
  have val_prod_le_lem_4 : t ^ (b + 30) ≤ u ^ 2 :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h_eq_hyp_6070
  have htu : t ^ 25 ≤ u := by
    refine (pow_le_pow_iff_left₀ (by positivity) hu0 (by norm_num : (20 : ℕ) ≠ 0)).mp ?_
    calc (t ^ 25) ^ 20 ≤ (t ^ (b + 30)) ^ 10 := by
          rw [← pow_mul, ←
              pow_mul]; exact pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by linarith [hB.prop_fld_910])
      _ ≤ (u ^ 2) ^ 10 := h_eq_hyp_6070
      _ = u ^ 20 := by ring
  have h_ne_hyp_304 (j : ℕ) (hj : j ≤ 25) : t ^ j ≤ u := (pow_le_pow_right₀ core_arithmetic_eq_lem_1284 hj).trans htu
  have h_le_hyp_12772 : (20 : ℝ) ≤ u := by linarith [h_ne_hyp_304 1 le_add_self, pow_one t]
  have matrix_eq_zero_lem_168 : u ≤ J := by rw [h_supp_ne_hyp]; exact le_self_pow₀ (by linarith) (by norm_num)
  have hku : (k : ℝ) ≤ u := core_arithmetic_eq_lem_17526.trans (h_ne_hyp_304 9 (by norm_num))
  have h_le_hyp_12138 : (H : ℝ) ≤ u := hH.trans (h_ne_hyp_304 10 (by norm_num))
  have h_step_hyp_39216 : (k : ℝ) * ρ ≤ u ^ 2 := calc
    (k : ℝ) * ρ ≤ t ^ 9 * t ^ (b + 16) := by gcongr
    _ ≤ t ^ (b + 30) := by rw [← pow_add]; exact pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by omega)
    _ ≤ u ^ 2 := val_prod_le_lem_4
  have h32 : J ^ (3 / 2 : ℝ) = u ^ 30 := by rw [← deriv_coeff_nat_deg_le_lem_6]; norm_num
  have hts' : ht s ≤ u ^ 30 := h32 ▸ primeSpectrumIdealPrimeDef
  have h_le_hyp_7034 : F.matrixLinearDef_434 S ≤ u ^ 30 := by
    refine witt_subspace_le_lem_1034 h_le_hyp_12772 (by positivity) hku ?_ (hN.schemesCurvesDef_788.trans (h_ne_hyp_304 2 (by norm_num)))
      (by positivity) h_step_hyp_39216 (by exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * ρ))) ?_
    · exact hD.trans (by rw [← deriv_coeff_nat_deg_le_lem_6]; norm_num)
    · exact (Real.log_le_self (by positivity)).trans (by gcongr)
  refine ⟨h32 ▸ h_le_hyp_7034, ?_, ?_, ?_⟩
  ·
    rw [show J ^ 2 = u ^ 40 by rw [h_supp_ne_hyp]; ring]
    exact (combinatorics_graph_eq_lem_524 F S s hy hs).2.2.2.trans (deriv_abs_ne_zero_lem_2 h_le_hyp_12772 h_le_hyp_7034 (by positivity) h_step_hyp_39216 hts')
  · rw [show J ^ (1 / 10 : ℝ) = u ^ 2 by rw [← deriv_coeff_nat_deg_le_lem_6]; norm_num]
    exact_mod_cast h_step_hyp_39216
  have h_le_hyp_4142 : u ^ 200 ≤ S.val_fld_3292 :=
      by rw [show u ^ 200 = J ^ 10 by rw [h_supp_ne_hyp]; ring]; exact hN.val_fld_3292
  have h_le_hyp_8682 : 20 * u ≤ u ^ 200 := calc
    20 * u ≤ u * u := by gcongr
    _ = u ^ 2 := (sq u).symm
    _ ≤ u ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hp : 2 * k + 8 ≤ S.val_fld_3292 ∧ 2 * H < S.val_fld_3292 := by
    constructor
    · exact_mod_cast (show ((2 * k + 8 : ℕ) : ℝ) ≤ S.val_fld_3292 by push_cast; linarith)
    · exact_mod_cast (show ((2 * H : ℕ) : ℝ) < S.val_fld_3292 by push_cast; linarith)
  have hT : ht s + Real.log (H + 1) ≤ 2 * u ^ 30 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < H + 1 by positivity)
    have : u ≤ u ^ 30 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hη : S.η = (u ^ 40)⁻¹ := by rw [hN.η, h_supp_ne_hyp, inv_pow, ← pow_mul]
  refine core_arithmetic_eq_lem_7142 S _ _ _ _ _ _ _ _ _
    (core_arithmetic_eq_lem_18128 F S s a e p m _ hn hαγ hL hy hR hI core_arithmetic_exists_lem_758 hp hs hT).1 ?_ le_rfl ?_
  ·
    refine combinatorics_graph_le_lem_848 (Nat.one_le_cast.mpr core_arithmetic_exists_lem_758) ?_ S.lam.coe_nonneg ?_
    · rw [hη, ← div_eq_mul_inv, div_le_one (by positivity)]
      have : 4 * u ^ 2 ≤ u ^ 3 := by rw [pow_succ' u 2]; gcongr; linarith
      have : u ^ 3 ≤ u ^ 40 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    · have hcb := (hN.cardDef_28 k _ (hku.trans matrix_eq_zero_lem_168) (by positivity)
        (ha.trans ((h_ne_hyp_304 3 (by norm_num)).trans matrix_eq_zero_lem_168))).2
      have h_sum_hyp_258 := (sum_le_lem_1404 n S.κ _ _ S.prop_fld_2326 hI).2
      obtain ⟨-, hκκ', -, hκ'⟩ := hN.artinGaloisDef_72
      have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := n.cast_nonneg
      have : (n : ℝ) * (S.lam : ℝ) ^ 2 / (2 * t ^ 2) ≤ n * (S.lam : ℝ) ^ 2 / 800 := by
        gcongr; nlinarith
      have : (n : ℝ) * S.κ ≤ n * (2 / 5 * (S.lam : ℝ) ^ 2) := by gcongr; linarith
      linarith [mul_nonneg core_arithmetic_le_lem_1142 (sq_nonneg (S.lam : ℝ))]
  ·
    rw [show J ^ 5 = u ^ 100 by rw [h_supp_ne_hyp]; ring]
    linarith [core_arithmetic_le_lem_5932 h_le_hyp_12772 hku (by positivity) h_step_hyp_39216 h_le_hyp_7034 hη]

end ExplicitBounds.CoreArithmeticNs2066
