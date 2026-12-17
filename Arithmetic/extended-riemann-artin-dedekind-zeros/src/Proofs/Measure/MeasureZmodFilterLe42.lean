module
public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.ZMod.ZmodExpLogLe
public import Proofs.Measure.MeasureZmodLogLe2
public import Proofs.Topology.FilterDistNnrealEq4
public import Proofs.Measure.MeasureIntegralFilter6
public import Proofs.Topology.ZmodFilterNnrealBijective

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829

theorem zmod_dist_le_lem (hH : expNnrealDef_4) (hR : zmodDistExpDef) : ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503),
    AuxNs1240 c sc g → 2 * (1 - 3 / sc.T) ≤ Real.exp (g.K * g.η) →
    Real.exp (g.K * g.η) ≤ 2 * (1 - 1 / sc.T) →
    ∀ k : ℕ, sc.n ≤ k → sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ (2 : ℝ) ^ k →
      (2 : ℝ) ^ k ≤ Real.exp sc.T →
    ∀ (J : w.AuxNs3805 sc (2 ^ k)
        (aux_sym_9833.Cone.auxDef_5939 sc.n fun μ => ∑ i ∈ Finset.range g.K, (g.aux_sym_2084 i).indicator 1 μ))
      (B : aux_sym_1797 → ZMod (2 ^ k)), AuxNs2909 B →
      dist (aux_decl_921 (fun o => ((B o).val : ZMod (2 ^ sc.n)))
          (J.Y B ⊞₂ (sc.T ^ 2).toNNReal • aux_sym_9505 w.A.toAuxStruct53 fun o => (B o).val / 2 ^ sc.n))
        (aux_sym_9505 w.A.toAuxStruct53 fun o => ((B o).val : ZMod (2 ^ sc.n))) ^ 2 ≤ C * sc.n / sc.T := by
  obtain ⟨cF, hF⟩ := aux_sym_9833.aux_sym_84 hH hR
  refine ⟨400, max cF 6, ?_⟩
  intro w sc g h_step_4520 h3 h1 k hk aux_sym_8976 aux_sym_10764 J B hB
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_11987 : AuxNs1240 6 sc g := AuxNs1240.mono (le_max_right _ _) h_step_4520
  have h_step_51864 : AuxNs1240 cF sc g := AuxNs1240.mono (le_max_left _ _) h_step_4520
  have he0 : 0 < sc.e := sc.aux_sym_1729
  have h_step_24773 : sc.e ≤ (sc.T ^ 6)⁻¹ := h_step_11987.1.1
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.aux_sym_1418
  set W := w.A.toAuxStruct53 with hW
  let q₀ : Nat.Primes := ⟨2, Nat.prime_two⟩
  have h_step_53852 : ((q₀ : ℕ) : ℝ) = 2 := by show ((2 : ℕ) : ℝ) = 2; norm_num
  have h_step_55759 : sc.T ^ 6 ≤ g.β := h_step_11987.2.2.2.1
  have h_step_45884 : 1 ≤ g.β * sc.T := by
    have h_step_48525 : (1 : ℝ) ≤ sc.T ^ 6 := one_le_pow₀ (by linarith)
    nlinarith
  have h_step_33655 : 0 ≤ sc.Y := by linarith [sc.aux_le_lem_6323]
  have h_step_51751 : sc.Y ^ sc.n * (g.β * sc.T) ^ (cF * (sc.n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k := by
    rw [h_step_53852]
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_45884
      (Nat.mul_le_mul_right _ (le_max_left _ _))) (pow_nonneg h_step_33655 _)) aux_sym_8976
  have h_step_30031 := MeasureIntegralNs7.aux_eq_lem_2175 g sc.n
  have key : ∀ (a : ℕ → ℝ → ℝ≥0), a = ((MeasureIntegralNs7.auxDef_4661 g sc.n).trunc (MeasureIntegralNs7.auxDef_4661 g sc.n).n).aux_sym_3831 →
      ∀ J' : w.AuxNs3805 sc ((q₀ : ℕ) ^ k) a,
        aux_sym_6129 (J'.Y B) (aux_sym_9505 W fun o => (B o).val / (q₀ : ℕ) ^ sc.n) ≤ 1 / sc.T := by
    intro a ha J'
    subst ha
    exact hF w sc g h_step_51864 q₀ (by rw [h_step_53852]; linarith) g.K (MeasureIntegralNs7.auxDef_4661 g sc.n)
      (MeasureIntegralNs7.aux_le_lem_231 g sc.n) (by rw [h_step_53852]; exact h1) k sc.n (MeasureIntegralNs7.aux_le_lem_231 g sc.n) hk
      h_step_51751 (by rw [h_step_53852]; exact aux_sym_10764) J' B hB
  have h_step_19489 : aux_sym_6129 (J.Y B) (aux_sym_9505 W fun o => (B o).val / 2 ^ sc.n) ≤ 1 / sc.T :=
    key (MeasureIntegralNs7.nnrealFinsetIndicatorDef_7 g sc.n) h_step_30031.symm J
  have hu := ZmodFilterNs2.aux_lem_9246 hk hB
  have h_step_55255 := ZmodFilterNs2.of_zmod_lem_167 W hk B
  have hF0 := aux_sym_9833.zmod_lem_139 W hk B
  have hρ : 0 < (sc.T ^ 2).toNNReal := Real.toNNReal_pos.2 (by positivity)
  have h_step_39632 := FilterDistNs.dist_le_of_nnreal_lem_81 (W := W) hu (J.Y B) hρ
  rw [h_step_55255, Real.coe_toNNReal _ (by positivity)] at h_step_39632
  rw [hF0]
  refine h_step_39632.trans ?_
  rw [← hF0]
  have hA := (aux_sym_3104.1 hu).1
  have h_step_15694 : aux_sym_2804 (aux_sym_9505 W fun o => ((B o).val : ZMod (2 ^ sc.n))) ^ 2 = sc.n * Real.log 2 := by
    rw [aux_eq_lem_12804 hA.1, hA.H, ZMod.card, Nat.cast_pow, Real.log_pow]
    push_cast; ring
  have hg2 := AuxNs1686.AuxNs3805.le_of_nnreal_lem_24 w J hB
  have hip := AuxNs1686.AuxNs3805.le_of_nnreal_lem_101 w J hB
  have e1 := MeasureIntegralNs7.aux_eq_lem_5903 g sc.n
  have e2 := MeasureIntegralNs7.aux_eq_lem_10914 g sc.n
  erw [e1] at hg2
  erw [e2] at hip
  set M := (g.K : ℝ) * g.η with hM
  have aux_sym_7333 : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) g.fld_2681.le
  have h_step_29218 : M ≤ Real.log 2 := by
    have h2 : Real.exp M ≤ 2 := le_trans h1 (by
      have : 0 ≤ 1 / sc.T := by positivity
      linarith)
    rw [← Real.log_exp M]
    exact Real.log_le_log (Real.exp_pos _) h2
  have h_step_6444 : Real.log 2 - 6 / sc.T ≤ M := by
    have hx0 : 0 < 1 - 3 / sc.T := by
      have : 3 / sc.T ≤ 3 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_step_49552
      linarith
    have hl := Real.log_le_log (by positivity) h3
    rw [Real.log_exp, Real.log_mul (by norm_num) hx0.ne'] at hl
    have hb := Real.one_sub_inv_le_log_of_pos hx0
    have hinv : (1 - 3 / sc.T)⁻¹ = sc.T / (sc.T - 3) := by
      field_simp
    have hq : sc.T / (sc.T - 3) - 1 ≤ 6 / sc.T := by
      rw [div_sub_one (by linarith), div_le_div_iff₀ (by linarith) aux_sym_4786]
      nlinarith
    rw [hinv] at hb
    linarith
  have h_step_11388 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  set u := 1 / sc.T with hu'
  have hu0 : 0 ≤ u := by positivity
  have hE : sc.e * sc.T ≤ u := by
    have aux_sym_2979 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ (by linarith)
    have aux_sym_10106 : sc.e * sc.T ^ 6 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h_step_24773 (by positivity : (0 : ℝ) ≤ sc.T ^ 6)
      rwa [inv_mul_cancel₀ (by positivity)] at this
    rw [hu', le_div_iff₀ aux_sym_4786]
    nlinarith
  have h_step_13830 : u ≤ sc.n * u := le_mul_of_one_le_left hu0 hn1
  have aux_sym_6640 : (sc.n : ℝ) * (Real.log 2 - M) ≤ sc.n * (6 * u) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h_step_22523 : 6 / sc.T = 6 * u := by rw [hu']; ring
    linarith [h_step_6444, h_step_22523]
  set g2 := aux_sym_2804 (J.Y B) ^ 2 with h_step_46209
  have h_step_5472 : g2 ≤ sc.n * M + 100 * (sc.e * sc.T) := by linarith [(abs_le.1 hg2).2]
  have h_step_26879 : sc.n * M - 100 * (sc.e * sc.T) ≤ aux_sym_6129 (J.Y B) (aux_sym_9505 W B) := by linarith [(abs_le.1 hip).1]
  have h_step_21265 : 0 ≤ g2 := by positivity
  have h_step_10878 : g2 ≤ sc.n + 1 := by
    have : (sc.n : ℝ) * M ≤ sc.n := mul_le_of_le_one_right (by positivity) (h_step_29218.trans h_step_11388)
    have : 100 * (sc.e * sc.T) ≤ 1 := by
      have : u ≤ 1 / 100 := by rw [hu']; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_step_49552
      linarith
    linarith
  have aux_sym_2075 : g2 / sc.T ^ 2 ≤ sc.n * u + u := by
    rw [show (sc.n : ℝ) * u + u = (sc.n + 1) / sc.T by rw [hu']; ring, div_le_div_iff₀ (by positivity) aux_sym_4786]
    have h_step_23329 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
    calc g2 * sc.T ≤ (sc.n + 1) * sc.T := mul_le_mul_of_nonneg_right h_step_10878 aux_sym_4786.le
      _ ≤ (sc.n + 1) * sc.T ^ 2 := mul_le_mul_of_nonneg_left h_step_23329 (by positivity)
  rw [h_step_15694]
  have hgoal : ((400 : ℕ) : ℝ) * sc.n / sc.T = 400 * (sc.n * u) := by rw [hu']; push_cast; ring
  rw [hgoal]
  linarith [h_step_19489, aux_sym_2075, h_step_5472, h_step_26879, aux_sym_6640, hE, h_step_13830]

end aux_sym_10207.Filter
