module
public import Proofs.Measure.MeasurableMeasureGalois14
public import Proofs.Measure.MeasurableMeasureGalois19
public import Proofs.Measure.MeasureGaloisNumberField320
public import Proofs.Measure.MeasureGaloisNumberField310
public import Proofs.Measure.MeasureGaloisNumberField307
public import Proofs.Measure.MeasureIntegralGaloisLe7
public import Proofs.Measure.MeasureIntegralGaloisLe6
public import Proofs.Galois.GaloisNumberFieldFinrankLt3
public import Proofs.Measure.MeasureIntegralPrimeLe5
public import Proofs.Finset.ExpLogFinsetLe27
public import Proofs.Measure.MeasureExpLog23
public import Proofs.Measure.MeasureExpLogLe24
public import Proofs.ZMod.ZmodNnreal15

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem aux_lem_3915 (hL : expLogDef_3 L) (hP : logDef_142 L) (hR : logSqrtDef_2 L) : measurableExpLogDef L := by
  obtain ⟨h_step_53486, h_step_18673, h_step_13420⟩ := aux_sym_9833.Field.AuxNs305.exp_log_le_lem_41 L hP
  obtain ⟨h_step_4722, h_step_24110, h_step_55255⟩ := aux_sym_9833.Field.AuxNs305.card_le_lem_381 L hL hP hR
  have hκ : 10 ≤ max h_step_53486 h_step_4722 := le_trans h_step_18673 (le_max_left _ _)
  obtain ⟨c, c', hc, h_step_4520⟩ := exp_log_le_lem_35 (max h_step_53486 h_step_4722) hκ
  have h_step_30515 : 0 < (c' + 1) * max h_step_53486 h_step_4722 := Nat.mul_pos (Nat.succ_pos _) (by omega)
  have h_step_42225 : c' ≤ (c' + 1) * max h_step_53486 h_step_4722 :=
    le_trans (by omega : c' ≤ (c' + 1) * 1) (Nat.mul_le_mul_left _ (by omega))
  refine ⟨c, (c' + 1) * max h_step_53486 h_step_4722, by omega, ?_⟩
  intro w m ℓ sc sc₁ g Lp aux_sym_7610 hℓ hn hn₁ hω₁ hT₁ he₁ hτ₁ hG₁ h_step_1110 h_step_1081 h_step_54713 h_step_30198 h_step_42609 h_step_8188 h_step_20545 h_step_1867 hη
    vr j₀ wd M a h_step_714 htop hT
  obtain ⟨h_step_15731, -, h_step_1787, -⟩ := h_step_30198
  have h_step_16467 : 1 ≤ m := le_trans h_step_30515 aux_sym_7610
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast h_step_16467
  have aux_sym_2239 : (m : ℝ) ^ c' ≤ (m : ℝ) ^ ((c' + 1) * max h_step_53486 h_step_4722) := pow_le_pow_right₀ hm1 h_step_42225
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have h_step_5876 : AuxNs1240 c' sc g := AuxNs1240.mono h_step_42225 h_step_15731
  have h_step_10953 : (1 : ℝ) ≤ g.β := (one_le_pow₀ aux_sym_9572).trans h_step_5876.2.2.2.1
  have h_step_17974 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have hmono : ∀ y x : ℝ, 0 ≤ x → y * (g.β * sc.T) ^ ((c' + 1) * max h_step_53486 h_step_4722) ≤ x →
      y * (g.β * sc.T) ^ c' ≤ x := by
    intro y x hx hyx
    rcases le_or_gt y 0 with hy | hy
    · nlinarith [pow_nonneg (le_trans zero_le_one h_step_17974) c']
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_17974 h_step_42225) hy.le).trans hyx
  have h_step_49739 : c' ≤ m := h_step_42225.trans aux_sym_7610
  have aux_sym_600 : g.η ≤ ((m : ℝ) ^ c')⁻¹ := hη.trans (inv_anti₀ (by positivity) aux_sym_2239)
  have h_step_40306 : (m : ℝ) ^ c' ≤ vr := aux_sym_2239.trans h_step_714
  have hT' : (m : ℝ) ^ c' ≤ sc.T := aux_sym_2239.trans hT
  obtain ⟨h, k, S, G, aux_sym_8794, aux_sym_6639, hτ, he, h_step_34337, h_step_9639⟩ :=
    h_step_4520 m ℓ sc g Lp h_step_49739 hℓ hn h_step_54713 h_step_5876 h_step_8188 h_step_20545 h_step_1867 aux_sym_600 h_step_40306 htop hT'
  change AuxNs2226 (max h_step_53486 h_step_4722) sc.ω g Lp m h k ⌊sc.lo⌋₊ ℓ S G wd at aux_sym_8794
  have hS1 : (1 : ℝ) ≤ S := aux_sym_8794.aux_le_lem_4637
  have hSK : S ^ max h_step_53486 h_step_4722 ≤ sc.T ^ ((c' + 1) * max h_step_53486 h_step_4722) := by
    calc S ^ max h_step_53486 h_step_4722 ≤ (S ^ 3) ^ max h_step_53486 h_step_4722 :=
          pow_le_pow_left₀ (by linarith) (le_self_pow₀ hS1 (by norm_num)) _
      _ ≤ ((m : ℝ) ^ c') ^ max h_step_53486 h_step_4722 := pow_le_pow_left₀ (by positivity) aux_sym_6639 _
      _ = (m : ℝ) ^ (c' * max h_step_53486 h_step_4722) := by rw [← pow_mul]
      _ ≤ (m : ℝ) ^ ((c' + 1) * max h_step_53486 h_step_4722) := pow_le_pow_right₀ hm1 (Nat.mul_le_mul_right _ (by omega))
      _ ≤ sc.T := hT
      _ ≤ sc.T ^ ((c' + 1) * max h_step_53486 h_step_4722) := le_self_pow₀ aux_sym_9572 h_step_30515.ne'
  have h_step_18540 : w.AuxNs6346 (max h_step_53486 h_step_4722) sc.ω g Lp m h k ⌊sc.lo⌋₊ ℓ S G wd :=
    ⟨aux_sym_8794, AuxNs1686.AuxNs1736.mono w (inv_anti₀ (pow_pos (by linarith) _) hSK) h_step_1787, h_step_42609⟩
  have aux_sym_5778 := h_step_18540.mono h_step_18673 (le_max_left _ _)
  have h_step_53544 := h_step_18540.mono h_step_24110 (le_max_right _ _)
  have hlo : sc.lo = (⌊sc.lo⌋₊ : ℝ) := h_step_5876.2.2.2.2.2.2.1
  have h_step_16517 : sc.Y ≤ 4 * (⌊sc.lo⌋₊ : ℝ) := h_step_54713.trans_eq (congrArg (fun t => 4 * t) hlo)
  have h_step_46769 := aux_sym_8794.aux_le_lem_10584
  have aux_sym_3668 : 2 ≤ m := by
    have : (2 : ℝ) ≤ m := le_trans (by norm_num) h_step_46769
    exact_mod_cast this
  have h_step_40688 := aux_sym_8794.aux_lt_lem_1167
  have h_step_8699 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) h_step_46769
  have h_step_39571 : 0 < (m : ℝ) ^ 2 * wd := by positivity
  have h_step_52482 : 0 < (m : ℝ) * wd := by positivity
  have hj := AuxNs2226.aux_lt_lem_311 g Lp
  have h_step_12966 := aux_sym_8794.fld_1188
  have aux_sym_514 : 2 ≤ c := by omega
  have h_step_37757 : AuxNs1583 (1 / 20) (auxDef_2269 (200 * ℓ) (1 / 20)) :=
    aux_lem_4548 (by norm_num) (by norm_num) (by linarith)
  have hK : 2 * ((m : ℝ) ^ 2 * wd) ≤ g.β * Real.exp (g.K * g.η) := by
    have := aux_sym_8794.top_le; linarith
  obtain ⟨iA, aux_sym_6470, hE⟩ := of_exp_lem_2 (A := 2 ^ h) (m := m) (j₀ := g.auxDef_4211 Lp)
    (M := (m : ℝ) * wd) (a := (m : ℝ) ^ 2 * wd) h_step_37757 g Nat.one_le_two_pow aux_sym_3668 hj aux_sym_8794.aux_le_lem_7770
    aux_sym_8794.aux_le_lem_1110 aux_sym_8794.aux_le_lem_1928 hK aux_sym_8794.fld_1681
  have h_step_10826 : integralExpFinsetDef g Lp m h ℓ wd iA aux_sym_6470 := hE
  have h_step_13802 := aux_sym_8794.exp_lem_27 h_step_10826.1
  set A := 2 ^ h with h_step_53407
  set rr : ℕ → ℝ := fun α => g.β * Real.exp (aux_sym_6470 α * g.η) / ((m : ℝ) ^ 2 * wd) with h_step_12771
  simp only [M, a]
  have h_step_37854 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hpc : (200 : ℝ) ≤ ℓ ^ c := le_trans h_step_12966 (le_self_pow₀ (by linarith) (by omega))
  have hsr : ∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1 = ∑ α : Fin A, (A : ℝ) * rr α :=
    (sum_eq_lem_256 (fun p => rr p.1)).trans (by simp)
  have hcard : ((A * A : ℕ) : ℝ) = ∑ _α : Fin A, (A : ℝ) := by simp
  refine ⟨A * A, fun x => rr (finProdFinEquiv.symm x).1, fun x => (auxDef_5223 h_step_13802 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt), fun x => iA (finProdFinEquiv.symm x).1, fun x => aux_sym_6470 (finProdFinEquiv.symm x).1,
    fun x => auxDef_2757 m A wd (rr (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2, auxDef_385 m,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h_step_53407]; positivity
  · exact aux_sym_8794.aux_le_lem_5845.trans (aux_sym_6639.trans aux_sym_2239)
  · have hk := (log_le_lem_844 h_step_13802).1
    have aux_sym_5417 := aux_sym_8794.log_le_lem_339 aux_sym_514
    have hlm : 0 < Real.log m := Real.log_pos (by linarith)
    calc (m : ℝ) / ℓ ^ c ≤ m / (2000 * Real.log m) :=
          div_le_div_of_nonneg_left h_step_8699.le (by positivity) aux_sym_5417
      _ ≤ auxDef_385 m := hk
  · exact (log_le_lem_844 h_step_13802).2
  · intro x
    obtain ⟨hr1, aux_sym_4352⟩ := h_step_13802.aux_sym_1025 _ (finProdFinEquiv.symm x).1.isLt
    refine ⟨by linarith, aux_sym_4352, ?_, h_step_13802.tiles _ (finProdFinEquiv.symm x).1.isLt⟩
    rw [aux_eq_lem_11667 h_step_13802 (finProdFinEquiv.symm x).1.isLt]
    exact aux_le_lem_749 h_step_13802 _ (finProdFinEquiv.symm x).2.isLt
  · intro x
    exact h_step_13802.top_eq _ (finProdFinEquiv.symm x).1.isLt
  · intro x i h1 h2
    exact aux_eq_lem_7114 h_step_13802 (finProdFinEquiv.symm x).1.isLt _ h1 h2
  · intro x i hi
    beta_reduce at hi
    obtain ⟨h1, h2, -⟩ := h_step_13802.tiles _ (finProdFinEquiv.symm x).1.isLt
    show aux_sym_7386 g Lp m A k wd (rr (finProdFinEquiv.symm x).1) (aux_sym_6470 (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2 i = 0
    unfold aux_sym_7386
    rw [if_neg (by omega), if_neg (by omega)]
  · intro x
    obtain ⟨-, -, h1, h2, -, -⟩ := h_step_10826.1 _ (finProdFinEquiv.symm x).1.isLt
    have hee := exp_le_lem_250 g
    have h_step_5857 : (30 : ℝ) ≤ c := by exact_mod_cast (by omega : 30 ≤ c)
    constructor
    · rw [div_le_iff₀ (by linarith)]
      have h3 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ c)
      have h4 := mul_le_mul_of_nonneg_left h_step_5857 h_step_52482.le
      linarith
    · have h3 := mul_le_mul_of_nonneg_left hee (by linarith : (0 : ℝ) ≤ 1.3 * ((m : ℝ) * wd))
      have h4 := mul_le_mul_of_nonneg_right h_step_5857 h_step_52482.le
      linarith
  · intro x
    exact measurable_lem_157 h_step_13802 _ _
  · intro x μ hμ
    have hμ' : g.auxDef_4211 Lp ≤ μ := hμ
    obtain ⟨h1, h2⟩ := aux_le_lem_5204 h_step_13802 (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt hμ'
    refine ⟨h1, h2.trans (min_le_min le_rfl ?_)⟩
    have hμp : 0 < μ := lt_of_lt_of_le hj hμ'
    have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (by omega : 1 ≤ c)
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left h_step_52482.le hc1) hμp.le
  · intro x μ μ' hμ hμμ'
    exact aux_le_lem_9923 h_step_13802 (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt hμ hμμ'
  · intro x μ μ' hμ hμμ'
    exact aux_le_lem_5941 h_step_13802 (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt hμ hμμ'
  · intro x μ hμ hμ'
    exact aux_le_lem_3188 h_step_13802 (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt hμ hμ'
  · intro μ hμ
    have hμ' : 2 * g.auxDef_4211 Lp ≤ μ := hμ
    constructor
    · have key : ∀ α : Fin A, (A : ℝ) * rr α * auxDef_385 m * auxDef_2503 (μ / wd) - 200 * A ≤
          ∑ a : Fin A, rr α * auxDef_2757 m A wd (rr α) a (rr α * μ) := by
        intro α
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun a => auxDef_2757 m A wd (rr α) a (rr α * μ))]
        have h1 := finset_sum_le_lem_98 h_step_13802 α.isLt hμ'
        obtain ⟨hr1, aux_sym_4352⟩ := h_step_13802.aux_sym_1025 _ α.isLt
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ rr α)
        have h3 := mul_le_mul_of_nonneg_right aux_sym_4352 (by linarith : (0 : ℝ) ≤ 100 * A)
        linarith only [h2, h3]
      have e1 : (∑ α : Fin A, (A : ℝ) * rr α) * auxDef_385 m * auxDef_2503 (μ / wd) =
          ∑ α : Fin A, (A : ℝ) * rr α * auxDef_385 m * auxDef_2503 (μ / wd) := by
        rw [Finset.sum_mul, Finset.sum_mul]
      have e2 : (∑ _α : Fin A, (A : ℝ)) * ℓ ^ c = ∑ _α : Fin A, (A : ℝ) * ℓ ^ c := Finset.sum_mul _ _ _
      calc (∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1) * auxDef_385 m * auxDef_2503 (μ / wd) - ((A * A : ℕ) : ℝ) * ℓ ^ c
          ≤ ∑ α : Fin A, ((A : ℝ) * rr α * auxDef_385 m * auxDef_2503 (μ / wd) - 200 * A) := by
            rw [hsr, hcard, e1, e2, Finset.sum_sub_distrib]
            exact sub_le_sub le_rfl (Finset.sum_le_sum fun α _ => by linarith only [mul_le_mul_of_nonneg_left hpc h_step_37854])
        _ ≤ ∑ α : Fin A, ∑ a : Fin A, rr α * auxDef_2757 m A wd (rr α) a (rr α * μ) :=
            Finset.sum_le_sum fun α _ => key α
        _ = ∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1 * auxDef_2757 m A wd (rr (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2 (rr (finProdFinEquiv.symm x).1 * μ) :=
            (sum_eq_lem_256 (fun p => rr p.1 * auxDef_2757 m A wd (rr p.1) p.2 (rr p.1 * μ))).symm
    · have key : ∀ α : Fin A, ∑ a : Fin A, rr α * (auxDef_5223 h_step_13802 α a α.isLt).finsetIndicatorSumDef (rr α * μ) ≤
          (A : ℝ) * rr α * auxDef_385 m * auxDef_2503 (μ / wd) + 200 * A := by
        intro α
        rw [← Finset.mul_sum,
          Fin.sum_univ_eq_sum_range (fun a => (auxDef_5223 h_step_13802 α a α.isLt).finsetIndicatorSumDef (rr α * μ))]
        have h1 := finset_sum_le_lem_37 h_step_13802 α.isLt hμ'
        obtain ⟨hr1, aux_sym_4352⟩ := h_step_13802.aux_sym_1025 _ α.isLt
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ rr α)
        have h3 := mul_le_mul_of_nonneg_right aux_sym_4352 (by linarith : (0 : ℝ) ≤ 100 * A)
        linarith only [h2, h3]
      have e1 : (∑ α : Fin A, (A : ℝ) * rr α) * auxDef_385 m * auxDef_2503 (μ / wd) =
          ∑ α : Fin A, (A : ℝ) * rr α * auxDef_385 m * auxDef_2503 (μ / wd) := by
        rw [Finset.sum_mul, Finset.sum_mul]
      have e2 : (∑ _α : Fin A, (A : ℝ)) * ℓ ^ c = ∑ _α : Fin A, (A : ℝ) * ℓ ^ c := Finset.sum_mul _ _ _
      calc ∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1 * (auxDef_5223 h_step_13802 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).finsetIndicatorSumDef (rr (finProdFinEquiv.symm x).1 * μ)
          = ∑ α : Fin A, ∑ a : Fin A, rr α * (auxDef_5223 h_step_13802 α a α.isLt).finsetIndicatorSumDef (rr α * μ) :=
            sum_eq_lem_256 (fun p => rr p.1 * (auxDef_5223 h_step_13802 p.1 p.2 p.1.isLt).finsetIndicatorSumDef (rr p.1 * μ))
        _ ≤ ∑ α : Fin A, ((A : ℝ) * rr α * auxDef_385 m * auxDef_2503 (μ / wd) + 200 * A) :=
            Finset.sum_le_sum fun α _ => key α
        _ ≤ (∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1) * auxDef_385 m * auxDef_2503 (μ / wd) + ((A * A : ℕ) : ℝ) * ℓ ^ c := by
            rw [hsr, hcard, e1, e2, Finset.sum_add_distrib]
            exact add_le_add le_rfl (Finset.sum_le_sum fun α _ => by linarith only [mul_le_mul_of_nonneg_left hpc h_step_37854])
  · have key : ∀ α : Fin A, ∑ a : Fin A, rr α * ((auxDef_5223 h_step_13802 α a α.isLt).n : ℝ) ≤
        4 * ((A : ℝ) * rr α) * auxDef_385 m + 200 * A := by
      intro α
      rw [← Finset.mul_sum]
      have hn' : ∀ a : Fin A, ((auxDef_5223 h_step_13802 α a α.isLt).n : ℝ) = auxDef_1915 m A k a := fun a => by
        rw [aux_eq_lem_11667 h_step_13802]
      simp only [hn']
      rw [Fin.sum_univ_eq_sum_range (fun a => (auxDef_1915 m A k a : ℝ))]
      have h1 := finset_sum_le_lem_104 h_step_13802
      obtain ⟨hr1, aux_sym_4352⟩ := h_step_13802.aux_sym_1025 _ α.isLt
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ rr α)
      have h3 := mul_le_mul_of_nonneg_right aux_sym_4352 (by linarith : (0 : ℝ) ≤ 100 * A)
      linarith only [h2, h3]
    have e1 : 4 * (∑ α : Fin A, (A : ℝ) * rr α) * auxDef_385 m =
        ∑ α : Fin A, 4 * ((A : ℝ) * rr α) * auxDef_385 m := by
      rw [Finset.mul_sum, Finset.sum_mul]
    have e2 : (∑ _α : Fin A, (A : ℝ)) * ℓ ^ c = ∑ _α : Fin A, (A : ℝ) * ℓ ^ c := Finset.sum_mul _ _ _
    calc ∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1 * ((auxDef_5223 h_step_13802 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n : ℝ)
        = ∑ α : Fin A, ∑ a : Fin A, rr α * ((auxDef_5223 h_step_13802 α a α.isLt).n : ℝ) :=
          sum_eq_lem_256 (fun p => rr p.1 * ((auxDef_5223 h_step_13802 p.1 p.2 p.1.isLt).n : ℝ))
      _ ≤ ∑ α : Fin A, (4 * ((A : ℝ) * rr α) * auxDef_385 m + 200 * A) :=
          Finset.sum_le_sum fun α _ => key α
      _ ≤ 4 * (∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1) * auxDef_385 m + ((A * A : ℕ) : ℝ) * ℓ ^ c := by
          rw [hsr, hcard, e1, e2, Finset.sum_add_distrib]
          exact add_le_add le_rfl (Finset.sum_le_sum fun α _ => by linarith only [mul_le_mul_of_nonneg_left hpc h_step_37854])
  · intro h_step_42040 h_step_26419 aux_sym_9753 _ aux_sym_5088 h_step_40234 h_step_9512 hgq aux_sym_4873 JB
    have h_step_29699 := hmono _ _ (Nat.cast_nonneg _) h_step_40234
    have aux_sym_3753 := aux_sym_8794.aux_le_lem_2702
    have h_step_3243 := aux_le_lem_380 h_step_12966 (le_max_left h_step_53486 h_step_4722) hκ hc
    have h_step_30971 := aux_le_lem_380 h_step_12966 (le_max_right h_step_53486 h_step_4722) hκ hc
    constructor
    · have h_step_34892 : ∀ x : Fin (A * A), AuxNs5372 h_step_53486 sc.ω m ℓ S wd 1 (aux_sym_5088 (auxDef_5223 h_step_13802 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1) := by
        intro x
        obtain ⟨h1, h2, -⟩ := hgq x
        refine (h_step_9639 _ (by exact_mod_cast hmono _ _ (by positivity) h1) ?_).mono (le_max_left _ _) aux_sym_3753
        have h2' : ((aux_sym_5088 (auxDef_5223 h_step_13802 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1 : ℕ) : ℝ) ≤ aux_sym_9753 := by exact_mod_cast h2
        exact (Real.log_le_log (by positivity) h2').trans h_step_9512
      have aux_sym_4200 : ∀ x : Fin (A * A), Real.exp ((200 * ℓ) ^ (h_step_53486 + 3)) ≤ ((aux_sym_5088 (auxDef_5223 h_step_13802 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1 : ℕ) : ℝ) := by
        intro x
        obtain ⟨-, -, h3⟩ := hgq x
        have : (200 * ℓ) ^ (h_step_53486 + 3) ≤ ℓ ^ c := by
          have := pow_nonneg (show (0 : ℝ) ≤ 200 * ℓ by linarith) (h_step_53486 + 3); linarith
        push_cast
        exact (Real.exp_le_exp.2 this).trans h3
      have h_step_32633 : ∀ x x' : Fin (A * A), (finProdFinEquiv.symm x).2 = (finProdFinEquiv.symm x').2 →
          aux_sym_5088 (auxDef_5223 h_step_13802 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1 = aux_sym_5088 (auxDef_5223 h_step_13802 (finProdFinEquiv.symm x').1 (finProdFinEquiv.symm x').2 (finProdFinEquiv.symm x').1.isLt).n + 1 := by
        intro x x' hxx'
        rw [aux_eq_lem_11667 h_step_13802, aux_eq_lem_11667 h_step_13802, hxx']
      have hPa := h_step_13420 w sc.ω h_step_42040 g Lp m h k ⌊sc.lo⌋₊ ℓ S G wd sc₁ iA aux_sym_6470 finProdFinEquiv.symm
        (fun x => aux_sym_5088 (auxDef_5223 h_step_13802 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1) aux_sym_5778 h_step_10826 hω₁ hn₁ (h_step_1110.trans hlo) (by rw [h_step_1081]; exact h_step_16517)
        (by rw [hT₁]; exact aux_sym_6639.trans hT') (by rw [hτ₁]; exact hτ) (by rw [he₁]; exact he) h_step_34892 aux_sym_4200 h_step_32633 aux_sym_4873
      intro X hX
      refine AuxNs1686.aux_sym_49.mono (w := w) (hPa X hX) (aux_sym_6639.trans aux_sym_2239) ?_ le_rfl
      refine add_le_add (le_of_eq (Finset.sum_congr rfl ?_)) ?_
      · intro x _
        beta_reduce
        rw [← h_step_13802.top_eq _ (finProdFinEquiv.symm x).1.isLt]; push_cast; ring
      · rw [Fintype.card_fin]
        calc ((A * A : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ (h_step_53486 + 3)
            = ((A * A : ℕ) : ℝ) * ((m : ℝ) ^ 2 * wd) * (4 * (200 * ℓ) ^ (h_step_53486 + 3)) := by ring
          _ ≤ ((A * A : ℕ) : ℝ) * ((m : ℝ) ^ 2 * wd) * ℓ ^ c :=
            mul_le_mul_of_nonneg_left h_step_3243 (mul_nonneg (Nat.cast_nonneg _) h_step_39571.le)
    · have h_step_34892 := (h_step_34337 aux_sym_9753 h_step_29699 h_step_9512).mono (le_max_right _ _) aux_sym_3753
      have hPb := h_step_55255 w sc.ω h_step_26419 g Lp m h k ⌊sc.lo⌋₊ ℓ S G wd sc iA aux_sym_6470 rr h_step_13802 finProdFinEquiv.symm aux_sym_9753 h_step_53544 h_step_10826
        rfl hn hlo h_step_16517 (aux_sym_6639.trans hT') hτ he h_step_34892 JB
      intro X hX
      refine AuxNs1686.aux_sym_49.mono (w := w) (hPb X hX) (aux_sym_6639.trans aux_sym_2239) ?_ le_rfl
      rw [Fintype.card_fin]
      have h_step_54353 : 0 ≤ ((A * A : ℕ) : ℝ) * m * ((m : ℝ) * wd) := by positivity
      have hp0 := pow_nonneg (show (0 : ℝ) ≤ 200 * ℓ by linarith) (h_step_4722 + 3)
      calc ((A * A : ℕ) : ℝ) * m * ((m : ℝ) * wd) * (200 * ℓ) ^ (h_step_4722 + 3)
          ≤ ((A * A : ℕ) : ℝ) * m * ((m : ℝ) * wd) * (4 * (200 * ℓ) ^ (h_step_4722 + 3)) :=
            mul_le_mul_of_nonneg_left (by linarith) h_step_54353
        _ ≤ ((A * A : ℕ) : ℝ) * m * ((m : ℝ) * wd) * ℓ ^ c := mul_le_mul_of_nonneg_left h_step_30971 h_step_54353

end aux_sym_9833.Field.AuxNs305
