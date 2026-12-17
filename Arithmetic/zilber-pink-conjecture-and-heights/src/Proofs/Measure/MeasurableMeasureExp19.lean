module
public import Proofs.Measure.MeasureExpLogDefs4
public import Proofs.Measure.MeasureIntegralExp8
public import Proofs.Measure.MeasurableMeasureExpEq2
public import Proofs.Measure.MeasurableMeasureExpMem2
public import Proofs.Measure.MeasureIntegralExpLt

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace aux_sym_9833

open aux_sym_9833.AuxNs38 aux_sym_9833.AuxNs4418

def nnrealDef_15 {g : aux_sym_6503} {L : ℕ} (m A k : ℕ) (wd r : ℝ) (h_step_38449 : ℝ → ℝ) (t : AuxStruct14 g L) (α a : ℕ) :
    ℕ → ℝ → ℝ≥0 := fun d μ =>
  min 1 ((aux_decl_55 A a (logFinsetSumDef_17 m k wd r μ d / logDef_8 (aux_sym_6783 m))).toNNReal +
    aux_sym_8013 (fun ν => (aux_decl_55 A (A - 1 - α) (h_step_38449 ν)).toNNReal) d μ + t.nnrealFinsetIndicatorDef L d μ)

theorem measurable_lem_21 (g : aux_sym_6503) (L m : ℕ) (ℓ wd : ℝ) : Measurable (auxDef_11423 g L m ℓ wd) :=
  measurable_lem_115 _ _ _ _ _ _

theorem aux_lem_3421 {ℓ : ℝ} (hℓ : 1 ≤ ℓ) : AuxNs1583 (1 / 20) (auxDef_2269 (200 * ℓ) (1 / 20)) :=
  aux_lem_4548 (by norm_num) (by norm_num) (by linarith)

theorem aux_le_lem_8070 {m : ℕ} (hm : 2 ≤ m) :
    0 < ((m : ℝ) ^ 40)⁻¹ ∧ ((m : ℝ) ^ 40)⁻¹ ≤ (1 / 20 : ℝ) ^ 2 / 100 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have aux_sym_5406 : (40000 : ℝ) ≤ (m : ℝ) ^ 40 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hm' 40)
  refine ⟨by positivity, ?_⟩
  rw [show (1 / 20 : ℝ) ^ 2 / 100 = (40000 : ℝ)⁻¹ by norm_num]
  exact inv_anti₀ (by norm_num) aux_sym_5406

theorem aux_le_lem_5203 {g : aux_sym_6503} {L m : ℕ} {ℓ wd : ℝ} (hm : 2 ≤ m) (hℓ : 1 ≤ ℓ) (μ : ℝ) :
    0 ≤ auxDef_11423 g L m ℓ wd μ ∧ auxDef_11423 g L m ℓ wd μ ≤ 1 := by
  obtain ⟨hh, hh'⟩ := aux_le_lem_8070 hm
  unfold auxDef_11423 auxDef_1781 logDef_107
  split_ifs
  · exact Set.mem_Icc.mp (aux_mem_lem_1682 (aux_lem_3421 hℓ) (by norm_num) (by norm_num) hh hh' _ _ _)
  · exact ⟨le_rfl, zero_le_one⟩

theorem aux_eq_zero_lem_1109 {g : aux_sym_6503} {L m : ℕ} {ℓ wd : ℝ} (hm : 2 ≤ m) (hℓ : 1 ≤ ℓ) (h_step_40688 : 0 < wd)
    {μ : ℝ} (hμ : 2 * ((m : ℝ) * wd) < μ) : auxDef_11423 g L m ℓ wd μ = 0 := by
  obtain ⟨hh, -⟩ := aux_le_lem_8070 hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hM : 0 < (m : ℝ) * wd := mul_pos hm0 h_step_40688
  have hμ0 : 0 < μ := by linarith
  have hb : 0 < g.auxDef_4211 L / 2 := by
    unfold aux_sym_6503.auxDef_4211 aux_sym_6503.expDef_36
    have := g.fld_2271
    positivity
  have hP : (0 : ℝ) < (m : ℝ) ^ 40 := by positivity
  have h_step_37308 : (40000 : ℝ) ≤ (m : ℝ) ^ 40 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hm : (2 : ℝ) ≤ m) 40)
  have aux_sym_3898 : Real.log (μ / (g.auxDef_4211 L / 2)) / ((m : ℝ) ^ 40)⁻¹ -
      Real.log ((m : ℝ) * wd / (g.auxDef_4211 L / 2)) / ((m : ℝ) ^ 40)⁻¹ =
      Real.log (μ / ((m : ℝ) * wd)) * (m : ℝ) ^ 40 := by
    rw [div_inv_eq_mul, div_inv_eq_mul, Real.log_div hμ0.ne' hb.ne', Real.log_div hM.ne' hb.ne',
      Real.log_div hμ0.ne' hM.ne']
    ring
  have aux_sym_5417 : Real.log 2 < Real.log (μ / ((m : ℝ) * wd)) :=
    Real.log_lt_log (by norm_num) (by rw [lt_div_iff₀ hM]; linarith)
  have aux_sym_7560 := Real.log_two_gt_d9
  have aux_sym_8200 := mul_lt_mul_of_pos_right (lt_trans aux_sym_7560 aux_sym_5417) hP
  have hρ : (auxDef_1837 (1 / 20) ((m : ℝ) ^ 40)⁻¹ : ℝ) < (m : ℝ) ^ 40 / 20 + 1 := by
    unfold auxDef_1837
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 1 / 20 / ((m : ℝ) ^ 40)⁻¹ by positivity)
    rw [div_inv_eq_mul] at this ⊢
    linarith
  unfold auxDef_11423 auxDef_1781 logDef_107 logDef_138
  rw [if_pos hμ0]
  refine aux_eq_zero_lem_1594 (aux_lem_3421 hℓ) (by norm_num) (by norm_num) hh ?_
  intro ht
  have aux_sym_4050 := (Set.mem_Ico.mp ht).2
  have hfl : ((auxDef_1837 (1 / 20) ((m : ℝ) ^ 40)⁻¹ : ℕ) : ℤ) ≤
      ⌊Real.log (μ / (g.auxDef_4211 L / 2)) / ((m : ℝ) ^ 40)⁻¹ -
        Real.log ((m : ℝ) * wd / (g.auxDef_4211 L / 2)) / ((m : ℝ) ^ 40)⁻¹⌋ := by
    rw [Int.le_floor, aux_sym_3898]
    push_cast
    linarith
  have aux_sym_1264 := Int.le_floor_add (Real.log ((m : ℝ) * wd / (g.auxDef_4211 L / 2)) / ((m : ℝ) ^ 40)⁻¹)
    (Real.log (μ / (g.auxDef_4211 L / 2)) / ((m : ℝ) ^ 40)⁻¹ -
      Real.log ((m : ℝ) * wd / (g.auxDef_4211 L / 2)) / ((m : ℝ) ^ 40)⁻¹)
  rw [add_sub_cancel] at aux_sym_1264
  omega

theorem AuxNs2226.log_le_lem_255 {κ : ℕ} {ω : AuxNs26} {g : aux_sym_6503} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : AuxNs2226 κ ω g L m h k Y ℓ S G wd) : Real.log ((m : ℝ) * wd / g.auxDef_4211 L) ≤ (m : ℝ) / 24 := by
  have hm : (10 : ℝ) ^ 6 ≤ m := hR.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hℓ : 200 ≤ ℓ := hR.fld_1188
  have hS1 : 1 ≤ S := le_trans (one_le_pow₀ hm1) hR.fld_1307
  have h_step_714 : 1 ≤ g.expDef_36 L := by
    unfold aux_sym_6503.expDef_36
    exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.fld_2681.le)
  have hβ : 1 ≤ g.β := le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hS1 h_step_714)) hR.fld_2737
  have hj : 1 ≤ g.auxDef_4211 L := one_le_mul_of_one_le_of_one_le hβ h_step_714
  have h_step_40688 : 0 < wd := lt_of_lt_of_le (mul_pos (by linarith) (by positivity)) hR.fld_1878
  have hM : 0 < (m : ℝ) * wd := mul_pos (by linarith) h_step_40688
  have h_step_29088 : (m : ℝ) * wd ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 4 * m by linarith) hM.le
    calc (m : ℝ) * wd = 1 * ((m : ℝ) * wd) := by ring
      _ ≤ 4 * m * ((m : ℝ) * wd) := this
      _ = 4 * ((m : ℝ) ^ 2 * wd) := by ring
  have h1 : Real.log ((m : ℝ) * wd / g.auxDef_4211 L) ≤ Real.log (4 * ((m : ℝ) ^ 2 * wd)) :=
    Real.log_le_log (div_pos hM (by linarith)) (le_trans (div_le_self hM.le hj) h_step_29088)
  have h2 : 4 * Real.log (4 * ((m : ℝ) ^ 2 * wd)) ≤ ℓ := by
    have hp : Real.log ((4 * ((m : ℝ) ^ 2 * wd)) ^ 4) = 4 * Real.log (4 * ((m : ℝ) ^ 2 * wd)) := by
      simp [Real.log_pow]
    rw [← hp]
    exact le_trans (Real.log_le_log (by positivity) hR.fld_46) hR.log_fld_64
  have h3 : 200 * ℓ ≤ m :=
    le_trans (le_self_pow₀ (by linarith) (by have := hR.fld_1405; omega)) hR.fld_581
  linarith

theorem of_nnreal_lem_248 {n : ℕ} {a b c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hb : AuxNs5949 n b)
    (hc : AuxNs5949 n c) : AuxNs5949 n fun d μ => min 1 (a d μ + b d μ + c d μ) := by
  refine ⟨fun d => ?_, ⟨1, fun d μ => min_le_left _ _⟩, fun d μ => ?_, fun d hd => ?_⟩
  · exact measurable_const.min (((ha.1 d).add (hb.1 d)).add (hc.1 d))
  · exact min_le_min_left _ (add_le_add (add_le_add (ha.2.2.1 d μ) (hb.2.2.1 d μ)) (hc.2.2.1 d μ))
  · funext μ
    simp [ha.2.2.2 d hd, hb.2.2.2 d hd, hc.2.2.2 d hd]

section
variable {κ : ℕ} {ω : AuxNs26} {g : aux_sym_6503} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA aux_sym_6470 : ℕ → ℕ}

theorem aux_le_lem_421 (m A k : ℕ) (wd r : ℝ) (h_step_38449 : ℝ → ℝ) (t : AuxStruct14 g L) (α a d : ℕ) (μ : ℝ) :
    nnrealDef_15 m A k wd r h_step_38449 t α a d μ ≤ 1 :=
  min_le_left _ _

theorem aux_lem_25404 (hT : ExpStruct4 g L m (2 ^ h) k wd r iA aux_sym_6470) (α a : Fin (2 ^ h)) :
    AuxNs5949 (2 * m) (nnrealDef_15 m (2 ^ h) k wd (r α) (auxDef_11423 g L m ℓ wd) (auxDef_5223 hT α a α.isLt) α a) := by
  have hr := hT.aux_sym_1025 α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have h1 := aux_lem_32353 hT.m_ge hT.aux_sym_6118 hr0 hT.k_pos (2 ^ h) a
  have h2' := of_measurable_lem_31 (2 ^ h) (2 ^ h - 1 - α) (measurable_lem_21 g L m ℓ wd)
  have h2 : AuxNs5949 (2 * m)
      (aux_sym_8013 fun μ => (aux_decl_55 (2 ^ h) (2 ^ h - 1 - α) (auxDef_11423 g L m ℓ wd μ)).toNNReal) :=
    ⟨h2'.1, h2'.2.1, h2'.2.2.1, fun d hd => h2'.2.2.2 d (by have := hT.m_ge; omega)⟩
  have hn : (auxDef_5223 hT α a α.isLt).n ≤ 2 * m := by
    rw [aux_eq_lem_11667 hT α.isLt a]
    exact aux_le_lem_749 hT a a.isLt
  have h3 := AuxStruct14.aux_lem_13820 (t := auxDef_5223 hT α a α.isLt) L hn
  exact of_nnreal_lem_248 h1 h2 h3

theorem aux_eq_zero_lem_994 (hR : AuxNs2226 κ ω g L m h k Y ℓ S G wd)
    (hT : ExpStruct4 g L m (2 ^ h) k wd r iA aux_sym_6470) (hE : integralExpFinsetDef g L m h ℓ wd iA aux_sym_6470)
    (α a : Fin (2 ^ h)) (d : ℕ) {μ : ℝ} (hμ : μ ≤ g.β ∨ 2 * ((m : ℝ) ^ 2 * wd) < μ) :
    nnrealDef_15 m (2 ^ h) k wd (r α) (auxDef_11423 g L m ℓ wd) (auxDef_5223 hT α a α.isLt) α a d μ = 0 := by
  have hr := hT.aux_sym_1025 α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have h_step_40688 := hT.aux_sym_6118
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hT.k_pos
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have aux_sym_3668 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
  have hβ := g.fld_2271
  have h_step_714 := hR.fld_1398
  have hj : g.auxDef_4211 L = g.β * g.expDef_36 L := rfl
  have h_step_32107 : 0 < g.auxDef_4211 L := by
    rw [hj]
    unfold aux_sym_6503.expDef_36
    positivity
  have h_step_3408 : g.auxDef_4211 L ≤ wd :=
    le_trans (le_mul_of_one_le_right h_step_32107.le (one_le_pow₀ hm1)) hR.fld_1878
  have h_step_1570 : wd ≤ (m : ℝ) ^ 2 * wd := le_mul_of_one_le_left h_step_40688.le aux_sym_3668
  have hmm : (m : ℝ) * wd ≤ (m : ℝ) ^ 2 * wd := by
    have := mul_le_mul_of_nonneg_right hm1 (mul_nonneg (by linarith : (0 : ℝ) ≤ m) h_step_40688.le)
    nlinarith
  have hX : logFinsetSumDef_17 m k wd (r α) μ d = 0 := by
    rcases hμ with hμ | hμ
    · apply aux_eq_zero_lem_216 h_step_40688 hr0 hT.k_pos
      rw [le_div_iff₀ (by positivity)]
      have e1 : 8 * (k : ℝ) * g.β ≤ wd := by
        calc 8 * (k : ℝ) * g.β ≤ g.β * (8 * k * (m : ℝ) ^ 2) := by
              have := mul_le_mul_of_nonneg_left aux_sym_3668 (by positivity : (0 : ℝ) ≤ 8 * k * g.β)
              nlinarith
          _ ≤ g.β * g.expDef_36 L := mul_le_mul_of_nonneg_left h_step_714 hβ.le
          _ ≤ wd := hj ▸ h_step_3408
      have e2 := mul_le_mul_of_nonneg_right hμ (by positivity : (0 : ℝ) ≤ 2 * k)
      have aux_sym_7858 := mul_le_mul_of_nonneg_right hr.1 h_step_40688.le
      have aux_sym_755 : 0 ≤ (k : ℝ) * g.β := by positivity
      nlinarith
    · have h0 := aux_le_lem_903 m k h_step_40688 hr0 μ d
      have hw : (aux_sym_10891 (aux_sym_6783 m) : ℝ) ≤ m := by
        exact_mod_cast aux_le_lem_9953 (by have := hT.m_ge; omega)
      rw [aux_eq_zero_lem_664 ?_ d] at h0
      · exact le_antisymm h0 (aux_le_lem_7427 _ _ _ _ _ _)
      · rw [le_div_iff₀ (mul_pos hr0 h_step_40688)]
        have : (aux_sym_10891 (aux_sym_6783 m) : ℝ) / 3 * (r α * wd) ≤ (m : ℝ) / 3 * (2 * wd) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hr.2 h_step_40688.le) (by positivity) (by positivity)
        nlinarith
  have hY : aux_sym_8013 (fun ν => (aux_decl_55 (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (auxDef_11423 g L m ℓ wd ν)).toNNReal) d μ = 0 := by
    have hφ : auxDef_11423 g L m ℓ wd μ = 0 := by
      rcases hμ with hμ | hμ
      · apply hE.2.2.2.2 μ
        have h3 : (3 : ℝ) ≤ g.expDef_36 L := le_trans (by nlinarith) h_step_714
        rw [hj]
        nlinarith
      · exact aux_eq_zero_lem_1109 (by have := hT.m_ge; omega) (by linarith [hR.fld_1188]) h_step_40688 (by linarith)
    simp only [aux_sym_8013]
    split_ifs <;> simp [hφ, aux_eq_zero_lem_1044]
  have aux_sym_5944 : (auxDef_5223 hT α a α.isLt).nnrealFinsetIndicatorDef L d μ = 0 := by
    unfold AuxStruct14.nnrealFinsetIndicatorDef
    refine Finset.sum_eq_zero fun i hi => ?_
    split_ifs
    · apply Set.indicator_of_notMem
      intro hmem
      rcases hμ with hμ | hμ
      · exact absurd (g.aux_lt_lem_283 hmem) (not_lt.mpr hμ)
      · have h1 := g.exp_le_lem_280 (Finset.mem_range.mp hi) hmem
        have h2 : g.β * Real.exp (L * g.η) = g.auxDef_4211 L := rfl
        linarith
    · rfl
  unfold nnrealDef_15
  rw [hX, hY, aux_sym_5944]
  simp [aux_eq_zero_lem_1044]

end

end aux_sym_9833
