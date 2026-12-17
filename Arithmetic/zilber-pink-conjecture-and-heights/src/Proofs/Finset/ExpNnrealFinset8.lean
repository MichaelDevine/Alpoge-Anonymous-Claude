module
public import Proofs.Measure.MeasurableMeasureExp19
public import Proofs.Finset.ExpNnrealFinsetLt3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
namespace aux_sym_9833

open aux_sym_9833.AuxNs38 MeasureExpNs13 ExpNnrealNs4
open scoped NNReal

section
variable {κ : ℕ} {ω : AuxNs26} {g : aux_sym_6503} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA aux_sym_6470 : ℕ → ℕ}

theorem aux_lem_14367 (hR : AuxNs2226 κ ω g L m h k Y ℓ S G wd)
    (hT : ExpStruct4 g L m (2 ^ h) k wd r iA aux_sym_6470) (hE : integralExpFinsetDef g L m h ℓ wd iA aux_sym_6470)
    (α a : Fin (2 ^ h)) (d : ℕ) {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ g.auxDef_4211 L) :
    nnrealDef_15 m (2 ^ h) k wd (r α) (auxDef_11423 g L m ℓ wd) (auxDef_5223 hT α a α.isLt) α a d μ =
      (auxDef_5223 hT α a α.isLt).nnrealFinsetIndicatorDef (iA α) d μ := by
  have hm := hT.m_ge
  have hk := hT.k_pos
  have h_step_40688 := hT.aux_sym_6118
  have hr := hT.aux_sym_1025 α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have hβ := g.fld_2271
  have hti := hT.tiles α α.isLt
  have hA : 0 < 2 ^ h := by positivity
  have h_step_54887 := aux_lt_lem_1346 hm
  have hj : g.auxDef_4211 L = g.β * Real.exp (L * g.η) := rfl
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_26068 : (12 : ℝ) ≤ m := by exact_mod_cast hm
  have hkj := hR.fld_2049
  have h_step_40483 : r α * wd / (2 * k) ≤ g.auxDef_4211 L / 3 := by
    rw [div_le_iff₀ (by positivity)]
    have e1 : r α * wd ≤ 2 * wd := mul_le_mul_of_nonneg_right hr.2 h_step_40688.le
    nlinarith
  by_cases hμβ : μ ≤ g.β
  · rw [aux_eq_zero_lem_994 hR hT hE α a d (Or.inl hμβ),
      aux_eq_zero_lem_343 _ (fun i _ => aux_lem_25814 hμβ)]
  push Not at hμβ
  obtain ⟨i₀, hi₀, hmem⟩ := lt_of_exp_lem_6 hμβ (by rw [← hj]; exact hμ)
  have aux_sym_8976 : (auxDef_5223 hT α a α.isLt).nnrealFinsetIndicatorDef L d μ =
      if d < (auxDef_5223 hT α a α.isLt).aux_sym_8131 i₀ then 1 else 0 := aux_lt_lem_66 _ hmem hi₀
  rw [aux_lt_lem_66 _ hmem (lt_of_lt_of_le hi₀ hti.1)]
  unfold nnrealDef_15
  rw [aux_sym_8976, eq_zero_of_nnreal_lem_54]
  by_cases hμs : μ ≤ r α * wd / (2 * k)
  · have hW := aux_eq_zero_lem_216 (m := m) h_step_40688 hr0 hk hμs d
    have hφ : auxDef_11423 g L m ℓ wd μ = 0 := hE.2.2.2.2 μ (hμs.trans h_step_40483)
    rw [hW, hφ, zero_div, aux_eq_zero_lem_645, aux_eq_zero_lem_645, Real.toNNReal_zero, zero_add, ite_self, zero_add]
    split_ifs <;> simp
  push Not at hμs
  have hy : 1 / (2 * (k : ℝ)) ≤ μ / (r α * wd) := by
    rw [div_lt_iff₀ (by positivity)] at hμs
    rw [div_le_div_iff₀ (by positivity) (mul_pos hr0 h_step_40688)]
    linarith
  have htop : aux_sym_6470 α ≤ i₀ + L := by
    by_contra hc
    push Not at hc
    have h1 : (((i₀ + 1 + L : ℕ) : ℝ)) * g.η ≤ (aux_sym_6470 α) * g.η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show i₀ + 1 + L ≤ aux_sym_6470 α by omega)) g.fld_2681.le
    have h2 := Real.exp_le_exp.mpr h1
    rw [show (((i₀ + 1 + L : ℕ) : ℝ)) * g.η = ((i₀ : ℝ) + 1) * g.η + L * g.η by push_cast; ring,
      Real.exp_add] at h2
    have h3 := hT.top_eq α α.isLt
    have h4 := hmem.2
    have h5 := hR.fld_1398
    unfold aux_sym_6503.expDef_36 at h5
    rw [div_lt_iff₀ (by positivity)] at hμs
    have h_step_20868 : 0 < μ := by linarith
    have hA1 := mul_le_mul_of_nonneg_left h2 hβ.le
    have hA2 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (L * g.η)).le
    have aux_sym_5044 := mul_le_mul_of_nonneg_left h5 h_step_20868.le
    have aux_sym_9466 := mul_lt_mul_of_pos_right hμs (by positivity : (0 : ℝ) < 4 * (m : ℝ) ^ 2)
    have hpos : 0 < r α * ((m : ℝ) ^ 2 * wd) := by positivity
    nlinarith
  rw [aux_eq_lem_4449 hT α.isLt hi₀ htop]
  by_cases hd : d < auxDef_1915 m (2 ^ h) k a
  · rw [if_pos hd]
    exact min_eq_left le_add_self
  · rw [if_neg hd, add_zero]
    have hn1 : 1 ≤ auxDef_1915 m (2 ^ h) k a := by unfold auxDef_1915 aux_sym_217; omega
    have aux_sym_6653 : d ≠ 0 := by omega
    have hM : logFinsetSumDef_7 (aux_sym_6783 m) (μ / (r α * wd)) d ≤ auxDef_1323 (aux_sym_6783 m) (2 ^ h) a := by
      by_contra hc
      push Not at hc
      have h1 := aux_lt_lem_712 (aux_le_lem_2653 hm) (aux_le_lem_950 hm _ _)
        (div_pos hμ0 (mul_pos hr0 h_step_40688)) hc
      have h2 : aux_sym_217 (aux_sym_6783 m) (auxDef_1323 (aux_sym_6783 m) (2 ^ h) a) (μ / (r α * wd)) ≤
          aux_sym_217 (aux_sym_6783 m) (auxDef_1323 (aux_sym_6783 m) (2 ^ h) a) (1 / (2 * (k : ℝ))) :=
        aux_lem_28625 _ _ hy
      unfold auxDef_1915 at hd
      omega
    rw [if_neg aux_sym_6653, add_zero,
      aux_eq_zero_lem_601 hA h_step_54887 ((aux_le_lem_903 m k h_step_40688 hr0 μ d).trans hM),
      Real.toNNReal_zero]
    exact min_eq_right zero_le

theorem exp_le_lem_86 (hR : AuxNs2226 κ ω g L m h k Y ℓ S G wd)
    (hT : ExpStruct4 g L m (2 ^ h) k wd r iA aux_sym_6470) (hE : integralExpFinsetDef g L m h ℓ wd iA aux_sym_6470)
    (α a : Fin (2 ^ h)) {μ : ℝ} (hμ : g.auxDef_4211 L < μ) :
    ((nnrealDef_15 m (2 ^ h) k wd (r α) (auxDef_11423 g L m ℓ wd) (auxDef_5223 hT α a α.isLt) α a 0 μ : ℝ) -
        ((auxDef_5223 hT α a α.isLt).nnrealFinsetIndicatorDef (iA α) 0 μ : ℝ)) ^ 2 ≤
      (aux_decl_55 (2 ^ h) (2 ^ h - 1 - α) (auxDef_11423 g L m ℓ wd μ) -
        if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 := by
  have hm := hT.m_ge
  have hk := hT.k_pos
  have h_step_40688 := hT.aux_sym_6118
  have hr := hT.aux_sym_1025 α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have hβ := g.fld_2271
  have hti := hT.tiles α α.isLt
  have hj : g.auxDef_4211 L = g.β * Real.exp (L * g.η) := rfl
  have h_step_37761 : g.β < g.auxDef_4211 L := by
    have hL : (0 : ℝ) < L := by have := hT.aux_sym_9473; exact_mod_cast (by omega : 0 < L)
    have hx : 0 < (L : ℝ) * g.η := mul_pos hL g.fld_2681
    have := Real.add_one_lt_exp hx.ne'
    rw [hj]
    nlinarith
  have h_step_14818 : (auxDef_5223 hT α a α.isLt).nnrealFinsetIndicatorDef L 0 μ = 0 :=
    aux_eq_zero_lem_343 _ (fun i hi => of_exp_lem_11 hi (by rw [← hj]; exact hμ))
  have hlo := aux_le_lem_1923 (2 ^ h) (2 ^ h - 1 - α) (auxDef_11423 g L m ℓ wd μ)
  have h_step_22291 := aux_le_lem_1923 (2 ^ h) a (logFinsetSumDef_17 m k wd (r α) μ 0 / logDef_8 (aux_sym_6783 m))
  have hs : (nnrealDef_15 m (2 ^ h) k wd (r α) (auxDef_11423 g L m ℓ wd) (auxDef_5223 hT α a α.isLt) α a 0 μ : ℝ) =
      min 1 (aux_decl_55 (2 ^ h) a (logFinsetSumDef_17 m k wd (r α) μ 0 / logDef_8 (aux_sym_6783 m)) +
        aux_decl_55 (2 ^ h) (2 ^ h - 1 - α) (auxDef_11423 g L m ℓ wd μ)) := by
    unfold nnrealDef_15
    rw [eq_zero_of_nnreal_lem_54, if_pos rfl, h_step_14818, add_zero, NNReal.coe_min, NNReal.coe_add, NNReal.coe_one,
      Real.coe_toNNReal _ hlo.1, Real.coe_toNNReal _ h_step_22291.1]
  rw [hs]
  by_cases h_step_3850 : μ ≤ g.β * Real.exp (iA α * g.η)
  · obtain ⟨i₀, hi₀, hmem⟩ := lt_of_exp_lem_6 (h_step_37761.trans hμ) h_step_3850
    have h_step_26368 : L ≤ i₀ := by
      by_contra hc
      push Not at hc
      exact of_exp_lem_11 hc (by rw [← hj]; exact hμ) hmem
    have htop := aux_le_lem_1280 hR hT α.isLt h_step_26368
    have h_step_6308 : i₀ < aux_sym_6470 α := lt_of_lt_of_le hi₀ hti.2.1
    have hpos : 0 < aux_sym_217 (aux_sym_6783 m) (auxDef_1323 (aux_sym_6783 m) (2 ^ h) ((a : ℕ) + 1))
        (g.β * Real.exp (i₀ * g.η) / (r α * wd)) := by
      unfold aux_sym_217
      omega
    rw [aux_lt_lem_66 _ hmem hi₀, exp_lem_25 hT α.isLt h_step_26368 h_step_6308 htop, if_pos hpos,
      if_pos h_step_3850, NNReal.coe_one]
    have e1 : aux_decl_55 (2 ^ h) (2 ^ h - 1 - α) (auxDef_11423 g L m ℓ wd μ) ≤
        min 1 (aux_decl_55 (2 ^ h) a (logFinsetSumDef_17 m k wd (r α) μ 0 / logDef_8 (aux_sym_6783 m)) +
          aux_decl_55 (2 ^ h) (2 ^ h - 1 - α) (auxDef_11423 g L m ℓ wd μ)) :=
      le_min hlo.2 (by linarith [h_step_22291.1])
    have e2 := min_le_left (1 : ℝ) (aux_decl_55 (2 ^ h) a (logFinsetSumDef_17 m k wd (r α) μ 0 / logDef_8 (aux_sym_6783 m)) +
          aux_decl_55 (2 ^ h) (2 ^ h - 1 - α) (auxDef_11423 g L m ℓ wd μ))
    nlinarith
  · push Not at h_step_3850
    rw [aux_eq_zero_lem_343 _ (fun i hi => of_exp_lem_11 hi h_step_3850), if_neg (not_le.mpr h_step_3850),
      eq_zero_of_exp_lem_5 hT α.isLt h_step_3850 0, zero_div, aux_eq_zero_lem_645, zero_add, min_eq_right hlo.2]
    simp

theorem exp_finset_le_lem_13 (hR : AuxNs2226 κ ω g L m h k Y ℓ S G wd)
    (hT : ExpStruct4 g L m (2 ^ h) k wd r iA aux_sym_6470) (hE : integralExpFinsetDef g L m h ℓ wd iA aux_sym_6470)
    (α a : Fin (2 ^ h)) {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : g.auxDef_4211 L < μ) :
    ((nnrealDef_15 m (2 ^ h) k wd (r α) (auxDef_11423 g L m ℓ wd) (auxDef_5223 hT α a α.isLt) α a d μ : ℝ) -
        ((auxDef_5223 hT α a α.isLt).nnrealFinsetIndicatorDef (iA α) d μ : ℝ)) ^ 2 ≤
      (if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) *
          ((if d < aux_sym_10931 (aux_sym_6783 m) (auxDef_1323 (aux_sym_6783 m) (2 ^ h) a) (μ / (r α * wd)) then 1 else 0) -
            (if d < aux_sym_10931 (aux_sym_6783 m) (auxDef_1323 (aux_sym_6783 m) (2 ^ h) (a + 1)) (μ / (r α * wd))
              then 1 else 0)) +
        ∑ i ∈ Finset.Ico L (iA α), (g.aux_sym_2084 i).indicator 1 μ *
          ((if d < aux_sym_10931 (aux_sym_6783 m) (auxDef_1323 (aux_sym_6783 m) (2 ^ h) (a + 1))
              (g.β * Real.exp (i * g.η) / (r α * wd)) then 1 else 0) -
            (if d < aux_sym_10931 (aux_sym_6783 m) (auxDef_1323 (aux_sym_6783 m) (2 ^ h) (a + 1))
              (g.β * Real.exp ((i + 1) * g.η) / (r α * wd)) then 1 else 0)) := by
  have hm := hT.m_ge
  have hk := hT.k_pos
  have h_step_40688 := hT.aux_sym_6118
  have hr := hT.aux_sym_1025 α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have hβ := g.fld_2271
  have hti := hT.tiles α α.isLt
  have hj : g.auxDef_4211 L = g.β * Real.exp (L * g.η) := rfl
  have h_step_37761 : g.β < g.auxDef_4211 L := by
    have hL : (0 : ℝ) < L := by have := hT.aux_sym_9473; exact_mod_cast (by omega : 0 < L)
    have hx : 0 < (L : ℝ) * g.η := mul_pos hL g.fld_2681
    have := Real.add_one_lt_exp hx.ne'
    rw [hj]
    nlinarith
  have hA : 0 < 2 ^ h := by positivity
  have h_step_54887 := aux_lt_lem_1346 hm
  have hB := aux_le_lem_2653 hm
  have aux_sym_6653 : d ≠ 0 := by omega
  have hj0 : 0 < g.auxDef_4211 L := hβ.trans h_step_37761
  have hμ0 : 0 < μ := hj0.trans hμ
  have hrw := mul_pos hr0 h_step_40688
  have hy : 0 < μ / (r α * wd) := div_pos hμ0 hrw
  have h_step_14818 : (auxDef_5223 hT α a α.isLt).nnrealFinsetIndicatorDef L d μ = 0 :=
    aux_eq_zero_lem_343 _ (fun i hi => of_exp_lem_11 hi (by rw [← hj]; exact hμ))
  have hW := aux_eq_lem_7449 (m := m) (k := k) h_step_40688 hr0 hr.2 hR.fld_2049 hμ.le d
  have h_step_22291 := aux_le_lem_1923 (2 ^ h) a (logFinsetSumDef_7 (aux_sym_6783 m) (μ / (r α * wd)) d / logDef_8 (aux_sym_6783 m))
  have hs : (nnrealDef_15 m (2 ^ h) k wd (r α) (auxDef_11423 g L m ℓ wd) (auxDef_5223 hT α a α.isLt) α a d μ : ℝ) =
      aux_decl_55 (2 ^ h) a (logFinsetSumDef_7 (aux_sym_6783 m) (μ / (r α * wd)) d / logDef_8 (aux_sym_6783 m)) := by
    unfold nnrealDef_15
    rw [eq_zero_of_nnreal_lem_54, if_neg aux_sym_6653, h_step_14818, add_zero, add_zero, hW,
      min_eq_right (Real.toNNReal_le_one.mpr h_step_22291.2), Real.coe_toNNReal _ h_step_22291.1]
  rw [hs]
  by_cases h_step_3850 : μ ≤ g.β * Real.exp (iA α * g.η)
  · obtain ⟨i₀, hi₀, hmem⟩ := lt_of_exp_lem_6 (h_step_37761.trans hμ) h_step_3850
    have h_step_26368 : L ≤ i₀ := by
      by_contra hc
      push Not at hc
      exact of_exp_lem_11 hc (by rw [← hj]; exact hμ) hmem
    have htop := aux_le_lem_1280 hR hT α.isLt h_step_26368
    have h_step_6308 : i₀ < aux_sym_6470 α := lt_of_lt_of_le hi₀ hti.2.1
    rw [aux_lt_lem_66 _ hmem hi₀, exp_lem_25 hT α.isLt h_step_26368 h_step_6308 htop, if_pos h_step_3850, one_mul,
      Finset.sum_eq_single_of_mem i₀ (Finset.mem_Ico.mpr ⟨h_step_26368, hi₀⟩)]
    swap
    · intro j _ hj'
      rw [Set.indicator_of_notMem (fun h' => hj' (aux_eq_lem_7828 h' hmem)), zero_mul]
    rw [Set.indicator_of_mem hmem, Pi.one_apply, one_mul]
    have hyi : 0 < g.β * Real.exp (i₀ * g.η) / (r α * wd) := by positivity
    have h_step_2438 : 0 < g.β * Real.exp ((i₀ + 1) * g.η) / (r α * wd) := by positivity
    have hc0 := aux_le_lem_950 hm (2 ^ h) a
    have hc1 := aux_le_lem_950 hm (2 ^ h) ((a : ℕ) + 1)
    have hcc := aux_le_lem_9034 hm (2 ^ h) a
    have aux_sym_2418 := aux_iff_lem_1342 hB hc0 hy hd
    have aux_sym_1855 := aux_iff_lem_1342 hB hc1 hy hd
    have aux_sym_3783 := aux_iff_lem_1342 hB hc1 hyi hd
    have h_step_15675 := aux_iff_lem_1342 hB hc1 h_step_2438 hd
    have eL := aux_iff_lem_92 (B := aux_sym_6783 m) (c := auxDef_1323 (aux_sym_6783 m) (2 ^ h) ((a : ℕ) + 1))
      (y := g.β * Real.exp (i₀ * g.η) / (r α * wd)) hd
    have aux_sym_7333 : logFinsetSumDef_7 (aux_sym_6783 m) (μ / (r α * wd)) d ≤
        logFinsetSumDef_7 (aux_sym_6783 m) (g.β * Real.exp (i₀ * g.η) / (r α * wd)) d :=
      aux_lem_14786 _ d (div_le_div_of_nonneg_right hmem.1.le hrw.le)
    have hM1 : logFinsetSumDef_7 (aux_sym_6783 m) (g.β * Real.exp ((i₀ + 1) * g.η) / (r α * wd)) d ≤
        logFinsetSumDef_7 (aux_sym_6783 m) (μ / (r α * wd)) d :=
      aux_lem_14786 _ d (div_le_div_of_nonneg_right hmem.2 hrw.le)
    by_cases hQ : auxDef_1323 (aux_sym_6783 m) (2 ^ h) ((a : ℕ) + 1) < logFinsetSumDef_7 (aux_sym_6783 m) (μ / (r α * wd)) d
    · have hP := lt_of_le_of_lt hcc hQ
      have h_step_33797 := lt_of_lt_of_le hQ aux_sym_7333
      rw [if_pos (eL.mpr (aux_sym_3783.mpr h_step_33797)), if_pos (aux_sym_3783.mpr h_step_33797), if_pos (aux_sym_2418.mpr hP), if_pos (aux_sym_1855.mpr hQ),
        aux_eq_lem_6688 hA h_step_54887 hQ.le]
      split_ifs <;> norm_num
    · have h_step_52974 : ¬ auxDef_1323 (aux_sym_6783 m) (2 ^ h) ((a : ℕ) + 1) <
          logFinsetSumDef_7 (aux_sym_6783 m) (g.β * Real.exp ((i₀ + 1) * g.η) / (r α * wd)) d := by
        intro h'
        exact hQ (lt_of_lt_of_le h' hM1)
      rw [if_neg (mt aux_sym_1855.mp hQ), if_neg (mt h_step_15675.mp h_step_52974)]
      by_cases h_step_33797 : auxDef_1323 (aux_sym_6783 m) (2 ^ h) ((a : ℕ) + 1) <
          logFinsetSumDef_7 (aux_sym_6783 m) (g.β * Real.exp (i₀ * g.η) / (r α * wd)) d
      · rw [if_pos (eL.mpr (aux_sym_3783.mpr h_step_33797)), if_pos (aux_sym_3783.mpr h_step_33797)]
        by_cases hP : auxDef_1323 (aux_sym_6783 m) (2 ^ h) a < logFinsetSumDef_7 (aux_sym_6783 m) (μ / (r α * wd)) d
        · rw [if_pos (aux_sym_2418.mpr hP)]
          simp only [NNReal.coe_one]
          nlinarith [h_step_22291.1, h_step_22291.2]
        · rw [if_neg (mt aux_sym_2418.mp hP), aux_eq_zero_lem_601 hA h_step_54887 (not_lt.mp hP)]
          simp only [NNReal.coe_one]
          norm_num
      · rw [if_neg (fun h' => h_step_33797 (aux_sym_3783.mp (eL.mp h'))), if_neg (mt aux_sym_3783.mp h_step_33797)]
        by_cases hP : auxDef_1323 (aux_sym_6783 m) (2 ^ h) a < logFinsetSumDef_7 (aux_sym_6783 m) (μ / (r α * wd)) d
        · rw [if_pos (aux_sym_2418.mpr hP)]
          simp only [NNReal.coe_zero]
          nlinarith [h_step_22291.1, h_step_22291.2]
        · rw [if_neg (mt aux_sym_2418.mp hP), aux_eq_zero_lem_601 hA h_step_54887 (not_lt.mp hP)]
          simp
  · push Not at h_step_3850
    rw [aux_eq_zero_lem_343 _ (fun i hi => of_exp_lem_11 hi h_step_3850), if_neg (not_le.mpr h_step_3850),
      zero_mul, zero_add, Finset.sum_eq_zero]
    · rw [← hW, eq_zero_of_exp_lem_5 hT α.isLt h_step_3850 d, zero_div, aux_eq_zero_lem_645]
      simp
    · intro i hi
      rw [Set.indicator_of_notMem (of_exp_lem_11 (Finset.mem_Ico.mp hi).2 h_step_3850), zero_mul]

end

end aux_sym_9833
