module

public import Proofs.Measure.MeasureIntegralTendstoLe3

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace AuxNs2098
open aux_sym_279
variable {A : aux_sym_279} {σ : AuxNs4239} {d : AuxNs273 A} (R : (aux_sym_376 d σ).Real)
  {𝔏 : Type} [aux_sym_7861 𝔏] (𝔘 : aux_sym_7861.AuxNs398 σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
  {lam : ℕ → ℕ} {c : ℕ} {y z : ℕ → A.M.F}

theorem tendsto_nhds_of_log_lem (hl : AuxNs1035 σ lam) {r' r : ℕ → ℕ} {x : ℕ → ℚ} {ξ : ℝ≥0}
    (h : ∀ J, A.AuxNs1526 (y J) ∧ A.AuxNs1526 (z J) ∧ aux_sym_10033.AuxNs2652 (y J) (r' J) ∧ aux_sym_10033.AuxNs2652 (z J) (r J) ∧
      r' J ≤ c * lam J ∧ r J ≤ c * lam J ∧ 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    Tendsto (fun J => d.aux_sym_8246 (y J) (z J) (r' J) (r J) (x J) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((aux_sym_195 R 𝔘).b (aux_sym_205 𝔘 lam y) ((aux_sym_195 R 𝔘).aux_sym_344 (ξ • aux_sym_205 𝔘 lam z)))) := by
  have hz : A.AuxNs3690 lam c z := aux_lem_27663 fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2.1⟩
  obtain ⟨l, hf, hU, hb⟩ := aux_lem_713 R 𝔘 hl
    (fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2.1, (h J).2.2.2.2.2.2⟩) hx
  have aux_sym_6589 : R.C.toAuxStruct262.aux_sym_10069 (R.U l) = (ξ • aux_sym_205 𝔘 lam z).aux_sym_181 := by
    rw [hU]
    exact (aux_sym_195 R 𝔘).aux_eq_lem_679 _
  have hn : ((aux_sym_195 R 𝔘).aux_sym_344 (ξ • aux_sym_205 𝔘 lam z)).pt.1 =
      R.C.aux_sym_9569 (R.C.toAuxStruct262.aux_sym_10069 (R.U l)) (R.U l) := by
    rw [aux_sym_6589, hU]
    exact (aux_sym_195 R 𝔘).aux_eq_lem_4658 _
  refine (tendsto_nhds_mem_lem_7 R 𝔘 hl hf
    (fun J => ⟨(h J).1, (h J).2.2.1, (h J).2.2.2.2.1⟩) _ hn
    (aux_sym_6589 ▸ tendsto_nhds_of_nnreal_lem_6 𝔘 hl hz hx)).congr fun J => ?_
  rw [AuxNs273.aux_sym_8246]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [hb J _ ((h J).1.2 i)]
theorem finset_card_le_of_matrix_lem {ι : Type} [Fintype ι] {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ} (h₀ : A.AuxNs457 S₀)
    (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {y z : A.M.F} {r : ℕ} (hr : 1 ≤ r) (aux_sym_10730 : A.AuxNs1526 y)
    (aux_sym_403 : A.AuxNs1526 z)
    (hy : aux_sym_10033.AuxNs2652 y r) (hz : aux_sym_10033.AuxNs2652 z r) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.aux_decl_785 S₀ t (y.step i) +
          ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.aux_decl_785 S₀ t (z.step i) -
        d.logSumDef_11 y z - 24 * aux_sym_9945 r * (4 * Fintype.card ι) ≤
      ∑ i ∈ Finset.Ioc (-((r + r : ℕ) : ℤ)) (r + r : ℕ), d.aux_decl_785 S₀ t ((y ⊞₂ z).step i) := by
  have key := d.aux_decl_418 one_pos (by exact_mod_cast hr) aux_sym_10730 aux_sym_403 (aux_iff_lem_984.2 hy)
    (aux_iff_lem_984.2 hz)
    (fun U => d.aux_decl_785 S₀ t U + d.deg U) (by simp [d.aux_eq_zero_lem_503 h₀, d.aux_lem_32774]) (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) (4 * Fintype.card ι)
    (by positivity) fun S S' hS hS' => d.log_card_le_lem_114 h₀ ht hS hS'
  have e : (2 * (r : ℤ)) = ((r + r : ℕ) : ℤ) := by push_cast; ring
  simp only [div_one, Nat.floor_natCast, mul_one, one_mul, e, Finset.sum_add_distrib] at key
  simp only [AuxNs273.logSumDef_11, AuxNs273.D, aux_sym_9945, hy.integral_lem_8 (fun U => d.deg U) d.aux_lem_32774 d.aux_eq_zero_lem_858,
    hz.integral_lem_8 (fun U => d.deg U) d.aux_lem_32774 d.aux_eq_zero_lem_858,
    (hy.aux_lem_26659 hz).integral_lem_8 (fun U => d.deg U) d.aux_lem_32774 d.aux_eq_zero_lem_858]
  linarith
theorem le_of_eventually_filter_lem_15 (hl : AuxNs1035 σ lam) (hc : 1 ≤ c) (hy : A.AuxNs3690 lam c y) (hz : A.AuxNs3690 lam c z)
    {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.logSumDef_11 (y J) (z J) ≤ κ * (lam J * σ.u J))
    {n : R.C.X} (hn : n ∈ aux_decl_252 R) (h0 : R.C.toAuxStruct262.aux_sym_10069 n.pt.1 = 0) :
    (aux_sym_195 R 𝔘).b (aux_sym_205 𝔘 lam y) n + (aux_sym_195 R 𝔘).b (aux_sym_205 𝔘 lam z) n - κ ≤
      (aux_sym_195 R 𝔘).b (aux_sym_205 𝔘 lam y ⊞₂ aux_sym_205 𝔘 lam z) n := by
  obtain ⟨l, hf, hnl⟩ := hn
  have aux_sym_6589 : R.C.toAuxStruct262.aux_sym_10069 (R.U l) = 0 := hnl ▸ h0
  have aux_sym_2202 : n.pt.1 = R.C.aux_sym_9569 (R.C.toAuxStruct262.aux_sym_10069 (R.U l)) (R.U l) := by
    rw [aux_sym_6589, aux_sym_223.aux_eq_lem_845 (R.mem l)]
    exact hnl
  have L := fun {w : ℕ → A.M.F} {k : ℕ} (hw : A.AuxNs3690 lam k w) => tendsto_nhds_mem_lem_5 R 𝔘 hl hf
    (r := fun J => k * lam J) (fun J => ⟨(hw J).1, (hw J).2, le_rfl⟩) n aux_sym_2202
  have h_step_51721 := L (hy.box hz)
  rw [aux_sym_9150 𝔘 hl hy hz] at h_step_51721
  have hm : Tendsto (fun J => 24 * aux_sym_9945 (c * lam J) * (4 * (l.m J : ℝ)) / (lam J * σ.u J)) σ.𝒰
      (𝓝 0) := by
    refine (((AuxNs4239.AuxNs322.aux_lem_188 hl.le c).add l.rank).tendsto_nhds_lem_10 (C := 96) ?_).congr'
      (.of_forall fun J => div_div _ _ _)
    filter_upwards [hl.aux_sym_356] with J aux_sym_5952
    have := mul_le_mul (aux_lem_27594 (Nat.le_add_right (c * lam J) (l.m J)))
      (Nat.cast_le.2 (Nat.le_add_left (l.m J) (c * lam J))) (Nat.cast_nonneg _) (aux_le_lem_949 _)
    have h1 : (1 : ℝ) ≤ lam J := by exact_mod_cast Nat.one_le_iff_ne_zero.2 aux_sym_5952
    have g := aux_le_lem_949 (c * lam J)
    have aux_sym_6713 := mul_nonneg g (Nat.cast_nonneg (α := ℝ) (l.m J))
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (aux_sym_6713.trans this)]
  refine le_of_tendsto_of_tendsto
    (by simpa only [aux_sym_6589, zero_mul, mul_zero, sub_zero] using
      (((L hy).add (L hz)).sub_const κ).sub hm)
    (by simpa only [aux_sym_6589, zero_mul, mul_zero, sub_zero] using h_step_51721) ?_
  filter_upwards [h, hf.eventually_filter_eq_lem_33, hl.aux_sym_356, σ.eventually_filter_lt_lem_2] with J aux_sym_5952 top ne hu
  have box := finset_card_le_of_matrix_lem (d := d) (l.word J) top
    (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) ne))
    (hy J).1 (hz J).1 (hy J).2 (hz J).2
  rw [Fintype.card_fin, ← add_mul] at box
  have pos : 0 < (lam J : ℝ) * σ.u J := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero ne) hu
  rw [le_div_iff₀ pos, sub_mul, sub_mul, add_mul, div_mul_cancel₀ _ pos.ne',
    div_mul_cancel₀ _ pos.ne', div_mul_cancel₀ _ pos.ne']
  linarith
theorem le_of_eventually_filter_lem (hl : AuxNs1035 σ lam) (hy : A.AuxNs3690 lam c y) (hz : A.AuxNs3690 lam c z) {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.logSumDef_11 (y J) (z J) ≤ κ * (lam J * σ.u J))
    (n) (hn : n ∈ (aux_sym_195 R 𝔘).B) (h0 : (aux_sym_195 R 𝔘).aux_sym_10069 n = 0) :
    (aux_sym_195 R 𝔘).b (aux_sym_205 𝔘 lam y) n + (aux_sym_195 R 𝔘).b (aux_sym_205 𝔘 lam z) n - κ ≤
      (aux_sym_195 R 𝔘).b (aux_sym_205 𝔘 lam y ⊞₂ aux_sym_205 𝔘 lam z) n := by
  have aux_sym_4323 : ∀ w : aux_sym_6440 𝔏, ContinuousWithinAt (fun n => (aux_sym_195 R 𝔘).b w n)
      {x ∈ aux_decl_252 R | R.C.toAuxStruct262.aux_sym_10069 x.pt.1 = 0} n := fun w =>
    ((LipschitzOnWith.of_dist_le' (s := {x | (aux_sym_195 R 𝔘).aux_sym_10069 x = 0}) fun a ha a' ha' => by
      simpa only [(aux_sym_195 R 𝔘).aux_sym_1544, NNReal.coe_zero, zero_mul, sub_zero, Real.dist_eq] using
        ((aux_sym_195 R 𝔘).dist_nnreal_eq_zero_lem w (((0 : ℝ≥0) • w).aux_sym_366 0)).2.2.2.2 a a' ha ha').continuousOn
      n h0).mono fun x hx => hx.2
  exact ContinuousWithinAt.closure_le (aux_eq_zero_lem_1394 R hn h0)
    (((aux_sym_4323 _).add (aux_sym_4323 _)).sub continuousWithinAt_const) (aux_sym_4323 _) fun p hp =>
      le_of_eventually_filter_lem_15 R 𝔘 hl (Nat.le_add_left 1 c) (hy.aux_sym_224 c.le_succ) (hz.aux_sym_224 c.le_succ) h hp.1
        hp.2
end AuxNs2098
end aux_sym_4249
