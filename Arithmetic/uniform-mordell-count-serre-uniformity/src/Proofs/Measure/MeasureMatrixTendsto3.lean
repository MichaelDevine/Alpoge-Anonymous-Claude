module

public import Proofs.Measure.MeasureIntegralTendstoLe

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
  obtain ⟨l, aux_sym_9527, hU, hb⟩ := aux_lem_713 (d := d) R 𝔘 hl (c := c)
    (fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2⟩) hx
  have aux_sym_10069 : R.C.toAuxStruct262.aux_sym_10069 (R.U l) = (ξ • aux_sym_205 𝔘 lam z).aux_sym_181 := hU ▸ (aux_sym_195 R 𝔘).aux_eq_lem_679 _
  have hz : A.AuxNs3690 lam c z := aux_lem_27663 fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2.1⟩
  refine (tendsto_nhds_mem_lem_7 R 𝔘 hl aux_sym_9527 (c := c) (fun J => ⟨(h J).1, (h J).2.2.1, (h J).2.2.2.2.1⟩) _
    (by rw [aux_sym_10069, hU]; exact (aux_sym_195 R 𝔘).aux_eq_lem_4658 _) (aux_sym_10069 ▸ tendsto_nhds_of_nnreal_lem_6 𝔘 hl hz hx)).congr fun J => ?_
  simp only [hb J _ ((h J).1.2 _), AuxNs273.aux_sym_8246]

theorem finset_card_le_of_matrix_lem {ι : Type} [Fintype ι] {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ} (h₀ : A.AuxNs457 S₀)
    (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {y z : A.M.F} {r : ℕ} (hr : 1 ≤ r) (aux_sym_10730 : A.AuxNs1526 y) (aux_sym_403 : A.AuxNs1526 z)
    (hy : aux_sym_10033.AuxNs2652 y r) (hz : aux_sym_10033.AuxNs2652 z r) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.aux_decl_785 S₀ t (y.step i) + ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.aux_decl_785 S₀ t (z.step i) -
        d.logSumDef_11 y z - 24 * aux_sym_9945 r * (4 * Fintype.card ι) ≤
      ∑ i ∈ Finset.Ioc (-((r + r : ℕ) : ℤ)) (r + r : ℕ), d.aux_decl_785 S₀ t ((y ⊞₂ z).step i) := by
  have merge := d.aux_decl_418 one_pos (Nat.one_le_cast.2 hr) aux_sym_10730 aux_sym_403 (aux_iff_lem_984.2 hy) (aux_iff_lem_984.2 hz)
    (fun U => d.aux_decl_785 S₀ t U + d.deg U) (by rw [d.aux_eq_zero_lem_503 h₀, d.aux_lem_32774, add_zero]) (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) (4 * Fintype.card ι) (by positivity)
    fun _ _ => d.log_card_le_lem_114 h₀ ht
  have D : ∀ {w : A.M.F} {r : ℕ}, aux_sym_10033.AuxNs2652 w r → d.D w = -∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.deg (w.step i) :=
    fun hw => by rw [AuxNs273.D, hw.integral_lem_8 _ d.aux_lem_32774 d.aux_eq_zero_lem_858]
  simp only [div_one, Nat.floor_natCast, one_mul, mul_one, Finset.sum_add_distrib] at merge
  rw [AuxNs273.logSumDef_11, D hy, D hz, D (hy.aux_lem_26659 hz), aux_sym_9945, Nat.cast_add, ← two_mul]
  linarith

theorem le_of_eventually_filter_lem_15 (hl : AuxNs1035 σ lam) (hc : 1 ≤ c) (hy : A.AuxNs3690 lam c y) (hz : A.AuxNs3690 lam c z) {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.logSumDef_11 (y J) (z J) ≤ κ * (lam J * σ.u J))
    {n : R.C.X} (hn : n ∈ aux_decl_252 R) (h0 : R.C.toAuxStruct262.aux_sym_10069 n.pt.1 = 0) :
    (aux_sym_195 R 𝔘).b (aux_sym_205 𝔘 lam y) n + (aux_sym_195 R 𝔘).b (aux_sym_205 𝔘 lam z) n - κ ≤
      (aux_sym_195 R 𝔘).b (aux_sym_205 𝔘 lam y ⊞₂ aux_sym_205 𝔘 lam z) n := by
  obtain ⟨l, aux_sym_9527, hU⟩ := hn
  rw [hU] at h0
  have lim : ∀ {c : ℕ} {w : ℕ → A.M.F} {r : ℕ → ℕ}, (∀ J, r J = c * lam J) → A.AuxNs3690 lam c w → Tendsto (fun J =>
      (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), d.aux_decl_785 (l.S J) (l.t J) ((w J).step i)) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((aux_sym_195 R 𝔘).b (aux_sym_205 𝔘 lam w) n)) := fun hr hw => by
    simpa only [h0, zero_mul, mul_zero, sub_zero] using tendsto_nhds_mem_lem_5 R 𝔘 hl aux_sym_9527
      (fun J => ⟨(hw J).1, hr J ▸ (hw J).2, (hr J).le⟩) n (by rw [h0, aux_sym_223.aux_eq_lem_845 (R.mem l), hU])
  have err : Tendsto (fun J => 96 * c * (l.m J * Real.log (2 * (c * lam J : ℕ))) / σ.u J) σ.𝒰 (𝓝 0) := by
    refine (AuxNs4239.AuxNs322.add l.rank (AuxNs4239.AuxNs322.aux_lem_188 hl.le c)).tendsto_nhds_lem_10 (C := 96 * c) ?_
    filter_upwards [hl.aux_sym_356] with J aux_sym_5952
    have one : (1 : ℝ) ≤ (c * lam J : ℕ) := Nat.one_le_cast.2 (Nat.mul_pos hc (Nat.pos_of_ne_zero aux_sym_5952))
    have m₀ : (0 : ℝ) ≤ l.m J := Nat.cast_nonneg _
    have log : 0 ≤ Real.log (2 * (c * lam J : ℕ)) := Real.log_nonneg (by linarith)
    rw [abs_of_nonneg (by positivity), aux_sym_9945, Nat.cast_add, ← one_mul (Real.log _)]
    gcongr <;> linarith
  have left := (((lim (fun _ => rfl) hy).add (lim (fun _ => rfl) hz)).sub_const κ).sub err
  rw [sub_zero] at left
  rw [← aux_sym_9150 𝔘 hl hy hz]
  refine le_of_tendsto_of_tendsto left (lim (r := fun J => c * lam J + c * lam J) (fun _ => (add_mul ..).symm)
    (hy.box hz)) ?_
  filter_upwards [h, hl.aux_sym_356, aux_sym_9527.eventually_filter_eq_lem_33, σ.eventually_filter_lt_lem_2] with J hκ aux_sym_5952 top hu
  have pos : (0 : ℝ) < lam J := by positivity
  have step := finset_card_le_of_matrix_lem (d := d) (l.word J) top (Nat.mul_pos hc (Nat.pos_of_ne_zero aux_sym_5952)) (hy J).1 (hz J).1
    (hy J).2 (hz J).2
  have e : 96 * c * (l.m J * Real.log (2 * (c * lam J : ℕ))) / σ.u J =
      24 * aux_sym_9945 (c * lam J) * (4 * Fintype.card (Fin (l.m J))) / (lam J * σ.u J) := by
    rw [aux_sym_9945, Fintype.card_fin, Nat.cast_mul]
    field_simp
    ring
  rw [e, ← mul_div_cancel_right₀ κ (mul_pos pos hu).ne', ← add_div, ← sub_div, ← sub_div]
  gcongr
  linarith

theorem le_of_eventually_filter_lem (hl : AuxNs1035 σ lam) (hy : A.AuxNs3690 lam c y) (hz : A.AuxNs3690 lam c z) {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.logSumDef_11 (y J) (z J) ≤ κ * (lam J * σ.u J))
    (n) (hn : n ∈ (aux_sym_195 R 𝔘).B) (h0 : (aux_sym_195 R 𝔘).aux_sym_10069 n = 0) :
    (aux_sym_195 R 𝔘).b (aux_sym_205 𝔘 lam y) n + (aux_sym_195 R 𝔘).b (aux_sym_205 𝔘 lam z) n - κ ≤
      (aux_sym_195 R 𝔘).b (aux_sym_205 𝔘 lam y ⊞₂ aux_sym_205 𝔘 lam z) n := by
  obtain ⟨a, ha, lim⟩ := mem_closure_iff_seq_limit.1 (aux_eq_zero_lem_1394 R hn h0)
  have cont : ∀ w, Tendsto (fun i => (aux_sym_195 R 𝔘).b w (a i)) atTop (𝓝 ((aux_sym_195 R 𝔘).b w n)) := fun w => by
    have aux_sym_3679 := (tendsto_iff_dist_tendsto_zero.1 lim).const_mul (2 * aux_sym_2804 w)
    rw [mul_zero] at aux_sym_3679
    exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun i => (aux_sym_195 R 𝔘).dist_le_lem_147 w (ha i).2 h0) aux_sym_3679)
  exact le_of_tendsto_of_tendsto' (((cont _).add (cont _)).sub_const κ) (cont _) fun i => le_of_eventually_filter_lem_15 R 𝔘 hl
    (Nat.le_add_left 1 c) (hy.aux_sym_224 (Nat.le_add_right c 1)) (hz.aux_sym_224 (Nat.le_add_right c 1)) h (ha i).1 (ha i).2

end AuxNs2098
end aux_sym_4249
