module

public import Proofs.Measure.MeasureTendstoNhdsLe11
public import Proofs.Measure.MeasureDetPrimeNe2
import Proofs.Topology.TendstoEventuallyNhds20

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028

open aux_sym_10020
namespace AuxStruct10
variable {R : AuxNs6363} (S : AuxStruct10 R)
abbrev aux_sym_122 := ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F
def aux_sym_7087 (w w' : S.aux_sym_122) : Prop := (fun p => dist (w p) (w' p)) =o[R.filterComapDef] fun p => (S.lam p.1 : ℝ)
variable {S} {x z : S.X} {w w' w'' : S.aux_sym_122}

private theorem aux_lem_13643 (c : ℝ) : (fun _ => c) =o[R.filterComapDef] fun p => (S.lam p.1 : ℝ) := by
  exact isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp
    ((AuxNs2793.aux_sym_9372 S).comp R.tendsto_filter_lem_3)))
private theorem of_eventually_dist_lem_2 {e : ℕ × Nat.Primes → ℝ} (he : e =o[R.filterComapDef] fun p => (S.lam p.1 : ℝ))
    (h : ∀ᶠ p in R.filterComapDef, dist (w p) (w' p) ≤ e p) : S.aux_sym_7087 w w' := by
  refine (IsBigO.of_bound' (h.mono fun p hp => ?_)).trans_isLittleO he
  rw [Real.norm_of_nonneg dist_nonneg]
  exact hp.trans (Real.le_norm_self _)
private theorem tendsto_nhds_lem_23 {a b e : ℕ × Nat.Primes → ℝ} {c : ℝ}
    (he : e =o[R.filterComapDef] fun p => (S.lam p.1 : ℝ))
    (h : ∀ p, |a p - b p| ≤ e p) (ha : Tendsto (fun p => a p / S.lam p.1) R.filterComapDef (𝓝 c)) :
    Tendsto (fun p => b p / S.lam p.1) R.filterComapDef (𝓝 c) := by
  have hd : (fun p => a p - b p) =o[R.filterComapDef] fun p => (S.lam p.1 : ℝ) :=
    (IsBigO.of_bound' (.of_forall fun p => (h p).trans (Real.le_norm_self _))).trans_isLittleO he
  simpa [sub_div] using ha.sub hd.tendsto_div_nhds_zero
theorem aux_sym_7087.symm (h : S.aux_sym_7087 w w') : S.aux_sym_7087 w' w := by
  unfold aux_sym_7087 at *
  simpa only [dist_comm] using h
theorem aux_sym_7087.trans (h : S.aux_sym_7087 w w') (h' : S.aux_sym_7087 w' w'') : S.aux_sym_7087 w w'' := by
  exact of_eventually_dist_lem_2 (IsLittleO.add h h') (.of_forall fun p => dist_triangle _ _ _)
theorem of_eventually_lem_2 (h : ∀ᶠ p in R.filterComapDef, w p = w' p) : S.aux_sym_7087 w w' := by
  exact of_eventually_dist_lem_2 (aux_lem_13643 0) (h.mono fun p hp => by simp [hp])
theorem aux_lem_22726 {y} (h : S.aux_sym_96 y x.1) : S.aux_sym_22 x fun p => S.A.auxDef_6224 p.2 (y p.1) := by
  exact ⟨y, h, (aux_lem_13643 0).congr_left fun p => (dist_self _).symm⟩
theorem aux_sym_22.aux_sym_3679 (h : S.aux_sym_22 x w) (h' : S.aux_sym_22 x w') : S.aux_sym_7087 w w' := by
  obtain ⟨y, hy, hn⟩ := h
  obtain ⟨y₀, h₀, hn'⟩ := h'
  have lim : Tendsto (fun i => dist (y i) (y₀ i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
    simpa only [dist_self] using aux_sym_96.tendsto_nhds_lem_268 hy h₀
  refine aux_sym_7087.trans (aux_sym_7087.symm (w := fun p => S.A.auxDef_6224 p.2 (y p.1)) hn) (aux_sym_7087.trans (of_eventually_dist_lem_2
    ((AuxNs2793.filter_of_tendsto_nhds_lem S lim).comp_tendsto R.tendsto_filter_lem_3) (.of_forall fun p => ?_)) hn')
  simpa using (aux_sym_279.aux_lem_20003 p.2).dist_le_mul (y p.1) (y₀ p.1)
theorem aux_sym_22.congr (h : S.aux_sym_22 x w) (e : S.aux_sym_7087 w w') : S.aux_sym_22 x w' := by
  obtain ⟨y, hy, hn⟩ := h
  exact ⟨y, hy, aux_sym_7087.trans (w := fun p => S.A.auxDef_6224 p.2 (y p.1)) hn e⟩
theorem eventually_dist_le_of_filter_lem {y y' : ℕ → S.A.M.F} {ρ : ℕ → ℕ}
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.AuxNs1526 (y i) ∧ S.A.AuxNs1526 (y' i) ∧ aux_sym_10033.AuxNs2652 (y i) (ρ i) ∧
      aux_sym_10033.AuxNs2652 (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3) :
    ∀ᶠ p in R.filterComapDef, S.A.aux_sym_139 p.2 (y p.1) (y' p.1) ≤ 1 / R.J p.1 ^ 2 ∧
      dist (S.A.auxDef_6224 p.2 (y p.1 ⊞₂ y' p.1))
        (S.A.auxDef_6224 p.2 (y p.1) ⊞₂ S.A.auxDef_6224 p.2 (y' p.1)) ≤ 1 := by
  have hc := S.hA.nonneg
  have h_step_6964 := (AuxNs6363.tendsto_filter_lem_9 (R := R)).eventually_ge_atTop (8 + 2 * S.c₀)
  refine ((R.eventually_le_of_filter_log_lem _ (.of_forall fun i P => aux_sym_279.aux_le_lem_7000 P (y i) (y' i))
    ((h.and h_step_6964).mono fun i ⟨⟨aux_sym_10730, h_step_11047, hy, hy', h1, hρ, hD, hD'⟩, aux_sym_5952⟩ s => ?_)).and
    (R.tendsto_filter_lem_3.eventually (h.and h_step_6964))).mono
      fun p ⟨hp, ⟨aux_sym_10730, h_step_11047, hy, hy', _, hρ, _⟩, aux_sym_5952⟩ => ⟨hp, ?_⟩
  · have box := S.hA.box _ _ 1 _ one_pos (by exact_mod_cast h1) aux_sym_10730 h_step_11047 (aux_iff_lem_984.2 hy)
      (aux_iff_lem_984.2 hy')
    have := (S.d.log_lem_53 one_pos aux_sym_10730 h_step_11047 (aux_iff_lem_984.2 hy)
      (aux_iff_lem_984.2 hy')).sum_le_tsum s fun P _ =>
        mul_nonneg (Real.log_natCast_nonneg _) (aux_sym_279.aux_le_lem_7000 P _ _)
    have := mul_le_mul_of_nonneg_left (Real.log_le_self (x := 2 * ρ i / 1) (by positivity))
      (mul_nonneg hc (Nat.cast_nonneg (ρ i)))
    have h3 := pow_nonneg (by linarith : 0 ≤ R.J i) 3
    simp only [AuxNs273.logSumDef_11] at box
    beta_reduce
    simp only [mul_comm (S.A.aux_sym_139 _ _ _)]
    linarith [S.d.aux_sym_3481 (aux_sym_10730.box h_step_11047), mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Nat.cast_nonneg _) hρ 2) hc, mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith :
      1 ≤ R.J i) (by norm_num : 2 ≤ 3)) hc, mul_le_mul_of_nonneg_right aux_sym_5952 h3]
  · refine (sq_le_one_iff₀ dist_nonneg).1 ((S.d.dist_le_lem_179 one_pos aux_sym_10730 h_step_11047 (aux_iff_lem_984.2 hy)
      (aux_iff_lem_984.2 hy') p.2).1.trans ?_)
    have hcol := aux_sym_279.aux_le_lem_7000 p.2 (y p.1) (y' p.1)
    beta_reduce at hp
    rw [le_div_iff₀ (by nlinarith)] at hp
    nlinarith [mul_nonneg hcol (by linarith : 0 ≤ R.J p.1)]
private theorem eventually_filter_le_lem_115 {f : ℕ → ℝ} (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have aux_sym_5952 := AuxNs6363.tendsto_filter_lem_9 (R := R)
  filter_upwards [hC,
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp aux_sym_5952).eventually_ge_atTop C,
    aux_sym_5952.eventually_gt_atTop 0] with i hi hb h0
  have h1 := Real.rpow_nonneg h0.le (1 / 10 : ℝ)
  have e : R.J i ^ (9 / 10 : ℝ) * R.J i ^ (1 / 10 : ℝ) = R.J i := by
    rw [← Real.rpow_add h0]; norm_num
  replace hb : C ≤ R.J i ^ (9 / 10 : ℝ) := hb
  rw [Real.norm_of_nonneg h1] at hi
  linarith [Real.le_norm_self (f i), mul_le_mul_of_nonneg_right hb h1]
private theorem aux_sym_7570.aux_sym_33 {y} (h : S.aux_sym_7570 y) :
    ∀ᶠ i in (R.U : Filter ℕ), S.d.D (y i) ≤ R.J i ^ 3 := by
  obtain ⟨C, hC⟩ := h.height.bound
  filter_upwards [hC, eventually_filter_le_lem_115 ((AuxNs2793.filter_lem_14 S).const_mul_left (max C 1)),
    AuxNs2793.aux_le_lem_4201 R] with i hi hl aux_sym_5952
  have hm := (le_mul_of_one_le_left (Nat.cast_nonneg _) (le_max_right C 1)).trans hl
  have h_step_35628 : 0 ≤ R.J i := by linarith
  rw [norm_mul, norm_pow, Real.norm_natCast, Real.norm_of_nonneg h_step_35628] at hi
  have h0 : (0 : ℝ) ≤ S.lam i := Nat.cast_nonneg _
  nlinarith [(Real.le_norm_self (S.d.D (y i))).trans hi, le_max_left C 1, mul_nonneg h0 h_step_35628,
    mul_nonneg (mul_nonneg h0 h0) h_step_35628, sq_nonneg (R.J i)]
theorem aux_sym_22.box (h : S.aux_sym_22 x w) (h' : S.aux_sym_22 z w') : S.aux_sym_22 (x ⊞ z) fun p => w p ⊞₂ w' p := by
  obtain ⟨y, hy, hn⟩ := h
  obtain ⟨y', hy', hn'⟩ := h'
  obtain ⟨ρ, aux_sym_5829, hρ⟩ := hy.1.range
  obtain ⟨ρ', aux_sym_10838, h_step_39170⟩ := hy'.1.range
  have of_le : ∀ {u : S.A.M.F} {r r' : ℕ}, aux_sym_10033.AuxNs2652 u r → r ≤ r' → aux_sym_10033.AuxNs2652 u r' :=
    fun {u r r'} hu hr => ⟨hu.1, top_unique (hu.2.1 ▸ u.anti (by simpa using hr)),
      le_bot_iff.1 (hu.2.2 ▸ u.anti (by simpa using hr))⟩
  refine ⟨_, (aux_sym_96.box hy hy').1, of_eventually_dist_lem_2 ((aux_lem_13643 1).add (hn.add hn'))
    ((eventually_dist_le_of_filter_lem (ρ := fun i => ρ i + ρ' i + 1) ?_).mono fun p hp =>
      (dist_triangle _ _ _).trans (add_le_add hp.2 (aux_sym_10020.dist_lem_19 _ _ _ _)))⟩
  filter_upwards [eventually_filter_le_lem_115 ((hρ.add h_step_39170).add (AuxNs2793.filter_lem_28 R 1)),
    aux_sym_7570.aux_sym_33 hy.1, aux_sym_7570.aux_sym_33 hy'.1] with i hi hD hD'
  exact ⟨hy.1.fin i, hy'.1.fin i, of_le (aux_sym_5829 i) (by omega), of_le (aux_sym_10838 i) (by omega), by omega,
    by push_cast; linarith, hD, hD'⟩
theorem aux_sym_22.smul (h : S.aux_sym_22 x w) (t : ℝ≥0) : S.aux_sym_22 (t • x) fun p => t • w p := by
  obtain ⟨y, hy, hn⟩ := h
  obtain ⟨y', hy', -, aux_sym_3679, -⟩ := aux_sym_96.smul hy t
  exact ⟨y', hy', of_eventually_dist_lem_2 ((aux_lem_13643 2).add (hn.const_mul_left t)) (.of_forall fun p =>
    (dist_triangle _ (S.A.auxDef_6224 p.2 (t • y p.1)) _).trans (add_le_add
      (((aux_sym_279.aux_lem_20003 p.2).dist_le_mul _ _).trans (by simpa using aux_sym_3679 p.1))
      (le_of_eq (by rw [aux_sym_279.eq_of_nnreal_lem_449, aux_sym_10020.dist_eq_of_nnreal_lem]))))⟩
theorem aux_sym_22.aux_sym_192 (h : S.aux_sym_22 x w) (g : aux_sym_7646) : S.aux_sym_22 (g • x) fun p => g p.1 • w p := by
  obtain ⟨y, hy, hn⟩ := h
  refine ⟨_, (aux_sym_96.aux_sym_192 hy g).1, hn.congr_left fun p => ?_⟩
  simp only [AuxStruct53.aux_eq_lem_22, aux_sym_279.aux_lem_31005]
  exact (((S.A.res p.2).aux_lem_11934 (g p.1)).dist_eq _ _).symm
theorem aux_sym_2057 : S.aux_sym_22 0 fun _ => 0 := by
  have h0 : ∀ P, S.A.auxDef_6224 P 0 = 0 := fun P => aux_sym_6440.aux_eq_zero_lem_473 _ _ _
  exact ⟨fun _ => 0, aux_lem_22072, (aux_lem_13643 0).congr_left fun p => by simp [h0]⟩
private theorem aux_lem_22442 {y} (h : S.aux_sym_96 y x.1) :
    Tendsto (fun p => aux_sym_10020.aux_sym_2804 (S.A.auxDef_6224 p.2 (y p.1)) / S.lam p.1) R.filterComapDef (𝓝 (aux_sym_2804 x)) :=
  ((aux_sym_96.tendsto_nhds_lem_254 h).1.comp R.tendsto_filter_lem_3).congr fun p => by
    simp only [Function.comp_apply, aux_sym_279.aux_eq_lem_7953]
private theorem aux_sym_96.tendsto_nhds_lem_271 {y y'} (h : S.aux_sym_96 y x.1) (h' : S.aux_sym_96 y' z.1) :
    Tendsto (fun p =>
    dist (S.A.auxDef_6224 p.2 (y p.1)) (S.A.auxDef_6224 p.2 (y' p.1)) / S.lam p.1) R.filterComapDef (𝓝 (dist x z)) := by
  obtain ⟨w, hw, hn⟩ := aux_sym_22.box (aux_lem_22726 h) (aux_lem_22726 h')
  have lim := ((((aux_lem_22442 h).pow 2).const_mul 2).add (((aux_lem_22442 h').pow 2).const_mul 2)).sub
    ((tendsto_nhds_lem_23 hn (fun p => by unfold aux_sym_10020.aux_sym_2804; exact abs_dist_sub_le _ _ _) (aux_lem_22442 hw)
    (b := fun p => aux_sym_10020.aux_sym_2804 (S.A.auxDef_6224 p.2 (y p.1) ⊞₂ S.A.auxDef_6224 p.2 (y' p.1)))).pow 2) |>.sqrt
  rw [show 2 * aux_sym_2804 x ^ 2 + 2 * aux_sym_2804 z ^ 2 - aux_sym_2804 (x ⊞ z) ^ 2 = dist x z ^ 2 by
    rw [AuxNs4291.aux_sym_9005, AuxNs4291.aux_sym_9005, AuxNs4291.aux_sym_9005, AuxNs4291.fld_2006, AuxNs4291.aux_sym_4449]; ring,
    Real.sqrt_sq dist_nonneg] at lim
  refine lim.congr fun p => ?_
  rw [← Real.sqrt_sq (div_nonneg dist_nonneg (Nat.cast_nonneg (S.lam p.1)))]
  simp only [div_pow, aux_sym_10020.dist_lem, aux_sym_10020.aux_eq_lem_15214]
  ring_nf
theorem aux_sym_22.tendsto_nhds_lem_268 (h : S.aux_sym_22 x w) (h' : S.aux_sym_22 z w') :
    Tendsto (fun p => dist (w p) (w' p) / S.lam p.1) R.filterComapDef (𝓝 (dist x z)) := by
  obtain ⟨y, hy, hn⟩ := h
  obtain ⟨y', hy', hn'⟩ := h'
  refine tendsto_nhds_lem_23 (hn.add hn') (fun p => ?_) (aux_sym_96.tendsto_nhds_lem_271 hy hy')
  beta_reduce
  rw [← Real.dist_eq]
  exact dist_dist_dist_le _ _ _ _
theorem aux_sym_22.tendsto_nhds_lem_254 (h : S.aux_sym_22 x w) :
    Tendsto (fun p => aux_sym_10020.aux_sym_2804 (w p) / S.lam p.1) R.filterComapDef (𝓝 (aux_sym_2804 x)) := by
  obtain ⟨y, hy, hn⟩ := h
  refine tendsto_nhds_lem_23 hn (fun p => ?_) (aux_lem_22442 hy)
  beta_reduce
  exact abs_dist_sub_le _ _ _
theorem aux_sym_22.tendsto_nhds_lem_260 (h : S.aux_sym_22 x w) (h' : S.aux_sym_22 z w') :
    Tendsto (fun p => aux_sym_10020.aux_sym_6129 (w p) (w' p) / (S.lam p.1 : ℝ) ^ 2) R.filterComapDef (𝓝 (aux_sym_6129 x z)) := by
  have lim := ((h.tendsto_nhds_lem_254.pow 2).add (h'.tendsto_nhds_lem_254.pow 2)).sub
    ((h.tendsto_nhds_lem_268 h').pow 2) |>.div_const 2
  rw [← AuxNs4291.aux_sym_4277] at lim
  refine lim.congr fun p => ?_
  simp only [aux_sym_10020.aux_sym_6129, div_pow]
  ring
theorem aux_sym_22.aux_lem_392 (h : S.aux_sym_22 x w) (h' : S.aux_sym_22 z w) : x = z := by
  have lim := h.tendsto_nhds_lem_268 h'
  simp only [dist_self, zero_div] at lim
  exact dist_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds lim).symm
end AuxStruct10

end aux_sym_4249.AuxNs1028
