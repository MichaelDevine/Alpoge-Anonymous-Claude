module

public import Proofs.Measure.MeasureTendstoNhdsEq
public import Proofs.Measure.MeasureDetPrimeNe
import Proofs.Topology.TendstoEventuallyNhds2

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

private theorem tendsto_filter_lem_7 : Tendsto (fun p => (S.lam p.1 : ℝ)) R.filterComapDef atTop := (AuxNs2793.aux_sym_9372 S).comp R.tendsto_filter_lem_3
private theorem aux_lem_13643 (c : ℝ) : (fun _ => c) =o[R.filterComapDef] fun p => (S.lam p.1 : ℝ) :=
  isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp tendsto_filter_lem_7))
private theorem of_eventually_dist_lem_2 {e : ℕ × Nat.Primes → ℝ} (he : e =o[R.filterComapDef] fun p => (S.lam p.1 : ℝ))
    (h : ∀ᶠ p in R.filterComapDef, dist (w p) (w' p) ≤ e p) : S.aux_sym_7087 w w' :=
  IsBigO.trans_isLittleO (.of_bound' (h.mono fun _ hp =>
    (Real.norm_of_nonneg dist_nonneg).trans_le (hp.trans (le_abs_self _)))) he
private theorem tendsto_nhds_lem_23 {a b e : ℕ × Nat.Primes → ℝ} {c : ℝ} (he : e =o[R.filterComapDef] fun p => (S.lam p.1 : ℝ))
    (h : ∀ p, |a p - b p| ≤ e p) (ha : Tendsto (fun p => a p / S.lam p.1) R.filterComapDef (𝓝 c)) :
    Tendsto (fun p => b p / S.lam p.1) R.filterComapDef (𝓝 c) := by
  refine ha.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) he.tendsto_div_nhds_zero)
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (h p) (Nat.cast_nonneg _)

theorem aux_sym_7087.symm (h : S.aux_sym_7087 w w') : S.aux_sym_7087 w' w := IsLittleO.congr_left h fun _ => dist_comm _ _
theorem aux_sym_7087.trans (h : S.aux_sym_7087 w w') (h' : S.aux_sym_7087 w' w'') : S.aux_sym_7087 w w'' :=
  of_eventually_dist_lem_2 (IsLittleO.add h h') (.of_forall fun _ => dist_triangle _ _ _)
theorem of_eventually_lem_2 (h : ∀ᶠ p in R.filterComapDef, w p = w' p) : S.aux_sym_7087 w w' :=
  of_eventually_dist_lem_2 (isLittleO_zero _ _) (h.mono fun _ hp => (dist_eq_zero.2 hp).le)
theorem aux_lem_22726 {y} (h : S.aux_sym_96 y x.1) : S.aux_sym_22 x fun p => S.A.auxDef_6224 p.2 (y p.1) :=
  ⟨y, h, of_eventually_lem_2 (.of_forall fun _ => rfl)⟩
private theorem aux_sym_22.aux_lem_33180 {y} (h : S.aux_sym_22 x w) (hy : S.aux_sym_96 y x.1) : S.aux_sym_7087 (fun p => S.A.auxDef_6224 p.2 (y p.1)) w := by
  obtain ⟨y', hy', e⟩ := h
  have close := AuxNs2793.filter_of_tendsto_nhds_lem S (dist_self x.1 ▸ aux_sym_96.tendsto_nhds_lem_268 hy hy')
  refine aux_sym_7087.trans (of_eventually_dist_lem_2 (close.comp_tendsto R.tendsto_filter_lem_3) (.of_forall fun p => ?_)) e
  simpa using (aux_sym_279.aux_lem_20003 p.2).dist_le_mul (y p.1) (y' p.1)
theorem aux_sym_22.aux_sym_3679 (h : S.aux_sym_22 x w) (h' : S.aux_sym_22 x w') : S.aux_sym_7087 w w' :=
  (h.aux_lem_33180 (S.aux_lem_28598 x)).symm.trans (h'.aux_lem_33180 (S.aux_lem_28598 x))
theorem aux_sym_22.congr (h : S.aux_sym_22 x w) (e : S.aux_sym_7087 w w') : S.aux_sym_22 x w' :=
  h.imp fun _ hy => ⟨hy.1, aux_sym_7087.trans hy.2 e⟩

private theorem sum_le_lem_211 {y y' : S.A.M.F} {ρ : ℕ} (aux_sym_10730 : S.A.AuxNs1526 y) (h_step_11047 : S.A.AuxNs1526 y') (hy : aux_sym_10033.AuxNs2652 y ρ)
    (hy' : aux_sym_10033.AuxNs2652 y' ρ) (hρ : 1 ≤ ρ) (s : Finset Nat.Primes) :
    ∑ P ∈ s, S.A.aux_sym_139 P y y' * Real.log P ≤ S.d.D y + S.d.D y' + 2 * S.c₀ * (ρ : ℝ) ^ 2 := by
  have one : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have aux_sym_5647 := aux_iff_lem_984.2 hy
  have h_step_49621 := aux_iff_lem_984.2 hy'
  have box := S.hA.box y y' 1 ρ one_pos one aux_sym_10730 h_step_11047 aux_sym_5647 h_step_49621
  have part := (S.d.log_lem_53 one_pos aux_sym_10730 h_step_11047 aux_sym_5647 h_step_49621).sum_le_tsum s fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (aux_sym_279.aux_le_lem_7000 ℓ y y')
  have log : Real.log (2 * ρ) ≤ 2 * ρ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have aux_sym_2476 := mul_le_mul_of_nonneg_left log (mul_nonneg S.hA.nonneg (by linarith : (0 : ℝ) ≤ ρ))
  simp only [AuxNs273.logSumDef_11, div_one] at box
  simp only [mul_comm _ (Real.log _)]
  linarith [S.d.aux_sym_3481 (aux_sym_10730.box h_step_11047)]
theorem eventually_dist_le_of_filter_lem {y y' : ℕ → S.A.M.F} {ρ : ℕ → ℕ}
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.AuxNs1526 (y i) ∧ S.A.AuxNs1526 (y' i) ∧ aux_sym_10033.AuxNs2652 (y i) (ρ i) ∧ aux_sym_10033.AuxNs2652 (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3) :
    ∀ᶠ p in R.filterComapDef, S.A.aux_sym_139 p.2 (y p.1) (y' p.1) ≤ 1 / R.J p.1 ^ 2 ∧
      dist (S.A.auxDef_6224 p.2 (y p.1 ⊞₂ y' p.1)) (S.A.auxDef_6224 p.2 (y p.1) ⊞₂ S.A.auxDef_6224 p.2 (y' p.1)) ≤ 1 := by
  have top := R.aux_sym_5952.mono_left R.hU
  have small := R.eventually_le_of_filter_log_lem (fun i P => S.A.aux_sym_139 P (y i) (y' i))
    (.of_forall fun i P => aux_sym_279.aux_le_lem_7000 P _ _) (by
      filter_upwards [h, top.eventually_ge_atTop 1, top.eventually_ge_atTop (2 + 2 * S.c₀)]
        with i ⟨aux_sym_10730, h_step_11047, hy, hy', one, range, hD, hD'⟩ h₁ h₂ s
      have sq : (ρ i : ℝ) ^ 2 ≤ R.J i ^ 3 :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) range 2).trans (pow_le_pow_right₀ h₁ (by norm_num))
      calc _ ≤ _ := sum_le_lem_211 aux_sym_10730 h_step_11047 hy hy' one s
        _ ≤ (2 + 2 * S.c₀) * R.J i ^ 3 := by linarith [mul_le_mul_of_nonneg_left sq S.hA.nonneg]
        _ ≤ R.J i * R.J i ^ 3 := by gcongr
        _ = R.J i ^ 4 := by ring)
  filter_upwards [small, R.tendsto_filter_lem_3.eventually h, R.tendsto_filter_lem_3.eventually (top.eventually_ge_atTop 8)]
    with p hp ⟨aux_sym_10730, h_step_11047, hy, hy', _, range, _⟩ aux_sym_7269
  refine ⟨hp, (sq_le_one_iff₀ dist_nonneg).1 ?_⟩
  calc _ ≤ _ := (S.d.dist_le_lem_179 one_pos aux_sym_10730 h_step_11047 (aux_iff_lem_984.2 hy) (aux_iff_lem_984.2 hy') p.2).1
    _ ≤ R.J p.1 * R.J p.1 * (1 / R.J p.1 ^ 2) := by
      gcongr
      exact aux_sym_279.aux_le_lem_7000 _ _ _
    _ = 1 := by field_simp

private theorem eventually_filter_le_lem_115 {f : ℕ → ℝ} (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have top := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).comp (R.aux_sym_5952.mono_left R.hU)
  filter_upwards [hC, top.eventually_ge_atTop C, AuxNs2793.aux_le_lem_4201 R] with i hi aux_sym_7269 one
  have pos : 0 ≤ R.J i ^ (1 / 10 : ℝ) := by positivity
  calc f i ≤ C * R.J i ^ (1 / 10 : ℝ) := (le_abs_self _).trans (Real.norm_of_nonneg pos ▸ hi)
    _ ≤ R.J i ^ (1 / 10 : ℝ) * R.J i ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_right aux_sym_7269 pos
    _ ≤ R.J i ^ (1 : ℝ) := by
      rw [← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)
    _ = R.J i := Real.rpow_one _
private theorem aux_sym_7570.aux_sym_33 {y} (h : S.aux_sym_7570 y) : ∀ᶠ i in (R.U : Filter ℕ), S.d.D (y i) ≤ R.J i ^ 3 := by
  obtain ⟨C, hC⟩ := h.height.bound
  filter_upwards [hC, eventually_filter_le_lem_115 (AuxNs2793.filter_lem_14 S), eventually_filter_le_lem_115 ((AuxNs2793.filter_lem_14 S).const_mul_left C),
    AuxNs2793.aux_le_lem_4201 R] with i hi h₁ h₂ one
  calc S.d.D (y i) ≤ C * S.lam i * (S.lam i * R.J i) := by
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i)] at hi
        exact (le_abs_self _).trans (hi.trans_eq (by ring))
    _ ≤ R.J i * (R.J i * R.J i) := mul_le_mul h₂ (by gcongr) (by positivity) (by positivity)
    _ = R.J i ^ 3 := by ring
private theorem aux_sym_7570.aux_lem_15416 {y y'} (h : S.aux_sym_7570 y) (h' : S.aux_sym_7570 y') : ∃ ρ : ℕ → ℕ,
    ∀ᶠ i in (R.U : Filter ℕ), S.A.AuxNs1526 (y i) ∧ S.A.AuxNs1526 (y' i) ∧ aux_sym_10033.AuxNs2652 (y i) (ρ i) ∧ aux_sym_10033.AuxNs2652 (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3 := by
  obtain ⟨ρ, aux_sym_5829, hρ⟩ := h.range
  obtain ⟨ρ', aux_sym_10838, h_step_39170⟩ := h'.range
  refine ⟨fun i => ρ i + ρ' i + 1, ?_⟩
  filter_upwards [eventually_filter_le_lem_115 ((hρ.add h_step_39170).add (AuxNs2793.filter_lem_28 R 1)), h.aux_sym_33, h'.aux_sym_33] with i hi hD hD'
  exact ⟨h.fin i, h'.fin i, (aux_sym_5829 i).mono (by omega), (aux_sym_10838 i).mono (by omega), by omega, by exact_mod_cast hi,
    hD, hD'⟩

theorem aux_sym_22.box (h : S.aux_sym_22 x w) (h' : S.aux_sym_22 z w') : S.aux_sym_22 (x ⊞ z) fun p => w p ⊞₂ w' p := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', e'⟩ := h'
  obtain ⟨ρ, hρ⟩ := aux_sym_7570.aux_lem_15416 hy.1 hy'.1
  refine ⟨_, (aux_sym_96.box hy hy').1, of_eventually_dist_lem_2 ((aux_lem_13643 1).add (e.add e')) ?_⟩
  exact (eventually_dist_le_of_filter_lem hρ).mono fun p hp => (dist_triangle _ _ _).trans (add_le_add hp.2 (dist_lem_19 _ _ _ _))
theorem aux_sym_22.smul (h : S.aux_sym_22 x w) (t : ℝ≥0) : S.aux_sym_22 (t • x) fun p => t • w p := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', -, close, -⟩ := aux_sym_96.smul hy t
  refine ⟨y', hy', of_eventually_dist_lem_2 ((aux_lem_13643 2).add (e.const_mul_left t)) (.of_forall fun p => ?_)⟩
  have short := (aux_sym_279.aux_lem_20003 p.2).dist_le_mul (y' p.1) (t • y p.1)
  rw [NNReal.coe_one, one_mul, aux_sym_279.eq_of_nnreal_lem_449] at short
  exact (dist_triangle _ _ _).trans (add_le_add (short.trans (close p.1)) (aux_sym_10020.dist_eq_of_nnreal_lem t _ _).le)
theorem aux_sym_22.aux_sym_192 (h : S.aux_sym_22 x w) (g : aux_sym_7646) : S.aux_sym_22 (g • x) fun p => g p.1 • w p := by
  obtain ⟨y, hy, e⟩ := h
  refine ⟨_, (aux_sym_96.aux_sym_192 hy g).1, e.congr_left fun p => ?_⟩
  rw [AuxStruct53.aux_eq_lem_22, aux_sym_279.aux_lem_31005]
  exact (((S.A.res p.2).aux_lem_11934 (g p.1)).dist_eq _ _).symm
theorem aux_sym_2057 : S.aux_sym_22 0 fun _ => 0 :=
  (aux_lem_22726 (x := 0) aux_lem_22072).congr (of_eventually_lem_2 (.of_forall fun p =>
    aux_iff_lem_479.1 ((aux_sym_279.aux_eq_lem_7953 p.2 0).trans aux_eq_zero_lem_2150)))

private theorem aux_sym_96.tendsto_nhds_lem_184 {y y'} (h : S.aux_sym_96 y x.1) (h' : S.aux_sym_96 y' z.1) : Tendsto (fun p =>
    aux_sym_10020.aux_sym_6129 (S.A.auxDef_6224 p.2 (y p.1)) (S.A.auxDef_6224 p.2 (y' p.1)) / (S.lam p.1 : ℝ) ^ 2) R.filterComapDef (𝓝 (aux_sym_6129 x z)) := by
  obtain ⟨ρ, hρ⟩ := aux_sym_7570.aux_lem_15416 h.1 h'.1
  have low := (aux_sym_96.tendsto_nhds_lem_260 h h').comp R.tendsto_filter_lem_3
  have top := (tendsto_pow_atTop two_ne_zero).comp (tendsto_filter_lem_7 (S := S))
  have high := low.add (tendsto_const_nhds (x := 4).div_atTop top)
  rw [add_zero] at high
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
    (.of_forall fun p => div_le_div_of_nonneg_right (aux_sym_279.aux_le_lem_2150 p.2 _ _) (sq_nonneg _)) ?_
  filter_upwards [eventually_dist_le_of_filter_lem hρ, R.tendsto_filter_lem_3.eventually hρ, R.tendsto_filter_lem_3.eventually (AuxNs2793.aux_le_lem_4201 R)]
    with p hp ⟨aux_sym_10730, h_step_11047, hy, hy', _, range, _⟩ one
  have gp := (S.d.dist_le_lem_179 one_pos aux_sym_10730 h_step_11047 (aux_iff_lem_984.2 hy) (aux_iff_lem_984.2 hy') p.2).2
  have small : ρ p.1 * S.A.aux_sym_139 p.2 (y p.1) (y' p.1) ≤ 1 :=
    calc _ ≤ R.J p.1 ^ 2 * (1 / R.J p.1 ^ 2) :=
          mul_le_mul (range.trans (le_self_pow₀ one two_ne_zero)) hp.1 (aux_sym_279.aux_le_lem_7000 _ _ _) (sq_nonneg _)
      _ = 1 := by field_simp
  simp only [Function.comp_apply, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
private theorem aux_sym_96.tendsto_nhds_lem_295 {y} (h : S.aux_sym_96 y x.1) :
    Tendsto (fun p => aux_sym_10020.aux_sym_2804 (S.A.auxDef_6224 p.2 (y p.1)) / S.lam p.1) R.filterComapDef (𝓝 (aux_sym_2804 x)) :=
  ((aux_sym_96.tendsto_nhds_lem_254 h).1.comp R.tendsto_filter_lem_3).congr fun p => by rw [aux_sym_279.aux_eq_lem_7953]; rfl
private theorem aux_sym_96.tendsto_nhds_lem_271 {y y'} (h : S.aux_sym_96 y x.1) (h' : S.aux_sym_96 y' z.1) : Tendsto (fun p =>
    dist (S.A.auxDef_6224 p.2 (y p.1)) (S.A.auxDef_6224 p.2 (y' p.1)) / S.lam p.1) R.filterComapDef (𝓝 (dist x z)) := by
  have sq := (((h.tendsto_nhds_lem_295.pow 2).add (h'.tendsto_nhds_lem_295.pow 2)).sub
    ((h.tendsto_nhds_lem_184 h').const_mul 2)).sqrt
  rw [AuxNs4291.aux_sym_9005, AuxNs4291.aux_sym_9005, ← AuxNs4291.aux_sym_4449, Real.sqrt_sq dist_nonneg] at sq
  refine sq.congr fun p => ?_
  rw [← Real.sqrt_sq (div_nonneg dist_nonneg (Nat.cast_nonneg _)), div_pow (dist _ _), dist_lem]
  congr 1
  ring

theorem aux_sym_22.tendsto_nhds_lem_268 (h : S.aux_sym_22 x w) (h' : S.aux_sym_22 z w') :
    Tendsto (fun p => dist (w p) (w' p) / S.lam p.1) R.filterComapDef (𝓝 (dist x z)) := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', e'⟩ := h'
  exact tendsto_nhds_lem_23 (e.add e') (fun p => dist_dist_dist_le _ _ _ _) (aux_sym_96.tendsto_nhds_lem_271 hy hy')
theorem aux_sym_22.tendsto_nhds_lem_254 (h : S.aux_sym_22 x w) : Tendsto (fun p => aux_sym_10020.aux_sym_2804 (w p) / S.lam p.1) R.filterComapDef (𝓝 (aux_sym_2804 x)) :=
  h.tendsto_nhds_lem_268 aux_sym_2057
theorem aux_sym_22.tendsto_nhds_lem_260 (h : S.aux_sym_22 x w) (h' : S.aux_sym_22 z w') :
    Tendsto (fun p => aux_sym_10020.aux_sym_6129 (w p) (w' p) / (S.lam p.1 : ℝ) ^ 2) R.filterComapDef (𝓝 (aux_sym_6129 x z)) := by
  rw [AuxNs4291.aux_sym_4277]
  refine ((((h.tendsto_nhds_lem_254.pow 2).add (h'.tendsto_nhds_lem_254.pow 2)).sub ((h.tendsto_nhds_lem_268 h').pow 2)).div_const 2).congr
    fun p => ?_
  rw [aux_sym_10020.aux_sym_6129]
  ring
theorem aux_sym_22.aux_lem_392 (h : S.aux_sym_22 x w) (h' : S.aux_sym_22 z w) : x = z :=
  dist_eq_zero.1 (tendsto_nhds_unique (h.tendsto_nhds_lem_268 h') (by simp))
end AuxStruct10

end aux_sym_4249.AuxNs1028
