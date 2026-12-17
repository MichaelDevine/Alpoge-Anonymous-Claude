module
public import Proofs.Measure.MeasureFilterExp10
import Proofs.Topology.PrimeFilterDistEqZero2
import Proofs.Topology.CoprimeTendstoEventuallyLe

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028

open aux_sym_10020
namespace AuxStruct10
variable {R : AuxNs6363} (S : AuxStruct10 R)
theorem sum_le_lem_315 {ι : Type} [Fintype ι] (𝔭 : ι → aux_sym_360) (p : ∀ a, (S.aux_sym_195 (𝔭 a)).B) (x z : S.X)
    (h : ∀ a, (𝔭 a).AuxNs149 R) (hd : Pairwise fun a a' => (𝔭 a).AuxNs5081 R (𝔭 a')) :
    (-S.D x + ∑ a, (𝔭 a).depth R * (S.aux_sym_195 _).aux_sym_5047 x (p a)) + (-S.D z + ∑ a, (𝔭 a).depth R * (S.aux_sym_195 _).aux_sym_5047 z (p a)) ≤
      -S.D (x ⊞ z) + ∑ a, (𝔭 a).depth R * (S.aux_sym_195 _).aux_sym_5047 (x ⊞ z) (p a) := by
  have key := sum_le_lem_258 h hd p x z
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at key
  linarith

theorem aux_sym_1373 (Ps : ℕ → Finset ℕ) (x y : S.X) (e : ℝ) (hP : ∀ i, ∀ P ∈ Ps i, P.Prime)
    (h : (aux_sym_360.fin fun i => ∏ P ∈ Ps i, P).AuxNs149 R) (he : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) →
      dist ((S.aux_sym_195 (.fin P)).ν x) ((S.aux_sym_195 (.fin P)).ν y) ≤ e) :
    dist ((S.aux_sym_195 (.fin fun i => ∏ P ∈ Ps i, P)).ν x) ((S.aux_sym_195 (.fin fun i => ∏ P ∈ Ps i, P)).ν y) ≤ e := by
  obtain ⟨P, h_step_32599, hle⟩ := S.eventually_filter_le_lem_21 h (fun i => prod_mem_of_prime_finset_lem_2 (hP i)) x y
  refine hle.trans (he P ?_)
  filter_upwards [h_step_32599] with i hi
  rwa [Nat.primeFactors_prod (hP i)] at hi

private theorem tendsto_eventually_le_lem_5 {v : ℕ → ℕ} (aux_sym_6589 : R.AuxNs408 (aux_sym_2745 v)) {x z x' z' : S.X} {y w y' w' : ℕ → S.A.M.F}
    (hy : S.aux_sym_96 y x.1) (hw : S.aux_sym_96 w z.1) (hy' : S.aux_sym_96 y' x'.1) (hw' : S.aux_sym_96 w' z'.1) :
    ∃ f : ℕ → ℝ, Tendsto f (R.U : Filter ℕ) (𝓝 ((aux_sym_360.fin v).depth R * (dist x x' * aux_sym_2804 z + aux_sym_2804 x' * dist z z'))) ∧
      ∀ᶠ i in (R.U : Filter ℕ), S.A.aux_sym_5421 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i) -
        S.A.aux_sym_5421 (v i) (y' i) (w' i) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ f i := by
  have aux_sym_5417 : Tendsto (fun i => Real.log (v i) / R.J i) (R.U : Filter ℕ) (𝓝 ((aux_sym_360.fin v).depth R)) :=
    aux_sym_6589.tendsto_filter_lem_8.1
  refine ⟨_, aux_sym_5417.mul (((aux_sym_96.tendsto_nhds_lem_155 hy hy').mul (aux_sym_96.tendsto_nhds_lem_240 hw)).add
    ((aux_sym_96.tendsto_nhds_lem_240 hy').mul (aux_sym_96.tendsto_nhds_lem_155 hw hw'))), ?_⟩
  filter_upwards [S.eventually_filter_le_lem_83] with i hi
  have hl : (S.lam i : ℝ) ≠ 0 := by linarith [hi.1]
  have aux_sym_5952 : R.J i ≠ 0 := by linarith [hi.2]
  have h := S.A.dist_log_le_lem_9 (v i) (y i) (y' i) (w i) (w' i)
  rw [Int.cast_natCast, Nat.abs_cast] at h
  rw [← sub_div, div_le_iff₀ (mul_pos (pow_pos (by linarith [hi.1]) 2) (by linarith [hi.2]))]
  refine h.trans (le_of_eq ?_)
  field_simp

theorem tendsto_nhds_lem_163 {v : ℕ → ℕ} (aux_sym_6589 : R.AuxNs408 (aux_sym_2745 v)) {x z : S.X} {y y'} (h : S.aux_sym_96 y x.1) (h' : S.aux_sym_96 y' z.1) :
    Tendsto (fun i => S.A.aux_sym_5421 (v i) (y i) (y' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.aux_sym_1616 v x z)) := by
  have hr := S.aux_lem_28598 x
  have hr' := S.aux_lem_28598 z
  have h0 : S.aux_sym_96 (fun _ => 0) (0 : S.X).1 := S.aux_lem_22072
  obtain ⟨f₁, t₁, b₁⟩ := tendsto_eventually_le_lem_5 S aux_sym_6589 hr hr' h0 h0
  obtain ⟨f₂, t₂, b₂⟩ := tendsto_eventually_le_lem_5 S aux_sym_6589 h0 h0 hr hr'
  obtain ⟨C₁, hC₁⟩ : ∃ C, ∀ᶠ i in (R.U : Filter ℕ), f₁ i ≤ C :=
    ⟨_, (t₁.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C, ∀ᶠ i in (R.U : Filter ℕ), f₂ i ≤ C :=
    ⟨_, (t₂.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le⟩
  have hlim : Tendsto (fun i => S.A.aux_sym_5421 (v i) (S.rep x i) (S.rep z i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.aux_sym_1616 v x z)) := by
    refine AuxNs6363.tendsto_nhds_of_eventually_lem (C := max C₁ C₂) ?_
    filter_upwards [b₁, b₂, hC₁, hC₂] with i h1 h2 h3 h4
    simp only [aux_sym_279.aux_eq_zero_lem_172, zero_div, sub_zero, zero_sub] at h1 h2
    exact abs_le.2 ⟨by linarith [le_max_right C₁ C₂], by linarith [le_max_left C₁ C₂]⟩
  obtain ⟨f₃, t₃, b₃⟩ := tendsto_eventually_le_lem_5 S aux_sym_6589 h h' hr hr'
  obtain ⟨f₄, t₄, b₄⟩ := tendsto_eventually_le_lem_5 S aux_sym_6589 hr hr' h h'
  simp only [dist_self, zero_mul, mul_zero, add_zero] at t₃ t₄
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [sub_zero] using hlim.sub t₄)
    (by simpa only [add_zero] using hlim.add t₃) ?_ ?_
  · filter_upwards [b₄] with i hi
    linarith
  · filter_upwards [b₃] with i hi
    linarith

theorem aux_sym_2190 (v) (y z y' z' : S.X) (aux_sym_6589 : R.AuxNs408 (aux_sym_2745 v)) : S.aux_sym_1616 v y z - S.aux_sym_1616 v y' z' ≤
    (aux_sym_360.fin v).depth R * (dist y y' * aux_sym_2804 z + aux_sym_2804 y' * dist z z') := by
  obtain ⟨f, hf, hb⟩ := tendsto_eventually_le_lem_5 S aux_sym_6589 (S.aux_lem_28598 y) (S.aux_lem_28598 z) (S.aux_lem_28598 y') (S.aux_lem_28598 z')
  exact le_of_tendsto_of_tendsto ((S.tendsto_nhds_lem_163 aux_sym_6589 (S.aux_lem_28598 y) (S.aux_lem_28598 z)).sub
    (S.tendsto_nhds_lem_163 aux_sym_6589 (S.aux_lem_28598 y') (S.aux_lem_28598 z'))) hf hb

theorem aux_sym_1886 (v v' u : ℕ → ℕ) (r : ℕ) (y z : S.X) (e : ∀ i, v i = v' i * u i ^ r) (hu : (aux_sym_360.fin u).AuxNs149 R)
    (hd : (aux_sym_360.fin v').depth R = 0) (aux_sym_6589 : R.AuxNs408 (aux_sym_2745 v')) (h0 : ∀ᶠ i in (R.U : Filter ℕ), v' i ≠ 0) :
    S.aux_sym_1616 v y z = (aux_sym_360.fin u).depth R * (S.aux_sym_195 _).aux_sym_5047 y ((S.aux_sym_195 (.fin u)).ν ((r : ℝ≥0) • z)) := by
  have h_step_52497 := S.aux_lem_28598 y
  have hu2 : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i := hu.1
  obtain ⟨w, hw, -, h_step_42453, -⟩ := aux_sym_96.smul (S.aux_lem_28598 z) (r : ℝ≥0)
  have hL := S.aux_lem_26901 hu
  obtain ⟨aux_sym_7917, hν⟩ := hL.fld_893 ((r : ℝ≥0) • z) w hw
  have h_step_19984 := hL.tendsto_fld y (S.rep y) _ h_step_52497 aux_sym_7917
  rw [← hν] at h_step_19984
  have h_step_9445 := S.tendsto_nhds_of_log_lem_2 hu (f := fun i => S.A.aux_sym_5421 (u i) (S.rep y i) (w i)) (h_step_19984.congr' (by
    filter_upwards [hu2] with i hi
    have aux_sym_8036 : ((u i : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (show u i ≠ 0 by omega)
    rw [aux_sym_279.sum_eq_of_finset_lem_24 aux_sym_8036 _ _ (aux_decl_429 (u i)) fun ℓ hℓ =>
      aux_iff_lem_51.2 (Nat.mem_primeFactors.2 ⟨ℓ.2, Int.natCast_dvd_natCast.1 hℓ, by omega⟩)]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [aux_sym_279.logNnrealDef, padicValInt.of_nat, ← Nat.factorization_def _ ℓ.2]))
  have t₁ : Tendsto (fun i => Real.log (v' i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
    have := aux_sym_6589.tendsto_filter_lem_8.1
    rwa [show R.aux_decl_53 (fun i => Real.log (v' i : ℝ)) = 0 from hd] at this
  have t₂ : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 ((aux_sym_360.fin u).depth R)) :=
    hu.tendsto_nhds_lem_22
  have aux_sym_5630 := aux_sym_96.tendsto_nhds_lem_240 h_step_52497
  have aux_sym_3795 := aux_sym_96.tendsto_nhds_lem_240 (S.aux_lem_28598 z)
  have aux_sym_7125 : Tendsto (fun i => dist (w i) ((r : ℝ≥0) • S.rep z i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    squeeze_zero (fun _ => by positivity) (fun i => div_le_div_of_nonneg_right (h_step_42453 i) (Nat.cast_nonneg _))
      (tendsto_const_nhds.div_atTop S.tendsto_filter_lem_11)
  have hb := (t₁.mul (aux_sym_5630.mul aux_sym_3795)).add (t₂.mul (aux_sym_5630.mul aux_sym_7125))
  rw [zero_mul, mul_zero, mul_zero, add_zero] at hb
  have hdiff : Tendsto (fun i => S.A.aux_sym_5421 (v i) (S.rep y i) (S.rep z i) / ((S.lam i : ℝ) ^ 2 * R.J i) -
      S.A.aux_sym_5421 (u i) (S.rep y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hu2, h0, S.eventually_filter_le_lem_83] with i hi aux_sym_10642 hs
    have hl : (S.lam i : ℝ) ≠ 0 := by linarith [hs.1]
    have aux_sym_5952 : R.J i ≠ 0 := by linarith [hs.2]
    have hpos : (0 : ℝ) < (S.lam i : ℝ) ^ 2 * R.J i := mul_pos (by positivity) (by linarith [hs.2])
    have key := S.A.dist_log_le_lem_13 (v' := v' i) (u := u i) (by exact_mod_cast aux_sym_10642)
      (by exact_mod_cast (show u i ≠ 0 by omega)) r (S.rep y i) (S.rep z i) (w i)
    rw [Int.cast_natCast, Int.cast_natCast, Nat.abs_cast, Nat.abs_cast] at key
    rw [e i, Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    push_cast
    refine key.trans (le_of_eq ?_)
    field_simp
  have hsum := h_step_9445.add hdiff
  rw [add_zero] at hsum
  exact (hsum.congr fun i => by ring).limUnder_eq

theorem aux_sym_4441 (v) (y z : S.X) (hd : (aux_sym_360.fin v).depth R = 0) (aux_sym_6589 : R.AuxNs408 (aux_sym_2745 v)) : S.aux_sym_1616 v y z = 0 := by
  have h0 : S.aux_sym_1616 v 0 z = 0 := tendsto_nhds_unique (S.tendsto_nhds_lem_163 aux_sym_6589 (x := 0) S.aux_lem_22072 (S.aux_lem_28598 z))
    (by simpa only [aux_sym_279.aux_eq_zero_lem_172, zero_div] using tendsto_const_nhds)
  have h1 := S.aux_sym_2190 v y z 0 z aux_sym_6589
  have h2 := S.aux_sym_2190 v 0 z y z aux_sym_6589
  rw [hd, zero_mul] at h1 h2
  linarith

private theorem eventually_filter_le_lem_45 :
    ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ 2 ≤ u₀ R i ∧
      R.J i ≤ Real.log (u₀ R i) ∧ Real.log (u₀ R i) ≤ R.J i + 1 := by
  filter_upwards [R.hU (R.aux_sym_5952.eventually_ge_atTop 1)] with i hi
  have hle : Real.exp (R.J i) ≤ (u₀ R i : ℝ) := Nat.le_ceil _
  have hlt : (u₀ R i : ℝ) < Real.exp (R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have h1 := Real.add_one_le_exp (R.J i)
  have h2 : Real.exp (R.J i) + 1 ≤ Real.exp (R.J i + 1) := by
    rw [Real.exp_add]; nlinarith [Real.add_one_le_exp (1 : ℝ)]
  refine ⟨hi, by exact_mod_cast (show (2 : ℝ) ≤ u₀ R i by linarith), ?_, ?_⟩
  · simpa using Real.log_le_log (Real.exp_pos _) hle
  · simpa using Real.log_le_log (by linarith) (hlt.le.trans h2)

theorem aux_eq_lem_10881 : (aux_sym_360.inf (u₀ R)).AuxNs149 R ∧ (aux_sym_360.inf (u₀ R)).depth R = 1 := by
  have aux_sym_5952 : Tendsto (fun i => (R.J i)⁻¹) (R.U : Filter ℕ) (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp R.aux_sym_5952).mono_left R.hU
  have h_step_30186 : (aux_sym_360.inf (u₀ R)).depth R = 1 := by
    refine AuxNs6363.aux_eq_lem_283 (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa using aux_sym_5952.const_add (1 : ℝ)) ?_ ?_) <;>
      filter_upwards [eventually_filter_le_lem_45] with i hi <;> simp only [aux_sym_360.u]
    · rw [le_div_iff₀ (by linarith [hi.1])]; linarith [hi.2.2.1]
    · rw [div_le_iff₀ (by linarith [hi.1]), add_mul, one_mul, inv_mul_cancel₀ (by linarith [hi.1])]
      linarith [hi.2.2.2]
  refine ⟨⟨?_, ⟨2, ?_⟩, fun _ _ => by rw [h_step_30186]; exact one_pos⟩, h_step_30186⟩ <;>
    filter_upwards [eventually_filter_le_lem_45] with i hi
  · exact hi.2.1
  · have hpos : (0 : ℝ) < u₀ R i := Nat.cast_pos.2 (by omega)
    have := (Real.log_le_iff_le_exp hpos).1 (show Real.log (u₀ R i) ≤ 2 * R.J i by linarith)
    simpa [aux_sym_360.u] using this

variable {a c : ℕ → ℕ} (hac : ∀ i, 0 < a i ∧ a i ≤ c i) (hc : R.AuxNs408 (aux_sym_2745 c))
include hac hc

private theorem tendsto_nhds_le_lem_9 :
    Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ) (𝓝 (R.aux_decl_53 fun i => Real.log (c i / a i))) ∧
      0 ≤ R.aux_decl_53 fun i => Real.log (c i / a i) := by
  obtain ⟨C, hC⟩ := hc
  have aux_sym_7917 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (c i / a i) / R.J i ∧ Real.log (c i / a i) / R.J i ≤ C := by
    filter_upwards [hC, R.hU (R.aux_sym_5952.eventually_gt_atTop 0)] with i hi aux_sym_5952
    have ha : (1 : ℝ) ≤ a i := by exact_mod_cast (hac i).1
    have h_step_51276 : (a i : ℝ) ≤ c i := by exact_mod_cast (hac i).2
    have hc1 : (0 : ℝ) < c i := by linarith
    refine ⟨div_nonneg (Real.log_nonneg ((one_le_div (by linarith)).2 h_step_51276)) aux_sym_5952.le, (div_le_iff₀ aux_sym_5952).2 ?_⟩
    calc Real.log (c i / a i) ≤ Real.log (c i) := Real.log_le_log (by positivity) (div_le_self hc1.le ha)
      _ ≤ C * R.J i := (Real.log_le_log hc1 (by simpa using hi)).trans_eq (Real.log_exp _)
  have ht := AuxNs6363.tendsto_nhds_of_eventually_lem (aux_sym_7917.mono fun i hi => abs_le.2 ⟨by linarith [hi.1], hi.2⟩)
  exact ⟨ht, ge_of_tendsto ht (aux_sym_7917.mono fun i hi => hi.1)⟩

omit hc in
private theorem tendsto_nhds_of_log_lem {u : ℕ → ℕ} (hu : (aux_sym_360.inf u).AuxNs149 R) {ξ : ℝ≥0}
    (hlim : Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ) (𝓝 (ξ * (aux_sym_360.inf u).depth R)))
    {x z : S.X} {w w' : ℕ → S.A.M.F} {ρ ρ' : ℕ → ℕ} {C : ℝ} (hw : S.aux_sym_96 w x.1) (hw' : S.aux_sym_96 w' z.1)
    (aux_sym_9320 : ∀ᶠ i in (R.U : Filter ℕ), aux_sym_10033.AuxNs2652 (w i) (ρ i) ∧ aux_sym_10033.AuxNs2652 (w' i) (ρ' i) ∧
      (ρ i : ℝ) ≤ C * S.lam i ∧ (ρ' i : ℝ) ≤ C * S.lam i) :
    Tendsto (fun i => S.d.aux_sym_8246 (w i) (w' i) (ρ i) (ρ' i) ((c i : ℚ) / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((aux_sym_360.inf u).depth R * (S.aux_sym_195 (.inf u)).aux_sym_5047 x ((S.aux_sym_195 (.inf u)).ν (ξ • z)))) := by
  have hpos : 0 < (aux_sym_360.inf u).depth R := hu.2.2 u rfl
  have h_step_28292 : Tendsto (fun i => Real.log |(((c i : ℚ) / a i : ℚ) : ℝ)| / Real.log (u i))
      (R.U : Filter ℕ) (𝓝 (ξ : ℝ)) := by
    have := hlim.div hu.tendsto_nhds_lem_22 hpos.ne'
    rw [mul_div_cancel_right₀ _ hpos.ne'] at this
    refine this.congr' ?_
    filter_upwards [R.hU (R.aux_sym_5952.eventually_gt_atTop 0)] with i aux_sym_5952
    have hq : |(((c i : ℚ) / a i : ℚ) : ℝ)| = (c i : ℝ) / a i := by
      push_cast; exact abs_of_nonneg (by positivity)
    simp only [Pi.div_apply, hq, div_div_div_cancel_right₀ aux_sym_5952.ne']
    rfl
  have aux_sym_3753 : ∀ᶠ i in (R.U : Filter ℕ), aux_sym_10033.AuxNs2652 (w i) (ρ i) ∧ aux_sym_10033.AuxNs2652 (w' i) (ρ' i) ∧
      (ρ i : ℝ) ≤ C * S.lam i ∧ (ρ' i : ℝ) ≤ C * S.lam i ∧ 1 ≤ |((c i : ℚ) / a i)| := by
    filter_upwards [aux_sym_9320] with i h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ((one_le_div (by exact_mod_cast (hac i).1)).2
      (by exact_mod_cast (hac i).2)).trans (le_abs_self _)⟩
  refine S.tendsto_nhds_of_log_lem_2 hu (f := fun i => S.d.aux_sym_8246 (w i) (w' i) (ρ i) (ρ' i) ((c i : ℚ) / a i))
    (((S.aux_lem_29949 hu).aux_sym_8246 x z w w' ρ ρ' C (fun i => (c i : ℚ) / a i) ξ hw hw' aux_sym_3753 h_step_28292).congr fun i => ?_)
  show _ / _ = _ / _
  rw [mul_comm]
  rfl

theorem tendsto_nhds_of_eventually_lem_12 {x z : S.X} {y y'} {ρ ρ' : ℕ → ℕ} {e : ℝ} (h : S.aux_sym_96 y x.1) (h' : S.aux_sym_96 y' z.1)
    (hρ : ∀ᶠ i in (R.U : Filter ℕ), aux_sym_10033.AuxNs2652 (y i) (ρ i) ∧ aux_sym_10033.AuxNs2652 (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ e * S.lam i ∧
      (ρ' i : ℝ) ≤ e * S.lam i) :
    Tendsto (fun i => S.d.aux_sym_8246 (y i) (y' i) (ρ i) (ρ' i) (c i / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.aux_sym_10956 a c x z)) := by
  obtain ⟨-, hs0⟩ := tendsto_nhds_le_lem_9 hac hc
  obtain ⟨h_step_22970, hd₀⟩ := aux_eq_lem_10881 (R := R)
  have := tendsto_nhds_of_log_lem S hac h_step_22970 (ξ := (R.aux_decl_53 fun i => Real.log (c i / a i)).toNNReal)
    (by rw [hd₀, mul_one, Real.coe_toNNReal _ hs0]; exact (tendsto_nhds_le_lem_9 hac hc).1) h h' hρ
  rwa [hd₀, one_mul] at this

theorem aux_sym_8821 (u : ℕ → ℕ) (ξ : ℝ≥0) (y z : S.X) (hu : (aux_sym_360.inf u).AuxNs149 R)
    (hξ : R.aux_decl_53 (fun i => Real.log (c i / a i)) = ξ * (aux_sym_360.inf u).depth R) :
    S.aux_sym_10956 a c y z = (aux_sym_360.inf u).depth R * (S.aux_sym_195 _).aux_sym_5047 y ((S.aux_sym_195 (.inf u)).ν (ξ • z)) := by
  obtain ⟨hs, hs0⟩ := tendsto_nhds_le_lem_9 hac hc
  obtain ⟨h_step_22970, hd₀⟩ := aux_eq_lem_10881 (R := R)
  set s := R.aux_decl_53 fun i => Real.log (c i / a i)
  have h_step_23054 (A : ℝ≥0) : (S.aux_sym_195 (.inf (u₀ R))).aux_sym_5047 (S.aux_decl_133 A y)
      ((S.aux_sym_195 (.inf (u₀ R))).ν (s.toNNReal • S.aux_decl_133 A z)) =
      (aux_sym_360.inf u).depth R * (S.aux_sym_195 (.inf u)).aux_sym_5047 (S.aux_decl_133 A y) ((S.aux_sym_195 (.inf u)).ν (ξ • S.aux_decl_133 A z)) := by
    obtain ⟨w, hw, -, hwl⟩ := eq_of_nnreal_lem_100 (mem_of_nnreal_lem_7 A y) (Nat.le_ceil (2 * A))
    obtain ⟨w', hw', -, h_step_44282⟩ := eq_of_nnreal_lem_100 (mem_of_nnreal_lem_7 A z) (Nat.le_ceil (2 * A))
    have aux_sym_9320 : ∀ᶠ i in (R.U : Filter ℕ),
        aux_sym_10033.AuxNs2652 (w i) (⌈2 * A⌉₊ * S.lam i) ∧ aux_sym_10033.AuxNs2652 (w' i) (⌈2 * A⌉₊ * S.lam i) ∧
          ((⌈2 * A⌉₊ * S.lam i : ℕ) : ℝ) ≤ (⌈2 * A⌉₊ : ℝ) * S.lam i ∧
          ((⌈2 * A⌉₊ * S.lam i : ℕ) : ℝ) ≤ (⌈2 * A⌉₊ : ℝ) * S.lam i :=
      Eventually.of_forall fun i => ⟨hwl i, h_step_44282 i, by push_cast; rfl, by push_cast; rfl⟩
    have := tendsto_nhds_unique
      (tendsto_nhds_of_log_lem S hac h_step_22970 (by rwa [hd₀, mul_one, Real.coe_toNNReal _ hs0]) hw hw' aux_sym_9320)
      (tendsto_nhds_of_log_lem S hac hu (by rwa [← hξ]) hw hw' aux_sym_9320)
    rwa [hd₀, one_mul] at this
  have hl := (S.aux_sym_8186 h_step_22970).tendsto_nhds_of_nnreal_lem s.toNNReal y z
  simp only [h_step_23054] at hl
  exact tendsto_nhds_unique hl (((S.aux_sym_8186 hu).tendsto_nhds_of_nnreal_lem ξ y z).const_mul _)
end AuxStruct10

end aux_sym_4249.AuxNs1028
