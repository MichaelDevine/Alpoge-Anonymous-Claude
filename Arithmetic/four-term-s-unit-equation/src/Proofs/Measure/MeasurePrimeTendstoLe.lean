module

public import Proofs.Measure.MeasureFilterExp
import Proofs.Topology.PrimeFilterDistEqZero
import Proofs.Topology.TendstoEventuallyNhdsLe3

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
  have := sum_le_lem_258 h hd p x z
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at this
  linarith
theorem aux_sym_1373 (Ps : ℕ → Finset ℕ) (x y : S.X) (e : ℝ) (hP : ∀ i, ∀ P ∈ Ps i, P.Prime)
    (h : (aux_sym_360.fin fun i => ∏ P ∈ Ps i, P).AuxNs149 R) (he : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) →
      dist ((S.aux_sym_195 (.fin P)).ν x) ((S.aux_sym_195 (.fin P)).ν y) ≤ e) :
    dist ((S.aux_sym_195 (.fin fun i => ∏ P ∈ Ps i, P)).ν x) ((S.aux_sym_195 (.fin fun i => ∏ P ∈ Ps i, P)).ν y) ≤ e := by
  obtain ⟨P, mem, le⟩ := S.eventually_filter_le_lem_21 h (fun i => prod_mem_of_prime_finset_lem_2 (hP i)) x y
  exact le.trans (he P (mem.mono fun i hi => Nat.primeFactors_prod (hP i) ▸ hi))

private theorem tendsto_nhds_lem_75 {u : ℕ → ℕ} {p q : ℕ → ℝ} {d p₀ q₀ : ℝ}
    (hu : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 d))
    (hp : Tendsto (fun i => p i / S.lam i) (R.U : Filter ℕ) (𝓝 p₀))
    (hq : Tendsto (fun i => q i / S.lam i) (R.U : Filter ℕ) (𝓝 q₀)) :
    Tendsto (fun i => Real.log |((u i : ℤ) : ℝ)| * (p i * q i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (d * (p₀ * q₀))) :=
  (hu.mul (hp.mul hq)).congr fun i => by rw [Int.cast_natCast, Nat.abs_cast]; ring

private theorem aux_le_lem_5617 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i :=
  S.eventually_filter_le_lem_83.mono fun _ h => mul_nonneg (sq_nonneg _) (zero_le_one.trans h.2)

private theorem tendsto_eventually_le_lem_2 {v : ℕ → ℕ} (aux_sym_6589 : R.AuxNs408 (aux_sym_2745 v)) {x z x' z' : S.X} {y w y' w'}
    (hy : S.aux_sym_96 y x.1) (hw : S.aux_sym_96 w z.1) (hy' : S.aux_sym_96 y' x'.1) (hw' : S.aux_sym_96 w' z'.1) :
    ∃ f : ℕ → ℝ, Tendsto f (R.U : Filter ℕ) (𝓝 ((aux_sym_360.fin v).depth R * (dist x x' * aux_sym_2804 z + aux_sym_2804 x' * dist z z'))) ∧
      ∀ᶠ i in (R.U : Filter ℕ), S.A.aux_sym_5421 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i) -
        S.A.aux_sym_5421 (v i) (y' i) (w' i) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ f i := by
  rw [mul_add]
  refine ⟨_, (S.tendsto_nhds_lem_75 aux_sym_6589.tendsto_filter_lem_8.1 (hy.tendsto_nhds_lem_155 hy') hw.tendsto_nhds_lem_240).add
    (S.tendsto_nhds_lem_75 aux_sym_6589.tendsto_filter_lem_8.1 hy'.tendsto_nhds_lem_240 (hw.tendsto_nhds_lem_155 hw')), ?_⟩
  filter_upwards [S.aux_le_lem_5617] with i hi
  rw [← sub_div, ← add_div, ← mul_add]
  exact div_le_div_of_nonneg_right (aux_sym_279.dist_log_le_lem_9 _ _ _ _ _) hi

private theorem tendsto_eventually_le_lem_4 {v : ℕ → ℕ} (aux_sym_6589 : R.AuxNs408 (aux_sym_2745 v)) {x z : S.X} {y w}
    (hy : S.aux_sym_96 y x.1) (hw : S.aux_sym_96 w z.1) :
    ∃ f : ℕ → ℝ, Tendsto f (R.U : Filter ℕ) (𝓝 ((aux_sym_360.fin v).depth R * (aux_sym_2804 x * aux_sym_2804 z))) ∧
      ∀ᶠ i in (R.U : Filter ℕ), |S.A.aux_sym_5421 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i)| ≤ f i := by
  refine ⟨_, S.tendsto_nhds_lem_75 aux_sym_6589.tendsto_filter_lem_8.1 hy.tendsto_nhds_lem_240 hw.tendsto_nhds_lem_240, ?_⟩
  filter_upwards [S.aux_le_lem_5617] with i hi
  rw [abs_div, abs_of_nonneg hi]
  exact div_le_div_of_nonneg_right (aux_sym_279.log_le_lem_367 _ _ _) hi

private theorem tendsto_nhds_lem_267 {v : ℕ → ℕ} (aux_sym_6589 : R.AuxNs408 (aux_sym_2745 v)) {x z : S.X} {y w}
    (hy : S.aux_sym_96 y x.1) (hw : S.aux_sym_96 w z.1) :
    Tendsto (fun i => S.A.aux_sym_5421 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (aux_sym_10758 R.U fun i => S.A.aux_sym_5421 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i))) := by
  obtain ⟨f, lim, le⟩ := S.tendsto_eventually_le_lem_4 aux_sym_6589 hy hw
  refine tendsto_nhds_lem_109 R.U (C := (aux_sym_360.fin v).depth R * (aux_sym_2804 x * aux_sym_2804 z) + 1) ?_
  filter_upwards [le, lim.eventually_lt_const (lt_add_one _)] with i h₁ h₂ using h₁.trans h₂.le

theorem tendsto_nhds_lem_163 {v : ℕ → ℕ} (aux_sym_6589 : R.AuxNs408 (aux_sym_2745 v)) {x z : S.X} {y y'} (h : S.aux_sym_96 y x.1) (h' : S.aux_sym_96 y' z.1) :
    Tendsto (fun i => S.A.aux_sym_5421 (v i) (y i) (y' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.aux_sym_1616 v x z)) := by
  have lim := S.tendsto_nhds_lem_267 aux_sym_6589 h h'
  have h_step_16051 := S.tendsto_nhds_lem_267 aux_sym_6589 (S.aux_lem_28598 x) (S.aux_lem_28598 z)
  obtain ⟨f, hf, le⟩ := S.tendsto_eventually_le_lem_2 aux_sym_6589 h h' (S.aux_lem_28598 x) (S.aux_lem_28598 z)
  obtain ⟨g, hg, le'⟩ := S.tendsto_eventually_le_lem_2 aux_sym_6589 (S.aux_lem_28598 x) (S.aux_lem_28598 z) h h'
  simp only [dist_self, zero_mul, mul_zero, add_zero] at hf hg
  have up := le_of_tendsto_of_tendsto (lim.sub h_step_16051) hf le
  have low := le_of_tendsto_of_tendsto (h_step_16051.sub lim) hg le'
  exact lim.mono_right (le_of_eq (congrArg 𝓝 (le_antisymm (sub_nonpos.1 up) (sub_nonpos.1 low))))

private theorem aux_eq_lem_594 {u : ℕ → ℕ} (hu : (aux_sym_360.fin u).AuxNs149 R) (y z : S.X) :
    S.aux_sym_1616 u y z = (aux_sym_360.fin u).depth R * (S.aux_sym_195 _).aux_sym_5047 y ((S.aux_sym_195 (.fin u)).ν z) := by
  obtain ⟨b, e⟩ := (S.aux_lem_26901 hu).fld_893 z _ (S.aux_lem_28598 z)
  rw [e]
  refine aux_eq_lem_6276 ((S.tendsto_nhds_of_log_lem_2 hu ((S.aux_lem_26901 hu).tendsto_fld y _ _ (S.aux_lem_28598 y) b)).congr' ?_)
  filter_upwards [hu.1] with i hi
  have h0 : u i ≠ 0 := fun h => by simp [aux_sym_360.u, h] at hi
  rw [aux_sym_279.sum_eq_of_finset_lem_24 (Int.natCast_ne_zero.2 h0) _ _ (aux_decl_429 (u i)) fun ℓ hℓ =>
    aux_iff_lem_51.2 (Nat.mem_primeFactors.2 ⟨ℓ.2, Int.natCast_dvd_natCast.1 hℓ, h0⟩)]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [aux_sym_279.logNnrealDef, padicValInt.of_nat, Nat.factorization_def _ ℓ.2]

theorem aux_sym_1886 (v v' u : ℕ → ℕ) (r : ℕ) (y z : S.X) (e : ∀ i, v i = v' i * u i ^ r) (hu : (aux_sym_360.fin u).AuxNs149 R)
    (hd : (aux_sym_360.fin v').depth R = 0) (aux_sym_6589 : R.AuxNs408 (aux_sym_2745 v')) (h0 : ∀ᶠ i in (R.U : Filter ℕ), v' i ≠ 0) :
    S.aux_sym_1616 v y z = (aux_sym_360.fin u).depth R * (S.aux_sym_195 _).aux_sym_5047 y ((S.aux_sym_195 (.fin u)).ν ((r : ℝ≥0) • z)) := by
  obtain ⟨w, hw, -, aux_sym_3679, -⟩ := (S.aux_lem_28598 z).smul (r : ℝ≥0)
  have lim := S.tendsto_nhds_lem_163 hu.2.1 (z := (r : ℝ≥0) • z) (S.aux_lem_28598 y) hw
  have small : Tendsto (fun i => dist (w i) ((r : ℝ≥0) • S.rep z i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    squeeze_zero (fun i => by positivity) (fun i => div_le_div_of_nonneg_right (aux_sym_3679 i) (Nat.cast_nonneg _))
      (tendsto_const_nhds.div_atTop S.tendsto_filter_lem_11)
  have depth : Tendsto (fun i => Real.log (v' i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := hd ▸ aux_sym_6589.tendsto_filter_lem_8.1
  have err := (S.tendsto_nhds_lem_75 depth (S.aux_lem_28598 y).tendsto_nhds_lem_240 (S.aux_lem_28598 z).tendsto_nhds_lem_240).add
    (S.tendsto_nhds_lem_75 hu.tendsto_nhds_lem_22 (S.aux_lem_28598 y).tendsto_nhds_lem_240 small)
  simp only [zero_mul, mul_zero, add_zero] at err
  rw [← S.aux_eq_lem_594 hu]
  refine aux_eq_lem_6276 (lim.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ err))
  filter_upwards [S.aux_le_lem_5617, h0, hu.1] with i hi hv' hi₂
  have hu0 : u i ≠ 0 := fun h => by simp [aux_sym_360.u, h] at hi₂
  rw [dist_comm, Real.dist_eq, ← sub_div, ← add_div, abs_div, abs_of_nonneg hi, e, Nat.cast_mul, Nat.cast_pow]
  exact div_le_div_of_nonneg_right
    (aux_sym_279.dist_log_le_lem_13 (Int.natCast_ne_zero.2 hv') (Int.natCast_ne_zero.2 hu0) r _ _ _) hi
theorem aux_sym_4441 (v) (y z : S.X) (hd : (aux_sym_360.fin v).depth R = 0) (aux_sym_6589 : R.AuxNs408 (aux_sym_2745 v)) : S.aux_sym_1616 v y z = 0 := by
  obtain ⟨f, lim, le⟩ := S.tendsto_eventually_le_lem_4 aux_sym_6589 (S.aux_lem_28598 y) (S.aux_lem_28598 z)
  rw [hd, zero_mul] at lim
  exact aux_eq_lem_6276 (squeeze_zero_norm' le lim)
theorem aux_sym_2190 (v) (y z y' z' : S.X) (aux_sym_6589 : R.AuxNs408 (aux_sym_2745 v)) : S.aux_sym_1616 v y z - S.aux_sym_1616 v y' z' ≤
    (aux_sym_360.fin v).depth R * (dist y y' * aux_sym_2804 z + aux_sym_2804 y' * dist z z') := by
  obtain ⟨f, lim, le⟩ := S.tendsto_eventually_le_lem_2 aux_sym_6589 (S.aux_lem_28598 y) (S.aux_lem_28598 z) (S.aux_lem_28598 y') (S.aux_lem_28598 z')
  exact le_of_tendsto_of_tendsto ((S.tendsto_nhds_lem_163 aux_sym_6589 (S.aux_lem_28598 y) (S.aux_lem_28598 z)).sub
    (S.tendsto_nhds_lem_163 aux_sym_6589 (S.aux_lem_28598 y') (S.aux_lem_28598 z'))) lim le

private theorem exp_log_le_lem_5 {i : ℕ} (h : 1 ≤ R.J i) :
    2 ≤ u₀ R i ∧ R.J i ≤ Real.log (u₀ R i) ∧ (u₀ R i : ℝ) ≤ Real.exp (R.J i + 1) := by
  have low : Real.exp (R.J i) ≤ u₀ R i := Nat.le_ceil _
  have up : (u₀ R i : ℝ) < Real.exp (R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have two := Real.add_one_le_exp (R.J i)
  refine ⟨by exact_mod_cast (by linarith : (2 : ℝ) ≤ u₀ R i),
    (Real.le_log_iff_exp_le (by linarith)).2 low, ?_⟩
  rw [Real.exp_add]
  nlinarith [Real.add_one_le_exp (1 : ℝ)]

theorem aux_eq_lem_10881 : (aux_sym_360.inf (u₀ R)).AuxNs149 R ∧ (aux_sym_360.inf (u₀ R)).depth R = 1 := by
  have ev := R.tendsto_filter_lem_9.eventually_ge_atTop 1
  have depth : (aux_sym_360.inf (u₀ R)).depth R = 1 := by
    have up : Tendsto (fun i => 1 + 1 / R.J i) (R.U : Filter ℕ) (𝓝 1) := by
      simpa using (tendsto_const_nhds.div_atTop R.tendsto_filter_lem_9 (a := 1)).const_add 1
    refine AuxNs6363.aux_eq_lem_283 (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_)
    · filter_upwards [ev] with i hi using (one_le_div (by linarith)).2 (exp_log_le_lem_5 hi).2.1
    · filter_upwards [ev] with i hi
      obtain ⟨two, -, le⟩ := exp_log_le_lem_5 hi
      rw [one_add_div (by linarith)]
      exact div_le_div_of_nonneg_right
        ((Real.log_le_iff_le_exp (by exact_mod_cast two_pos.trans_le two)).2 le) (by linarith)
  refine ⟨⟨ev.mono fun i hi => (exp_log_le_lem_5 hi).1, ⟨2, ev.mono fun i hi => ?_⟩, fun _ _ => depth ▸ one_pos⟩, depth⟩
  rw [aux_sym_360.u, aux_sym_2745, Int.cast_natCast, Nat.abs_cast]
  exact (exp_log_le_lem_5 hi).2.2.trans (Real.exp_le_exp.2 (by linarith))

variable {a c : ℕ → ℕ} (hac : ∀ i, 0 < a i ∧ a i ≤ c i) (hc : R.AuxNs408 (aux_sym_2745 c))
include hac hc
omit hc in
private theorem aux_le_lem_4666 (i : ℕ) : (1 : ℚ) ≤ c i / a i :=
  (one_le_div (by exact_mod_cast (hac i).1)).2 (by exact_mod_cast (hac i).2)

private theorem tendsto_nhds_le_lem_9 : Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ)
    (𝓝 (R.aux_decl_53 fun i => Real.log (c i / a i))) ∧ 0 ≤ R.aux_decl_53 fun i => Real.log (c i / a i) := by
  have ev : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (c i / a i) / R.J i ∧
      Real.log (c i / a i) / R.J i ≤ Real.log (c i) / R.J i := by
    filter_upwards [R.tendsto_filter_lem_9.eventually_ge_atTop 0] with i hi
    have one : (1 : ℝ) ≤ c i / a i :=
      (one_le_div (by exact_mod_cast (hac i).1)).2 (by exact_mod_cast (hac i).2)
    exact ⟨div_nonneg (Real.log_nonneg one) hi, div_le_div_of_nonneg_right (Real.log_le_log (by linarith)
      (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (hac i).1))) hi⟩
  have lim : Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ)
      (𝓝 (R.aux_decl_53 fun i => Real.log (c i / a i))) := by
    refine AuxNs6363.tendsto_nhds_of_eventually_lem (C := R.aux_decl_53 (fun i => Real.log (c i)) + 1) ?_
    filter_upwards [ev, hc.tendsto_filter_lem_8.1.eventually_lt_const (lt_add_one _)] with i hi lt
    rw [abs_of_nonneg hi.1]
    exact hi.2.trans lt.le
  exact ⟨lim, ge_of_tendsto lim (ev.mono fun _ h => h.1)⟩

private theorem tendsto_nhds_of_log_lem {u : ℕ → ℕ} {ξ : ℝ≥0} (hu : (aux_sym_360.inf u).AuxNs149 R)
    (hξ : R.aux_decl_53 (fun i => Real.log (c i / a i)) = ξ * (aux_sym_360.inf u).depth R)
    {x z : S.X} {y y'} {ρ ρ' : ℕ → ℕ} {e : ℝ} (h : S.aux_sym_96 y x.1) (h' : S.aux_sym_96 y' z.1)
    (hρ : ∀ᶠ i in (R.U : Filter ℕ), aux_sym_10033.AuxNs2652 (y i) (ρ i) ∧ aux_sym_10033.AuxNs2652 (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ e * S.lam i ∧
      (ρ' i : ℝ) ≤ e * S.lam i) :
    Tendsto (fun i => S.d.aux_sym_8246 (y i) (y' i) (ρ i) (ρ' i) (c i / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((aux_sym_360.inf u).depth R * (S.aux_sym_195 _).aux_sym_5047 x ((S.aux_sym_195 (.inf u)).ν (ξ • z)))) := by
  have hd := hu.2.2 u rfl
  have ratio := (tendsto_nhds_le_lem_9 hac hc).1.div hu.tendsto_nhds_lem_22 hd.ne'
  rw [hξ, mul_div_cancel_right₀ _ hd.ne'] at ratio
  refine S.tendsto_nhds_of_log_lem_2 hu (((S.aux_lem_29949 hu).aux_sym_8246 x z y y' ρ ρ' e (fun i => c i / a i) ξ h h' ?_
    (ratio.congr' ?_)).congr fun i => by rw [mul_comm]; rfl)
  · filter_upwards [hρ] with i ⟨h₁, h₂, h₃, h₄⟩ using ⟨h₁, h₂, h₃, h₄, (aux_le_lem_4666 hac i).trans (le_abs_self _)⟩
  · filter_upwards [S.eventually_filter_le_lem_83] with i ⟨_, aux_sym_5952⟩
    rw [Pi.div_apply, div_div_div_cancel_right₀ (by linarith), Real.log_abs, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_natCast]
    rfl

theorem tendsto_nhds_of_eventually_lem_12 {x z : S.X} {y y'} {ρ ρ' : ℕ → ℕ} {e : ℝ} (h : S.aux_sym_96 y x.1) (h' : S.aux_sym_96 y' z.1)
    (hρ : ∀ᶠ i in (R.U : Filter ℕ), aux_sym_10033.AuxNs2652 (y i) (ρ i) ∧ aux_sym_10033.AuxNs2652 (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ e * S.lam i ∧
      (ρ' i : ℝ) ≤ e * S.lam i) :
    Tendsto (fun i => S.d.aux_sym_8246 (y i) (y' i) (ρ i) (ρ' i) (c i / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.aux_sym_10956 a c x z)) := by
  have lim := S.tendsto_nhds_of_log_lem hac hc (ξ := (R.aux_decl_53 fun i => Real.log (c i / a i)).toNNReal) aux_eq_lem_10881.1
    (by rw [aux_eq_lem_10881.2, mul_one, Real.coe_toNNReal _ (tendsto_nhds_le_lem_9 hac hc).2]) h h' hρ
  rwa [aux_eq_lem_10881.2, one_mul] at lim
theorem aux_sym_8821 (u : ℕ → ℕ) (ξ : ℝ≥0) (y z : S.X) (hu : (aux_sym_360.inf u).AuxNs149 R)
    (hξ : R.aux_decl_53 (fun i => Real.log (c i / a i)) = ξ * (aux_sym_360.inf u).depth R) :
    S.aux_sym_10956 a c y z = (aux_sym_360.inf u).depth R * (S.aux_sym_195 _).aux_sym_5047 y ((S.aux_sym_195 (.inf u)).ν (ξ • z)) := by
  refine tendsto_nhds_unique ((S.aux_sym_8186 aux_eq_lem_10881.1).tendsto_nhds_of_nnreal_lem _ y z)
    ((((S.aux_sym_8186 hu).tendsto_nhds_of_nnreal_lem ξ y z).const_mul _).congr fun A => ?_)
  obtain ⟨w, hw, -, int⟩ := eq_of_nnreal_lem_100 (mem_of_nnreal_lem_7 A y) (Nat.le_ceil _)
  obtain ⟨w', hw', -, aux_sym_3811⟩ := eq_of_nnreal_lem_100 (mem_of_nnreal_lem_7 A z) (Nat.le_ceil _)
  have hρ := Eventually.of_forall (f := (R.U : Filter ℕ)) fun i =>
    And.intro (int i) (And.intro (aux_sym_3811 i) (And.intro (Nat.cast_mul (α := ℝ) ⌈2 * A⌉₊ (S.lam i)).le
      (Nat.cast_mul (α := ℝ) ⌈2 * A⌉₊ (S.lam i)).le))
  exact tendsto_nhds_unique (S.tendsto_nhds_of_log_lem hac hc hu hξ hw hw' hρ) (S.tendsto_nhds_of_eventually_lem_12 hac hc hw hw' hρ)
end AuxStruct10

end aux_sym_4249.AuxNs1028
