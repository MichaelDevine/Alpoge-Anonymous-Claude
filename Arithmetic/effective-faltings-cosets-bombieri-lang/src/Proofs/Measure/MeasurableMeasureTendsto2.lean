module

public import Proofs.Measure.MeasureEventuallyFilterEq2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.AuxNs2210
open AuxNs6363

variable {R : AuxNs6363} {τ : Type} [Fintype τ]

theorem aux_lem_31464 {Y : auxDef_6683} {N N' : ℕ → ℝ} (h : R.AuxNs1162 Y N) {u : auxDef_283}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), |(u i : ℝ)| * N i ≤ N' i) : R.AuxNs1162 (u • Y) N' := by
  refine AuxNs803.mono' h (Eventually.of_forall fun _ => measureReal_nonneg) (hu.mono fun i hi => ?_)
  refine measureReal_mono fun ω hω => ?_
  by_contra hle
  have hY : |(Y i ω : ℝ)| ≤ N i := not_lt.1 hle
  have hlt : N' i < |((u i * Y i ω : ℤ) : ℝ)| := hω
  rw [Int.cast_mul, abs_mul] at hlt
  exact absurd ((mul_le_mul_of_nonneg_left hY (abs_nonneg _)).trans hi) (not_le.2 hlt)

theorem aux_lem_10201 {Z : auxDef_6683} {V : τ → auxDef_6683} (l : ∀ i, Loc (Z i)) (l' : ∀ β i, Loc (V β i)) (h : R.AuxNs1655 Z V)
    (β : τ) : R.AuxNs803 fun i => aux_sym_5955 (aux_sym_7730.map fun ω => (Z i ω, V β i ω)) ((aux_sym_7730.map (Z i)).prod (aux_sym_7730.map (V β i))) := by
  refine AuxNs803.mono h (fun _ => le_of_measure_lem_10 _ _) fun i => ?_
  have := aux_le_lem_1140 (aux_sym_7730.map fun ω => (Z i ω, fun α => V α i ω)) ((aux_sym_7730.map (Z i)).prod (aux_sym_7730.map fun ω α => V α i ω))
    (Prod.map id fun x => x β)
  rwa [Measure.map_map Measurable.of_discrete ((measurable_lem_45 (l i)).prodMk (measurable_lem_114 (l' · i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (measurable_lem_114 (l' · i))] at this

theorem of_exp_lem_15 {Z : auxDef_6683} {z} {V : τ → auxDef_6683} (h : R.AuxNs131 Z z) (l : ∀ β i, Loc (V β i))
    (hi : R.AuxNs1655 Z V) (u : auxDef_283) (β : τ) (hb : R.AuxNs1162 (u • V β) fun i => Real.exp (z i) / R.J i) :
    R.AuxNs131 (Z + u • V β) z ∧ R.AuxNs1655 (Z + u • V β) V :=
  of_exp_lem_12 h l hi (fun i x => u i * x β) ⟨1, by simp only [one_mul]; exact hb⟩

theorem aux_lem_16515 {Z Z' : auxDef_6683} {z} (h : R.AuxNs131 Z z) (l : ∀ i, Loc (Z' i)) (e : R.AuxNs2649 Z Z') :
    R.AuxNs131 Z' z :=
  AuxNs212.aux_lem_19118 h (fun _ => l) (aux_lem_31016 h.1 (fun _ => l) fun _ => e)

theorem aux_lem_18041 (V : auxDef_6683) {Z Z' : auxDef_6683} (e : R.AuxNs2649 Z Z') : R.AuxNs2649 (V + Z) (V + Z') :=
  AuxNs803.mono e (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω hc => hω (congrArg (V i ω + ·) hc)

theorem aux_lem_20338 {X Y : auxDef_6683} {x y} (h : R.AuxNs212 ![X, Y] ![x, y]) : R.AuxNs212 ![Y, X] ![y, x] := by
  have := h.comp ⟨![1, 0], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl

theorem aux_lem_10028 {Z : auxDef_6683} {z} {V : τ → auxDef_6683} (h : R.AuxNs131 Z z) (l : ∀ β i, Loc (V β i))
    (hi : R.AuxNs1655 Z V) (β : τ) {v} (aux_sym_6589 : R.AuxNs131 (V β) v) : R.AuxNs212 ![Z, V β] ![z, v] :=
  AuxNs594.aux_lem_16904 h aux_sym_6589 (hi.comp (h.1 ()) l fun _ _ x => x β)

theorem exp_le_lem_59 {u : auxDef_283} (hu : ∀ i, 0 ≤ u i) {z : ℕ → ℕ → ℝ} {r : ℕ}
    (h : ∀ α < r, ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (z (α + 1) i) ≤ Real.exp (z α i)) :
    ∀ᶠ i in (R.U : Filter ℕ), |((u ^ r) i : ℝ)| * Real.exp (z r i) ≤ Real.exp (z 0 i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    filter_upwards [ih fun α hα => h α (by omega), h r r.lt_succ_self, tendsto_filter_lem_9.eventually_ge_atTop 1]
      with i h₁ h₂ aux_sym_5952
    have h0 : (0 : ℝ) ≤ u i := by exact_mod_cast hu i
    have h₃ : u i * Real.exp (z (r + 1) i) ≤ Real.exp (z r i) := by
      refine le_trans ?_ h₂
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) aux_sym_5952
    rw [Pi.pow_apply, Int.cast_pow, abs_of_nonneg (by positivity)] at h₁ ⊢
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans h₁

theorem aux_sym_7805 (𝔭 : aux_sym_360) (i : ℕ) : 0 ≤ 𝔭.aux_sym_199 i := by
  cases 𝔭 <;> simp [aux_sym_360.aux_sym_199]

noncomputable abbrev aux_decl_713 (R : AuxNs6363) (i : ℕ) : ℝ := Real.log (2 * R.J i ^ 2 * R.P₀ i)

theorem aux_le_lem_513 {i : ℕ} (aux_sym_5952 : 1 ≤ R.J i) : (1 : ℝ) ≤ R.P₀ i := (one_le_pow₀ aux_sym_5952).trans (Nat.le_ceil _)

theorem aux_le_lem_4897 {i : ℕ} (aux_sym_5952 : 1 ≤ R.J i) : 1 ≤ 2 * R.J i ^ 2 * R.P₀ i :=
  one_le_mul_of_one_le_of_one_le (by nlinarith) (aux_le_lem_513 aux_sym_5952)

theorem exp_eq_lem_8 {i : ℕ} (aux_sym_5952 : 1 ≤ R.J i) : Real.exp (aux_decl_713 R i) = 2 * R.J i ^ 2 * R.P₀ i :=
  Real.exp_log (zero_lt_one.trans_le (aux_le_lem_4897 aux_sym_5952))

theorem tendsto_nhds_lem_65 : Tendsto (fun i => aux_decl_713 R i / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have aux_sym_5417 : Tendsto (fun i => 14 * (Real.log (R.J i) / R.J i)) (R.U : Filter ℕ) (𝓝 0) := by
    simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_filter_lem_9 (R := R))).const_mul 14
  refine squeeze_zero' ?_ ?_ aux_sym_5417
  · filter_upwards [tendsto_filter_lem_9.eventually_ge_atTop 1] with i aux_sym_5952
    exact div_nonneg (Real.log_nonneg (aux_le_lem_4897 aux_sym_5952)) (zero_le_one.trans aux_sym_5952)
  · filter_upwards [tendsto_filter_lem_9.eventually_ge_atTop 2] with i aux_sym_5952
    have hJ1 : 1 ≤ R.J i := one_le_two.trans aux_sym_5952
    have hP : (R.P₀ i : ℝ) ≤ 2 * R.J i ^ 10 := by
      have := Nat.ceil_lt_add_one (zero_le_one.trans (one_le_pow₀ (n := 10) hJ1))
      have h1 := one_le_pow₀ (n := 10) hJ1
      rw [P₀]
      linarith
    have hle : 2 * R.J i ^ 2 * R.P₀ i ≤ R.J i ^ 14 :=
      calc 2 * R.J i ^ 2 * R.P₀ i ≤ R.J i * R.J i ^ 2 * (R.J i * R.J i ^ 10) := by
            gcongr
            exact hP.trans (by gcongr)
        _ = R.J i ^ 14 := by ring
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (zero_le_one.trans hJ1)
    refine (Real.log_le_log (zero_lt_one.trans_le (aux_le_lem_4897 hJ1)) hle).trans_eq ?_
    rw [Real.log_pow]
    norm_num

theorem aux_lem_4818 {z : ℕ → ℝ} (h : R.AuxNs2477 z) (k : ℕ) : R.AuxNs2477 fun i => z i + k * aux_decl_713 R i := by
  refine (eq_of_tendsto_eventually_lem_5 ?_ h.aux_le_lem_8118.2 ?_).1
  · filter_upwards [h.1, tendsto_filter_lem_9.eventually_ge_atTop 1] with i hi aux_sym_5952
    exact hi.trans (le_add_of_nonneg_right (mul_nonneg k.cast_nonneg (Real.log_nonneg (aux_le_lem_4897 aux_sym_5952))))
  · simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using h.tendsto_nhds_lem_8.add (tendsto_nhds_lem_65.const_mul (k : ℝ))

variable {P : ℕ → ℕ}

theorem of_eventually_filter_lem_12 (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.aux_sym_3054 i) : (aux_sym_360.fin P).AuxNs149 R := by
  refine ⟨?_, ⟨11, ?_⟩, fun u hu => by cases hu⟩
  · filter_upwards [hP, tendsto_filter_lem_9.eventually_ge_atTop 1] with i hi aux_sym_5952 using (R.aux_lem_5941 hi aux_sym_5952).1.two_le
  · filter_upwards [hP, tendsto_filter_lem_9.eventually_ge_atTop 2] with i hi aux_sym_5952
    have aux_sym_4200 : R.J i ≤ Real.exp (R.J i) := by linarith [Real.add_one_le_exp (R.J i)]
    calc |((aux_sym_2745 (aux_sym_360.fin P).u i : ℤ) : ℝ)| = P i := by simp [aux_sym_360.u]
      _ ≤ 2 * R.J i ^ 10 := (R.aux_lem_5941 hi (one_le_two.trans     aux_sym_5952)).2.2.1
      _ ≤ Real.exp (R.J i) * Real.exp (R.J i) ^ 10 := by        gcongr; exact aux_sym_5952.trans aux_sym_4200
      _ = Real.exp (11 * R.J i) := by rw [← pow_succ',          ← Real.exp_nat_mul]; norm_num

theorem eventually_filter_le_lem_111 (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.aux_sym_3054 i) {z : ℕ → ℝ} (hz : R.AuxNs2477 z) (r : ℕ) :
    ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ P i ^ r ∧ R.J i * (P i ^ r : ℕ) ≤ Real.exp (z i) := by
  filter_upwards [hP, hz.1, tendsto_filter_lem_9.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp tendsto_filter_lem_9).eventually_ge_atTop ((11 * r + 1 : ℕ) : ℝ)] with i hi hz aux_sym_5952 aux_sym_5417
  obtain ⟨hprime, -, aux_sym_10764, -⟩ := R.aux_lem_5941 hi (one_le_two.trans aux_sym_5952)
  have hpos : 0 < R.J i := two_pos.trans_le aux_sym_5952
  refine ⟨Nat.one_le_pow _ _ hprime.pos, ?_⟩
  calc R.J i * (P i ^ r : ℕ) = R.J i * (P i : ℝ) ^ r := by rw [Nat.cast_pow]
    _ ≤ R.J i * (R.J i * R.J i ^ 10) ^ r := by gcongr; exact aux_sym_10764.trans (by gcongr)
    _ = R.J i ^ (11 * r + 1) := by ring
    _ = Real.exp ((11 * r + 1 : ℕ) * Real.log (R.J i)) := by rw [Real.exp_nat_mul, Real.exp_log hpos]
    _ ≤ Real.exp (Real.log (R.J i) ^ 2) := by
      rw [sq]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right aux_sym_5417 (Real.log_nonneg (one_le_two.trans aux_sym_5952)))
    _ ≤ Real.exp (z i) := Real.exp_le_exp.2 hz

def aux_decl_310 (Q : ℕ → ℕ) (X X₂ : auxDef_6683) : auxDef_6683 := fun i ω => (X₂ i ω - X i ω) / Q i

theorem aux_lem_25790 (Q : ℕ → ℕ) {X X₂ : auxDef_6683} (l : ∀ i, Loc (X i)) (l₂ : ∀ i, Loc (X₂ i)) (i : ℕ) :
    Loc (aux_decl_310 Q X X₂ i) :=
  ((l i).aux_sym_352 (l₂ i)).comp fun c => (c.2 - c.1) / (Q i : ℤ)

theorem aux_lem_7995 {Q : ℕ → ℕ} {X X₂ : auxDef_6683} (h : R.aux_decl_141 Q X X₂) : R.AuxNs2649 X₂ (X + aux_sym_2745 Q • aux_decl_310 Q X X₂) := by
  refine AuxNs803.mono h (fun _ => measureReal_nonneg) fun i => measureReal_mono fun ω hω hc => hω ?_
  change X₂ i ω = X i ω + Q i * ((X₂ i ω - X i ω) / Q i)
  rw [Int.mul_ediv_cancel' hc.dvd, add_sub_cancel]

theorem of_eventually_filter_lem_27 (Q : ℕ → ℕ) {X X₂ : auxDef_6683} {z} (h : R.AuxNs131 X z) (h₂ : R.AuxNs131 X₂ z) {N : ℕ → ℝ}
    (hN : ∀ᶠ i in (R.U : Filter ℕ), 2 * Real.exp (z i) ≤ N i) : R.AuxNs1162 (aux_decl_310 Q X X₂) N := by
  refine AuxNs803.mono' (AuxNs803.add h.aux_sym_277 h₂.aux_sym_277) (Eventually.of_forall fun _ => measureReal_nonneg)
    (hN.mono fun i hi => ?_)
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hc
  have hq : |(aux_decl_310 Q X X₂ i ω : ℝ)| ≤ |(X₂ i ω : ℝ) - X i ω| := by
    exact_mod_cast Int.abs_ediv_le_abs (X₂ i ω - X i ω) (Q i)
  have hlt : N i < |(aux_decl_310 Q X X₂ i ω : ℝ)| := hω
  linarith [abs_sub (X₂ i ω : ℝ) (X i ω), hc.1, hc.2]

end aux_sym_4249.AuxNs1028.AuxNs2210
