module

public import Proofs.ConvexMeasure.HeightsNormIff
import Proofs.WittSubspace.PlacedTensorLiouvilleMvpolyPolyEq
import Proofs.CoreArithmetic.PlacedTensorLiouvilleLogSumLe

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights

open CoreArithmeticNs3666
namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R)
theorem sum_le_lem_1066 {ι : Type} [Fintype ι] (𝔭 : ι → CoreArithmeticNs226) (p : ∀ a, (S.norm_iff_lem (𝔭 a)).B) (x z : S.X)
    (h : ∀ a, (𝔭 a).ConvexMeasureSitesNs2 R) (hd : Pairwise fun a a' => (𝔭 a).ArtinGaloisNs2326 R (𝔭 a')) :
    (-S.D x + ∑ a, (𝔭 a).depth R * (S.norm_iff_lem _).convexMeasureDef_398 x (p a)) + (-S.D z + ∑ a, (𝔭 a).depth R * (S.norm_iff_lem _).convexMeasureDef_398 z (p a)) ≤
      -S.D (x ⊞ z) + ∑ a, (𝔭 a).depth R * (S.norm_iff_lem _).convexMeasureDef_398 (x ⊞ z) (p a) := by
  have := sum_le_lem_876 h hd p x z
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at this
  linarith
theorem prod_le_of_prime_lem (Ps : ℕ → Finset ℕ) (x y : S.X) (e : ℝ) (hP : ∀ i, ∀ P ∈ Ps i, P.Prime)
    (h : (CoreArithmeticNs226.fin fun i => ∏ P ∈ Ps i, P).ConvexMeasureSitesNs2 R) (he : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) →
      dist ((S.norm_iff_lem (.fin P)).ν x) ((S.norm_iff_lem (.fin P)).ν y) ≤ e) :
    dist ((S.norm_iff_lem (.fin fun i => ∏ P ∈ Ps i, P)).ν x) ((S.norm_iff_lem (.fin fun i => ∏ P ∈ Ps i, P)).ν y) ≤ e := by
  obtain ⟨P, mem, le⟩ := S.core_arithmetic_eventually_lem_22 h (fun i => prime_coprime_prod_mem_lem_2 (hP i)) x y
  exact le.trans (he P (mem.mono fun i hi => Nat.primeFactors_prod (hP i) ▸ hi))

private theorem tendsto_log_abs_eq_lem_2 {u : ℕ → ℕ} {p q : ℕ → ℝ} {d p₀ q₀ : ℝ}
    (hu : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 d))
    (hp : Tendsto (fun i => p i / S.lam i) (R.U : Filter ℕ) (𝓝 p₀))
    (hq : Tendsto (fun i => q i / S.lam i) (R.U : Filter ℕ) (𝓝 q₀)) :
    Tendsto (fun i => Real.log |((u i : ℤ) : ℝ)| * (p i * q i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (d * (p₀ * q₀))) :=
  (hu.mul (hp.mul hq)).congr fun i => by rw [Int.cast_natCast, Nat.abs_cast]; ring

private theorem matrix_linear_le_lem_1304 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i :=
  S.tendsto_log_eventually_lem_8.mono fun _ h => mul_nonneg (sq_nonneg _) (zero_le_one.trans h.2)

private theorem tendsto_eventually_lem_10 {v : ℕ → ℕ} (core_arithmetic_eq_lem_15176 : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 v)) {x z x' z' : S.X} {y w y' w'}
    (hy : S.CoreArithmeticNs42 y x.1) (hw : S.CoreArithmeticNs42 w z.1) (hy' : S.CoreArithmeticNs42 y' x'.1) (hw' : S.CoreArithmeticNs42 w' z'.1) :
    ∃ f : ℕ → ℝ, Tendsto f (R.U : Filter ℕ) (𝓝 ((CoreArithmeticNs226.fin v).depth R * (dist x x' * norm_integral_eq_of_measurable_lem z + norm_integral_eq_of_measurable_lem x' * dist z z'))) ∧
      ∀ᶠ i in (R.U : Filter ℕ), S.A.wittSubspaceDef_534 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i) -
        S.A.wittSubspaceDef_534 (v i) (y' i) (w' i) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ f i := by
  rw [mul_add]
  refine ⟨_, (S.tendsto_log_abs_eq_lem_2 core_arithmetic_eq_lem_15176.tendsto_log_le_lem_10.1 (hy.tendsto_eq_lem_296 hy') hw.tendsto_eq_lem_494).add
    (S.tendsto_log_abs_eq_lem_2 core_arithmetic_eq_lem_15176.tendsto_log_le_lem_10.1 hy'.tendsto_eq_lem_494 (hw.tendsto_eq_lem_296 hw')), ?_⟩
  filter_upwards [S.matrix_linear_le_lem_1304] with i hi
  rw [← sub_div, ← add_div, ← mul_add]
  exact div_le_div_of_nonneg_right (MatrixLinearNs110.log_abs_le_lem_32 _ _ _ _ _) hi

private theorem tendsto_abs_eventually_lem_4 {v : ℕ → ℕ} (core_arithmetic_eq_lem_15176 : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 v)) {x z : S.X} {y w}
    (hy : S.CoreArithmeticNs42 y x.1) (hw : S.CoreArithmeticNs42 w z.1) :
    ∃ f : ℕ → ℝ, Tendsto f (R.U : Filter ℕ) (𝓝 ((CoreArithmeticNs226.fin v).depth R * (norm_integral_eq_of_measurable_lem x * norm_integral_eq_of_measurable_lem z))) ∧
      ∀ᶠ i in (R.U : Filter ℕ), |S.A.wittSubspaceDef_534 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i)| ≤ f i := by
  refine ⟨_, S.tendsto_log_abs_eq_lem_2 core_arithmetic_eq_lem_15176.tendsto_log_le_lem_10.1 hy.tendsto_eq_lem_494 hw.tendsto_eq_lem_494, ?_⟩
  filter_upwards [S.matrix_linear_le_lem_1304] with i hi
  rw [abs_div, abs_of_nonneg hi]
  exact div_le_div_of_nonneg_right (MatrixLinearNs110.log_abs_le_lem_92 _ _ _) hi

private theorem tendsto_eq_lem_552 {v : ℕ → ℕ} (core_arithmetic_eq_lem_15176 : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 v)) {x z : S.X} {y w}
    (hy : S.CoreArithmeticNs42 y x.1) (hw : S.CoreArithmeticNs42 w z.1) :
    Tendsto (fun i => S.A.wittSubspaceDef_534 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (tendstoDef_26 R.U fun i => S.A.wittSubspaceDef_534 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i))) := by
  obtain ⟨f, lim, le⟩ := S.tendsto_abs_eventually_lem_4 core_arithmetic_eq_lem_15176 hy hw
  refine tendsto_eq_lem_214 R.U (C := (CoreArithmeticNs226.fin v).depth R * (norm_integral_eq_of_measurable_lem x * norm_integral_eq_of_measurable_lem z) + 1) ?_
  filter_upwards [le, lim.eventually_lt_const (lt_add_one _)] with i h₁ h₂ using h₁.trans h₂.le

theorem tendsto_eq_lem_308 {v : ℕ → ℕ} (core_arithmetic_eq_lem_15176 : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 v)) {x z : S.X} {y y'} (h : S.CoreArithmeticNs42 y x.1) (h' : S.CoreArithmeticNs42 y' z.1) :
    Tendsto (fun i => S.A.wittSubspaceDef_534 (v i) (y i) (y' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.convexMeasureDef_136 v x z)) := by
  have lim := S.tendsto_eq_lem_552 core_arithmetic_eq_lem_15176 h h'
  have h_eq_hyp_2788 := S.tendsto_eq_lem_552 core_arithmetic_eq_lem_15176 (S.prime_eq_lem_232 x) (S.prime_eq_lem_232 z)
  obtain ⟨f, hf, le⟩ := S.tendsto_eventually_lem_10 core_arithmetic_eq_lem_15176 h h' (S.prime_eq_lem_232 x) (S.prime_eq_lem_232 z)
  obtain ⟨g, hg, le'⟩ := S.tendsto_eventually_lem_10 core_arithmetic_eq_lem_15176 (S.prime_eq_lem_232 x) (S.prime_eq_lem_232 z) h h'
  simp only [dist_self, zero_mul, mul_zero, add_zero] at hf hg
  have up := le_of_tendsto_of_tendsto (lim.sub h_eq_hyp_2788) hf le
  have low := le_of_tendsto_of_tendsto (h_eq_hyp_2788.sub lim) hg le'
  exact lim.mono_right (le_of_eq (congrArg 𝓝 (le_antisymm (sub_nonpos.1 up) (sub_nonpos.1 low))))

private theorem witt_subspace_eq_lem_106 {u : ℕ → ℕ} (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) (y z : S.X) :
    S.convexMeasureDef_136 u y z = (CoreArithmeticNs226.fin u).depth R * (S.norm_iff_lem _).convexMeasureDef_398 y ((S.norm_iff_lem (.fin u)).ν z) := by
  obtain ⟨b, e⟩ := (S.convex_measure_eq_lem_6150 hu).prop_fld_658 z _ (S.prime_eq_lem_232 z)
  rw [e]
  refine tensor_liouville_eq_lem_350 ((S.tendsto_eq_of_log_lem_2 hu ((S.convex_measure_eq_lem_6150 hu).tendsto_eq_fld_4 y _ _ (S.prime_eq_lem_232 y) b)).congr' ?_)
  filter_upwards [hu.1] with i hi
  have h0 : u i ≠ 0 := fun h => by simp [CoreArithmeticNs226.u, h] at hi
  rw [MatrixLinearNs110.sum_mem_of_prime_lem_6 (Int.natCast_ne_zero.2 h0) _ _ (coreArithmeticDef_100 (u i)) fun ℓ hℓ =>
    prime_iff_lem.2 (Nat.mem_primeFactors.2 ⟨ℓ.2, Int.natCast_dvd_natCast.1 hℓ, h0⟩)]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [MatrixLinearNs110.padicValLogPrimeDef, padicValInt.of_nat, Nat.factorization_def _ ℓ.2]

theorem witt_subspace_eq_lem_526 (v v' u : ℕ → ℕ) (r : ℕ) (y z : S.X) (e : ∀ i, v i = v' i * u i ^ r) (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R)
    (hd : (CoreArithmeticNs226.fin v').depth R = 0) (core_arithmetic_eq_lem_15176 : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 v')) (h0 : ∀ᶠ i in (R.U : Filter ℕ), v' i ≠ 0) :
    S.convexMeasureDef_136 v y z = (CoreArithmeticNs226.fin u).depth R * (S.norm_iff_lem _).convexMeasureDef_398 y ((S.norm_iff_lem (.fin u)).ν ((r : ℝ≥0) • z)) := by
  obtain ⟨w, hw, -, sum_ne_zero_of_abs_lem, -⟩ := (S.prime_eq_lem_232 z).smul (r : ℝ≥0)
  have lim := S.tendsto_eq_lem_308 hu.2.1 (z := (r : ℝ≥0) • z) (S.prime_eq_lem_232 y) hw
  have small : Tendsto (fun i => dist (w i) ((r : ℝ≥0) • S.rep z i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    squeeze_zero (fun i => by positivity) (fun i => div_le_div_of_nonneg_right (sum_ne_zero_of_abs_lem i) (Nat.cast_nonneg _))
      (tendsto_const_nhds.div_atTop S.tendsto_eventually_lem_24)
  have depth : Tendsto (fun i => Real.log (v' i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := hd ▸ core_arithmetic_eq_lem_15176.tendsto_log_le_lem_10.1
  have err := (S.tendsto_log_abs_eq_lem_2 depth (S.prime_eq_lem_232 y).tendsto_eq_lem_494 (S.prime_eq_lem_232 z).tendsto_eq_lem_494).add
    (S.tendsto_log_abs_eq_lem_2 hu.tendsto_log_eq_lem_6 (S.prime_eq_lem_232 y).tendsto_eq_lem_494 small)
  simp only [zero_mul, mul_zero, add_zero] at err
  rw [← S.witt_subspace_eq_lem_106 hu]
  refine tensor_liouville_eq_lem_350 (lim.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ err))
  filter_upwards [S.matrix_linear_le_lem_1304, h0, hu.1] with i hi hv' hi₂
  have hu0 : u i ≠ 0 := fun h => by simp [CoreArithmeticNs226.u, h] at hi₂
  rw [dist_comm, Real.dist_eq, ← sub_div, ← add_div, abs_div, abs_of_nonneg hi, e, Nat.cast_mul, Nat.cast_pow]
  exact div_le_div_of_nonneg_right
    (MatrixLinearNs110.log_abs_le_lem_52 (Int.natCast_ne_zero.2 hv') (Int.natCast_ne_zero.2 hu0) r _ _ _) hi
theorem witt_subspace_eq_zero_lem_106 (v) (y z : S.X) (hd : (CoreArithmeticNs226.fin v).depth R = 0) (core_arithmetic_eq_lem_15176 : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 v)) : S.convexMeasureDef_136 v y z = 0 := by
  obtain ⟨f, lim, le⟩ := S.tendsto_abs_eventually_lem_4 core_arithmetic_eq_lem_15176 (S.prime_eq_lem_232 y) (S.prime_eq_lem_232 z)
  rw [hd, zero_mul] at lim
  exact tensor_liouville_eq_lem_350 (squeeze_zero_norm' le lim)
theorem witt_subspace_le_lem_216 (v) (y z y' z' : S.X) (core_arithmetic_eq_lem_15176 : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 v)) : S.convexMeasureDef_136 v y z - S.convexMeasureDef_136 v y' z' ≤
    (CoreArithmeticNs226.fin v).depth R * (dist y y' * norm_integral_eq_of_measurable_lem z + norm_integral_eq_of_measurable_lem y' * dist z z') := by
  obtain ⟨f, lim, le⟩ := S.tendsto_eventually_lem_10 core_arithmetic_eq_lem_15176 (S.prime_eq_lem_232 y) (S.prime_eq_lem_232 z) (S.prime_eq_lem_232 y') (S.prime_eq_lem_232 z')
  exact le_of_tendsto_of_tendsto ((S.tendsto_eq_lem_308 core_arithmetic_eq_lem_15176 (S.prime_eq_lem_232 y) (S.prime_eq_lem_232 z)).sub
    (S.tendsto_eq_lem_308 core_arithmetic_eq_lem_15176 (S.prime_eq_lem_232 y') (S.prime_eq_lem_232 z'))) lim le

private theorem log_exp_le_lem_16 {i : ℕ} (h : 1 ≤ R.J i) :
    2 ≤ u₀ R i ∧ R.J i ≤ Real.log (u₀ R i) ∧ (u₀ R i : ℝ) ≤ Real.exp (R.J i + 1) := by
  have low : Real.exp (R.J i) ≤ u₀ R i := Nat.le_ceil _
  have up : (u₀ R i : ℝ) < Real.exp (R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have two := Real.add_one_le_exp (R.J i)
  refine ⟨by exact_mod_cast (by linarith : (2 : ℝ) ≤ u₀ R i),
    (Real.le_log_iff_exp_le (by linarith)).2 low, ?_⟩
  rw [Real.exp_add]
  nlinarith [Real.add_one_le_exp (1 : ℝ)]

theorem witt_subspace_eq_lem_2346 : (CoreArithmeticNs226.inf (u₀ R)).ConvexMeasureSitesNs2 R ∧ (CoreArithmeticNs226.inf (u₀ R)).depth R = 1 := by
  have ev := R.tendsto_abs_eventually_lem_2.eventually_ge_atTop 1
  have depth : (CoreArithmeticNs226.inf (u₀ R)).depth R = 1 := by
    have up : Tendsto (fun i => 1 + 1 / R.J i) (R.U : Filter ℕ) (𝓝 1) := by
      simpa using (tendsto_const_nhds.div_atTop R.tendsto_abs_eventually_lem_2 (a := 1)).const_add 1
    refine ConvexMeasureNs2052.artin_galois_eventually_lem_6 (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_)
    · filter_upwards [ev] with i hi using (one_le_div (by linarith)).2 (log_exp_le_lem_16 hi).2.1
    · filter_upwards [ev] with i hi
      obtain ⟨two, -, le⟩ := log_exp_le_lem_16 hi
      rw [one_add_div (by linarith)]
      exact div_le_div_of_nonneg_right
        ((Real.log_le_iff_le_exp (by exact_mod_cast two_pos.trans_le two)).2 le) (by linarith)
  refine ⟨⟨ev.mono fun i hi => (log_exp_le_lem_16 hi).1, ⟨2, ev.mono fun i hi => ?_⟩, fun _ _ => depth ▸ one_pos⟩, depth⟩
  rw [CoreArithmeticNs226.u, IsAbelianHeightsLePred24, Int.cast_natCast, Nat.abs_cast]
  exact (log_exp_le_lem_16 hi).2.2.trans (Real.exp_le_exp.2 (by linarith))

variable {a c : ℕ → ℕ} (hac : ∀ i, 0 < a i ∧ a i ≤ c i) (hc : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 c))
include hac hc
omit hc in
private theorem tendsto_log_le_lem_8 (i : ℕ) : (1 : ℚ) ≤ c i / a i :=
  (one_le_div (by exact_mod_cast (hac i).1)).2 (by exact_mod_cast (hac i).2)

private theorem tendsto_log_le_lem_12 : Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ)
    (𝓝 (R.matrix_linear_le_lem_4 fun i => Real.log (c i / a i))) ∧ 0 ≤ R.matrix_linear_le_lem_4 fun i => Real.log (c i / a i) := by
  have ev : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (c i / a i) / R.J i ∧
      Real.log (c i / a i) / R.J i ≤ Real.log (c i) / R.J i := by
    filter_upwards [R.tendsto_abs_eventually_lem_2.eventually_ge_atTop 0] with i hi
    have one : (1 : ℝ) ≤ c i / a i :=
      (one_le_div (by exact_mod_cast (hac i).1)).2 (by exact_mod_cast (hac i).2)
    exact ⟨div_nonneg (Real.log_nonneg one) hi, div_le_div_of_nonneg_right (Real.log_le_log (by linarith)
      (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (hac i).1))) hi⟩
  have lim : Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ)
      (𝓝 (R.matrix_linear_le_lem_4 fun i => Real.log (c i / a i))) := by
    refine ConvexMeasureNs2052.tendsto_prop_of_abs_lem (C := R.matrix_linear_le_lem_4 (fun i => Real.log (c i)) + 1) ?_
    filter_upwards [ev, hc.tendsto_log_le_lem_10.1.eventually_lt_const (lt_add_one _)] with i hi lt
    rw [abs_of_nonneg hi.1]
    exact hi.2.trans lt.le
  exact ⟨lim, ge_of_tendsto lim (ev.mono fun _ h => h.1)⟩

private theorem tendsto_eq_of_log_lem {u : ℕ → ℕ} {ξ : ℝ≥0} (hu : (CoreArithmeticNs226.inf u).ConvexMeasureSitesNs2 R)
    (hξ : R.matrix_linear_le_lem_4 (fun i => Real.log (c i / a i)) = ξ * (CoreArithmeticNs226.inf u).depth R)
    {x z : S.X} {y y'} {ρ ρ' : ℕ → ℕ} {e : ℝ} (h : S.CoreArithmeticNs42 y x.1) (h' : S.CoreArithmeticNs42 y' z.1)
    (hρ : ∀ᶠ i in (R.U : Filter ℕ), ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (ρ i) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ e * S.lam i ∧
      (ρ' i : ℝ) ≤ e * S.lam i) :
    Tendsto (fun i => S.d.logAbsSumDef_2 (y i) (y' i) (ρ i) (ρ' i) (c i / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((CoreArithmeticNs226.inf u).depth R * (S.norm_iff_lem _).convexMeasureDef_398 x ((S.norm_iff_lem (.inf u)).ν (ξ • z)))) := by
  have hd := hu.2.2 u rfl
  have ratio := (tendsto_log_le_lem_12 hac hc).1.div hu.tendsto_log_eq_lem_6 hd.ne'
  rw [hξ, mul_div_cancel_right₀ _ hd.ne'] at ratio
  refine S.tendsto_eq_of_log_lem_2 hu (((S.abs_eq_lem_1398 hu).logAbsSumDef_2 x z y y' ρ ρ' e (fun i => c i / a i) ξ h h' ?_
    (ratio.congr' ?_)).congr fun i => by rw [mul_comm]; rfl)
  · filter_upwards [hρ] with i ⟨h₁, h₂, h₃, h₄⟩ using ⟨h₁, h₂, h₃, h₄, (tendsto_log_le_lem_8 hac i).trans (le_abs_self _)⟩
  · filter_upwards [S.tendsto_log_eventually_lem_8] with i ⟨_, matrix_eq_zero_lem_168⟩
    rw [Pi.div_apply, div_div_div_cancel_right₀ (by linarith), Real.log_abs, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_natCast]
    rfl

theorem tendsto_eq_lem_396 {x z : S.X} {y y'} {ρ ρ' : ℕ → ℕ} {e : ℝ} (h : S.CoreArithmeticNs42 y x.1) (h' : S.CoreArithmeticNs42 y' z.1)
    (hρ : ∀ᶠ i in (R.U : Filter ℕ), ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (ρ i) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ e * S.lam i ∧
      (ρ' i : ℝ) ≤ e * S.lam i) :
    Tendsto (fun i => S.d.logAbsSumDef_2 (y i) (y' i) (ρ i) (ρ' i) (c i / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.logDef_82 a c x z)) := by
  have lim := S.tendsto_eq_of_log_lem hac hc (ξ := (R.matrix_linear_le_lem_4 fun i => Real.log (c i / a i)).toNNReal) witt_subspace_eq_lem_2346.1
    (by rw [witt_subspace_eq_lem_2346.2, mul_one, Real.coe_toNNReal _ (tendsto_log_le_lem_12 hac hc).2]) h h' hρ
  rwa [witt_subspace_eq_lem_2346.2, one_mul] at lim
theorem witt_subspace_eq_of_log_lem (u : ℕ → ℕ) (ξ : ℝ≥0) (y z : S.X) (hu : (CoreArithmeticNs226.inf u).ConvexMeasureSitesNs2 R)
    (hξ : R.matrix_linear_le_lem_4 (fun i => Real.log (c i / a i)) = ξ * (CoreArithmeticNs226.inf u).depth R) :
    S.logDef_82 a c y z = (CoreArithmeticNs226.inf u).depth R * (S.norm_iff_lem _).convexMeasureDef_398 y ((S.norm_iff_lem (.inf u)).ν (ξ • z)) := by
  refine tendsto_nhds_unique ((S.witt_subspace_eq_of_mvpoly_poly_lem_350 witt_subspace_eq_lem_2346.1).tendsto_eq_lem_62 _ y z)
    ((((S.witt_subspace_eq_of_mvpoly_poly_lem_350 hu).tendsto_eq_lem_62 ξ y z).const_mul _).congr fun A => ?_)
  obtain ⟨w, hw, -, int⟩ := core_arithmetic_exists_lem_296 (core_arithmetic_eq_zero_lem_720 A y) (Nat.le_ceil _)
  obtain ⟨w', hw', -, convex_measure_eq_lem_2568⟩ := core_arithmetic_exists_lem_296 (core_arithmetic_eq_zero_lem_720 A z) (Nat.le_ceil _)
  have hρ := Eventually.of_forall (f := (R.U : Filter ℕ)) fun i =>
    And.intro (int i) (And.intro (convex_measure_eq_lem_2568 i) (And.intro (Nat.cast_mul (α := ℝ) ⌈2 * A⌉₊ (S.lam i)).le
      (Nat.cast_mul (α := ℝ) ⌈2 * A⌉₊ (S.lam i)).le))
  exact tendsto_nhds_unique (S.tendsto_eq_of_log_lem hac hc hu hξ hw hw' hρ) (S.tendsto_eq_lem_396 hac hc hw hw' hρ)
end ConvexMeasureNs30

end PlacedTensorLiouville.Heights
