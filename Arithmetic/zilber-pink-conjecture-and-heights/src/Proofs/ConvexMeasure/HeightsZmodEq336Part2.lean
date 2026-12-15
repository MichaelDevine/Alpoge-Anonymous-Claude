module

public import Proofs.ConvexMeasure.HeightsIndexLogSumMemPart2
public import Proofs.ConvexMeasure.HeightsWittSubspaceNs26Part2
import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasureEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs140ContEq132Part2
import Proofs.CoreArithmetic.CoreArithmeticNs1618TendstoEventually44Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1130Part2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.Heights
open CoreArithmeticNs3666 ConvexMeasureNs2062

namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} {S : ConvexMeasureNs30 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.MatrixLinearNs1734}
variable {V V' : S.MatrixLinearNs812} {w : S.WittSubspaceNs26}

private theorem zmod_eq_lem_336 (P : Nat.Primes) (U : S.A.M.Sub Unit) : val (S.A.red P U) = val U := by
  simpa only [ConvexMeasureNs826.convex_measure_eq_lem_1920] using S.A.convex_measure_eq_lem_6836 P U

private theorem convex_measure_le_of_prime_lem_6 (P : Nat.Primes) {U U' : S.A.M.Sub Unit}
    (h : S.A.ConvexMeasureNs104 U) (h' : S.A.ConvexMeasureNs104 U') :
    val (S.A.red P (U ⊔ U')) - val (S.A.red P U ⊔ S.A.red P U') ≤ S.A.matrixPrimeDef_8 P U U' := by
  have key := PlacedTensorLiouville.MatrixLinearNs110.convex_measure_le_of_prime_lem_32 (A := S.A) P {true, false} fun b => cond b U U'
  simp only [Finset.sup_insert, Finset.sup_singleton, Bool.cond_true, Bool.cond_false] at key
  rw [ConvexMeasureNs826.convex_measure_eq_lem_6992, ConvexMeasureNs2062.convex_measure_eq_zero_lem_872,
    sup_eq_left.mpr ((S.A.red P).mono.le_map_sup U U')] at key
  refine (ENNReal.ofReal_le_iff_le_toReal ?_).mp key
  rw [← PlacedTensorLiouville.MatrixLinearNs110.matrix_eq_of_prime_lem_4]
  exact PlacedTensorLiouville.MatrixLinearNs110.log_ne_zero_of_matrix_lem P (S.d.summable _ _ (CoreArithmeticNs170.ConvexMeasureNs104.convex_measure_eq_lem_4092 h h'))

theorem convex_measure_le_of_prime_lem_30 (P : Nat.Primes) {U U' : S.A.M.Sub Unit} (h : S.A.ConvexMeasureNs104 U) (h' : S.A.ConvexMeasureNs104 U') :
    convexMeasureDef_34 (S.A.red P (U ⊔ U')) (S.A.red P U ⊔ S.A.red P U') ≤ S.A.matrixPrimeDef_8 P U U' ∧
    convexMeasureDef_34 (S.A.red P (U ⊓ U')) (S.A.red P U ⊓ S.A.red P U') ≤ S.A.matrixPrimeDef_8 P U U' := by
  constructor
  · rw [convex_measure_le_lem_2826, convex_measure_eq_lem_1834 ((S.A.red P).mono.le_map_sup U U')]
    exact convex_measure_le_of_prime_lem_6 P h h'
  · rw [convex_measure_eq_lem_1834 ((S.A.red P).mono.map_inf_le U U')]
    linarith [ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (S.A.red P U) (S.A.red P U'), ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 U U',
      zmod_eq_lem_336 P (U ⊓ U'), zmod_eq_lem_336 P (U ⊔ U'), zmod_eq_lem_336 P U, zmod_eq_lem_336 P U',
      convex_measure_le_of_prime_lem_6 P h h']

private theorem WittSubspaceNs282.log_prime_sum_le_lem_34 (h : S.WittSubspaceNs282 T) (h' : S.WittSubspaceNs282 T') : ∀ᶠ i in (R.U : Filter ℕ),
    ∀ s : Finset Nat.Primes, ∑ P ∈ s, S.A.matrixPrimeDef_8 P (T i) (T' i) * Real.log P ≤ R.J i ^ 4 := by
  filter_upwards [(h.tendsto_log_prime_eq_lem h').eventually_lt_const (lt_add_one _), R.hU S.exp_le_lem_62,
    CoreArithmeticNs1618.core_arithmetic_eventually_lem_60 R, CoreArithmeticNs1618.convex_measure_eventually_lem_86 S,
    R.tendsto_abs_eventually_lem_2.eventually_ge_atTop (S.logPrimeSumDef T T' + 1)] with i hi hl matrix_eq_zero_lem_168 h1 hι s
  rw [div_lt_iff₀ (by positivity)] at hi
  have h_eq_hyp_502 := hl.trans (Real.rpow_le_self_of_one_le matrix_eq_zero_lem_168 (by norm_num))
  have := mul_le_mul hι (mul_le_mul_of_nonneg_right h_eq_hyp_502 (by linarith : (0 : ℝ) ≤ R.J i))
    (by positivity) (by linarith)
  simp only [mul_comm (S.A.matrixPrimeDef_8 _ _ _)]
  linarith [log_prime_prop_lem_2 (h.word i) (h'.word i) s,
    pow_le_pow_right₀ matrix_eq_zero_lem_168 (show 3 ≤ 4 by norm_num)]

private theorem WittSubspaceNs282.tendsto_prime_eq_lem (h : S.WittSubspaceNs282 T) (h' : S.WittSubspaceNs282 T') :
    Tendsto (fun p : ℕ × Nat.Primes => S.A.matrixPrimeDef_8 p.2 (T p.1) (T' p.1)) R.primeDef_32 (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (.of_forall fun _ => ENNReal.toReal_nonneg)
    (R.convex_measure_eventually_of_log_prime_lem _ (.of_forall fun _ _ => ENNReal.toReal_nonneg) (h.log_prime_sum_le_lem_34 h'))
  simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop two_ne_zero).comp (R.tendsto_abs_eventually_lem_2.comp R.tendsto_eventually_lem_6))

private theorem core_arithmetic_le_lem_4666 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] (a a' b b' : L) :
    convexMeasureDef_34 (a ⊔ a') (b ⊔ b') ≤ convexMeasureDef_34 a b + convexMeasureDef_34 a' b' := by
  refine (convex_measure_eq_zero_lem_780 _ (b ⊔ a') _).trans (add_le_add (convex_measure_le_lem_3904 a b a') ?_)
  rw [sup_comm b a', sup_comm b b']
  exact convex_measure_le_lem_3904 a' b' b

private theorem core_arithmetic_le_lem_4044 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] (a a' b b' : L) :
    convexMeasureDef_34 (a ⊓ a') (b ⊓ b') ≤ convexMeasureDef_34 a b + convexMeasureDef_34 a' b' := by
  refine (convex_measure_eq_zero_lem_780 _ (b ⊓ a') _).trans (add_le_add (mono_le_lem_122 a b a') ?_)
  rw [inf_comm b a', inf_comm b b']
  exact mono_le_lem_122 a' b' b

theorem ConvexMeasureNs1036.abs_eq_lem_14 (h : S.ConvexMeasureNs1036 T V) (h' : S.ConvexMeasureNs1036 T' V') : S.ConvexMeasureNs1036 (T ⊔ T') (V ⊔ V') := by
  exact ⟨h.tm.abs_eq_lem_14 h'.tm, squeeze_zero (fun _ => convex_measure_le_lem_3026 _ _) (fun p => (convex_measure_eq_zero_lem_780 _ _ _).trans
    (add_le_add (convex_measure_le_of_prime_lem_30 p.2 (h.tm.word _) (h'.tm.word _)).1 (core_arithmetic_le_lem_4666 _ _ _ _)))
    (by simpa using (h.tm.tendsto_prime_eq_lem h'.tm).add (h.sum_ne_zero_of_abs_lem.add h'.sum_ne_zero_of_abs_lem))⟩

theorem ConvexMeasureNs1036.convex_measure_prop_lem_8 (h : S.ConvexMeasureNs1036 T V) (h' : S.ConvexMeasureNs1036 T' V') : S.ConvexMeasureNs1036 (T ⊓ T') (V ⊓ V') := by
  exact ⟨h.tm.convex_measure_prop_lem_8 h'.tm, squeeze_zero (fun _ => convex_measure_le_lem_3026 _ _) (fun p => (convex_measure_eq_zero_lem_780 _ _ _).trans
    (add_le_add (convex_measure_le_of_prime_lem_30 p.2 (h.tm.word _) (h'.tm.word _)).2 (core_arithmetic_le_lem_4044 _ _ _ _)))
    (by simpa using (h.tm.tendsto_prime_eq_lem h'.tm).add (h.sum_ne_zero_of_abs_lem.add h'.sum_ne_zero_of_abs_lem))⟩

private theorem tendsto_prime_eq_lem_4 (T : S.MatrixLinearNs1734) :
    Tendsto (fun p : ℕ × Nat.Primes => val (S.A.red p.2 (T p.1))) R.primeDef_32 (𝓝 (val (S.IsSubmoduleIffPred T))) := by
  exact ((S.IrredStruct2.tendsto_eq_lem_292 T).comp R.tendsto_eventually_lem_6).congr fun p => (zmod_eq_lem_336 p.2 (T p.1)).symm

private theorem ConvexMeasureNs1036.tendsto_eq_lem_292 (h : S.ConvexMeasureNs1036 T V) :
    Tendsto (fun p => val (V p)) R.primeDef_32 (𝓝 (val (S.IsSubmoduleIffPred T))) := by
  exact (tendsto_prime_eq_lem_4 T).congr_dist
    (squeeze_zero (fun _ => dist_nonneg) (fun _ => abs_le_lem_772 _ _) h.sum_ne_zero_of_abs_lem)

theorem ConvexMeasureNs1036.tendsto_eq_lem_432 (h : S.ConvexMeasureNs1036 T V) (h' : S.ConvexMeasureNs1036 T' V') :
    Tendsto (fun p => rel (V p) (V' p)) R.primeDef_32 (𝓝 (rel (S.IsSubmoduleIffPred T) (S.IsSubmoduleIffPred T'))) := by
  have := h.tendsto_eq_lem_292.sub (h.convex_measure_prop_lem_8 h').tendsto_eq_lem_292
  rw [S.convex_measure_eq_lem_2728] at this
  exact this

private theorem tendsto_eventually_lem_46 : ∀ᶠ p in R.primeDef_32, (0 : ℝ) < S.lam p.1 := by
  exact R.tendsto_eventually_lem_6.eventually ((CoreArithmeticNs1618.convex_measure_eventually_lem_86 S).mono fun _ => zero_lt_one.trans_le)

private theorem tendsto_eq_of_abs_lem_6 (c : ℝ) :
    Tendsto (fun i => c * S.lam i / S.lam i) (R.U : Filter ℕ) (𝓝 c) := by
  refine tendsto_const_nhds.congr' ((CoreArithmeticNs1618.convex_measure_eventually_lem_86 S).mono fun i h => ?_)
  exact (mul_div_cancel_right₀ c (zero_lt_one.trans_le h).ne').symm

private theorem MatrixLinearExpansionNs.tendsto_eq_of_prime_lem_2 {w' : S.WittSubspaceNs26} (e : S.MatrixLinearExpansionNs w w') {a b : ℕ × Nat.Primes → ℝ}
    {α β : ℝ} (ha : Tendsto (fun p : ℕ × Nat.Primes => a p / S.lam p.1) R.primeDef_32 (𝓝 α))
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.primeDef_32 (𝓝 β)) (lt : β < α) :
    Tendsto (fun p => rel ((w p).step (a p)) ((w' p).step (b p))) R.primeDef_32 (𝓝 0) := by
  have hq := (e.tendsto_div_nhds_zero.pow 2).div_const (((α - β) / 2) ^ 2)
  rw [zero_pow two_ne_zero, zero_div] at hq
  refine squeeze_zero' (.of_forall fun _ => convex_measure_le_lem_3808 _ _) ?_ hq
  filter_upwards [(ha.sub hb).eventually (lt_mem_nhds (by linarith : (α - β) / 2 < α - β)),
    tendsto_eventually_lem_46] with p hp hl
  rw [← sub_div, lt_div_iff₀ hl] at hp
  have hr : 0 < (S.lam p.1 : ℝ) * ((α - β) / 2) := mul_pos hl (by linarith)
  calc _ ≤ rel ((w p).step (a p)) ((w' p).step (a p - S.lam p.1 * ((α - β) / 2))) :=
        convex_measure_le_lem_3936 _ ((w' p).anti (by linarith))
    _ ≤ _ := by
      rw [div_pow, div_div, ← mul_pow, le_div_iff₀ (pow_pos hr 2)]
      linarith [FilteredRingGrading.convex_measure_le_lem_842 (w p) (w' p) (a p) hr]

private theorem convex_measure_eventually_of_tendsto_prime_lem {ε : ℝ} (h : rel (S.IsSubmoduleIffPred T) (S.IsSubmoduleIffPred T') < ε)
    {e : ℕ × Nat.Primes → ℝ} (he : Tendsto e R.primeDef_32 (𝓝 0)) :
    ∀ᶠ p in R.primeDef_32, rel (S.A.red p.2 (T p.1)) (S.A.red p.2 (T' p.1)) + e p < ε := by
  have hT := ((tendsto_prime_eq_lem_4 T).sub (tendsto_prime_eq_lem_4 (T ⊓ T'))).add he
  filter_upwards [hT.eventually (gt_mem_nhds (by simpa [rel] using h))] with p hp
  have : val (S.A.red p.2 ((T ⊓ T') p.1)) ≤ _ :=
    ConvexMeasureNs2062.strict.monotone ((S.A.red p.2).monotone.map_inf_le (T p.1) (T' p.1))
  unfold rel; linarith

section ConvexMeasureNs1600
variable (h : S.PolynomialRingsNs6 x w) {β γ : ℝ} {b : ℕ × Nat.Primes → ℝ}
  (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.primeDef_32 (𝓝 β))
include h hb

private theorem PolynomialRingsNs6.tendsto_eq_lem_322 (lt : β < γ) (hT : S.IsSubmoduleIffPred T ≤ (S.IsCoreArithmeticEqPred10 x).step γ) :
    Tendsto (fun p => rel (S.A.red p.2 (T p.1)) ((w p).step (b p))) R.primeDef_32 (𝓝 0) := by
  obtain ⟨y, hy, hn⟩ := h
  have hc := (tendsto_eq_of_abs_lem_6 (S := S) ((β + γ) / 2)).comp R.tendsto_eventually_lem_6
  have hle := hT.trans (CoreArithmeticNs42.convex_measure_le_of_tendsto_lem_34 (S := S) hy (tendsto_eq_of_abs_lem_6 ((β + γ) / 2)) (by linarith))
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun p => ha.trans_le (convex_measure_le_lem_3808 _ _),
    fun ε hε => ?_⟩
  refine (convex_measure_eventually_of_tendsto_prime_lem ((convex_measure_eq_zero_lem_766 hle).trans_lt hε)
    (MatrixLinearExpansionNs.tendsto_eq_of_prime_lem_2 (a := fun p => (β + γ) / 2 * S.lam p.1) hn hc hb
      (by linarith))).mono
    fun p hp => (convex_measure_le_lem_2974 _ _ _).trans_lt hp

private theorem PolynomialRingsNs6.tendsto_eq_lem_466 (lt : γ < β) (hT : (S.IsCoreArithmeticEqPred10 x).step γ ≤ S.IsSubmoduleIffPred T) :
    Tendsto (fun p => rel ((w p).step (b p)) (S.A.red p.2 (T p.1))) R.primeDef_32 (𝓝 0) := by
  obtain ⟨y, hy, hn⟩ := h
  have hc := (tendsto_eq_of_abs_lem_6 (S := S) ((β + γ) / 2)).comp R.tendsto_eventually_lem_6
  have hle := (CoreArithmeticNs42.convex_measure_le_lem_1098 (S := S) hy (tendsto_eq_of_abs_lem_6 ((β + γ) / 2)) (by linarith)).trans hT
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun p => ha.trans_le (convex_measure_le_lem_3808 _ _),
    fun ε hε => ?_⟩
  refine (convex_measure_eventually_of_tendsto_prime_lem ((convex_measure_eq_zero_lem_766 hle).trans_lt hε)
    (MatrixLinearExpansionNs.tendsto_eq_of_prime_lem_2 (b := fun p => (β + γ) / 2 * S.lam p.1) (MatrixLinearExpansionNs.symm hn) hb hc
      (by linarith))).mono fun p hp => ?_
  exact (convex_measure_le_lem_2974 _ _ _).trans_lt ((add_comm _ _).trans_lt hp)

private theorem PolynomialRingsNs6.convex_measure_le_of_tendsto_lem_24 (lt : β < γ) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.primeDef_32 (𝓝 G)) :
    val ((S.IsCoreArithmeticEqPred10 x).step γ) ≤ G := by
  have e := h.tendsto_eq_lem_322 hb lt (S.convex_measure_eq_lem_5514 ((S.IsCoreArithmeticEqPred10 x).step γ)).le
  have := le_of_tendsto_of_tendsto ((tendsto_prime_eq_lem_4 (S.core_arithmetic_eq_zero_lem_8 ((S.IsCoreArithmeticEqPred10 x).step γ))).sub e)
    hG (.of_forall fun p => by simp only [rel, sub_sub_cancel]; exact convex_measure_le_lem_2072 inf_le_right)
  rwa [sub_zero, S.convex_measure_eq_lem_5514] at this

private theorem PolynomialRingsNs6.convex_measure_le_of_tendsto_lem_32 (lt : γ < β) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.primeDef_32 (𝓝 G)) :
    G ≤ val ((S.IsCoreArithmeticEqPred10 x).step γ) := by
  have e := h.tendsto_eq_lem_466 hb lt (S.convex_measure_eq_lem_5514 ((S.IsCoreArithmeticEqPred10 x).step γ)).ge
  have := le_of_tendsto_of_tendsto hG ((tendsto_prime_eq_lem_4 (S.core_arithmetic_eq_zero_lem_8 ((S.IsCoreArithmeticEqPred10 x).step γ))).add e)
    (.of_forall fun p => by
      dsimp only [rel]; rw [add_sub_left_comm]
      exact le_add_of_nonneg_right (sub_nonneg.2 (convex_measure_le_lem_2072 inf_le_right)))
  rwa [add_zero, S.convex_measure_eq_lem_5514] at this

end ConvexMeasureNs1600

theorem PolynomialRingsNs6.convex_measure_eq_of_cont_tendsto_lem_2 (h : S.PolynomialRingsNs6 x w) {β : ℝ}
    (hc : ContinuousAt (fun c => val ((S.IsCoreArithmeticEqPred10 x).step c)) β) (hT : S.WittSubspaceNs282 T)
    (e : S.IsSubmoduleIffPred T = (S.IsCoreArithmeticEqPred10 x).step β) {b : ℕ × Nat.Primes → ℝ}
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.primeDef_32 (𝓝 β)) :
    S.ConvexMeasureNs1036 T fun p => (w p).step (b p) := by
  refine ⟨hT, tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun p => ha.trans_le
    (convex_measure_le_lem_3026 _ _), fun ε hε => ?_⟩⟩
  have core_arithmetic_eq_lem_15176 := hc.eventually_mem (Metric.ball_mem_nhds _ (half_pos hε))
  obtain ⟨γ, lt, hγ⟩ := core_arithmetic_eq_lem_15176.exists_gt
  obtain ⟨γ', schemes_curves_lt_lem_130, hγ'⟩ := core_arithmetic_eq_lem_15176.exists_lt
  simp only [Metric.mem_ball, Real.dist_eq] at hγ hγ'
  filter_upwards [convex_measure_eventually_of_tendsto_prime_lem (T' := S.core_arithmetic_eq_zero_lem_8 ((S.IsCoreArithmeticEqPred10 x).step γ)) (ε := ε / 2) (by
      rw [e, S.convex_measure_eq_lem_5514, convex_measure_eq_zero_lem_872, sup_eq_left.2 ((S.IsCoreArithmeticEqPred10 x).anti lt.le)]
      linarith [(abs_lt.1 hγ).1]) (h.tendsto_eq_lem_322 hb lt (S.convex_measure_eq_lem_5514 _).le),
    convex_measure_eventually_of_tendsto_prime_lem (T := S.core_arithmetic_eq_zero_lem_8 ((S.IsCoreArithmeticEqPred10 x).step γ')) (T' := T) (ε := ε / 2) (by
      rw [e, S.convex_measure_eq_lem_5514, convex_measure_eq_zero_lem_872, sup_eq_left.2 ((S.IsCoreArithmeticEqPred10 x).anti schemes_curves_lt_lem_130.le)]
      linarith [(abs_lt.1 hγ').2]) (h.tendsto_eq_lem_466 hb schemes_curves_lt_lem_130 (S.convex_measure_eq_lem_5514 _).ge)] with p p1 p2
  rw [convex_measure_le_lem_906, ← add_halves ε]
  exact add_lt_add ((convex_measure_le_lem_2974 _ _ _).trans_lt p1)
    ((convex_measure_le_lem_2974 _ _ _).trans_lt ((add_comm _ _).trans_lt p2))

private theorem convex_measure_eq_lem_1696 {L : Type*} [CoreArithmeticExtendNs4 L] {y : FilteredRingGrading L} {d t : ℝ} (pos : 0 < t)
    (law : y.schemes_curves_eq_lem_2 = ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal) (c : ℝ) :
    val (y.step (c * t)) = IsAbsLePred54 (d / t) c := by
  have hg : ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal =
      (ProbabilityTheory.gaussianReal 0 1).map (d * ·) := by
    rw [ProbabilityTheory.gaussianReal_map_const_mul]; congr 1
    · simp
    · ext; simp [sq_nonneg]
  rw [← FilteredRingGrading.convex_measure_eq_lem_1800, law, hg, map_measureReal_apply (measurable_const_mul d) measurableSet_Ici,
    IsAbsLePred54]
  congr 1; ext z
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, div_mul_eq_mul_div,
    le_div_iff₀ pos]

theorem PolynomialRingsNs6.cont_eq_lem_388 (h : S.PolynomialRingsNs6 x w) (hx : x ≠ 0)
    (hw : ∀ᶠ p in R.primeDef_32,
      (w p).schemes_curves_eq_lem_2 = ProbabilityTheory.gaussianReal 0 (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (w p) ^ 2).toNNReal) :
    Continuous fun c => val ((S.IsCoreArithmeticEqPred10 x).step c) := by
  have hN : Continuous fun c => IsAbsLePred54 (norm_integral_eq_of_measurable_lem x) c := continuous_iff_continuousAt.2 fun c =>
    (ConvexMeasureNs140.cont_eq_lem_132 (dist_ne_zero.2 hx) c).comp
      (continuousAt_const.prodMk continuousAt_id)
  have hG (c : ℝ) : Tendsto (fun p => val ((w p).step (c * S.lam p.1))) R.primeDef_32
      (𝓝 (IsAbsLePred54 (norm_integral_eq_of_measurable_lem x) c)) :=
    ((ConvexMeasureNs140.cont_eq_lem_132 (dist_ne_zero.2 hx) c).tendsto.comp
      (h.tendsto_eq_lem_524.prodMk_nhds tendsto_const_nhds)).congr'
      (by filter_upwards [hw, tendsto_eventually_lem_46] with p hp hl using (convex_measure_eq_lem_1696 hl hp c).symm)
  convert hN using 1
  funext γ
  exact le_antisymm
    (ge_of_tendsto ((hN.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Iio γ)))
      (eventually_nhdsWithin_of_forall fun c hc =>
        h.convex_measure_le_of_tendsto_lem_24 ((tendsto_eq_of_abs_lem_6 c).comp R.tendsto_eventually_lem_6) hc (hG c)))
    (le_of_tendsto ((hN.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Ioi γ)))
      (eventually_nhdsWithin_of_forall fun c hc =>
        h.convex_measure_le_of_tendsto_lem_32 ((tendsto_eq_of_abs_lem_6 c).comp R.tendsto_eventually_lem_6) hc (hG c)))

end ConvexMeasureNs30
end PlacedTensorLiouville.Heights
