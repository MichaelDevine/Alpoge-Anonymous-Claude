module

public import Proofs.ConvexMeasure.HeightsIndexLogSumMem
public import Proofs.ConvexMeasure.HeightsWittSubspaceNs26
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart46
import Proofs.ConvexMeasure.ConvexMeasureNs140ContEq132
import Proofs.CoreArithmetic.CoreArithmeticNs1618TendstoEventually44
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1130

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.Heights
open CoreArithmeticNs3666 ConvexMeasureNs2062

namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} {S : ConvexMeasureNs30 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.MatrixLinearNs1734}
variable {V V' : S.MatrixLinearNs812} {w : S.WittSubspaceNs26}

private theorem zmod_eq_lem_336 (P : Nat.Primes) (U : S.A.M.Sub Unit) : val (S.A.red P U) = val U := S.A.convex_measure_eq_lem_6836 P U

private theorem convex_measure_le_of_prime_lem_6 (P : Nat.Primes) {U U' : S.A.M.Sub Unit} (h : S.A.ConvexMeasureNs104 U) (h' : S.A.ConvexMeasureNs104 U') :
    val (S.A.red P (U ⊔ U')) - val (S.A.red P U ⊔ S.A.red P U') ≤ S.A.matrixPrimeDef_8 P U U' := by
  have fin := MatrixLinearNs110.log_ne_zero_of_matrix_lem P
    (S.d.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) _ (MatrixLinearNs110.convex_measure_eq_lem_7706 h h'))
  have cast : ∀ (K : Type) [CommRing K],
      matrixMatrixDef_262 K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 :=
    fun K _ => by ext i (j | j) <;> simp
  obtain ⟨le, index⟩ := S.A.convex_measure_le_of_matrix_lem_34 P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (MatrixLinearNs110.matrix_linear_prop_lem_1388 U U')
  have bound := ENNReal.toReal_mono fin index
  rw [ConvexMeasureNs826.core_arithmetic_le_lem_3296 le, ← MatrixLinearNs110.matrix_ne_lem_22, ← MatrixLinearNs110.matrix_eq_lem_808] at bound
  simpa only [MatrixLinearNs110.matrix_linear_prop_lem_1388, cast, S.A.matrix_linear_eq_of_finrank_lem_2, CoreArithmeticNs170.Sub.matrix_eq_lem_624, CoreArithmeticNs170.Sub.matrix_eq_lem, ConvexMeasureNs826.convex_measure_eq_lem_1920] using bound

theorem convex_measure_le_of_prime_lem_30 (P : Nat.Primes) {U U' : S.A.M.Sub Unit} (h : S.A.ConvexMeasureNs104 U) (h' : S.A.ConvexMeasureNs104 U') :
    convexMeasureDef_34 (S.A.red P (U ⊔ U')) (S.A.red P U ⊔ S.A.red P U') ≤ S.A.matrixPrimeDef_8 P U U' ∧
    convexMeasureDef_34 (S.A.red P (U ⊓ U')) (S.A.red P U ⊓ S.A.red P U') ≤ S.A.matrixPrimeDef_8 P U U' := by
  have bound := convex_measure_le_of_prime_lem_6 P h h'
  rw [convex_measure_le_lem_2826, convex_measure_eq_lem_1834 ((S.A.red P).mono.le_map_sup U U'), convex_measure_eq_lem_1834 ((S.A.red P).mono.map_inf_le U U')]
  refine ⟨bound, ?_⟩
  have above := matrix_linear_exists_of_matrix_lem_30 U U'
  have below := matrix_linear_exists_of_matrix_lem_30 (S.A.red P U) (S.A.red P U')
  simp only [zmod_eq_lem_336] at bound below ⊢
  linarith

private theorem WittSubspaceNs282.log_prime_sum_le_lem_34 (h : S.WittSubspaceNs282 T) (h' : S.WittSubspaceNs282 T') : ∀ᶠ i in (R.U : Filter ℕ),
    ∀ s : Finset Nat.Primes, ∑ P ∈ s, S.A.matrixPrimeDef_8 P (T i) (T' i) * Real.log P ≤ R.J i ^ 4 := by
  filter_upwards [(h.tendsto_log_prime_eq_lem h').eventually_le_const (lt_add_one _), CoreArithmeticNs1618.convex_measure_eventually_lem_86 S, CoreArithmeticNs1618.core_arithmetic_eventually_lem_60 R,
    R.hU S.exp_le_lem_62, (R.matrix_eq_zero_lem_168.mono_left R.hU).eventually_ge_atTop (S.logPrimeSumDef T T' + 1)] with i hi one matrix_eq_zero_lem_168 range matrix_linear_mem_of_mvpoly_poly_lem_134 s
  have lam : (S.lam i : ℝ) ≤ R.J i :=
    le_trans range ((Real.rpow_le_rpow_of_exponent_le matrix_eq_zero_lem_168 (by norm_num)).trans_eq (Real.rpow_one _))
  rw [div_le_iff₀ (by positivity)] at hi
  calc ∑ P ∈ s, S.A.matrixPrimeDef_8 P (T i) (T' i) * Real.log P
      = ∑ P ∈ s, Real.log P * S.A.matrixPrimeDef_8 P (T i) (T' i) := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ (S.logPrimeSumDef T T' + 1) * (S.lam i * R.J i) := (log_prime_prop_lem_2 (h.word i) (h'.word i) s).trans hi
    _ ≤ R.J i * (R.J i * R.J i) := by gcongr
    _ = R.J i ^ 3 := by ring
    _ ≤ R.J i ^ 4 := pow_le_pow_right₀ matrix_eq_zero_lem_168 (by norm_num)

private theorem WittSubspaceNs282.tendsto_prime_eq_lem (h : S.WittSubspaceNs282 T) (h' : S.WittSubspaceNs282 T') :
    Tendsto (fun p : ℕ × Nat.Primes => S.A.matrixPrimeDef_8 p.2 (T p.1) (T' p.1)) R.primeDef_32 (𝓝 0) := by
  have nonneg : ∀ i P, 0 ≤ S.A.matrixPrimeDef_8 P (T i) (T' i) := fun _ _ => ENNReal.toReal_nonneg
  have top := (tendsto_pow_atTop two_ne_zero).comp ((R.matrix_eq_zero_lem_168.mono_left R.hU).comp R.tendsto_eventually_lem_6)
  exact squeeze_zero' (.of_forall fun _ => nonneg _ _)
    (R.convex_measure_eventually_of_log_prime_lem _ (.of_forall nonneg) (h.log_prime_sum_le_lem_34 h')) (tendsto_const_nhds.div_atTop top)

private theorem core_arithmetic_le_lem_4666 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] (a a' b b' : L) :
    convexMeasureDef_34 (a ⊔ a') (b ⊔ b') ≤ convexMeasureDef_34 a b + convexMeasureDef_34 a' b' := by
  have right := convex_measure_le_lem_3904 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [convex_measure_eq_zero_lem_780 (a ⊔ a') (b ⊔ a') (b ⊔ b'), convex_measure_le_lem_3904 a b a']

private theorem core_arithmetic_le_lem_4044 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] (a a' b b' : L) :
    convexMeasureDef_34 (a ⊓ a') (b ⊓ b') ≤ convexMeasureDef_34 a b + convexMeasureDef_34 a' b' := by
  have right := mono_le_lem_122 a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [convex_measure_eq_zero_lem_780 (a ⊓ a') (b ⊓ a') (b ⊓ b'), mono_le_lem_122 a b a']

theorem ConvexMeasureNs1036.abs_eq_lem_14 (h : S.ConvexMeasureNs1036 T V) (h' : S.ConvexMeasureNs1036 T' V') : S.ConvexMeasureNs1036 (T ⊔ T') (V ⊔ V') := by
  refine ⟨h.tm.abs_eq_lem_14 h'.tm, squeeze_zero (fun _ => convex_measure_le_lem_3026 _ _) (fun p => ?_)
    (by simpa using (h.tm.tendsto_prime_eq_lem h'.tm).add (h.sum_ne_zero_of_abs_lem.add h'.sum_ne_zero_of_abs_lem))⟩
  exact (convex_measure_eq_zero_lem_780 _ _ _).trans
    (add_le_add (convex_measure_le_of_prime_lem_30 p.2 (h.tm.word p.1) (h'.tm.word p.1)).1 (core_arithmetic_le_lem_4666 _ _ _ _))

theorem ConvexMeasureNs1036.convex_measure_prop_lem_8 (h : S.ConvexMeasureNs1036 T V) (h' : S.ConvexMeasureNs1036 T' V') : S.ConvexMeasureNs1036 (T ⊓ T') (V ⊓ V') := by
  refine ⟨h.tm.convex_measure_prop_lem_8 h'.tm, squeeze_zero (fun _ => convex_measure_le_lem_3026 _ _) (fun p => ?_)
    (by simpa using (h.tm.tendsto_prime_eq_lem h'.tm).add (h.sum_ne_zero_of_abs_lem.add h'.sum_ne_zero_of_abs_lem))⟩
  exact (convex_measure_eq_zero_lem_780 _ _ _).trans
    (add_le_add (convex_measure_le_of_prime_lem_30 p.2 (h.tm.word p.1) (h'.tm.word p.1)).2 (core_arithmetic_le_lem_4044 _ _ _ _))

private theorem tendsto_prime_eq_lem_4 (T : S.MatrixLinearNs1734) :
    Tendsto (fun p : ℕ × Nat.Primes => val (S.A.red p.2 (T p.1))) R.primeDef_32 (𝓝 (val (S.IsSubmoduleIffPred T))) :=
  ((S.IrredStruct2.tendsto_eq_lem_292 T).comp R.tendsto_eventually_lem_6).congr fun p => (zmod_eq_lem_336 p.2 _).symm

private theorem ConvexMeasureNs1036.tendsto_eq_lem_292 (h : S.ConvexMeasureNs1036 T V) : Tendsto (fun p => val (V p)) R.primeDef_32 (𝓝 (val (S.IsSubmoduleIffPred T))) :=
  (tendsto_prime_eq_lem_4 T).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun _ => abs_le_lem_772 _ _) h.sum_ne_zero_of_abs_lem)

theorem ConvexMeasureNs1036.tendsto_eq_lem_432 (h : S.ConvexMeasureNs1036 T V) (h' : S.ConvexMeasureNs1036 T' V') :
    Tendsto (fun p => rel (V p) (V' p)) R.primeDef_32 (𝓝 (rel (S.IsSubmoduleIffPred T) (S.IsSubmoduleIffPred T'))) := by
  simp only [convex_measure_eq_zero_lem_872, ← convex_measure_eq_lem_4752]
  exact (h.abs_eq_lem_14 h').tendsto_eq_lem_292.sub h'.tendsto_eq_lem_292

private theorem tendsto_eventually_lem_46 : ∀ᶠ p in R.primeDef_32, (0 : ℝ) < S.lam p.1 :=
  R.tendsto_eventually_lem_6.eventually ((CoreArithmeticNs1618.tendsto_eventually_lem_44 S).eventually_gt_atTop 0)

private theorem tendsto_eq_of_abs_lem_6 (c : ℝ) : Tendsto (fun i => c * S.lam i / S.lam i) (R.U : Filter ℕ) (𝓝 c) :=
  tendsto_const_nhds.congr' (((CoreArithmeticNs1618.tendsto_eventually_lem_44 S).eventually_gt_atTop 0).mono fun _ pos =>
    (mul_div_cancel_right₀ c pos.ne').symm)

private theorem MatrixLinearExpansionNs.tendsto_eq_of_prime_lem_2 {w' : S.WittSubspaceNs26} (e : S.MatrixLinearExpansionNs w w') {a b : ℕ × Nat.Primes → ℝ} {α β : ℝ}
    (ha : Tendsto (fun p : ℕ × Nat.Primes => a p / S.lam p.1) R.primeDef_32 (𝓝 α))
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.primeDef_32 (𝓝 β)) (lt : β < α) :
    Tendsto (fun p => rel ((w p).step (a p)) ((w' p).step (b p))) R.primeDef_32 (𝓝 0) := by
  have abelian_heights_eq_lem_3072 := ha.sub hb
  have lim := (e.tendsto_div_nhds_zero.div abelian_heights_eq_lem_3072 (sub_pos.2 lt).ne').pow 2
  rw [zero_div, zero_pow two_ne_zero] at lim
  refine squeeze_zero' (.of_forall fun _ => convex_measure_le_lem_3808 _ _) ?_ lim
  filter_upwards [abelian_heights_eq_lem_3072.eventually_const_lt (sub_pos.2 lt), tendsto_eventually_lem_46 (S := S)] with p hp pos
  rw [← sub_div, div_pos_iff_of_pos_right pos] at hp
  have matrix_linear_le_lem_2112 := FilteredRingGrading.convex_measure_le_lem_842 (w p) (w' p) (a p) hp
  rw [sub_sub_cancel, ← le_div_iff₀' (by positivity), ← div_pow] at matrix_linear_le_lem_2112
  rwa [Pi.div_apply, ← sub_div, div_div_div_cancel_right₀ pos.ne']

section ConvexMeasureNs1600
variable (h : S.PolynomialRingsNs6 x w) {β γ : ℝ} {b : ℕ × Nat.Primes → ℝ}
  (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.primeDef_32 (𝓝 β))
include h hb

private theorem PolynomialRingsNs6.tendsto_eq_lem_322 (lt : β < γ) (hT : S.IsSubmoduleIffPred T ≤ (S.IsCoreArithmeticEqPred10 x).step γ) :
    Tendsto (fun p => rel (S.A.red p.2 (T p.1)) ((w p).step (b p))) R.primeDef_32 (𝓝 0) := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨c, low, high⟩ := exists_between lt
  have first := (S.IrredStruct2.tendsto_iff_lem_10.1 (hT.trans (CoreArithmeticNs42.convex_measure_le_of_tendsto_lem_34 hy (tendsto_eq_of_abs_lem_6 c) high))).comp R.tendsto_eventually_lem_6
  have second := MatrixLinearExpansionNs.tendsto_eq_of_prime_lem_2 e ((tendsto_eq_of_abs_lem_6 c).comp R.tendsto_eventually_lem_6) hb low
  refine squeeze_zero (fun _ => convex_measure_le_lem_3808 _ _) (fun p => ?_) (by simpa using first.add second)
  exact (convex_measure_le_lem_2974 _ _ _).trans (add_le_add (convex_measure_le_of_mono_lem (S.A.red p.2).mono (zmod_eq_lem_336 p.2) _ _) le_rfl)

private theorem PolynomialRingsNs6.tendsto_eq_lem_466 (lt : γ < β) (hT : (S.IsCoreArithmeticEqPred10 x).step γ ≤ S.IsSubmoduleIffPred T) :
    Tendsto (fun p => rel ((w p).step (b p)) (S.A.red p.2 (T p.1))) R.primeDef_32 (𝓝 0) := by
  obtain ⟨y, hy, e⟩ := h
  have first := MatrixLinearExpansionNs.tendsto_eq_of_prime_lem_2 (MatrixLinearExpansionNs.symm e) hb ((tendsto_eq_of_abs_lem_6 γ).comp R.tendsto_eventually_lem_6) lt
  have second := (S.IrredStruct2.tendsto_iff_lem_10.1 ((CoreArithmeticNs42.convex_measure_le_lem_1098 hy (tendsto_eq_of_abs_lem_6 γ) le_rfl).trans hT)).comp R.tendsto_eventually_lem_6
  refine squeeze_zero (fun _ => convex_measure_le_lem_3808 _ _) (fun p => ?_) (by simpa using first.add second)
  exact (convex_measure_le_lem_2974 _ _ _).trans (add_le_add le_rfl (convex_measure_le_of_mono_lem (S.A.red p.2).mono (zmod_eq_lem_336 p.2) _ _))

private theorem PolynomialRingsNs6.convex_measure_le_of_tendsto_lem_24 (lt : β < γ) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.primeDef_32 (𝓝 G)) : val ((S.IsCoreArithmeticEqPred10 x).step γ) ≤ G := by
  have lim := hG.add (h.tendsto_eq_lem_322 hb lt (S.convex_measure_eq_lem_5514 _).le)
  rw [add_zero] at lim
  rw [← S.convex_measure_eq_lem_5514 ((S.IsCoreArithmeticEqPred10 x).step γ)]
  refine le_of_tendsto_of_tendsto' (tendsto_prime_eq_lem_4 _) lim fun p => ?_
  exact sub_le_iff_le_add'.1 ((abs_le_lem_1380 _ _).trans_le (sub_le_self _ (convex_measure_le_lem_3808 _ _)))

private theorem PolynomialRingsNs6.convex_measure_le_of_tendsto_lem_32 (lt : γ < β) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.primeDef_32 (𝓝 G)) : G ≤ val ((S.IsCoreArithmeticEqPred10 x).step γ) := by
  have lim := (tendsto_prime_eq_lem_4 (S.core_arithmetic_eq_zero_lem_8 ((S.IsCoreArithmeticEqPred10 x).step γ))).add (h.tendsto_eq_lem_466 hb lt (S.convex_measure_eq_lem_5514 _).ge)
  rw [add_zero, S.convex_measure_eq_lem_5514] at lim
  refine le_of_tendsto_of_tendsto' hG lim fun p => ?_
  exact sub_le_iff_le_add'.1 ((abs_le_lem_1380 _ _).trans_le (sub_le_self _ (convex_measure_le_lem_3808 _ _)))

end ConvexMeasureNs1600

private theorem convex_measure_eventually_of_tendsto_prime_lem {ε : ℝ} (h : rel (S.IsSubmoduleIffPred T) (S.IsSubmoduleIffPred T') < ε) {e : ℕ × Nat.Primes → ℝ}
    (he : Tendsto e R.primeDef_32 (𝓝 0)) :
    ∀ᶠ p in R.primeDef_32, rel (S.A.red p.2 (T p.1)) (S.A.red p.2 (T' p.1)) + e p < ε := by
  have lim := ((S.IrredStruct2.tendsto_eq_lem_432 T T').comp R.tendsto_eventually_lem_6).add he
  rw [add_zero] at lim
  exact (lim.eventually_lt_const h).mono fun p hp =>
    (add_le_add (convex_measure_le_of_mono_lem (S.A.red p.2).mono (zmod_eq_lem_336 p.2) _ _) le_rfl).trans_lt hp

theorem PolynomialRingsNs6.convex_measure_eq_of_cont_tendsto_lem_2 (h : S.PolynomialRingsNs6 x w) {β : ℝ} (hc : ContinuousAt (fun c => val ((S.IsCoreArithmeticEqPred10 x).step c)) β) (hT : S.WittSubspaceNs282 T)
    (e : S.IsSubmoduleIffPred T = (S.IsCoreArithmeticEqPred10 x).step β) {b : ℕ × Nat.Primes → ℝ}
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.primeDef_32 (𝓝 β)) :
    S.ConvexMeasureNs1036 T fun p => (w p).step (b p) := by
  have drop : ∀ {a c : ℝ}, c ≤ a → rel ((S.IsCoreArithmeticEqPred10 x).step c) ((S.IsCoreArithmeticEqPred10 x).step a) =
      val ((S.IsCoreArithmeticEqPred10 x).step c) - val ((S.IsCoreArithmeticEqPred10 x).step a) := fun le => by
    rw [rel, inf_eq_right.2 ((S.IsCoreArithmeticEqPred10 x).anti le)]
  refine ⟨hT, ?_⟩
  simp only [convex_measure_le_lem_906]
  rw [← add_zero 0]
  refine Tendsto.add (tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (convex_measure_le_lem_3808 _ _), fun ε hε => ?_⟩)
    (tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (convex_measure_le_lem_3808 _ _), fun ε hε => ?_⟩)
  ·
    obtain ⟨γ, sum_ne_zero_of_abs_lem, lt⟩ := (((hc.eventually (lt_mem_nhds (sub_lt_self _ hε))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi β))).exists
    have small : rel (S.IsSubmoduleIffPred T) (S.IsSubmoduleIffPred (S.core_arithmetic_eq_zero_lem_8 ((S.IsCoreArithmeticEqPred10 x).step γ))) < ε := by
      rw [e, S.convex_measure_eq_lem_5514, drop (le_of_lt lt)]
      linarith
    filter_upwards [convex_measure_eventually_of_tendsto_prime_lem small (h.tendsto_eq_lem_322 hb lt (S.convex_measure_eq_lem_5514 _).le)] with p hp
    exact (convex_measure_le_lem_2974 _ _ _).trans_lt hp
  ·
    obtain ⟨γ, sum_ne_zero_of_abs_lem, lt⟩ := (((hc.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Iio β))).exists
    have small : rel (S.IsSubmoduleIffPred (S.core_arithmetic_eq_zero_lem_8 ((S.IsCoreArithmeticEqPred10 x).step γ))) (S.IsSubmoduleIffPred T) < ε := by
      rw [e, S.convex_measure_eq_lem_5514, drop (le_of_lt lt)]
      linarith
    filter_upwards [convex_measure_eventually_of_tendsto_prime_lem small (h.tendsto_eq_lem_466 hb lt (S.convex_measure_eq_lem_5514 _).ge)] with p hp
    exact (convex_measure_le_lem_2974 _ _ _).trans_lt ((add_comm _ _).trans_lt hp)

private theorem convex_measure_eq_lem_1696 {L : Type*} [CoreArithmeticExtendNs4 L] {y : FilteredRingGrading L} {d t : ℝ} (pos : 0 < t)
    (law : y.schemes_curves_eq_lem_2 = ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal) (c : ℝ) :
    val (y.step (c * t)) = IsAbsLePred54 (d / t) c := by
  have scale := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) d
  rw [mul_zero, mul_one, ← Real.toNNReal_of_nonneg (sq_nonneg d)] at scale
  rw [← FilteredRingGrading.convex_measure_eq_lem_1800, law, ← scale, map_measureReal_apply (by fun_prop) measurableSet_Ici, IsAbsLePred54]
  congr 1
  ext a
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, div_mul_eq_mul_div, le_div_iff₀ pos]

theorem PolynomialRingsNs6.cont_eq_lem_388 (h : S.PolynomialRingsNs6 x w) (hx : x ≠ 0)
    (hw : ∀ᶠ p in R.primeDef_32, (w p).schemes_curves_eq_lem_2 = ProbabilityTheory.gaussianReal 0 (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (w p) ^ 2).toNNReal) :
    Continuous fun c => val ((S.IsCoreArithmeticEqPred10 x).step c) := by
  have ne : norm_integral_eq_of_measurable_lem x ≠ 0 := fun e => hx (dist_eq_zero.1 e)
  have cont : Continuous (IsAbsLePred54 (norm_integral_eq_of_measurable_lem x)) := continuous_iff_continuousAt.2 fun c =>
    (ConvexMeasureNs140.cont_eq_lem_132 ne c).comp (f := fun c => (norm_integral_eq_of_measurable_lem x, c)) (by fun_prop)
  have level : ∀ c : ℝ, Tendsto (fun p : ℕ × Nat.Primes => c * S.lam p.1 / S.lam p.1) R.primeDef_32 (𝓝 c) :=
    fun c => (tendsto_eq_of_abs_lem_6 c).comp R.tendsto_eventually_lem_6
  have lim : ∀ c, Tendsto (fun p => val ((w p).step (c * S.lam p.1))) R.primeDef_32 (𝓝 (IsAbsLePred54 (norm_integral_eq_of_measurable_lem x) c)) := fun c => by
    refine ((ConvexMeasureNs140.cont_eq_lem_132 ne c).tendsto.comp (h.tendsto_eq_lem_524.prodMk_nhds tendsto_const_nhds)).congr' ?_
    filter_upwards [hw, tendsto_eventually_lem_46 (S := S)] with p law pos
    exact (convex_measure_eq_lem_1696 pos law c).symm
  refine cont.congr fun γ => le_antisymm
    (le_of_tendsto ((cont.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Ioi γ))) ?_)
    (ge_of_tendsto ((cont.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Iio γ))) ?_)
  · filter_upwards [self_mem_nhdsWithin] with c hc
    exact h.convex_measure_le_of_tendsto_lem_32 (level c) hc (lim c)
  · filter_upwards [self_mem_nhdsWithin] with c hc
    exact h.convex_measure_le_of_tendsto_lem_24 (level c) hc (lim c)

end ConvexMeasureNs30
end PlacedTensorLiouville.Heights
