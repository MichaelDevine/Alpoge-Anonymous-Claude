module

public import Proofs.Measure.MeasurePrimeCoprimeEq
public import Proofs.Measure.MeasureTendstoEventually8
import Proofs.Measure.MeasureIntegralMatrixEq4
import Proofs.Measure.MeasurableMeasureIntegral15
import Proofs.Topology.TendstoEventuallyNhds2
import Proofs.Measure.MeasureIntegrableFilterDefs

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.AuxNs1028
open aux_sym_10020 AuxStruct315

namespace AuxStruct10
variable {R : AuxNs6363} {S : AuxStruct10 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.AuxNs4330}
variable {V V' : S.AuxNs2056} {w : S.aux_sym_122}

private theorem aux_eq_lem_4768 (P : Nat.Primes) (U : S.A.M.Sub Unit) : val (S.A.red P U) = val U := S.A.aux_sym_9838 P U

private theorem aux_le_lem_2575 (P : Nat.Primes) {U U' : S.A.M.Sub Unit} (h : S.A.AuxNs457 U) (h' : S.A.AuxNs457 U') :
    val (S.A.red P (U ⊔ U')) - val (S.A.red P U ⊔ S.A.red P U') ≤ S.A.auxDef_9267 P U U' := by
  have fin := aux_sym_279.aux_ne_lem_227 P
    (S.d.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) _ (aux_sym_279.aux_lem_33532 h h'))
  have cast : ∀ (K : Type) [CommRing K],
      aux_sym_9362 K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 :=
    fun K _ => by ext i (j | j) <;> simp
  obtain ⟨le, index⟩ := S.A.aux_sym_8319 P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (aux_sym_279.aux_decl_764 U U')
  have bound := ENNReal.toReal_mono fin index
  rw [aux_sym_3844.aux_eq_lem_7888 le, ← aux_sym_279.eq_of_matrix_lem_838, ← aux_sym_279.matrix_eq_lem_88] at bound
  simpa only [aux_sym_279.aux_decl_764, cast, S.A.aux_sym_1430, AuxStruct26.Sub.matrix_eq_lem_72, AuxStruct26.Sub.aux_lem_78, aux_sym_3844.aux_eq_lem_4150] using bound

theorem aux_le_lem_9681 (P : Nat.Primes) {U U' : S.A.M.Sub Unit} (h : S.A.AuxNs457 U) (h' : S.A.AuxNs457 U') :
    aux_decl_247 (S.A.red P (U ⊔ U')) (S.A.red P U ⊔ S.A.red P U') ≤ S.A.auxDef_9267 P U U' ∧
    aux_decl_247 (S.A.red P (U ⊓ U')) (S.A.red P U ⊓ S.A.red P U') ≤ S.A.auxDef_9267 P U U' := by
  have bound := aux_le_lem_2575 P h h'
  rw [aux_eq_lem_10867, aux_eq_lem_3923 ((S.A.red P).mono.le_map_sup U U'), aux_eq_lem_3923 ((S.A.red P).mono.map_inf_le U U')]
  refine ⟨bound, ?_⟩
  have above := aux_sym_4634 U U'
  have below := aux_sym_4634 (S.A.red P U) (S.A.red P U')
  simp only [aux_eq_lem_4768] at bound below ⊢
  linarith

private theorem aux_sym_2464.eventually_filter_le_lem_110 (h : S.aux_sym_2464 T) (h' : S.aux_sym_2464 T') : ∀ᶠ i in (R.U : Filter ℕ),
    ∀ s : Finset Nat.Primes, ∑ P ∈ s, S.A.auxDef_9267 P (T i) (T' i) * Real.log P ≤ R.J i ^ 4 := by
  filter_upwards [(h.tendsto_nhds_lem_54 h').eventually_le_const (lt_add_one _), AuxNs2793.aux_le_lem_6335 S, AuxNs2793.aux_le_lem_4201 R,
    R.hU S.aux_sym_1290, (R.aux_sym_5952.mono_left R.hU).eventually_ge_atTop (S.aux_decl_345 T T' + 1)] with i hi one aux_sym_5952 range aux_sym_7269 s
  have lam : (S.lam i : ℝ) ≤ R.J i :=
    le_trans range ((Real.rpow_le_rpow_of_exponent_le aux_sym_5952 (by norm_num)).trans_eq (Real.rpow_one _))
  rw [div_le_iff₀ (by positivity)] at hi
  calc ∑ P ∈ s, S.A.auxDef_9267 P (T i) (T' i) * Real.log P
      = ∑ P ∈ s, Real.log P * S.A.auxDef_9267 P (T i) (T' i) := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ (S.aux_decl_345 T T' + 1) * (S.lam i * R.J i) := (log_sum_le_of_finset_lem_30 (h.word i) (h'.word i) s).trans hi
    _ ≤ R.J i * (R.J i * R.J i) := by gcongr
    _ = R.J i ^ 3 := by ring
    _ ≤ R.J i ^ 4 := pow_le_pow_right₀ aux_sym_5952 (by norm_num)

private theorem aux_sym_2464.tendsto_nhds_lem_36 (h : S.aux_sym_2464 T) (h' : S.aux_sym_2464 T') :
    Tendsto (fun p : ℕ × Nat.Primes => S.A.auxDef_9267 p.2 (T p.1) (T' p.1)) R.filterComapDef (𝓝 0) := by
  have nonneg : ∀ i P, 0 ≤ S.A.auxDef_9267 P (T i) (T' i) := fun _ _ => ENNReal.toReal_nonneg
  have top := (tendsto_pow_atTop two_ne_zero).comp ((R.aux_sym_5952.mono_left R.hU).comp R.tendsto_filter_lem_3)
  exact squeeze_zero' (.of_forall fun _ => nonneg _ _)
    (R.eventually_le_of_filter_log_lem _ (.of_forall nonneg) (h.eventually_filter_le_lem_110 h')) (tendsto_const_nhds.div_atTop top)

private theorem aux_le_lem_7228 {L : Type*} [Lattice L] [AuxStruct315 L] (a a' b b' : L) :
    aux_decl_247 (a ⊔ a') (b ⊔ b') ≤ aux_decl_247 a b + aux_decl_247 a' b' := by
  have right := aux_le_lem_9554 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [aux_le_lem_7107 (a ⊔ a') (b ⊔ a') (b ⊔ b'), aux_le_lem_9554 a b a']

private theorem aux_le_lem_6183 {L : Type*} [Lattice L] [AuxStruct315 L] (a a' b b' : L) :
    aux_decl_247 (a ⊓ a') (b ⊓ b') ≤ aux_decl_247 a b + aux_decl_247 a' b' := by
  have right := aux_le_lem_9678 a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [aux_le_lem_7107 (a ⊓ a') (b ⊓ a') (b ⊓ b'), aux_le_lem_9678 a b a']

theorem AuxNs3353.aux_decl_213 (h : S.AuxNs3353 T V) (h' : S.AuxNs3353 T' V') : S.AuxNs3353 (T ⊔ T') (V ⊔ V') := by
  refine ⟨h.tm.aux_decl_213 h'.tm, squeeze_zero (fun _ => aux_le_lem_7355 _ _) (fun p => ?_)
    (by simpa using (h.tm.tendsto_nhds_lem_36 h'.tm).add (h.aux_sym_3679.add h'.aux_sym_3679))⟩
  exact (aux_le_lem_7107 _ _ _).trans
    (add_le_add (aux_le_lem_9681 p.2 (h.tm.word p.1) (h'.tm.word p.1)).1 (aux_le_lem_7228 _ _ _ _))

theorem AuxNs3353.aux_decl_208 (h : S.AuxNs3353 T V) (h' : S.AuxNs3353 T' V') : S.AuxNs3353 (T ⊓ T') (V ⊓ V') := by
  refine ⟨h.tm.aux_decl_208 h'.tm, squeeze_zero (fun _ => aux_le_lem_7355 _ _) (fun p => ?_)
    (by simpa using (h.tm.tendsto_nhds_lem_36 h'.tm).add (h.aux_sym_3679.add h'.aux_sym_3679))⟩
  exact (aux_le_lem_7107 _ _ _).trans
    (add_le_add (aux_le_lem_9681 p.2 (h.tm.word p.1) (h'.tm.word p.1)).2 (aux_le_lem_6183 _ _ _ _))

private theorem tendsto_nhds_lem_61 (T : S.AuxNs4330) :
    Tendsto (fun p : ℕ × Nat.Primes => val (S.A.red p.2 (T p.1))) R.filterComapDef (𝓝 (val (S.aux_sym_205 T))) :=
  ((S.aux_sym_7520.tendsto_nhds_lem_153 T).comp R.tendsto_filter_lem_3).congr fun p => (aux_eq_lem_4768 p.2 _).symm

private theorem AuxNs3353.tendsto_nhds_lem_153 (h : S.AuxNs3353 T V) : Tendsto (fun p => val (V p)) R.filterComapDef (𝓝 (val (S.aux_sym_205 T))) :=
  (tendsto_nhds_lem_61 T).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun _ => aux_le_lem_3476 _ _) h.aux_sym_3679)

theorem AuxNs3353.tendsto_nhds_lem_214 (h : S.AuxNs3353 T V) (h' : S.AuxNs3353 T' V') :
    Tendsto (fun p => rel (V p) (V' p)) R.filterComapDef (𝓝 (rel (S.aux_sym_205 T) (S.aux_sym_205 T'))) := by
  simp only [aux_eq_lem_12754, ← aux_sym_7061]
  exact (h.aux_decl_213 h').tendsto_nhds_lem_153.sub h'.tendsto_nhds_lem_153

private theorem aux_sym_9855 : ∀ᶠ p in R.filterComapDef, (0 : ℝ) < S.lam p.1 :=
  R.tendsto_filter_lem_3.eventually ((AuxNs2793.aux_sym_9372 S).eventually_gt_atTop 0)

private theorem tendsto_filter_lem_4 (c : ℝ) : Tendsto (fun i => c * S.lam i / S.lam i) (R.U : Filter ℕ) (𝓝 c) :=
  tendsto_const_nhds.congr' (((AuxNs2793.aux_sym_9372 S).eventually_gt_atTop 0).mono fun _ pos =>
    (mul_div_cancel_right₀ c pos.ne').symm)

private theorem aux_sym_7087.tendsto_nhds_lem_31 {w' : S.aux_sym_122} (e : S.aux_sym_7087 w w') {a b : ℕ × Nat.Primes → ℝ} {α β : ℝ}
    (ha : Tendsto (fun p : ℕ × Nat.Primes => a p / S.lam p.1) R.filterComapDef (𝓝 α))
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.filterComapDef (𝓝 β)) (lt : β < α) :
    Tendsto (fun p => rel ((w p).step (a p)) ((w' p).step (b p))) R.filterComapDef (𝓝 0) := by
  have aux_sym_10411 := ha.sub hb
  have lim := (e.tendsto_div_nhds_zero.div aux_sym_10411 (sub_pos.2 lt).ne').pow 2
  rw [zero_div, zero_pow two_ne_zero] at lim
  refine squeeze_zero' (.of_forall fun _ => aux_le_lem_9282 _ _) ?_ lim
  filter_upwards [aux_sym_10411.eventually_const_lt (sub_pos.2 lt), aux_sym_9855 (S := S)] with p hp pos
  rw [← sub_div, div_pos_iff_of_pos_right pos] at hp
  have aux_sym_9373 := aux_sym_6440.aux_le_lem_2020 (w p) (w' p) (a p) hp
  rw [sub_sub_cancel, ← le_div_iff₀' (by positivity), ← div_pow] at aux_sym_9373
  rwa [Pi.div_apply, ← sub_div, div_div_div_cancel_right₀ pos.ne']

section AuxNs4995
variable (h : S.aux_sym_22 x w) {β γ : ℝ} {b : ℕ × Nat.Primes → ℝ}
  (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.filterComapDef (𝓝 β))
include h hb

private theorem aux_sym_22.tendsto_nhds_lem_167 (lt : β < γ) (hT : S.aux_sym_205 T ≤ (S.aux_sym_240 x).step γ) :
    Tendsto (fun p => rel (S.A.red p.2 (T p.1)) ((w p).step (b p))) R.filterComapDef (𝓝 0) := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨c, low, high⟩ := exists_between lt
  have first := (S.aux_sym_7520.tendsto_nhds_iff_lem_5.1 (hT.trans (aux_sym_96.le_of_tendsto_nhds_lem_20 hy (tendsto_filter_lem_4 c) high))).comp R.tendsto_filter_lem_3
  have second := aux_sym_7087.tendsto_nhds_lem_31 e ((tendsto_filter_lem_4 c).comp R.tendsto_filter_lem_3) hb low
  refine squeeze_zero (fun _ => aux_le_lem_9282 _ _) (fun p => ?_) (by simpa using first.add second)
  exact (aux_le_lem_7259 _ _ _).trans (add_le_add (aux_le_lem_1306 (S.A.red p.2).mono (aux_eq_lem_4768 p.2) _ _) le_rfl)

private theorem aux_sym_22.tendsto_nhds_lem_230 (lt : γ < β) (hT : (S.aux_sym_240 x).step γ ≤ S.aux_sym_205 T) :
    Tendsto (fun p => rel ((w p).step (b p)) (S.A.red p.2 (T p.1))) R.filterComapDef (𝓝 0) := by
  obtain ⟨y, hy, e⟩ := h
  have first := aux_sym_7087.tendsto_nhds_lem_31 (aux_sym_7087.symm e) hb ((tendsto_filter_lem_4 γ).comp R.tendsto_filter_lem_3) lt
  have second := (S.aux_sym_7520.tendsto_nhds_iff_lem_5.1 ((aux_sym_96.aux_le_lem_2649 hy (tendsto_filter_lem_4 γ) le_rfl).trans hT)).comp R.tendsto_filter_lem_3
  refine squeeze_zero (fun _ => aux_le_lem_9282 _ _) (fun p => ?_) (by simpa using first.add second)
  exact (aux_le_lem_7259 _ _ _).trans (add_le_add le_rfl (aux_le_lem_1306 (S.A.red p.2).mono (aux_eq_lem_4768 p.2) _ _))

private theorem aux_sym_22.le_of_tendsto_nhds_lem_14 (lt : β < γ) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.filterComapDef (𝓝 G)) : val ((S.aux_sym_240 x).step γ) ≤ G := by
  have lim := hG.add (h.tendsto_nhds_lem_167 hb lt (S.aux_eq_lem_12112 _).le)
  rw [add_zero] at lim
  rw [← S.aux_eq_lem_12112 ((S.aux_sym_240 x).step γ)]
  refine le_of_tendsto_of_tendsto' (tendsto_nhds_lem_61 _) lim fun p => ?_
  exact sub_le_iff_le_add'.1 ((aux_eq_lem_9494 _ _).trans_le (sub_le_self _ (aux_le_lem_9282 _ _)))

private theorem aux_sym_22.le_of_tendsto_nhds_lem_19 (lt : γ < β) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.filterComapDef (𝓝 G)) : G ≤ val ((S.aux_sym_240 x).step γ) := by
  have lim := (tendsto_nhds_lem_61 (S.aux_sym_249 ((S.aux_sym_240 x).step γ))).add (h.tendsto_nhds_lem_230 hb lt (S.aux_eq_lem_12112 _).ge)
  rw [add_zero, S.aux_eq_lem_12112] at lim
  refine le_of_tendsto_of_tendsto' hG lim fun p => ?_
  exact sub_le_iff_le_add'.1 ((aux_eq_lem_9494 _ _).trans_le (sub_le_self _ (aux_le_lem_9282 _ _)))

end AuxNs4995

private theorem eventually_lt_of_tendsto_nhds_lem {ε : ℝ} (h : rel (S.aux_sym_205 T) (S.aux_sym_205 T') < ε) {e : ℕ × Nat.Primes → ℝ}
    (he : Tendsto e R.filterComapDef (𝓝 0)) :
    ∀ᶠ p in R.filterComapDef, rel (S.A.red p.2 (T p.1)) (S.A.red p.2 (T' p.1)) + e p < ε := by
  have lim := ((S.aux_sym_7520.tendsto_nhds_lem_214 T T').comp R.tendsto_filter_lem_3).add he
  rw [add_zero] at lim
  exact (lim.eventually_lt_const h).mono fun p hp =>
    (add_le_add (aux_le_lem_1306 (S.A.red p.2).mono (aux_eq_lem_4768 p.2) _ _) le_rfl).trans_lt hp

theorem aux_sym_22.of_tendsto_nhds_lem_4 (h : S.aux_sym_22 x w) {β : ℝ} (hc : ContinuousAt (fun c => val ((S.aux_sym_240 x).step c)) β) (hT : S.aux_sym_2464 T)
    (e : S.aux_sym_205 T = (S.aux_sym_240 x).step β) {b : ℕ × Nat.Primes → ℝ}
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.filterComapDef (𝓝 β)) :
    S.AuxNs3353 T fun p => (w p).step (b p) := by
  have drop : ∀ {a c : ℝ}, c ≤ a → rel ((S.aux_sym_240 x).step c) ((S.aux_sym_240 x).step a) =
      val ((S.aux_sym_240 x).step c) - val ((S.aux_sym_240 x).step a) := fun le => by
    rw [rel, inf_eq_right.2 ((S.aux_sym_240 x).anti le)]
  refine ⟨hT, ?_⟩
  simp only [aux_eq_lem_3486]
  rw [← add_zero 0]
  refine Tendsto.add (tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (aux_le_lem_9282 _ _), fun ε hε => ?_⟩)
    (tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (aux_le_lem_9282 _ _), fun ε hε => ?_⟩)
  ·
    obtain ⟨γ, aux_sym_3679, lt⟩ := (((hc.eventually (lt_mem_nhds (sub_lt_self _ hε))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi β))).exists
    have small : rel (S.aux_sym_205 T) (S.aux_sym_205 (S.aux_sym_249 ((S.aux_sym_240 x).step γ))) < ε := by
      rw [e, S.aux_eq_lem_12112, drop (le_of_lt lt)]
      linarith
    filter_upwards [eventually_lt_of_tendsto_nhds_lem small (h.tendsto_nhds_lem_167 hb lt (S.aux_eq_lem_12112 _).le)] with p hp
    exact (aux_le_lem_7259 _ _ _).trans_lt hp
  ·
    obtain ⟨γ, aux_sym_3679, lt⟩ := (((hc.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Iio β))).exists
    have small : rel (S.aux_sym_205 (S.aux_sym_249 ((S.aux_sym_240 x).step γ))) (S.aux_sym_205 T) < ε := by
      rw [e, S.aux_eq_lem_12112, drop (le_of_lt lt)]
      linarith
    filter_upwards [eventually_lt_of_tendsto_nhds_lem small (h.tendsto_nhds_lem_230 hb lt (S.aux_eq_lem_12112 _).ge)] with p hp
    exact (aux_le_lem_7259 _ _ _).trans_lt ((add_comm _ _).trans_lt hp)

private theorem aux_eq_lem_3617 {L : Type*} [aux_sym_7861 L] {y : aux_sym_6440 L} {d t : ℝ} (pos : 0 < t)
    (law : y.aux_decl_3 = ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal) (c : ℝ) :
    val (y.step (c * t)) = auxDef_3573 (d / t) c := by
  have scale := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) d
  rw [mul_zero, mul_one, ← Real.toNNReal_of_nonneg (sq_nonneg d)] at scale
  rw [← aux_sym_6440.aux_eq_lem_3850, law, ← scale, map_measureReal_apply (by fun_prop) measurableSet_Ici, auxDef_3573]
  congr 1
  ext a
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, div_mul_eq_mul_div, le_div_iff₀ pos]

theorem aux_sym_22.continuous_of_eventually_lem (h : S.aux_sym_22 x w) (hx : x ≠ 0)
    (hw : ∀ᶠ p in R.filterComapDef, (w p).aux_decl_3 = ProbabilityTheory.gaussianReal 0 (aux_sym_10020.aux_sym_2804 (w p) ^ 2).toNNReal) :
    Continuous fun c => val ((S.aux_sym_240 x).step c) := by
  have ne : aux_sym_2804 x ≠ 0 := fun e => hx (dist_eq_zero.1 e)
  have cont : Continuous (auxDef_3573 (aux_sym_2804 x)) := continuous_iff_continuousAt.2 fun c =>
    (AuxNs640.continuous_lem_63 ne c).comp (f := fun c => (aux_sym_2804 x, c)) (by fun_prop)
  have level : ∀ c : ℝ, Tendsto (fun p : ℕ × Nat.Primes => c * S.lam p.1 / S.lam p.1) R.filterComapDef (𝓝 c) :=
    fun c => (tendsto_filter_lem_4 c).comp R.tendsto_filter_lem_3
  have lim : ∀ c, Tendsto (fun p => val ((w p).step (c * S.lam p.1))) R.filterComapDef (𝓝 (auxDef_3573 (aux_sym_2804 x) c)) := fun c => by
    refine ((AuxNs640.continuous_lem_63 ne c).tendsto.comp (h.tendsto_nhds_lem_254.prodMk_nhds tendsto_const_nhds)).congr' ?_
    filter_upwards [hw, aux_sym_9855 (S := S)] with p law pos
    exact (aux_eq_lem_3617 pos law c).symm
  refine cont.congr fun γ => le_antisymm
    (le_of_tendsto ((cont.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Ioi γ))) ?_)
    (ge_of_tendsto ((cont.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Iio γ))) ?_)
  · filter_upwards [self_mem_nhdsWithin] with c hc
    exact h.le_of_tendsto_nhds_lem_19 (level c) hc (lim c)
  · filter_upwards [self_mem_nhdsWithin] with c hc
    exact h.le_of_tendsto_nhds_lem_14 (level c) hc (lim c)

end AuxStruct10
end aux_sym_4249.AuxNs1028
