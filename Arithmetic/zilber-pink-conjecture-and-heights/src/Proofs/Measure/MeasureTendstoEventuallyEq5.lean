module

public import Proofs.Measure.MeasureCoprimeTendstoEq
public import Proofs.Measure.MeasureTendstoEventually25
import Proofs.Measure.MeasureIntegralMatrixEq7
import Proofs.Measure.MeasurableMeasureIntegral88
import Proofs.Topology.TendstoEventuallyNhds20
import Proofs.Measure.MeasureIntegrableEventuallyDefs

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.AuxNs1028
open aux_sym_10020 AuxStruct315

namespace AuxStruct10
variable {R : AuxNs6363} {S : AuxStruct10 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.AuxNs4330}
variable {V V' : S.AuxNs2056} {w : S.aux_sym_122}

private theorem aux_eq_lem_4768 (P : Nat.Primes) (U : S.A.M.Sub Unit) : val (S.A.red P U) = val U := by
  simpa only [aux_sym_3844.aux_eq_lem_4150] using S.A.aux_sym_9838 P U

private theorem aux_le_lem_2575 (P : Nat.Primes) {U U' : S.A.M.Sub Unit}
    (h : S.A.AuxNs457 U) (h' : S.A.AuxNs457 U') :
    val (S.A.red P (U ⊔ U')) - val (S.A.red P U ⊔ S.A.red P U') ≤ S.A.auxDef_9267 P U U' := by
  have key := aux_sym_4249.aux_sym_279.le_of_finset_lem_139 (A := S.A) P {true, false} fun b => cond b U U'
  simp only [Finset.sup_insert, Finset.sup_singleton, Bool.cond_true, Bool.cond_false] at key
  rw [aux_sym_3844.ennreal_eq_lem_27, AuxStruct315.aux_eq_lem_12754,
    sup_eq_left.mpr ((S.A.red P).mono.le_map_sup U U')] at key
  refine (ENNReal.ofReal_le_iff_le_toReal ?_).mp key
  rw [← aux_sym_4249.aux_sym_279.matrix_lem_48]
  exact aux_sym_4249.aux_sym_279.aux_ne_lem_227 P (S.d.summable _ _ (AuxStruct26.AuxNs457.aux_sym_6126 h h'))

theorem aux_le_lem_9681 (P : Nat.Primes) {U U' : S.A.M.Sub Unit} (h : S.A.AuxNs457 U) (h' : S.A.AuxNs457 U') :
    aux_decl_247 (S.A.red P (U ⊔ U')) (S.A.red P U ⊔ S.A.red P U') ≤ S.A.auxDef_9267 P U U' ∧
    aux_decl_247 (S.A.red P (U ⊓ U')) (S.A.red P U ⊓ S.A.red P U') ≤ S.A.auxDef_9267 P U U' := by
  constructor
  · rw [aux_eq_lem_10867, aux_eq_lem_3923 ((S.A.red P).mono.le_map_sup U U')]
    exact aux_le_lem_2575 P h h'
  · rw [aux_eq_lem_3923 ((S.A.red P).mono.map_inf_le U U')]
    linarith [AuxStruct315.aux_sym_4634 (S.A.red P U) (S.A.red P U'), AuxStruct315.aux_sym_4634 U U',
      aux_eq_lem_4768 P (U ⊓ U'), aux_eq_lem_4768 P (U ⊔ U'), aux_eq_lem_4768 P U, aux_eq_lem_4768 P U',
      aux_le_lem_2575 P h h']

private theorem aux_sym_2464.eventually_filter_le_lem_110 (h : S.aux_sym_2464 T) (h' : S.aux_sym_2464 T') : ∀ᶠ i in (R.U : Filter ℕ),
    ∀ s : Finset Nat.Primes, ∑ P ∈ s, S.A.auxDef_9267 P (T i) (T' i) * Real.log P ≤ R.J i ^ 4 := by
  filter_upwards [(h.tendsto_nhds_lem_54 h').eventually_lt_const (lt_add_one _), R.hU S.aux_sym_1290,
    AuxNs2793.aux_le_lem_4201 R, AuxNs2793.aux_le_lem_6335 S,
    R.tendsto_filter_lem_9.eventually_ge_atTop (S.aux_decl_345 T T' + 1)] with i hi hl aux_sym_5952 h1 hι s
  rw [div_lt_iff₀ (by positivity)] at hi
  have h_step_3082 := hl.trans (Real.rpow_le_self_of_one_le aux_sym_5952 (by norm_num))
  have := mul_le_mul hι (mul_le_mul_of_nonneg_right h_step_3082 (by linarith : (0 : ℝ) ≤ R.J i))
    (by positivity) (by linarith)
  simp only [mul_comm (S.A.auxDef_9267 _ _ _)]
  linarith [log_sum_le_of_finset_lem_30 (h.word i) (h'.word i) s,
    pow_le_pow_right₀ aux_sym_5952 (show 3 ≤ 4 by norm_num)]

private theorem aux_sym_2464.tendsto_nhds_lem_36 (h : S.aux_sym_2464 T) (h' : S.aux_sym_2464 T') :
    Tendsto (fun p : ℕ × Nat.Primes => S.A.auxDef_9267 p.2 (T p.1) (T' p.1)) R.filterComapDef (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (.of_forall fun _ => ENNReal.toReal_nonneg)
    (R.eventually_le_of_filter_log_lem _ (.of_forall fun _ _ => ENNReal.toReal_nonneg) (h.eventually_filter_le_lem_110 h'))
  simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop two_ne_zero).comp (R.tendsto_filter_lem_9.comp R.tendsto_filter_lem_3))

private theorem aux_le_lem_7228 {L : Type*} [Lattice L] [AuxStruct315 L] (a a' b b' : L) :
    aux_decl_247 (a ⊔ a') (b ⊔ b') ≤ aux_decl_247 a b + aux_decl_247 a' b' := by
  refine (aux_le_lem_7107 _ (b ⊔ a') _).trans (add_le_add (aux_le_lem_9554 a b a') ?_)
  rw [sup_comm b a', sup_comm b b']
  exact aux_le_lem_9554 a' b' b

private theorem aux_le_lem_6183 {L : Type*} [Lattice L] [AuxStruct315 L] (a a' b b' : L) :
    aux_decl_247 (a ⊓ a') (b ⊓ b') ≤ aux_decl_247 a b + aux_decl_247 a' b' := by
  refine (aux_le_lem_7107 _ (b ⊓ a') _).trans (add_le_add (aux_le_lem_9678 a b a') ?_)
  rw [inf_comm b a', inf_comm b b']
  exact aux_le_lem_9678 a' b' b

theorem AuxNs3353.aux_decl_213 (h : S.AuxNs3353 T V) (h' : S.AuxNs3353 T' V') : S.AuxNs3353 (T ⊔ T') (V ⊔ V') := by
  exact ⟨h.tm.aux_decl_213 h'.tm, squeeze_zero (fun _ => aux_le_lem_7355 _ _) (fun p => (aux_le_lem_7107 _ _ _).trans
    (add_le_add (aux_le_lem_9681 p.2 (h.tm.word _) (h'.tm.word _)).1 (aux_le_lem_7228 _ _ _ _)))
    (by simpa using (h.tm.tendsto_nhds_lem_36 h'.tm).add (h.aux_sym_3679.add h'.aux_sym_3679))⟩

theorem AuxNs3353.aux_decl_208 (h : S.AuxNs3353 T V) (h' : S.AuxNs3353 T' V') : S.AuxNs3353 (T ⊓ T') (V ⊓ V') := by
  exact ⟨h.tm.aux_decl_208 h'.tm, squeeze_zero (fun _ => aux_le_lem_7355 _ _) (fun p => (aux_le_lem_7107 _ _ _).trans
    (add_le_add (aux_le_lem_9681 p.2 (h.tm.word _) (h'.tm.word _)).2 (aux_le_lem_6183 _ _ _ _)))
    (by simpa using (h.tm.tendsto_nhds_lem_36 h'.tm).add (h.aux_sym_3679.add h'.aux_sym_3679))⟩

private theorem tendsto_nhds_lem_61 (T : S.AuxNs4330) :
    Tendsto (fun p : ℕ × Nat.Primes => val (S.A.red p.2 (T p.1))) R.filterComapDef (𝓝 (val (S.aux_sym_205 T))) := by
  exact ((S.aux_sym_7520.tendsto_nhds_lem_153 T).comp R.tendsto_filter_lem_3).congr fun p => (aux_eq_lem_4768 p.2 (T p.1)).symm

private theorem AuxNs3353.tendsto_nhds_lem_153 (h : S.AuxNs3353 T V) :
    Tendsto (fun p => val (V p)) R.filterComapDef (𝓝 (val (S.aux_sym_205 T))) := by
  exact (tendsto_nhds_lem_61 T).congr_dist
    (squeeze_zero (fun _ => dist_nonneg) (fun _ => aux_le_lem_3476 _ _) h.aux_sym_3679)

theorem AuxNs3353.tendsto_nhds_lem_214 (h : S.AuxNs3353 T V) (h' : S.AuxNs3353 T' V') :
    Tendsto (fun p => rel (V p) (V' p)) R.filterComapDef (𝓝 (rel (S.aux_sym_205 T) (S.aux_sym_205 T'))) := by
  have := h.tendsto_nhds_lem_153.sub (h.aux_decl_208 h').tendsto_nhds_lem_153
  rw [S.aux_sym_4040] at this
  exact this

private theorem aux_sym_9855 : ∀ᶠ p in R.filterComapDef, (0 : ℝ) < S.lam p.1 := by
  exact R.tendsto_filter_lem_3.eventually ((AuxNs2793.aux_le_lem_6335 S).mono fun _ => zero_lt_one.trans_le)

private theorem tendsto_filter_lem_4 (c : ℝ) :
    Tendsto (fun i => c * S.lam i / S.lam i) (R.U : Filter ℕ) (𝓝 c) := by
  refine tendsto_const_nhds.congr' ((AuxNs2793.aux_le_lem_6335 S).mono fun i h => ?_)
  exact (mul_div_cancel_right₀ c (zero_lt_one.trans_le h).ne').symm

private theorem aux_sym_7087.tendsto_nhds_lem_31 {w' : S.aux_sym_122} (e : S.aux_sym_7087 w w') {a b : ℕ × Nat.Primes → ℝ}
    {α β : ℝ} (ha : Tendsto (fun p : ℕ × Nat.Primes => a p / S.lam p.1) R.filterComapDef (𝓝 α))
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.filterComapDef (𝓝 β)) (lt : β < α) :
    Tendsto (fun p => rel ((w p).step (a p)) ((w' p).step (b p))) R.filterComapDef (𝓝 0) := by
  have hq := (e.tendsto_div_nhds_zero.pow 2).div_const (((α - β) / 2) ^ 2)
  rw [zero_pow two_ne_zero, zero_div] at hq
  refine squeeze_zero' (.of_forall fun _ => aux_le_lem_9282 _ _) ?_ hq
  filter_upwards [(ha.sub hb).eventually (lt_mem_nhds (by linarith : (α - β) / 2 < α - β)),
    aux_sym_9855] with p hp hl
  rw [← sub_div, lt_div_iff₀ hl] at hp
  have hr : 0 < (S.lam p.1 : ℝ) * ((α - β) / 2) := mul_pos hl (by linarith)
  calc _ ≤ rel ((w p).step (a p)) ((w' p).step (a p - S.lam p.1 * ((α - β) / 2))) :=
        aux_le_lem_9646 _ ((w' p).anti (by linarith))
    _ ≤ _ := by
      rw [div_pow, div_div, ← mul_pow, le_div_iff₀ (pow_pos hr 2)]
      linarith [aux_sym_6440.aux_le_lem_2020 (w p) (w' p) (a p) hr]

private theorem eventually_lt_of_tendsto_nhds_lem {ε : ℝ} (h : rel (S.aux_sym_205 T) (S.aux_sym_205 T') < ε)
    {e : ℕ × Nat.Primes → ℝ} (he : Tendsto e R.filterComapDef (𝓝 0)) :
    ∀ᶠ p in R.filterComapDef, rel (S.A.red p.2 (T p.1)) (S.A.red p.2 (T' p.1)) + e p < ε := by
  have hT := ((tendsto_nhds_lem_61 T).sub (tendsto_nhds_lem_61 (T ⊓ T'))).add he
  filter_upwards [hT.eventually (gt_mem_nhds (by simpa [rel] using h))] with p hp
  have : val (S.A.red p.2 ((T ⊓ T') p.1)) ≤ _ :=
    AuxStruct315.strict.monotone ((S.A.red p.2).monotone.map_inf_le (T p.1) (T' p.1))
  unfold rel; linarith

section AuxNs4995
variable (h : S.aux_sym_22 x w) {β γ : ℝ} {b : ℕ × Nat.Primes → ℝ}
  (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.filterComapDef (𝓝 β))
include h hb

private theorem aux_sym_22.tendsto_nhds_lem_167 (lt : β < γ) (hT : S.aux_sym_205 T ≤ (S.aux_sym_240 x).step γ) :
    Tendsto (fun p => rel (S.A.red p.2 (T p.1)) ((w p).step (b p))) R.filterComapDef (𝓝 0) := by
  obtain ⟨y, hy, hn⟩ := h
  have hc := (tendsto_filter_lem_4 (S := S) ((β + γ) / 2)).comp R.tendsto_filter_lem_3
  have hle := hT.trans (aux_sym_96.le_of_tendsto_nhds_lem_20 (S := S) hy (tendsto_filter_lem_4 ((β + γ) / 2)) (by linarith))
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun p => ha.trans_le (aux_le_lem_9282 _ _),
    fun ε hε => ?_⟩
  refine (eventually_lt_of_tendsto_nhds_lem ((aux_sym_7315 hle).trans_lt hε)
    (aux_sym_7087.tendsto_nhds_lem_31 (a := fun p => (β + γ) / 2 * S.lam p.1) hn hc hb
      (by linarith))).mono
    fun p hp => (aux_le_lem_7259 _ _ _).trans_lt hp

private theorem aux_sym_22.tendsto_nhds_lem_230 (lt : γ < β) (hT : (S.aux_sym_240 x).step γ ≤ S.aux_sym_205 T) :
    Tendsto (fun p => rel ((w p).step (b p)) (S.A.red p.2 (T p.1))) R.filterComapDef (𝓝 0) := by
  obtain ⟨y, hy, hn⟩ := h
  have hc := (tendsto_filter_lem_4 (S := S) ((β + γ) / 2)).comp R.tendsto_filter_lem_3
  have hle := (aux_sym_96.aux_le_lem_2649 (S := S) hy (tendsto_filter_lem_4 ((β + γ) / 2)) (by linarith)).trans hT
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun p => ha.trans_le (aux_le_lem_9282 _ _),
    fun ε hε => ?_⟩
  refine (eventually_lt_of_tendsto_nhds_lem ((aux_sym_7315 hle).trans_lt hε)
    (aux_sym_7087.tendsto_nhds_lem_31 (b := fun p => (β + γ) / 2 * S.lam p.1) (aux_sym_7087.symm hn) hb hc
      (by linarith))).mono fun p hp => ?_
  exact (aux_le_lem_7259 _ _ _).trans_lt ((add_comm _ _).trans_lt hp)

private theorem aux_sym_22.le_of_tendsto_nhds_lem_14 (lt : β < γ) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.filterComapDef (𝓝 G)) :
    val ((S.aux_sym_240 x).step γ) ≤ G := by
  have e := h.tendsto_nhds_lem_167 hb lt (S.aux_eq_lem_12112 ((S.aux_sym_240 x).step γ)).le
  have := le_of_tendsto_of_tendsto ((tendsto_nhds_lem_61 (S.aux_sym_249 ((S.aux_sym_240 x).step γ))).sub e)
    hG (.of_forall fun p => by simp only [rel, sub_sub_cancel]; exact aux_sym_5520 inf_le_right)
  rwa [sub_zero, S.aux_eq_lem_12112] at this

private theorem aux_sym_22.le_of_tendsto_nhds_lem_19 (lt : γ < β) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.filterComapDef (𝓝 G)) :
    G ≤ val ((S.aux_sym_240 x).step γ) := by
  have e := h.tendsto_nhds_lem_230 hb lt (S.aux_eq_lem_12112 ((S.aux_sym_240 x).step γ)).ge
  have := le_of_tendsto_of_tendsto hG ((tendsto_nhds_lem_61 (S.aux_sym_249 ((S.aux_sym_240 x).step γ))).add e)
    (.of_forall fun p => by
      dsimp only [rel]; rw [add_sub_left_comm]
      exact le_add_of_nonneg_right (sub_nonneg.2 (aux_sym_5520 inf_le_right)))
  rwa [add_zero, S.aux_eq_lem_12112] at this

end AuxNs4995

theorem aux_sym_22.of_tendsto_nhds_lem_4 (h : S.aux_sym_22 x w) {β : ℝ}
    (hc : ContinuousAt (fun c => val ((S.aux_sym_240 x).step c)) β) (hT : S.aux_sym_2464 T)
    (e : S.aux_sym_205 T = (S.aux_sym_240 x).step β) {b : ℕ × Nat.Primes → ℝ}
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.filterComapDef (𝓝 β)) :
    S.AuxNs3353 T fun p => (w p).step (b p) := by
  refine ⟨hT, tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun p => ha.trans_le
    (aux_le_lem_7355 _ _), fun ε hε => ?_⟩⟩
  have aux_sym_6589 := hc.eventually_mem (Metric.ball_mem_nhds _ (half_pos hε))
  obtain ⟨γ, lt, hγ⟩ := aux_sym_6589.exists_gt
  obtain ⟨γ', aux_sym_9148, hγ'⟩ := aux_sym_6589.exists_lt
  simp only [Metric.mem_ball, Real.dist_eq] at hγ hγ'
  filter_upwards [eventually_lt_of_tendsto_nhds_lem (T' := S.aux_sym_249 ((S.aux_sym_240 x).step γ)) (ε := ε / 2) (by
      rw [e, S.aux_eq_lem_12112, aux_eq_lem_12754, sup_eq_left.2 ((S.aux_sym_240 x).anti lt.le)]
      linarith [(abs_lt.1 hγ).1]) (h.tendsto_nhds_lem_167 hb lt (S.aux_eq_lem_12112 _).le),
    eventually_lt_of_tendsto_nhds_lem (T := S.aux_sym_249 ((S.aux_sym_240 x).step γ')) (T' := T) (ε := ε / 2) (by
      rw [e, S.aux_eq_lem_12112, aux_eq_lem_12754, sup_eq_left.2 ((S.aux_sym_240 x).anti aux_sym_9148.le)]
      linarith [(abs_lt.1 hγ').2]) (h.tendsto_nhds_lem_230 hb aux_sym_9148 (S.aux_eq_lem_12112 _).ge)] with p p1 p2
  rw [aux_eq_lem_3486, ← add_halves ε]
  exact add_lt_add ((aux_le_lem_7259 _ _ _).trans_lt p1)
    ((aux_le_lem_7259 _ _ _).trans_lt ((add_comm _ _).trans_lt p2))

private theorem aux_eq_lem_3617 {L : Type*} [aux_sym_7861 L] {y : aux_sym_6440 L} {d t : ℝ} (pos : 0 < t)
    (law : y.aux_decl_3 = ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal) (c : ℝ) :
    val (y.step (c * t)) = auxDef_3573 (d / t) c := by
  have hg : ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal =
      (ProbabilityTheory.gaussianReal 0 1).map (d * ·) := by
    rw [ProbabilityTheory.gaussianReal_map_const_mul]; congr 1
    · simp
    · ext; simp [sq_nonneg]
  rw [← aux_sym_6440.aux_eq_lem_3850, law, hg, map_measureReal_apply (measurable_const_mul d) measurableSet_Ici,
    auxDef_3573]
  congr 1; ext z
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, div_mul_eq_mul_div,
    le_div_iff₀ pos]

theorem aux_sym_22.continuous_of_eventually_lem (h : S.aux_sym_22 x w) (hx : x ≠ 0)
    (hw : ∀ᶠ p in R.filterComapDef,
      (w p).aux_decl_3 = ProbabilityTheory.gaussianReal 0 (aux_sym_10020.aux_sym_2804 (w p) ^ 2).toNNReal) :
    Continuous fun c => val ((S.aux_sym_240 x).step c) := by
  have hN : Continuous fun c => auxDef_3573 (aux_sym_2804 x) c := continuous_iff_continuousAt.2 fun c =>
    (AuxNs640.continuous_lem_63 (dist_ne_zero.2 hx) c).comp
      (continuousAt_const.prodMk continuousAt_id)
  have hG (c : ℝ) : Tendsto (fun p => val ((w p).step (c * S.lam p.1))) R.filterComapDef
      (𝓝 (auxDef_3573 (aux_sym_2804 x) c)) :=
    ((AuxNs640.continuous_lem_63 (dist_ne_zero.2 hx) c).tendsto.comp
      (h.tendsto_nhds_lem_254.prodMk_nhds tendsto_const_nhds)).congr'
      (by filter_upwards [hw, aux_sym_9855] with p hp hl using (aux_eq_lem_3617 hl hp c).symm)
  convert hN using 1
  funext γ
  exact le_antisymm
    (ge_of_tendsto ((hN.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Iio γ)))
      (eventually_nhdsWithin_of_forall fun c hc =>
        h.le_of_tendsto_nhds_lem_14 ((tendsto_filter_lem_4 c).comp R.tendsto_filter_lem_3) hc (hG c)))
    (le_of_tendsto ((hN.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Ioi γ)))
      (eventually_nhdsWithin_of_forall fun c hc =>
        h.le_of_tendsto_nhds_lem_19 ((tendsto_filter_lem_4 c).comp R.tendsto_filter_lem_3) hc (hG c)))

end AuxStruct10
end aux_sym_4249.AuxNs1028
