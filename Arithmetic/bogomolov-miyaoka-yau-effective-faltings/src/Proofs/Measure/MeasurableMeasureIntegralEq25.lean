import Proofs.Measure.MeasurableMeasureIntegral46

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs1254

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open aux_sym_5167.aux_sym_7962.Field aux_sym_5167.aux_sym_7962.AuxNs3968

namespace AuxNs5127

open scoped Topology

lemma coeff_sum_eq_of_poly_lem_24 (p : ℂ[X][X]) {N : ℕ} (hN : p.natDegree < N) (x y : ℂ) :
    p.evalEval x y = ∑ i ∈ Finset.range N, (p.coeff i).eval x * y ^ i := by
  rw [Polynomial.evalEval, eval_eq_sum_range' hN, eval_finsetSum]
  simp

lemma eval_eq_lem_121 (p : ℂ[X][X]) (x y : ℂ) :
    p.evalEval x y = (p.map (evalRingHom x)).eval y := by
  rw [eval_map, eval₂_evalRingHom]

lemma complex_of_poly_lem (p : ℂ[X][X]) (n : WithTop ℕ∞) :
    ContDiff ℂ n (fun v : ℂ × ℂ => p.evalEval v.1 v.2) := by
  have e : (fun v : ℂ × ℂ => p.evalEval v.1 v.2) =
      fun v => ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i).eval v.1 * v.2 ^ i := by
    funext v
    exact coeff_sum_eq_of_poly_lem_24 p (Nat.lt_succ_self _) v.1 v.2
  rw [e]
  refine ContDiff.sum fun i _ => ?_
  have hc : ContDiff ℂ n fun x : ℂ => (p.coeff i).eval x := by
    simpa [coe_aeval_eq_eval] using Polynomial.contDiff_aeval (𝕜 := ℂ) (p.coeff i) n
  exact (hc.comp contDiff_fst).mul (contDiff_snd.pow i)

lemma deriv_of_complex_lem_19 (p : ℂ[X][X]) (x y : ℂ) :
    HasDerivAt (fun T => p.evalEval x T) ((derivative p).evalEval x y) y := by
  simp_rw [eval_eq_lem_121, ← derivative_map]
  exact (p.map (evalRingHom x)).hasDerivAt y

lemma deriv_of_poly_complex_lem (Φ Ψ : ℂ[X][X]) (hΨ : ∀ i, Ψ.coeff i = derivative (Φ.coeff i)) (x y : ℂ) :
    HasDerivAt (fun z => Φ.evalEval z y) (Ψ.evalEval x y) x := by
  have h_step_16137 : Φ.natDegree < Φ.natDegree + 1 := Nat.lt_succ_self _
  have h_step_4206 : Ψ.natDegree < Φ.natDegree + 1 := by
    refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.2 fun m hm => ?_)
    rw [hΨ, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hm), derivative_zero]
  have key : eval (C y) Ψ = derivative (eval (C y) Φ) := by
    rw [eval_eq_sum_range' h_step_4206, eval_eq_sum_range' h_step_16137, derivative_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hΨ, ← C_pow, derivative_mul, derivative_C, mul_zero, add_zero]
  show HasDerivAt (fun z => eval z (eval (C y) Φ)) (eval x (eval (C y) Ψ)) x
  rw [key]
  exact (eval (C y) Φ).hasDerivAt x

lemma complex_deriv_lem_4 (Φ Ψ : ℂ[X][X]) (hΨ : ∀ i, Ψ.coeff i = derivative (Φ.coeff i))
    (z T a b : ℂ) :
    fderiv ℂ (fun v : ℂ × ℂ => Φ.evalEval v.1 v.2) (z, T) (a, b) =
      a * Ψ.evalEval z T + b * (derivative Φ).evalEval z T := by
  set L := fderiv ℂ (fun v : ℂ × ℂ => Φ.evalEval v.1 v.2) (z, T)
  have hF : HasFDerivAt (fun v : ℂ × ℂ => Φ.evalEval v.1 v.2) L (z, T) :=
    ((complex_of_poly_lem Φ 1).differentiable one_ne_zero _).hasFDerivAt
  have h1 : L (1, 0) = Ψ.evalEval z T := by
    have := hF.comp_hasDerivAt z ((hasDerivAt_id' z).prodMk (hasDerivAt_const z T))
    exact this.unique (deriv_of_poly_complex_lem Φ Ψ hΨ z T)
  have h2 : L (0, 1) = (derivative Φ).evalEval z T := by
    have := hF.comp_hasDerivAt T ((hasDerivAt_const T z).prodMk (hasDerivAt_id' T))
    exact this.unique (deriv_of_complex_lem_19 Φ z T)
  have e : ((a, b) : ℂ × ℂ) = a • ((1 : ℂ), (0 : ℂ)) + b • ((0 : ℂ), (1 : ℂ)) := by simp
  rw [e, map_add, map_smul, map_smul, h1, h2, smul_eq_mul, smul_eq_mul]

lemma complex_deriv_of_poly_lem_5 (Φ Ψ : ℂ[X][X]) (hΨ : ∀ i, Ψ.coeff i = derivative (Φ.coeff i)) (z T : ℂ)
    (hb : (derivative Φ).evalEval z T ≠ 0) :
    (fderiv ℂ (fun v : ℂ × ℂ => Φ.evalEval v.1 v.2) (z, T) ∘L
      ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hb), ?_⟩
  refine ContinuousLinearMap.ext_ring ?_
  simp [complex_deriv_lem_4 Φ Ψ hΨ]

def aux_sym_8606 (Φ Ψ : ℂ[X][X]) (V : Set ℂ) (g : ℂ → ℂ) (z : ℂ) : Prop :=
  g z ∈ V ∧ Φ.evalEval z (g z) = 0 ∧ (∀ T ∈ V, Φ.evalEval z T = 0 → T = g z) ∧
    (derivative Φ).evalEval z (g z) ≠ 0 ∧ Ψ.evalEval z (g z) ≠ 0 ∧
      HasDerivAt g (-(Ψ.evalEval z (g z)) / (derivative Φ).evalEval z (g z)) z

lemma measurable_complex_mem_of_poly_lem (Φ Ψ : ℂ[X][X]) (hΨ : ∀ i, Ψ.coeff i = derivative (Φ.coeff i)) (z₀ T₀ : ℂ)
    (h0 : Φ.evalEval z₀ T₀ = 0) (ha : (derivative Φ).evalEval z₀ T₀ ≠ 0)
    (hb : Ψ.evalEval z₀ T₀ ≠ 0) :
    ∃ U V : Set ℂ, ∃ g : ℂ → ℂ, IsOpen U ∧ IsOpen V ∧ z₀ ∈ U ∧ T₀ ∈ V ∧
      U ⊆ Metric.ball z₀ 1 ∧ Measurable g ∧ ∀ z ∈ U, aux_sym_8606 Φ Ψ V g z := by
  classical
  set f : ℂ × ℂ → ℂ := fun v => Φ.evalEval v.1 v.2 with h_step_3303
  have cdf : ContDiffAt ℂ 1 f (z₀, T₀) := (complex_of_poly_lem Φ 1).contDiffAt
  have aux_sym_2030 : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  have if₂ := complex_deriv_of_poly_lem_5 Φ Ψ hΨ z₀ T₀ ha
  set ψ := cdf.implicitFunction aux_sym_2030 if₂ with h_step_55570
  have hfu : f (z₀, T₀) = 0 := h0
  have aux_sym_10280 : ∀ᶠ x in 𝓝 z₀, f (x, ψ x) = 0 := by
    have := cdf.eventually_apply_implicitFunction aux_sym_2030 if₂
    rw [hfu] at this
    exact this
  have E2 : ∀ᶠ v in 𝓝 (z₀, T₀), f v = 0 ↔ ψ v.1 = v.2 := by
    have := cdf.eventually_apply_eq_iff_implicitFunction aux_sym_2030 if₂
    rw [hfu] at this
    exact this
  have h_step_42005 : ContDiffAt ℂ 1 ψ z₀ := cdf.contDiffAt_implicitFunction aux_sym_2030 if₂
  have aux_sym_2639 : ∀ᶠ x in 𝓝 z₀, ContDiffAt ℂ 1 ψ x := h_step_42005.eventually (by simp)
  have hcont : Continuous f := (complex_of_poly_lem Φ 1).continuous
  have hcont' : Continuous fun v : ℂ × ℂ => (derivative Φ).evalEval v.1 v.2 :=
    (complex_of_poly_lem _ 1).continuous
  have h_step_42981 : Continuous fun v : ℂ × ℂ => Ψ.evalEval v.1 v.2 :=
    (complex_of_poly_lem _ 1).continuous
  have aux_sym_6929 : ∀ᶠ v in 𝓝 (z₀, T₀),
      (derivative Φ).evalEval v.1 v.2 ≠ 0 ∧ Ψ.evalEval v.1 v.2 ≠ 0 :=
    (hcont'.continuousAt.eventually_ne ha).and (h_step_42981.continuousAt.eventually_ne hb)
  have h_step_43690 : ψ z₀ = T₀ := cdf.implicitFunction_apply_self aux_sym_2030 if₂
  obtain ⟨U₁, V, hU₁, h_step_1009, hV, h_step_36691, hUV⟩ := mem_nhds_prod_iff'.1 (E2.and aux_sym_6929)
  have aux_sym_3065 : ∀ᶠ x in 𝓝 z₀, ψ x ∈ V :=
    h_step_42005.continuousAt.preimage_mem_nhds (by rw [h_step_43690]; exact hV.mem_nhds h_step_36691)
  obtain ⟨t, ht, h_step_38711, h_step_18192⟩ := mem_nhds_iff.1 (aux_sym_10280.and (aux_sym_2639.and aux_sym_3065))
  set U := t ∩ U₁ ∩ Metric.ball z₀ 1 with h_step_35600
  have hUo : IsOpen U := (h_step_38711.inter hU₁).inter Metric.isOpen_ball
  have h_step_39225 : z₀ ∈ U := ⟨⟨h_step_18192, h_step_1009⟩, Metric.mem_ball_self one_pos⟩
  have h_step_26246 : ContinuousOn ψ U := fun z hz =>
    (ht hz.1.1).2.1.continuousAt.continuousWithinAt
  refine ⟨U, V, U.piecewise ψ 0, hUo, hV, h_step_39225, h_step_36691, Set.inter_subset_right,
    ContinuousOn.measurable_piecewise h_step_26246 continuousOn_const hUo.measurableSet, ?_⟩
  intro z hz
  have heq : U.piecewise ψ 0 =ᶠ[𝓝 z] ψ := by
    filter_upwards [hUo.mem_nhds hz] with x hx
    exact Set.piecewise_eq_of_mem _ _ _ hx
  have h_step_5611 : U.piecewise ψ 0 z = ψ z := Set.piecewise_eq_of_mem _ _ _ hz
  obtain ⟨aux_sym_706, hcd, hV'⟩ := ht hz.1.1
  have h_step_16059 := hUV (Set.mk_mem_prod hz.1.2 hV')
  simp only [Set.mem_ofPred_eq] at h_step_16059
  refine ⟨h_step_5611 ▸ hV', h_step_5611 ▸ aux_sym_706, ?_, h_step_5611 ▸ h_step_16059.2.1, h_step_5611 ▸ h_step_16059.2.2, ?_⟩
  · intro T hT aux_sym_4786
    rw [h_step_5611]
    exact ((hUV (Set.mk_mem_prod hz.1.2 hT)).1.1 aux_sym_4786).symm
  · rw [h_step_5611, heq.hasDerivAt_iff]
    have hd : HasDerivAt ψ (deriv ψ z) z :=
      (hcd.differentiableAt (by simp)).hasDerivAt
    have hk : HasDerivAt (fun x => f (x, ψ x))
        (Ψ.evalEval z (ψ z) + deriv ψ z * (derivative Φ).evalEval z (ψ z)) z := by
      have hF : HasFDerivAt f (fderiv ℂ f (z, ψ z)) (z, ψ z) :=
        ((complex_of_poly_lem Φ 1).differentiable one_ne_zero _).hasFDerivAt
      have := hF.comp_hasDerivAt z ((hasDerivAt_id' z).prodMk hd)
      rw [h_step_3303, complex_deriv_lem_4 Φ Ψ hΨ, one_mul] at this
      exact this
    have aux_sym_6142 : HasDerivAt (fun x => f (x, ψ x)) 0 z := by
      refine (hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [h_step_38711.mem_nhds hz.1.1] with x hx
      exact (ht hx).1
    have hsum := hk.unique aux_sym_6142
    have aux_sym_8036 := h_step_16059.2.1
    have : deriv ψ z = -Ψ.evalEval z (ψ z) / (derivative Φ).evalEval z (ψ z) := by
      field_simp
      linear_combination hsum
    rw [← this]
    exact hd

lemma aux_le_lem_100 (Φ : ℂ[X][X]) (z : ℂ) (S : Set ℕ) (r : ℕ → ℂ) (hr : Set.InjOn r S)
    (aux_sym_5102 : ∀ n ∈ S, Φ.evalEval z (r n) = 0 ∧ (derivative Φ).evalEval z (r n) ≠ 0) :
    ∑' _ : S, (1 : ℝ≥0∞) ≤ Φ.natDegree := by
  set P := Φ.map (evalRingHom z) with h_step_45036
  have hmem : ∀ n : S, r n ∈ P.roots.toFinset := by
    intro n
    obtain ⟨h0, h1⟩ := aux_sym_5102 n n.2
    have hP : P ≠ 0 := by
      intro hP
      apply h1
      rw [eval_eq_lem_121, ← derivative_map, ← h_step_45036, hP]
      simp
    rw [Multiset.mem_toFinset, mem_roots hP]
    show eval (r n) P = 0
    rw [h_step_45036, ← eval_eq_lem_121]
    exact h0
  have hinj : Function.Injective (fun n : S => (⟨r n, hmem n⟩ : P.roots.toFinset)) := by
    intro a b hab
    exact Subtype.ext (hr a.2 b.2 (congrArg Subtype.val hab))
  calc ∑' _ : S, (1 : ℝ≥0∞) ≤ ∑' _ : P.roots.toFinset, (1 : ℝ≥0∞) :=
        ENNReal.tsum_comp_le_tsum_of_injective hinj (fun _ : P.roots.toFinset => (1 : ℝ≥0∞))
    _ = P.roots.toFinset.card := by
        rw [Finset.tsum_subtype (f := fun _ => (1 : ℝ≥0∞))]
        simp
    _ ≤ Φ.natDegree := by
        exact_mod_cast (Multiset.toFinset_card_le _).trans ((card_roots' P).trans natDegree_map_le)

lemma aux_eq_lem_6638 {w : ℂ} {n : ℕ} (hw : ‖w - 3 * n‖ < 1) : ⌊w.re / 3 + 1 / 2⌋₊ = n := by
  have h := (Complex.abs_re_le_norm (w - 3 * n)).trans_lt hw
  have e : (w - 3 * (n : ℂ)).re = w.re - 3 * n := by simp
  rw [e, abs_lt] at h
  have aux_sym_1930 : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [Nat.floor_eq_iff (by linarith)]
  constructor <;> linarith

lemma norm_eq_of_complex_lem_46 (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) : ‖a / b‖ₑ ^ 2 * ‖-b / a‖ₑ ^ 2 = 1 := by
  have e : a / b * (-b / a) = -1 := by field_simp
  rw [← mul_pow, ← enorm_mul, e]
  simp

theorem aux_decl_21 (aux_sym_8827 : AuxNs2278) (Φ Ψ : ℂ[X][X]) (h : ℂ → ℝ≥0∞)
    (hΨ : ∀ i, Ψ.coeff i = derivative (Φ.coeff i)) (hh : Measurable h) :
    ∫⁻ T, ∑' z : {z | Φ.evalEval z T = 0 ∧ (derivative Φ).evalEval z T ≠ 0 ∧
      Ψ.evalEval z T ≠ 0}, h z * ‖(derivative Φ).evalEval z.1 T / Ψ.evalEval z.1 T‖ₑ ^ 2 ≤
      Φ.natDegree * ∫⁻ z, h z := by
  classical
  set C : Set (ℂ × ℂ) := {v | Φ.evalEval v.1 v.2 = 0 ∧ (derivative Φ).evalEval v.1 v.2 ≠ 0 ∧
    Ψ.evalEval v.1 v.2 ≠ 0} with hC
  have loc : ∀ v : ℂ × ℂ, ∃ U V : Set ℂ, ∃ g : ℂ → ℂ, IsOpen U ∧ IsOpen V ∧
      (v ∈ C → v.1 ∈ U ∧ v.2 ∈ V) ∧ U ⊆ Metric.ball v.1 1 ∧ Measurable g ∧
      ∀ z ∈ U, aux_sym_8606 Φ Ψ V g z := by
    intro v
    by_cases aux_sym_6589 : v ∈ C
    · obtain ⟨U, V, g, hU, hV, h1, h2, hb, hg, h_step_52168⟩ :=
        measurable_complex_mem_of_poly_lem Φ Ψ hΨ v.1 v.2 aux_sym_6589.1 aux_sym_6589.2.1 aux_sym_6589.2.2
      exact ⟨U, V, g, hU, hV, fun _ => ⟨h1, h2⟩, hb, hg, h_step_52168⟩
    · exact ⟨∅, ∅, 0, isOpen_empty, isOpen_empty, fun h => absurd h aux_sym_6589,
        Set.empty_subset _, measurable_const, fun z hz => absurd hz (Set.notMem_empty z)⟩
  choose U V g hU hV hmem hball hgm h_step_52168 using loc
  obtain ⟨t, -, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun v => U v ×ˢ V v) (s := C) fun v aux_sym_6589 =>
      mem_nhdsWithin_of_mem_nhds (((hU v).prod (hV v)).mem_nhds
        (Set.mk_mem_prod (hmem v aux_sym_6589).1 (hmem v aux_sym_6589).2))
  obtain ⟨e, he⟩ := Set.countable_iff_exists_subset_range.1 htc
  set Q : ℕ → Set (ℂ × ℂ) := fun n => U (e n) ×ˢ V (e n) with hQ
  have h_step_3913 : ∀ n, IsOpen (Q n) := fun n => (hU _).prod (hV _)
  have h_step_11279 : ∀ v ∈ C, ∃ n, v ∈ Q n := by
    intro v aux_sym_6589
    obtain ⟨x, hx, hvx⟩ := Set.mem_iUnion₂.1 (hcov aux_sym_6589)
    obtain ⟨n, rfl⟩ := he hx
    exact ⟨n, hvx⟩
  set A : ℕ → Set (ℂ × ℂ) := fun n => Q n \ ⋃ m ∈ Finset.range n, Q m with hA
  have h_step_5902 : ∀ n, MeasurableSet (A n) := fun n =>
    (h_step_3913 n).measurableSet.diff (Finset.measurableSet_biUnion _ fun m _ => (h_step_3913 m).measurableSet)
  have h_step_43385 : ∀ n, A n ⊆ Q n := fun n => Set.sdiff_subset
  have h_step_5551 : ∀ v n m, v ∈ A n → v ∈ A m → n = m := by
    intro v n m hn hm
    by_contra aux_sym_8036
    rcases lt_or_gt_of_ne aux_sym_8036 with hlt | hlt
    · exact hm.2 (Set.mem_iUnion₂.2 ⟨n, Finset.mem_range.2 hlt, hn.1⟩)
    · exact hn.2 (Set.mem_iUnion₂.2 ⟨m, Finset.mem_range.2 hlt, hm.1⟩)
  have h_step_15113 : ∀ v ∈ C, ∃ n, v ∈ A n := by
    intro v aux_sym_6589
    have hex := h_step_11279 v aux_sym_6589
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    simp only [Set.mem_iUnion, Finset.mem_range, not_exists]
    exact fun m hm => Nat.find_min hex hm
  set d : ℕ → ℂ := fun n => (e n).1 - 3 * n with hd
  set W : ℕ → Set ℂ := fun n => (fun w => w + d n) ⁻¹' U (e n) with hW
  have h_step_51250 : ∀ n, IsOpen (W n) := fun n => (hU _).preimage (continuous_id.add continuous_const)
  set k : ℂ → ℕ := fun w => ⌊w.re / 3 + 1 / 2⌋₊ with hk
  have h_step_4176 : ∀ n, ∀ w ∈ W n, k w = n := by
    intro n w hw
    apply aux_eq_lem_6638
    have := hball (e n) hw
    rw [Metric.mem_ball, dist_eq_norm] at this
    convert this using 2
    simp only [d]
    ring
  have h_step_2760 : Pairwise (Function.onFun Disjoint W) := by
    intro n m hnm
    refine Set.disjoint_left.2 fun w hn hm => hnm ?_
    rw [← h_step_4176 n w hn, h_step_4176 m w hm]
  set G : ℂ → ℂ := fun w => g (e (k w)) (w + d (k w)) with hG
  set prodDef_38 := ⋃ n, W n with h_step_698
  have h_step_25590 : ∀ n, ∀ w ∈ W n, G =ᶠ[𝓝 w] fun x => g (e n) (x + d n) := by
    intro n w hw
    filter_upwards [(h_step_51250 n).mem_nhds hw] with x hx
    simp only [G, h_step_4176 n x hx]
  have h_step_49138 : ∀ n, ∀ w ∈ W n, HasDerivAt G
      (-(Ψ.evalEval (w + d n) (g (e n) (w + d n))) /
        (derivative Φ).evalEval (w + d n) (g (e n) (w + d n))) w := by
    intro n w hw
    rw [(h_step_25590 n w hw).hasDerivAt_iff]
    exact ((h_step_52168 (e n) _ hw).2.2.2.2.2).comp_add_const w (d n)
  set B : ℕ → Set ℂ := fun n => {z | z ∈ U (e n) ∧ (z, g (e n) z) ∈ A n} with hB
  have aux_sym_6184 : ∀ n, MeasurableSet (B n) := fun n =>
    (hU _).measurableSet.inter ((h_step_5902 n).preimage (measurable_id.prodMk (hgm _)))
  set ρ : ℂ → ℂ → ℝ≥0∞ := fun z T => ‖(derivative Φ).evalEval z T / Ψ.evalEval z T‖ₑ ^ 2
    with h_step_44124
  set F : ℂ × ℕ → ℝ≥0∞ := fun p =>
    (B p.2).indicator (fun z => h z * ρ z (g (e p.2) z)) (p.1 + d p.2) with hF
  set H : ℂ → ℝ≥0∞ := fun w => F (w, k w) with hH
  have h_step_46958 : Measurable k := ((Complex.measurable_re.div_const 3).add_const _).nat_floor
  have hρ : Measurable fun p : ℂ × ℂ => ρ p.1 p.2 := by
    have c1 := (complex_of_poly_lem (derivative Φ) 0).continuous.measurable
    have c2 := (complex_of_poly_lem Ψ 0).continuous.measurable
    exact ((c1.div c2).enorm).pow_const 2
  have h_step_6425 : Measurable F := by
    refine measurable_from_prod_countable_left fun n => ?_
    have h1 : Measurable ((B n).indicator (fun z => h z * ρ z (g (e n) z))) :=
      (hh.mul (hρ.comp (measurable_id.prodMk (hgm _)))).indicator (aux_sym_6184 n)
    have h2 := h1.comp (measurable_add_const (d n))
    exact h2
  have h_step_22721 : Measurable H := h_step_6425.comp (measurable_id.prodMk h_step_46958)
  have h_step_35781 : IsOpen prodDef_38 := isOpen_iUnion h_step_51250
  have h_step_27738 : DifferentiableOn ℂ G prodDef_38 := by
    intro w hw
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hw
    exact (h_step_49138 n w hn).differentiableAt.differentiableWithinAt
  have key := aux_sym_8827 prodDef_38 G H h_step_35781 h_step_27738 h_step_22721
  have hleft : ∀ T, ∑' z : {z | Φ.evalEval z T = 0 ∧ (derivative Φ).evalEval z T ≠ 0 ∧
      Ψ.evalEval z T ≠ 0}, h z * ‖(derivative Φ).evalEval z.1 T / Ψ.evalEval z.1 T‖ₑ ^ 2 ≤
      ∑' w : {w | w ∈ prodDef_38 ∧ G w = T ∧ deriv G w ≠ 0}, H w := by
    intro T
    have aux_sym_9291 : ∀ z : {z | Φ.evalEval z T = 0 ∧ (derivative Φ).evalEval z T ≠ 0 ∧
        Ψ.evalEval z T ≠ 0}, ∃ n, ((z : ℂ), T) ∈ A n := fun z => h_step_15113 _ z.2
    choose N hN using aux_sym_9291
    have h_step_34820 : ∀ z : {z | Φ.evalEval z T = 0 ∧ (derivative Φ).evalEval z T ≠ 0 ∧
        Ψ.evalEval z T ≠ 0}, (z : ℂ) - d (N z) ∈ W (N z) ∧ g (e (N z)) z = T ∧
          (z : ℂ) ∈ B (N z) := by
      intro z
      have hQ' := h_step_43385 _ (hN z)
      have hT : g (e (N z)) z = T := ((h_step_52168 (e (N z)) z hQ'.1).2.2.1 T hQ'.2 z.2.1).symm
      refine ⟨by simpa [W] using hQ'.1, hT, hQ'.1, ?_⟩
      rw [hT]
      exact hN z
    have h_step_27698 : ∀ z : {z | Φ.evalEval z T = 0 ∧ (derivative Φ).evalEval z T ≠ 0 ∧
        Ψ.evalEval z T ≠ 0}, (z : ℂ) - d (N z) ∈ {w | w ∈ prodDef_38 ∧ G w = T ∧ deriv G w ≠ 0} := by
      intro z
      obtain ⟨hw, hT, -⟩ := h_step_34820 z
      have hk' := h_step_4176 _ _ hw
      have hz' : (z : ℂ) - d (N z) + d (N z) = z := sub_add_cancel _ _
      refine ⟨Set.mem_iUnion.2 ⟨_, hw⟩, ?_, ?_⟩
      · simp only [G, hk', hz', hT]
      · rw [(h_step_49138 _ _ hw).deriv, hz', hT]
        exact div_ne_zero (neg_ne_zero.2 z.2.2.2) z.2.2.1
    let ι : {z | Φ.evalEval z T = 0 ∧ (derivative Φ).evalEval z T ≠ 0 ∧
        Ψ.evalEval z T ≠ 0} → {w | w ∈ prodDef_38 ∧ G w = T ∧ deriv G w ≠ 0} :=
      fun z => ⟨(z : ℂ) - d (N z), h_step_27698 z⟩
    have hinj : Function.Injective ι := by
      intro aux_sym_7014 aux_sym_619 h12
      have hw : (aux_sym_7014 : ℂ) - d (N aux_sym_7014) = (aux_sym_619 : ℂ) - d (N aux_sym_619) := congrArg Subtype.val h12
      have hn : N aux_sym_7014 = N aux_sym_619 := by
        rw [← h_step_4176 _ _ (h_step_34820 aux_sym_7014).1, ← h_step_4176 _ _ (h_step_34820 aux_sym_619).1, hw]
      apply Subtype.ext
      rw [hn] at hw
      exact sub_left_injective hw
    have aux_sym_1515 : ∀ z, H (ι z) = h z * ‖(derivative Φ).evalEval z.1 T / Ψ.evalEval z.1 T‖ₑ ^ 2 := by
      intro z
      obtain ⟨hw, hT, h_step_37778⟩ := h_step_34820 z
      have hz' : (z : ℂ) - d (N z) + d (N z) = z := sub_add_cancel _ _
      simp only [ι, H, F, h_step_4176 _ _ hw, hz']
      rw [Set.indicator_of_mem h_step_37778, hT]
    calc _ = ∑' z, H (ι z) := tsum_congr fun z => (aux_sym_1515 z).symm
      _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective hinj (fun w => H w)
  have h_step_40890 : ∀ z, ∑' n, (B n).indicator h z ≤ Φ.natDegree * h z := by
    intro z
    have e1 : ∀ n, (B n).indicator h z = {n | z ∈ B n}.indicator 1 n * h z := by
      intro n
      by_cases hz : z ∈ B n
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (show n ∈ {n | z ∈ B n} from hz)]
        simp
      · rw [Set.indicator_of_notMem hz,
          Set.indicator_of_notMem (show n ∉ {n | z ∈ B n} from hz), zero_mul]
    simp_rw [e1]
    rw [ENNReal.tsum_mul_right, ← tsum_subtype]
    gcongr
    refine aux_le_lem_100 Φ z {n | z ∈ B n} (fun n => g (e n) z) ?_ ?_
    · intro n hn m hm hnm
      have hA' : (z, g (e m) z) ∈ A n := by
        have := hn.2
        simp only at hnm
        rwa [hnm] at this
      exact h_step_5551 _ n m hA' hm.2
    · intro n hn
      obtain ⟨-, h0, -, ha, -, -⟩ := h_step_52168 (e n) z hn.1
      exact ⟨h0, ha⟩
  have hright : ∫⁻ w in prodDef_38, H w * ‖deriv G w‖ₑ ^ 2 ≤ Φ.natDegree * ∫⁻ z, h z := by
    rw [h_step_698, lintegral_iUnion (fun n => (h_step_51250 n).measurableSet) h_step_2760]
    have h_step_19583 : ∀ n, ∫⁻ w in W n, H w * ‖deriv G w‖ₑ ^ 2 ≤ ∫⁻ z, (B n).indicator h z := by
      intro n
      calc ∫⁻ w in W n, H w * ‖deriv G w‖ₑ ^ 2
          = ∫⁻ w in W n, (B n).indicator h (w + d n) := by
            refine setLIntegral_congr_fun (h_step_51250 n).measurableSet fun w hw => ?_
            have hz : w + d n ∈ U (e n) := hw
            obtain ⟨-, -, -, ha, hb, -⟩ := h_step_52168 (e n) _ hz
            simp only [H, F, h_step_4176 n w hw, (h_step_49138 n w hw).deriv]
            by_cases hB' : w + d n ∈ B n
            · rw [Set.indicator_of_mem hB', Set.indicator_of_mem hB', mul_assoc, h_step_44124]
              simp only
              rw [norm_eq_of_complex_lem_46 _ _ ha hb, mul_one]
            · rw [Set.indicator_of_notMem hB', Set.indicator_of_notMem hB', zero_mul]
        _ ≤ ∫⁻ w, (B n).indicator h (w + d n) := setLIntegral_le_lintegral _ _
        _ = ∫⁻ z, (B n).indicator h z := lintegral_add_right_eq_self _ _
    calc ∑' n, ∫⁻ w in W n, H w * ‖deriv G w‖ₑ ^ 2 ≤ ∑' n, ∫⁻ z, (B n).indicator h z :=
          ENNReal.tsum_le_tsum h_step_19583
      _ = ∫⁻ z, ∑' n, (B n).indicator h z :=
          (lintegral_tsum fun n => (hh.indicator (aux_sym_6184 n)).aemeasurable).symm
      _ ≤ ∫⁻ z, Φ.natDegree * h z := lintegral_mono fun z => h_step_40890 z
      _ = Φ.natDegree * ∫⁻ z, h z := lintegral_const_mul _ hh
  calc _ ≤ ∫⁻ T, ∑' w : {w | w ∈ prodDef_38 ∧ G w = T ∧ deriv G w ≠ 0}, H w := lintegral_mono hleft
    _ ≤ ∫⁻ w in prodDef_38, H w * ‖deriv G w‖ₑ ^ 2 := key
    _ ≤ _ := hright

end AuxNs5127

theorem AuxNs5127 : auxDef_4521 := by
  intro b Φ Ψ h hΨ hh
  exact AuxNs5127.aux_decl_21 b.aux_sym_8827 Φ Ψ h hΨ hh

end aux_sym_5167.aux_sym_7962.AuxNs1254
