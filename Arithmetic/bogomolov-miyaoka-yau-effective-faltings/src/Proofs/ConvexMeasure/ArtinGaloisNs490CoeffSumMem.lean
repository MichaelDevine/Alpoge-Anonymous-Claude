import Proofs.WittSubspace.ArtinGaloisNs490FinrankEq

noncomputable section

namespace Arithmetic2.MilnorWood.ArtinGaloisNs490

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open Arithmetic2.MilnorWood.Field Arithmetic2.MilnorWood.Genus

namespace ConvexMeasureNs1636

open scoped Topology

lemma coeff_sum_mem_of_nat_deg_lem_16 (p : ℂ[X][X]) {N : ℕ} (hN : p.natDegree < N) (x y : ℂ) :
    p.evalEval x y = ∑ i ∈ Finset.range N, (p.coeff i).eval x * y ^ i := by
  rw [Polynomial.evalEval, eval_eq_sum_range' hN, eval_finsetSum]
  simp

lemma poly_eq_lem_314 (p : ℂ[X][X]) (x y : ℂ) :
    p.evalEval x y = (p.map (evalRingHom x)).eval y := by
  rw [eval_map, eval₂_evalRingHom]

lemma convex_measure_eq_lem_3488 (p : ℂ[X][X]) (n : WithTop ℕ∞) :
    ContDiff ℂ n (fun v : ℂ × ℂ => p.evalEval v.1 v.2) := by
  have e : (fun v : ℂ × ℂ => p.evalEval v.1 v.2) =
      fun v => ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i).eval v.1 * v.2 ^ i := by
    funext v
    exact coeff_sum_mem_of_nat_deg_lem_16 p (Nat.lt_succ_self _) v.1 v.2
  rw [e]
  refine ContDiff.sum fun i _ => ?_
  have hc : ContDiff ℂ n fun x : ℂ => (p.coeff i).eval x := by
    simpa [coe_aeval_eq_eval] using Polynomial.contDiff_aeval (𝕜 := ℂ) (p.coeff i) n
  exact (hc.comp contDiff_fst).mul (contDiff_snd.pow i)

lemma has_deriv_deriv_eq_of_diff_lem_4 (p : ℂ[X][X]) (x y : ℂ) :
    HasDerivAt (fun T => p.evalEval x T) ((derivative p).evalEval x y) y := by
  simp_rw [poly_eq_lem_314, ← derivative_map]
  exact (p.map (evalRingHom x)).hasDerivAt y

lemma has_deriv_eq_of_deriv_coeff_lem (Φ Ψ : ℂ[X][X]) (hΨ : ∀ i, Ψ.coeff i = derivative (Φ.coeff i)) (x y : ℂ) :
    HasDerivAt (fun z => Φ.evalEval z y) (Ψ.evalEval x y) x := by
  have h_nat_deg_lt_hyp_10 : Φ.natDegree < Φ.natDegree + 1 := Nat.lt_succ_self _
  have h_nat_deg_lt_hyp_4 : Ψ.natDegree < Φ.natDegree + 1 := by
    refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.2 fun m hm => ?_)
    rw [hΨ, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hm), derivative_zero]
  have key : eval (C y) Ψ = derivative (eval (C y) Φ) := by
    rw [eval_eq_sum_range' h_nat_deg_lt_hyp_4, eval_eq_sum_range' h_nat_deg_lt_hyp_10, derivative_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hΨ, ← C_pow, derivative_mul, derivative_C, mul_zero, add_zero]
  show HasDerivAt (fun z => eval z (eval (C y) Φ)) (eval x (eval (C y) Ψ)) x
  rw [key]
  exact (eval (C y) Φ).hasDerivAt x

lemma deriv_eq_of_diff_lem (Φ Ψ : ℂ[X][X]) (hΨ : ∀ i, Ψ.coeff i = derivative (Φ.coeff i))
    (z T a b : ℂ) :
    fderiv ℂ (fun v : ℂ × ℂ => Φ.evalEval v.1 v.2) (z, T) (a, b) =
      a * Ψ.evalEval z T + b * (derivative Φ).evalEval z T := by
  set L := fderiv ℂ (fun v : ℂ × ℂ => Φ.evalEval v.1 v.2) (z, T)
  have hF : HasFDerivAt (fun v : ℂ × ℂ => Φ.evalEval v.1 v.2) L (z, T) :=
    ((convex_measure_eq_lem_3488 Φ 1).differentiable one_ne_zero _).hasFDerivAt
  have h1 : L (1, 0) = Ψ.evalEval z T := by
    have := hF.comp_hasDerivAt z ((hasDerivAt_id' z).prodMk (hasDerivAt_const z T))
    exact this.unique (has_deriv_eq_of_deriv_coeff_lem Φ Ψ hΨ z T)
  have h2 : L (0, 1) = (derivative Φ).evalEval z T := by
    have := hF.comp_hasDerivAt T ((hasDerivAt_const T z).prodMk (hasDerivAt_id' T))
    exact this.unique (has_deriv_deriv_eq_of_diff_lem_4 Φ z T)
  have e : ((a, b) : ℂ × ℂ) = a • ((1 : ℂ), (0 : ℂ)) + b • ((0 : ℂ), (1 : ℂ)) := by simp
  rw [e, map_add, map_smul, map_smul, h1, h2, smul_eq_mul, smul_eq_mul]

lemma cont_deriv_eq_of_coeff_lem (Φ Ψ : ℂ[X][X]) (hΨ : ∀ i, Ψ.coeff i = derivative (Φ.coeff i)) (z T : ℂ)
    (hb : (derivative Φ).evalEval z T ≠ 0) :
    (fderiv ℂ (fun v : ℂ × ℂ => Φ.evalEval v.1 v.2) (z, T) ∘L
      ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hb), ?_⟩
  refine ContinuousLinearMap.ext_ring ?_
  simp [deriv_eq_of_diff_lem Φ Ψ hΨ]

def CoreArithmeticNs3170 (Φ Ψ : ℂ[X][X]) (V : Set ℂ) (g : ℂ → ℂ) (z : ℂ) : Prop :=
  g z ∈ V ∧ Φ.evalEval z (g z) = 0 ∧ (∀ T ∈ V, Φ.evalEval z T = 0 → T = g z) ∧
    (derivative Φ).evalEval z (g z) ≠ 0 ∧ Ψ.evalEval z (g z) ≠ 0 ∧
      HasDerivAt g (-(Ψ.evalEval z (g z)) / (derivative Φ).evalEval z (g z)) z

lemma measurable_mem_of_deriv_coeff_lem (Φ Ψ : ℂ[X][X]) (hΨ : ∀ i, Ψ.coeff i = derivative (Φ.coeff i)) (z₀ T₀ : ℂ)
    (h0 : Φ.evalEval z₀ T₀ = 0) (ha : (derivative Φ).evalEval z₀ T₀ ≠ 0)
    (hb : Ψ.evalEval z₀ T₀ ≠ 0) :
    ∃ U V : Set ℂ, ∃ g : ℂ → ℂ, IsOpen U ∧ IsOpen V ∧ z₀ ∈ U ∧ T₀ ∈ V ∧
      U ⊆ Metric.ball z₀ 1 ∧ Measurable g ∧ ∀ z ∈ U, CoreArithmeticNs3170 Φ Ψ V g z := by
  classical
  set f : ℂ × ℂ → ℂ := fun v => Φ.evalEval v.1 v.2 with h_step_hyp_3754
  have cdf : ContDiffAt ℂ 1 f (z₀, T₀) := (convex_measure_eq_lem_3488 Φ 1).contDiffAt
  have suppCoeffSumDef_2 : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  have if₂ := cont_deriv_eq_of_coeff_lem Φ Ψ hΨ z₀ T₀ ha
  set ψ := cdf.implicitFunction suppCoeffSumDef_2 if₂ with h_step_hyp_62774
  have hfu : f (z₀, T₀) = 0 := h0
  have CoreArithmeticNs3744 : ∀ᶠ x in 𝓝 z₀, f (x, ψ x) = 0 := by
    have := cdf.eventually_apply_implicitFunction suppCoeffSumDef_2 if₂
    rw [hfu] at this
    exact this
  have E2 : ∀ᶠ v in 𝓝 (z₀, T₀), f v = 0 ↔ ψ v.1 = v.2 := by
    have := cdf.eventually_apply_eq_iff_implicitFunction suppCoeffSumDef_2 if₂
    rw [hfu] at this
    exact this
  have h_step_hyp_47504 : ContDiffAt ℂ 1 ψ z₀ := cdf.contDiffAt_implicitFunction suppCoeffSumDef_2 if₂
  have PolynomialRingsNs606 : ∀ᶠ x in 𝓝 z₀, ContDiffAt ℂ 1 ψ x := h_step_hyp_47504.eventually (by simp)
  have hcont : Continuous f := (convex_measure_eq_lem_3488 Φ 1).continuous
  have hcont' : Continuous fun v : ℂ × ℂ => (derivative Φ).evalEval v.1 v.2 :=
    (convex_measure_eq_lem_3488 _ 1).continuous
  have h_cont_hyp_214 : Continuous fun v : ℂ × ℂ => Ψ.evalEval v.1 v.2 :=
    (convex_measure_eq_lem_3488 _ 1).continuous
  have CoreArithmeticNs2568 : ∀ᶠ v in 𝓝 (z₀, T₀),
      (derivative Φ).evalEval v.1 v.2 ≠ 0 ∧ Ψ.evalEval v.1 v.2 ≠ 0 :=
    (hcont'.continuousAt.eventually_ne ha).and (h_cont_hyp_214.continuousAt.eventually_ne hb)
  have h_ne_zero_hyp_1598 : ψ z₀ = T₀ := cdf.implicitFunction_apply_self suppCoeffSumDef_2 if₂
  obtain ⟨U₁, V, hU₁, h_step_hyp_1186, hV, h_step_hyp_41584, hUV⟩ := mem_nhds_prod_iff'.1 (E2.and CoreArithmeticNs2568)
  have ArtinGaloisNs896 : ∀ᶠ x in 𝓝 z₀, ψ x ∈ V :=
    h_step_hyp_47504.continuousAt.preimage_mem_nhds (by rw [h_ne_zero_hyp_1598]; exact hV.mem_nhds h_step_hyp_41584)
  obtain ⟨t, ht, h_mem_hyp_2992, h_mem_hyp_1472⟩ := mem_nhds_iff.1 (CoreArithmeticNs3744.and (PolynomialRingsNs606.and ArtinGaloisNs896))
  set U := t ∩ U₁ ∩ Metric.ball z₀ 1 with h_step_hyp_40330
  have hUo : IsOpen U := (h_mem_hyp_2992.inter hU₁).inter Metric.isOpen_ball
  have h_mem_hyp_3050 : z₀ ∈ U := ⟨⟨h_mem_hyp_1472, h_step_hyp_1186⟩, Metric.mem_ball_self one_pos⟩
  have h_step_hyp_29700 : ContinuousOn ψ U := fun z hz =>
    (ht hz.1.1).2.1.continuousAt.continuousWithinAt
  refine ⟨U, V, U.piecewise ψ 0, hUo, hV, h_mem_hyp_3050, h_step_hyp_41584, Set.inter_subset_right,
    ContinuousOn.measurable_piecewise h_step_hyp_29700 continuousOn_const hUo.measurableSet, ?_⟩
  intro z hz
  have heq : U.piecewise ψ 0 =ᶠ[𝓝 z] ψ := by
    filter_upwards [hUo.mem_nhds hz] with x hx
    exact Set.piecewise_eq_of_mem _ _ _ hx
  have h_ne_zero_hyp_186 : U.piecewise ψ 0 z = ψ z := Set.piecewise_eq_of_mem _ _ _ hz
  obtain ⟨core_arithmetic_eq_zero_lem_46, hcd, hV'⟩ := ht hz.1.1
  have h_step_hyp_18170 := hUV (Set.mk_mem_prod hz.1.2 hV')
  simp only [Set.mem_ofPred_eq] at h_step_hyp_18170
  refine ⟨h_ne_zero_hyp_186 ▸ hV', h_ne_zero_hyp_186 ▸ core_arithmetic_eq_zero_lem_46, ?_, h_ne_zero_hyp_186 ▸ h_step_hyp_18170.2.1, h_ne_zero_hyp_186 ▸ h_step_hyp_18170.2.2, ?_⟩
  · intro T hT val_fld_2864
    rw [h_ne_zero_hyp_186]
    exact ((hUV (Set.mk_mem_prod hz.1.2 hT)).1.1 val_fld_2864).symm
  · rw [h_ne_zero_hyp_186, heq.hasDerivAt_iff]
    have hd : HasDerivAt ψ (deriv ψ z) z :=
      (hcd.differentiableAt (by simp)).hasDerivAt
    have hk : HasDerivAt (fun x => f (x, ψ x))
        (Ψ.evalEval z (ψ z) + deriv ψ z * (derivative Φ).evalEval z (ψ z)) z := by
      have hF : HasFDerivAt f (fderiv ℂ f (z, ψ z)) (z, ψ z) :=
        ((convex_measure_eq_lem_3488 Φ 1).differentiable one_ne_zero _).hasFDerivAt
      have := hF.comp_hasDerivAt z ((hasDerivAt_id' z).prodMk hd)
      rw [h_step_hyp_3754, deriv_eq_of_diff_lem Φ Ψ hΨ, one_mul] at this
      exact this
    have core_arithmetic_exists_lem_758 : HasDerivAt (fun x => f (x, ψ x)) 0 z := by
      refine (hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [h_mem_hyp_2992.mem_nhds hz.1.1] with x hx
      exact (ht hx).1
    have hsum := hk.unique core_arithmetic_exists_lem_758
    have coeff_ne_zero_of_val_lem := h_step_hyp_18170.2.1
    have : deriv ψ z = -Ψ.evalEval z (ψ z) / (derivative Φ).evalEval z (ψ z) := by
      field_simp
      linear_combination hsum
    rw [← this]
    exact hd

lemma matrix_linear_prop_of_poly_inj_lem (Φ : ℂ[X][X]) (z : ℂ) (S : Set ℕ) (r : ℕ → ℂ) (hr : Set.InjOn r S)
    (witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ n ∈ S, Φ.evalEval z (r n) = 0 ∧ (derivative Φ).evalEval z (r n) ≠ 0) :
    ∑' _ : S, (1 : ℝ≥0∞) ≤ Φ.natDegree := by
  set P := Φ.map (evalRingHom z) with h_step_hyp_50862
  have hmem : ∀ n : S, r n ∈ P.roots.toFinset := by
    intro n
    obtain ⟨h0, h1⟩ := witt_subspace_prop_of_mvpoly_poly_lem_138 n n.2
    have hP : P ≠ 0 := by
      intro hP
      apply h1
      rw [poly_eq_lem_314, ← derivative_map, ← h_step_hyp_50862, hP]
      simp
    rw [Multiset.mem_toFinset, mem_roots hP]
    show eval (r n) P = 0
    rw [h_step_hyp_50862, ← poly_eq_lem_314]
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

lemma core_arithmetic_eq_lem_10302 {w : ℂ} {n : ℕ} (hw : ‖w - 3 * n‖ < 1) : ⌊w.re / 3 + 1 / 2⌋₊ = n := by
  have h := (Complex.abs_re_le_norm (w - 3 * n)).trans_lt hw
  have e : (w - 3 * (n : ℂ)).re = w.re - 3 * n := by simp
  rw [e, abs_lt] at h
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [Nat.floor_eq_iff (by linarith)]
  constructor <;> linarith

lemma norm_eq_lem_454 (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) : ‖a / b‖ₑ ^ 2 * ‖-b / a‖ₑ ^ 2 = 1 := by
  have e : a / b * (-b / a) = -1 := by field_simp
  rw [← mul_pow, ← enorm_mul, e]
  simp

theorem ideal_exists_of_prime_lem (measurable_det_deriv_subset_lem : ConvexMeasureNs706) (Φ Ψ : ℂ[X][X]) (h : ℂ → ℝ≥0∞)
    (hΨ : ∀ i, Ψ.coeff i = derivative (Φ.coeff i)) (hh : Measurable h) :
    ∫⁻ T, ∑' z : {z | Φ.evalEval z T = 0 ∧ (derivative Φ).evalEval z T ≠ 0 ∧
      Ψ.evalEval z T ≠ 0}, h z * ‖(derivative Φ).evalEval z.1 T / Ψ.evalEval z.1 T‖ₑ ^ 2 ≤
      Φ.natDegree * ∫⁻ z, h z := by
  classical
  set C : Set (ℂ × ℂ) := {v | Φ.evalEval v.1 v.2 = 0 ∧ (derivative Φ).evalEval v.1 v.2 ≠ 0 ∧
    Ψ.evalEval v.1 v.2 ≠ 0} with hC
  have loc : ∀ v : ℂ × ℂ, ∃ U V : Set ℂ, ∃ g : ℂ → ℂ, IsOpen U ∧ IsOpen V ∧
      (v ∈ C → v.1 ∈ U ∧ v.2 ∈ V) ∧ U ⊆ Metric.ball v.1 1 ∧ Measurable g ∧
      ∀ z ∈ U, CoreArithmeticNs3170 Φ Ψ V g z := by
    intro v
    by_cases core_arithmetic_eq_lem_15176 : v ∈ C
    · obtain ⟨U, V, g, hU, hV, h1, h2, hb, hg, h_step_hyp_58940⟩ :=
        measurable_mem_of_deriv_coeff_lem Φ Ψ hΨ v.1 v.2 core_arithmetic_eq_lem_15176.1 core_arithmetic_eq_lem_15176.2.1 core_arithmetic_eq_lem_15176.2.2
      exact ⟨U, V, g, hU, hV, fun _ => ⟨h1, h2⟩, hb, hg, h_step_hyp_58940⟩
    · exact ⟨∅, ∅, 0, isOpen_empty, isOpen_empty, fun h => absurd h core_arithmetic_eq_lem_15176,
        Set.empty_subset _, measurable_const, fun z hz => absurd hz (Set.notMem_empty z)⟩
  choose U V g hU hV hmem hball hgm h_step_hyp_58940 using loc
  obtain ⟨t, -, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun v => U v ×ˢ V v) (s := C) fun v core_arithmetic_eq_lem_15176 =>
      mem_nhdsWithin_of_mem_nhds (((hU v).prod (hV v)).mem_nhds
        (Set.mk_mem_prod (hmem v core_arithmetic_eq_lem_15176).1 (hmem v core_arithmetic_eq_lem_15176).2))
  obtain ⟨e, he⟩ := Set.countable_iff_exists_subset_range.1 htc
  set Q : ℕ → Set (ℂ × ℂ) := fun n => U (e n) ×ˢ V (e n) with hQ
  have h_le_hyp_1082 : ∀ n, IsOpen (Q n) := fun n => (hU _).prod (hV _)
  have h_exists_hyp_104 : ∀ v ∈ C, ∃ n, v ∈ Q n := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨x, hx, hvx⟩ := Set.mem_iUnion₂.1 (hcov core_arithmetic_eq_lem_15176)
    obtain ⟨n, rfl⟩ := he hx
    exact ⟨n, hvx⟩
  set A : ℕ → Set (ℂ × ℂ) := fun n => Q n \ ⋃ m ∈ Finset.range n, Q m with hA
  have h_measurable_hyp_14 : ∀ n, MeasurableSet (A n) := fun n =>
    (h_le_hyp_1082 n).measurableSet.diff (Finset.measurableSet_biUnion _ fun m _ => (h_le_hyp_1082 m).measurableSet)
  have h_eq_hyp_7572 : ∀ n, A n ⊆ Q n := fun n => Set.sdiff_subset
  have h_mem_hyp_468 : ∀ v n m, v ∈ A n → v ∈ A m → n = m := by
    intro v n m hn hm
    by_contra coeff_ne_zero_of_val_lem
    rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with hlt | hlt
    · exact hm.2 (Set.mem_iUnion₂.2 ⟨n, Finset.mem_range.2 hlt, hn.1⟩)
    · exact hn.2 (Set.mem_iUnion₂.2 ⟨m, Finset.mem_range.2 hlt, hm.1⟩)
  have h_exists_hyp_136 : ∀ v ∈ C, ∃ n, v ∈ A n := by
    intro v core_arithmetic_eq_lem_15176
    have hex := h_exists_hyp_104 v core_arithmetic_eq_lem_15176
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    simp only [Set.mem_iUnion, Finset.mem_range, not_exists]
    exact fun m hm => Nat.find_min hex hm
  set d : ℕ → ℂ := fun n => (e n).1 - 3 * n with hd
  set W : ℕ → Set ℂ := fun n => (fun w => w + d n) ⁻¹' U (e n) with hW
  have h_eq_hyp_8942 : ∀ n, IsOpen (W n) := fun n => (hU _).preimage (continuous_id.add continuous_const)
  set k : ℂ → ℕ := fun w => ⌊w.re / 3 + 1 / 2⌋₊ with hk
  have h_eq_hyp_678 : ∀ n, ∀ w ∈ W n, k w = n := by
    intro n w hw
    apply core_arithmetic_eq_lem_10302
    have := hball (e n) hw
    rw [Metric.mem_ball, dist_eq_norm] at this
    convert this using 2
    simp only [d]
    ring
  have h_step_hyp_3198 : Pairwise (Function.onFun Disjoint W) := by
    intro n m hnm
    refine Set.disjoint_left.2 fun w hn hm => hnm ?_
    rw [← h_eq_hyp_678 n w hn, h_eq_hyp_678 m w hm]
  set G : ℂ → ℂ := fun w => g (e (k w)) (w + d (k w)) with hG
  set prodDef_86 := ⋃ n, W n with h_step_hyp_848
  have h_deriv_eq_hyp_16 : ∀ n, ∀ w ∈ W n, G =ᶠ[𝓝 w] fun x => g (e n) (x + d n) := by
    intro n w hw
    filter_upwards [(h_eq_hyp_8942 n).mem_nhds hw] with x hx
    simp only [G, h_eq_hyp_678 n x hx]
  have h_step_hyp_55498 : ∀ n, ∀ w ∈ W n, HasDerivAt G
      (-(Ψ.evalEval (w + d n) (g (e n) (w + d n))) /
        (derivative Φ).evalEval (w + d n) (g (e n) (w + d n))) w := by
    intro n w hw
    rw [(h_deriv_eq_hyp_16 n w hw).hasDerivAt_iff]
    exact ((h_step_hyp_58940 (e n) _ hw).2.2.2.2.2).comp_add_const w (d n)
  set B : ℕ → Set ℂ := fun n => {z | z ∈ U (e n) ∧ (z, g (e n) z) ∈ A n} with hB
  have val_fld_3706 : ∀ n, MeasurableSet (B n) := fun n =>
    (hU _).measurableSet.inter ((h_measurable_hyp_14 n).preimage (measurable_id.prodMk (hgm _)))
  set ρ : ℂ → ℂ → ℝ≥0∞ := fun z T => ‖(derivative Φ).evalEval z T / Ψ.evalEval z T‖ₑ ^ 2
    with h_step_hyp_49854
  set F : ℂ × ℕ → ℝ≥0∞ := fun p =>
    (B p.2).indicator (fun z => h z * ρ z (g (e p.2) z)) (p.1 + d p.2) with hF
  set H : ℂ → ℝ≥0∞ := fun w => F (w, k w) with hH
  have h_measurable_hyp_102 : Measurable k := ((Complex.measurable_re.div_const 3).add_const _).nat_floor
  have hρ : Measurable fun p : ℂ × ℂ => ρ p.1 p.2 := by
    have c1 := (convex_measure_eq_lem_3488 (derivative Φ) 0).continuous.measurable
    have c2 := (convex_measure_eq_lem_3488 Ψ 0).continuous.measurable
    exact ((c1.div c2).enorm).pow_const 2
  have h_eq_hyp_1120 : Measurable F := by
    refine measurable_from_prod_countable_left fun n => ?_
    have h1 : Measurable ((B n).indicator (fun z => h z * ρ z (g (e n) z))) :=
      (hh.mul (hρ.comp (measurable_id.prodMk (hgm _)))).indicator (val_fld_3706 n)
    have h2 := h1.comp (measurable_add_const (d n))
    exact h2
  have h_le_hyp_6318 : Measurable H := h_eq_hyp_1120.comp (measurable_id.prodMk h_measurable_hyp_102)
  have h_step_hyp_40522 : IsOpen prodDef_86 := isOpen_iUnion h_eq_hyp_8942
  have h_diff_on_diff_hyp_26 : DifferentiableOn ℂ G prodDef_86 := by
    intro w hw
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hw
    exact (h_step_hyp_55498 n w hn).differentiableAt.differentiableWithinAt
  have key := measurable_det_deriv_subset_lem prodDef_86 G H h_step_hyp_40522 h_diff_on_diff_hyp_26 h_le_hyp_6318
  have hleft : ∀ T, ∑' z : {z | Φ.evalEval z T = 0 ∧ (derivative Φ).evalEval z T ≠ 0 ∧
      Ψ.evalEval z T ≠ 0}, h z * ‖(derivative Φ).evalEval z.1 T / Ψ.evalEval z.1 T‖ₑ ^ 2 ≤
      ∑' w : {w | w ∈ prodDef_86 ∧ G w = T ∧ deriv G w ≠ 0}, H w := by
    intro T
    have prop_fld_1984 : ∀ z : {z | Φ.evalEval z T = 0 ∧ (derivative Φ).evalEval z T ≠ 0 ∧
        Ψ.evalEval z T ≠ 0}, ∃ n, ((z : ℂ), T) ∈ A n := fun z => h_exists_hyp_136 _ z.2
    choose N hN using prop_fld_1984
    have h_le_hyp_9768 : ∀ z : {z | Φ.evalEval z T = 0 ∧ (derivative Φ).evalEval z T ≠ 0 ∧
        Ψ.evalEval z T ≠ 0}, (z : ℂ) - d (N z) ∈ W (N z) ∧ g (e (N z)) z = T ∧
          (z : ℂ) ∈ B (N z) := by
      intro z
      have hQ' := h_eq_hyp_7572 _ (hN z)
      have hT : g (e (N z)) z = T := ((h_step_hyp_58940 (e (N z)) z hQ'.1).2.2.1 T hQ'.2 z.2.1).symm
      refine ⟨by simpa [W] using hQ'.1, hT, hQ'.1, ?_⟩
      rw [hT]
      exact hN z
    have h_step_hyp_31398 : ∀ z : {z | Φ.evalEval z T = 0 ∧ (derivative Φ).evalEval z T ≠ 0 ∧
        Ψ.evalEval z T ≠ 0}, (z : ℂ) - d (N z) ∈ {w | w ∈ prodDef_86 ∧ G w = T ∧ deriv G w ≠ 0} := by
      intro z
      obtain ⟨hw, hT, -⟩ := h_le_hyp_9768 z
      have hk' := h_eq_hyp_678 _ _ hw
      have hz' : (z : ℂ) - d (N z) + d (N z) = z := sub_add_cancel _ _
      refine ⟨Set.mem_iUnion.2 ⟨_, hw⟩, ?_, ?_⟩
      · simp only [G, hk', hz', hT]
      · rw [(h_step_hyp_55498 _ _ hw).deriv, hz', hT]
        exact div_ne_zero (neg_ne_zero.2 z.2.2.2) z.2.2.1
    let ι : {z | Φ.evalEval z T = 0 ∧ (derivative Φ).evalEval z T ≠ 0 ∧
        Ψ.evalEval z T ≠ 0} → {w | w ∈ prodDef_86 ∧ G w = T ∧ deriv G w ≠ 0} :=
      fun z => ⟨(z : ℂ) - d (N z), h_step_hyp_31398 z⟩
    have hinj : Function.Injective ι := by
      intro matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 h12
      have hw : (matrix_linear_mem_lem_1776 : ℂ) - d (N matrix_linear_mem_lem_1776) = (matrix_linear_ne_zero_lem_38 : ℂ) - d (N matrix_linear_ne_zero_lem_38) := congrArg Subtype.val h12
      have hn : N matrix_linear_mem_lem_1776 = N matrix_linear_ne_zero_lem_38 := by
        rw [← h_eq_hyp_678 _ _ (h_le_hyp_9768 matrix_linear_mem_lem_1776).1, ← h_eq_hyp_678 _ _ (h_le_hyp_9768 matrix_linear_ne_zero_lem_38).1, hw]
      apply Subtype.ext
      rw [hn] at hw
      exact sub_left_injective hw
    have zmodDef_48 : ∀ z, H (ι z) = h z * ‖(derivative Φ).evalEval z.1 T / Ψ.evalEval z.1 T‖ₑ ^ 2 := by
      intro z
      obtain ⟨hw, hT, h_step_hyp_42790⟩ := h_le_hyp_9768 z
      have hz' : (z : ℂ) - d (N z) + d (N z) = z := sub_add_cancel _ _
      simp only [ι, H, F, h_eq_hyp_678 _ _ hw, hz']
      rw [Set.indicator_of_mem h_step_hyp_42790, hT]
    calc _ = ∑' z, H (ι z) := tsum_congr fun z => (zmodDef_48 z).symm
      _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective hinj (fun w => H w)
  have h_card_hyp_132 : ∀ z, ∑' n, (B n).indicator h z ≤ Φ.natDegree * h z := by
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
    refine matrix_linear_prop_of_poly_inj_lem Φ z {n | z ∈ B n} (fun n => g (e n) z) ?_ ?_
    · intro n hn m hm hnm
      have hA' : (z, g (e m) z) ∈ A n := by
        have := hn.2
        simp only at hnm
        rwa [hnm] at this
      exact h_mem_hyp_468 _ n m hA' hm.2
    · intro n hn
      obtain ⟨-, h0, -, ha, -, -⟩ := h_step_hyp_58940 (e n) z hn.1
      exact ⟨h0, ha⟩
  have hright : ∫⁻ w in prodDef_86, H w * ‖deriv G w‖ₑ ^ 2 ≤ Φ.natDegree * ∫⁻ z, h z := by
    rw [h_step_hyp_848, lintegral_iUnion (fun n => (h_eq_hyp_8942 n).measurableSet) h_step_hyp_3198]
    have h_step_hyp_22144 : ∀ n, ∫⁻ w in W n, H w * ‖deriv G w‖ₑ ^ 2 ≤ ∫⁻ z, (B n).indicator h z := by
      intro n
      calc ∫⁻ w in W n, H w * ‖deriv G w‖ₑ ^ 2
          = ∫⁻ w in W n, (B n).indicator h (w + d n) := by
            refine setLIntegral_congr_fun (h_eq_hyp_8942 n).measurableSet fun w hw => ?_
            have hz : w + d n ∈ U (e n) := hw
            obtain ⟨-, -, -, ha, hb, -⟩ := h_step_hyp_58940 (e n) _ hz
            simp only [H, F, h_eq_hyp_678 n w hw, (h_step_hyp_55498 n w hw).deriv]
            by_cases hB' : w + d n ∈ B n
            · rw [Set.indicator_of_mem hB', Set.indicator_of_mem hB', mul_assoc, h_step_hyp_49854]
              simp only
              rw [norm_eq_lem_454 _ _ ha hb, mul_one]
            · rw [Set.indicator_of_notMem hB', Set.indicator_of_notMem hB', zero_mul]
        _ ≤ ∫⁻ w, (B n).indicator h (w + d n) := setLIntegral_le_lintegral _ _
        _ = ∫⁻ z, (B n).indicator h z := lintegral_add_right_eq_self _ _
    calc ∑' n, ∫⁻ w in W n, H w * ‖deriv G w‖ₑ ^ 2 ≤ ∑' n, ∫⁻ z, (B n).indicator h z :=
          ENNReal.tsum_le_tsum h_step_hyp_22144
      _ = ∫⁻ z, ∑' n, (B n).indicator h z :=
          (lintegral_tsum fun n => (hh.indicator (val_fld_3706 n)).aemeasurable).symm
      _ ≤ ∫⁻ z, Φ.natDegree * h z := lintegral_mono fun z => h_card_hyp_132 z
      _ = Φ.natDegree * ∫⁻ z, h z := lintegral_const_mul _ hh
  calc _ ≤ ∫⁻ T, ∑' w : {w | w ∈ prodDef_86 ∧ G w = T ∧ deriv G w ≠ 0}, H w := lintegral_mono hleft
    _ ≤ ∫⁻ w in prodDef_86, H w * ‖deriv G w‖ₑ ^ 2 := key
    _ ≤ _ := hright

end ConvexMeasureNs1636

theorem ConvexMeasureNs1636 : IsWittSubspaceEqPred536 := by
  intro b Φ Ψ h hΨ hh
  exact ConvexMeasureNs1636.ideal_exists_of_prime_lem b.measurable_det_deriv_subset_lem Φ Ψ h hΨ hh

end Arithmetic2.MilnorWood.ArtinGaloisNs490
