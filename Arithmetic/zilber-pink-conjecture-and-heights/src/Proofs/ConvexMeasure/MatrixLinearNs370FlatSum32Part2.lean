module

public import Proofs.ConvexMeasure.MatrixLinearNs370WittSubspaceMain
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
open ConvexMeasureNs2026
open Set
private def sumDef_32 (J i : ℕ) : Set (ℝ × ℝ) :=
  {q | ⌊q.1 + (i - ⌊J * (q.1 - q.2)⌋) / J⌋ ≠ ⌊q.2 + i / J⌋}
private theorem measurable_eq_lem_16 (J i : ℕ) : MeasurableSet (sumDef_32 J i) := by
  have fl : Measurable fun q : ℝ × ℝ => ((⌊(J : ℝ) * (q.1 - q.2)⌋ : ℤ) : ℝ) :=
    (measurable_of_countable _).comp (Int.measurable_floor.comp (by fun_prop))
  exact (measurableSet_eq_fun (Int.measurable_floor.comp (by fun_prop))
    (Int.measurable_floor.comp (by fun_prop))).compl
private theorem convex_measure_lt_lem_256 {J i : ℕ} (matrix_eq_zero_lem_168 : 0 < J) {q : ℝ × ℝ} (h : q ∈ sumDef_32 J i) :
    ∃ k : ℤ, J * q.2 < (J * k - i : ℤ) ∧ ((J * k - i : ℤ) : ℝ) < J * q.2 + 1 := by
  have hJ' : (0 : ℝ) < J := Nat.cast_pos.2 matrix_eq_zero_lem_168
  set d := (J : ℝ) * (q.1 - q.2)
  have abelian_heights_eq_lem_3072 : q.1 + (i - ⌊d⌋) / J - (q.2 + i / J) = (d - ⌊d⌋) / J := by
    simp only [d]; field_simp; ring
  have g₀ : 0 ≤ (d - ⌊d⌋) / J := div_nonneg (sub_nonneg.2 (Int.floor_le d)) hJ'.le
  have g₁ : (d - ⌊d⌋) / J < 1 / J :=
    div_lt_div_of_pos_right (by linarith [Int.lt_floor_add_one d]) hJ'
  set k := ⌊q.1 + (i - ⌊d⌋) / J⌋
  have up : ⌊q.2 + i / J⌋ < k :=
    lt_of_le_of_ne (Int.floor_mono (by linarith)) (Ne.symm h)
  have lo : q.2 + i / J < k := Int.floor_lt.1 up
  have hi : (k : ℝ) < q.2 + i / J + 1 / J := by linarith [Int.floor_le (q.1 + (i - ⌊d⌋) / J)]
  have e₁ : (J : ℝ) * (i / J) = i := mul_div_cancel₀ _ hJ'.ne'
  have e₂ : (J : ℝ) * (1 / J) = 1 := mul_one_div_cancel hJ'.ne'
  refine ⟨k, ?_, ?_⟩ <;> push_cast <;>
    nlinarith [mul_lt_mul_of_pos_left lo hJ', mul_lt_mul_of_pos_left hi hJ']
private theorem disjoint_eq_lem_26 {J : ℕ} :
    Pairwise (Function.onFun Disjoint fun i : Fin J => sumDef_32 J i) := by
  intro i i' ne
  refine Set.disjoint_left.2 fun q h h' => ne ?_
  obtain ⟨k, hk, hk'⟩ := convex_measure_lt_lem_256 i.pos h
  obtain ⟨l, hl, hl'⟩ := convex_measure_lt_lem_256 i.pos h'
  push_cast at hk hk' hl hl'
  have a := Int.cast_lt.1 (show ((J * k - i : ℤ) : ℝ) < ((J * l - i' + 1 : ℤ) : ℝ) by
    push_cast; linarith)
  have b := Int.cast_lt.1 (show ((J * l - i' : ℤ) : ℝ) < ((J * k - i + 1 : ℤ) : ℝ) by
    push_cast; linarith)
  have hi := And.intro i.2 i'.2
  rcases lt_trichotomy k l with kl | rfl | abs_exists_lem_148
  · nlinarith
  · exact Fin.ext (by omega)
  · nlinarith
private theorem zmod_eq_lem_874 {Q ϱ a b : ℝ} {J R R' : ℕ} (hQ : 1 ≤ Q) (hR : (R : ℝ) = ϱ * Q)
    (hR' : (R' : ℝ) = 2 * J * R) (i : Fin J) (ha : |a| ≤ ϱ - 1) (hb : |b| ≤ ϱ - 1)
    (h : (Q * a, Q * -b) ∉ sumDef_32 J i) {m : ℤ} (hm : m = IsConvexMeasureIffPred4 R' (Q * J * (a + b) + 0)) :
    IsConvexMeasureIffPred4 R (Q * a + Int.fract ((((i : ℕ) : ℝ) - m) / J)) + ⌊(((i : ℕ) : ℝ) - m) / J⌋ =
      IsConvexMeasureIffPred4 R (Q * -b + (i : ℕ) / J) := by
  have matrix_eq_zero_lem_168 : (0 : ℝ) < J := Nat.cast_pos.2 i.pos
  obtain ⟨a₁, a₂⟩ := abs_le.1 ha
  obtain ⟨b₁, b₂⟩ := abs_le.1 hb
  have h_step_hyp_43780 : (0 : ℝ) ≤ Q := by linarith
  have pa := And.intro (mul_nonneg h_step_hyp_43780 (sub_nonneg.2 a₂)) (mul_nonneg h_step_hyp_43780 (sub_nonneg.2 a₁))
  have pb := And.intro (mul_nonneg h_step_hyp_43780 (sub_nonneg.2 b₂)) (mul_nonneg h_step_hyp_43780 (sub_nonneg.2 b₁))
  have hm' : m = ⌊Q * J * (a + b)⌋ := by
    rw [hm, add_zero, measurable_eq_of_abs_lem]; rw [hR', hR, abs_le]
    constructor <;> nlinarith [mul_nonneg pa.1 matrix_eq_zero_lem_168.le, mul_nonneg pb.1 matrix_eq_zero_lem_168.le,
      mul_nonneg pa.2 matrix_eq_zero_lem_168.le, mul_nonneg pb.2 matrix_eq_zero_lem_168.le]
  set y := (((i : ℕ) : ℝ) - m) / J
  have y₀ := And.intro (Int.fract_nonneg y) (Int.fract_lt_one y)
  have i₀ := And.intro (by positivity : (0 : ℝ) ≤ ((i : ℕ) : ℝ) / J)
    ((div_lt_one matrix_eq_zero_lem_168).2 (by exact_mod_cast i.2) : ((i : ℕ) : ℝ) / J < 1)
  rw [measurable_eq_of_abs_lem (abs_le.2 ⟨by nlinarith [pa.2, y₀.1], by nlinarith [pa.1, y₀.2]⟩),
    measurable_eq_of_abs_lem (abs_le.2 ⟨by nlinarith [pb.1, i₀.1], by nlinarith [pb.2, i₀.2]⟩),
    ← Int.floor_add_intCast, add_assoc, Int.fract_add_floor]
  simp only [sumDef_32, mem_ofPred_eq, not_not] at h
  rwa [show (J : ℝ) * (Q * a - Q * -b) = Q * J * (a + b) by ring, ← hm'] at h
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {p : ℕ} [Fact p.Prime] {Λ : ConvexMeasureNs412 K}
  {α α' β β' : M.F}
omit [Infinite K] in
theorem ConvexMeasureFlatNs4.convex_measure_eq_zero_lem_826 (H : ConvexMeasureFlatNs4 α α' β β') : FilteredRingGrading.ConvexMeasureShiftNs (α ⊞₂ β) (α' ⊞₂ β') ∧
    FilteredRingGrading.WittSubspacePointsNs4 (α ⊞₂ β) (α' ⊞₂ β') α ∧ FilteredRingGrading.WittSubspacePointsNs4 (α ⊞₂ β) (α' ⊞₂ β') α' := by
  obtain ⟨h_eq_hyp_7096, h_step_hyp_10964⟩ := H.val_fld_2618.convex_measure_prop_lem_1792 H.prop_fld_1302 H.polynomial_rings_prop_lem_2038.1 H.polynomial_rings_prop_lem_2038.2
  have par := fun z hz => (H.val_fld_2618.polynomial_rings_iff_lem_330 z).1 hz
  obtain ⟨o, sum⟩ := CoreArithmeticNs3666.convex_measure_eq_zero_lem_826 H.val_fld_2618 H.prop_fld_1302 (par _ h_eq_hyp_7096) (par _ h_step_hyp_10964)
  refine ⟨o, (FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 o _).2 (sum _ (par _ h_eq_hyp_7096) ?_),
    (FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 o _).2 (sum _ (par _ h_step_hyp_10964) ?_)⟩
  exacts [(H.prop_fld_1302.polynomial_rings_iff_lem_330 _).1 H.prop_fld_1302.convex_measure_eq_lem_3640, (H.prop_fld_1302.polynomial_rings_iff_lem_330 _).1 H.prop_fld_1302.convex_measure_eq_lem_1652]
omit [Infinite K] in
theorem ConvexMeasureFlatNs4.convex_measure_eq_lem_5530 (H : ConvexMeasureFlatNs4 α α' β β') {κ θ R e}
    (he : ConvexMeasureNs2074 (α ⊞₂ β) (α' ⊞₂ β') κ θ R e) (j τ ϱ) :
    FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' (convexMeasureDef_230 p H.prop_fld_1302 j τ ϱ).z ∧ FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' (convexMeasureDef_230 p H.prop_fld_1302 j τ ϱ).z' := by
  obtain ⟨o, k, k'⟩ := H.convex_measure_eq_zero_lem_826
  obtain ⟨c, c'⟩ := (convex_measure_prop_of_prime_lem_44 p H.prop_fld_1302 j τ ϱ).convex_measure_prop_lem_644 o k k'
  exact ⟨he.polynomial_rings_prop_lem_2038 c, he.polynomial_rings_prop_lem_2038 c'⟩
section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : FilteredRingGrading.Flat (M.Sub Unit) ν} {a b : Ω → ℝ}
private def core_arithmetic_eq_zero_lem_8 (a b : Ω → ℝ) (ϱ : ℕ) : Set Ω :=
  {ω | (ϱ : ℝ) - 1 < |a ω|} ∪ {ω | (ϱ : ℝ) - 1 < |b ω|}
private theorem measurable_tendsto_eq_lem (ha : Measurable a) (hb : Measurable b) (ϱ : ℕ) :
    MeasurableSet (core_arithmetic_eq_zero_lem_8 a b ϱ) :=
  (measurableSet_lt measurable_const ha.abs).union (measurableSet_lt measurable_const hb.abs)
private theorem tendsto_eq_of_measurable_lem (ha : Measurable a) (hb : Measurable b) :
    Tendsto (fun ϱ => ν.real (core_arithmetic_eq_zero_lem_8 a b ϱ)) atTop (𝓝 0) := by
  have anti : Antitone (core_arithmetic_eq_zero_lem_8 a b) := fun m n hmn ω hω => by
    have : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    simp only [core_arithmetic_eq_zero_lem_8, mem_union, mem_ofPred_eq] at hω ⊢
    exact hω.imp (by intro; linarith) (by intro; linarith)
  have empty : ⋂ ϱ, core_arithmetic_eq_zero_lem_8 a b ϱ = ∅ := eq_empty_of_forall_notMem fun ω hω => by
    obtain ⟨n, hn⟩ := exists_nat_gt (|a ω| + |b ω| + 1)
    have := mem_iInter.1 hω n
    simp only [core_arithmetic_eq_zero_lem_8, mem_union, mem_ofPred_eq] at this
    rcases this with h | h <;> linarith [abs_nonneg (a ω), abs_nonneg (b ω)]
  have lim := tendsto_measure_iInter_atTop (μ := ν)
    (fun n => (measurable_tendsto_eq_lem ha hb n).nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩
  rw [empty, measure_empty] at lim
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim
  rwa [ENNReal.toReal_zero] at this
private theorem convex_measure_prop_lem_1154 (H : ConvexMeasureFlatNs4 α α' β β') (hβ : FilteredRingGrading.ConvexMeasureShiftNs β' β) (ha : Φ.Rep a α)
    (ha' : Φ.Rep (fun ω => -a ω) α') (hb : Φ.Rep b β) (hb' : Φ.Rep (fun ω => -b ω) β')
    (ξ : ConvexMeasureNs1422 Λ M) (hξ : ∀ t, FilteredRingGrading.WittSubspacePointsNs4 (α ⊞₂ β) (α' ⊞₂ β') (ξ.convex_measure_eq_lem_120 t)) (s : OnePoint K) {J : ℕ}
    (ϱ j : ℕ) (i : Fin J) {e c : ConvexMeasureNs2026.ConvexMeasureNs20 M}
    (he : ConvexMeasureNs2074 (α ⊞₂ β) (α' ⊞₂ β') ((p : ℝ≥0) ^ j * J) 0 (2 * J * (ϱ * p ^ j)) e)
    (hc : ConvexMeasureNs876 e c fun m => convexMeasureDef_230 p H.prop_fld_1302 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) (t : ℝ) :
    ConvexMeasureNs2062.convexMeasureDef_34 ((ξ.convexMeasureDef_436 j s c).step t) ((ξ.convexMeasureDef_436 j s (convexMeasureDef_230 p hβ j ((i : ℕ) / J) ϱ)).step t) ≤
      4 * ν.real (core_arithmetic_eq_zero_lem_8 a b ϱ ∪
        (fun ω => ((p : ℝ) ^ j * a ω, (p : ℝ) ^ j * -b ω)) ⁻¹' sumDef_32 J i) := by
  set cs := fun m : ℤ => convexMeasureDef_230 p H.prop_fld_1302 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ
  set k : ℤ → ℤ := fun m => if m ∈ IsMatrixLinearLePred72 e then ⌊(((i : ℕ) : ℝ) - m) / J⌋ else 0
  have h_step_hyp_3140 : ∀ m, (k m).natAbs ≤ (IsMatrixLinearLePred72 e).sup fun m => (k m).natAbs := fun m => by
    by_cases hm : m ∈ IsMatrixLinearLePred72 e
    exacts [Finset.le_sup (f := fun m => (k m).natAbs) hm, by simp [k, hm]]
  have IsNormNormLePred := fun m : ℤ => H.convex_measure_eq_lem_5530 (p := p) he j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ
  obtain ⟨c', hc'⟩ := convex_measure_exists_lem_108 e (fun m => convexMeasureDef_248 (cs m) (k m))
    (fun m => add_le_add (convex_measure_prop_of_prime_lem_44 p H.prop_fld_1302 j _ ϱ).range.le (h_step_hyp_3140 m))
    fun m => convex_measure_prop_lem_34 (IsNormNormLePred m) _
  rw [← matrix_linear_eq_lem_4110 j s hc hc' ξ (fun t => he.polynomial_rings_prop_lem_2038 (hξ t)) IsNormNormLePred]
  have h_step_hyp_21846 : ∀ x, IsConvexMeasureIffPred4 (2 * J * (ϱ * p ^ j)) x ∈ IsMatrixLinearLePred72 e := fun x => by
    rw [IsMatrixLinearLePred72, he.range]; exact convex_measure_mem_lem_208 _ x
  have lv := hc'.polynomial_rings_prop_lem_952 (he.polynomial_rings_prop_lem_952 (Φ.add ha hb) (by simpa only [neg_add] using Φ.add ha' hb'))
    (fun ω => h_step_hyp_21846 _) fun m => ((convex_measure_prop_of_prime_lem_44 p H.prop_fld_1302 j _ ϱ).polynomial_rings_prop_lem_952 ha ha').shift (k m)
  have matrixLinearDef_832 := (convex_measure_prop_of_prime_lem_44 p hβ j ((i : ℕ) / J) ϱ).polynomial_rings_prop_lem_952 hb' (by simpa only [neg_neg] using hb)
  refine lv.convex_measure_le_of_measurable_lem_24 matrixLinearDef_832 ((measurable_tendsto_eq_lem (Φ.measurable_exp_eq_of_cont_lem_2 ha) (Φ.measurable_exp_eq_of_cont_lem_2 hb) ϱ).union
    ((measurable_eq_lem_16 J i).preimage (by have := Φ.measurable_exp_eq_of_cont_lem_2 ha; have := Φ.measurable_exp_eq_of_cont_lem_2 hb; fun_prop)))
    (fun ω hω => ?_) ξ j s t
  simp only [core_arithmetic_eq_zero_lem_8, mem_union, mem_ofPred_eq, not_or, not_lt, mem_preimage] at hω
  simp only [k, h_step_hyp_21846, ite_true]; push_cast
  exact zmod_eq_lem_874 (one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).pos)) (by push_cast; ring)
    (by push_cast; ring) i hω.1.1 hω.1.2 hω.2 rfl
end Flat
private theorem core_arithmetic_le_lem_18 {x τ : ℝ} (hx : 0 ≤ x) (hτ : 0 < τ) : √(4 * x) ≤ x / τ + τ := by
  have e : x / τ * τ = x := div_mul_cancel₀ x hτ.ne'
  exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg (x / τ - τ)]⟩
theorem sum_exists_lem_186 (hM : M.mass_2 = 1) (H : ConvexMeasureFlatNs4 α α' β β') (hβ : FilteredRingGrading.ConvexMeasureShiftNs β' β)
    (ξ : ConvexMeasureNs1422 Λ M) (hξ : ∀ t, FilteredRingGrading.WittSubspacePointsNs4 (α ⊞₂ β) (α' ⊞₂ β') (ξ.convex_measure_eq_lem_120 t)) (s : OnePoint K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ h_step_hyp_9558 J : ℕ, 0 < J ∧ ∀ ϱ ≥ h_step_hyp_9558, ∀ j, ∃ (e : ConvexMeasureNs2026.ConvexMeasureNs20 M) (c : Fin J → ConvexMeasureNs2026.ConvexMeasureNs20 M) (κ : ℝ≥0)
      (R : ℕ), κ ≠ 0 ∧ ConvexMeasureNs2074 (α ⊞₂ β) (α' ⊞₂ β') κ 0 R e ∧
      (∀ i, ConvexMeasureNs876 e (c i) fun m => convexMeasureDef_230 p H.prop_fld_1302 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) ∧
      ∑ i, dist (ξ.convexMeasureDef_436 j s (c i)) (ξ.convexMeasureDef_436 j s (convexMeasureDef_230 p hβ j ((i : ℕ) / J) ϱ)) ≤ J * ε := by
  have comm : FilteredRingGrading.ConvexMeasureNs1104 (fun i : Bool => cond i α β) fun i => cond i α' β' := by
    refine ⟨fun i => by cases i; exacts [H.val_fld_2618, H.prop_fld_1302], fun i i' => ?_⟩
    cases i <;> cases i'
    exacts [⟨H.val_fld_2618.convex_measure_eq_lem_3640, H.val_fld_2618.convex_measure_eq_lem_1652⟩,
      H.val_fld_2618.convex_measure_prop_lem_1792 H.prop_fld_1302 H.polynomial_rings_prop_lem_2038.1 H.polynomial_rings_prop_lem_2038.2, H.polynomial_rings_prop_lem_2038,
      ⟨H.prop_fld_1302.convex_measure_eq_lem_3640, H.prop_fld_1302.convex_measure_eq_lem_1652⟩]
  obtain ⟨Ω, _, ν, _, Φ, f, rep⟩ := comm.MeasurableStruct2
  obtain ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩⟩ := And.intro (rep true) (rep false)
  obtain ⟨A, hA⟩ := ((FilteredRingGrading.tendsto_abs_integral_eq_lem_2 ξ).eventually_le_const
    (by positivity : 0 < ε / 4)).exists
  set τ := ε / 12 / (A + 1)
  have hτ : 0 < τ := by positivity
  have h_mem_hyp_3518 : A * τ ≤ ε / 12 := by rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := exists_nat_ge (1 / τ ^ 2)
  have hJ₀ : (0 : ℝ) < J := lt_of_lt_of_le (by positivity) matrix_eq_zero_lem_168
  obtain ⟨h_step_hyp_9558, h_step_hyp_61716⟩ := eventually_atTop.1 ((tendsto_eq_of_measurable_lem (ν := ν) (Φ.measurable_exp_eq_of_cont_lem_2 ha)
    (Φ.measurable_exp_eq_of_cont_lem_2 hb)).eventually_le_const (by positivity : 0 < τ ^ 2))
  refine ⟨h_step_hyp_9558, J, Nat.cast_pos.1 hJ₀, fun ϱ h_lt_hyp_82 j => ?_⟩
  have hκ : (p : ℝ≥0) ^ j * J ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) (by exact_mod_cast hJ₀.ne')
  obtain ⟨e, he⟩ := convex_measure_exists_lem_440 H.convex_measure_eq_zero_lem_826.1 hκ 0 (2 * J * (ϱ * p ^ j))
  choose c hc using fun i : Fin J => convex_measure_exists_lem_108 e
    (fun m => convexMeasureDef_230 p H.prop_fld_1302 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ)
    (fun m => (convex_measure_prop_of_prime_lem_44 p H.prop_fld_1302 j _ ϱ).range.le) fun m => H.convex_measure_eq_lem_5530 he j _ ϱ
  refine ⟨e, c, _, _, hκ, he, hc, ?_⟩
  set B := fun i : Fin J => (fun ω => ((p : ℝ) ^ j * f true ω, (p : ℝ) ^ j * -f false ω)) ⁻¹'
    sumDef_32 J i
  have coreArithmeticDef_2210 : ∀ i, MeasurableSet (B i) := fun i =>
    (measurable_eq_lem_16 J i).preimage (by have := Φ.measurable_exp_eq_of_cont_lem_2 ha; have := Φ.measurable_exp_eq_of_cont_lem_2 hb; fun_prop)
  have total : ∑ i, ν.real (B i) ≤ 1 := by
    have := sum_measureReal_le_measureReal_univ (μ := ν) (s := Finset.univ) (t := B)
      (fun i _ => coreArithmeticDef_2210 i) fun i _ i' _ ne => (disjoint_eq_lem_26 ne).preimage _
    rwa [Φ.integral_eq_lem_272, show mass_2 (M.Sub Unit) = 1 from hM] at this
  have artin_galois_eq_lem_548 : ∀ i, dist (ξ.convexMeasureDef_436 j s (c i)) (ξ.convexMeasureDef_436 j s (convexMeasureDef_230 p hβ j ((i : ℕ) / J) ϱ)) ≤
      ε / 2 + 2 * A * (2 * τ + ν.real (B i) / τ) := fun i => by
    have d := FilteredRingGrading.convex_measure_le_lem_416 (convex_measure_prop_lem_1154 H hβ ha ha' hb hb' ξ hξ s ϱ j i he (hc i)) A
    rw [FilteredRingGrading.convex_measure_eq_lem_3606 (ξ.convex_measure_eq_lem_3086 j s _), FilteredRingGrading.convex_measure_eq_lem_3606 (ξ.convex_measure_eq_lem_3086 j s _),
      NNReal.coe_natCast] at d
    have sh : ν.real (core_arithmetic_eq_zero_lem_8 (f true) (f false) ϱ ∪ B i) ≤ τ ^ 2 + ν.real (B i) :=
      (measureReal_union_le _ _).trans (add_le_add_left (h_step_hyp_61716 ϱ h_lt_hyp_82) _)
    have r := (core_arithmetic_le_lem_18 measureReal_nonneg hτ).trans (add_le_add_left (div_le_div_of_nonneg_right
      sh hτ.le) τ)
    rw [add_div, sq, mul_div_cancel_right₀ _ hτ.ne'] at r
    nlinarith [mul_le_mul_of_nonneg_left r (by positivity : (0 : ℝ) ≤ 2 * A)]
  refine (Finset.sum_le_sum fun i _ => artin_galois_eq_lem_548 i).trans ?_
  have hB : (∑ i, ν.real (B i)) / τ ≤ J * τ := by
    rw [div_le_iff₀ hτ]; rw [div_le_iff₀ (by positivity)] at matrix_eq_zero_lem_168; nlinarith
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 2 * A),
    mul_le_mul_of_nonneg_left h_mem_hyp_3518 hJ₀.le]
end PlacedTensorLiouville.MatrixLinearNs370
