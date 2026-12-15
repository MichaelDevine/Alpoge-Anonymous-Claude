module

public import Proofs.MatrixLinear.MatrixLinearNs370WittSubspaceMain
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIff

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
open ConvexMeasureNs2026
open Set

private def sumDef_32 (J i : ℕ) : Set (ℝ × ℝ) := {q | ⌊q.1 + (i - ⌊J * (q.1 - q.2)⌋) / J⌋ ≠ ⌊q.2 + i / J⌋}

private theorem measurable_eq_lem_16 (J i : ℕ) : MeasurableSet (sumDef_32 J i) := by
  have m : Measurable fun q : ℝ × ℝ => (⌊J * (q.1 - q.2)⌋ : ℝ) :=
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp (Int.measurable_floor.comp (by fun_prop))
  exact (measurableSet_eq_fun (Int.measurable_floor.comp (by fun_prop))
    (Int.measurable_floor.comp (by fun_prop))).compl

private theorem convex_measure_lt_lem_256 {J i : ℕ} (matrix_eq_zero_lem_168 : 0 < J) {q : ℝ × ℝ} (h : q ∈ sumDef_32 J i) :
    ∃ k : ℤ, J * q.2 < (J * k - i : ℤ) ∧ ((J * k - i : ℤ) : ℝ) < J * q.2 + 1 := by
  have hJ' : (0 : ℝ) < J := Nat.cast_pos.2 matrix_eq_zero_lem_168
  have h₁ := Int.floor_le (J * (q.1 - q.2))
  have h₂ := Int.lt_floor_add_one (J * (q.1 - q.2))
  set m := ⌊J * (q.1 - q.2)⌋
  have mvpolyPolyMvpolyDef_202 : J * (q.1 + (i - m) / J) = J * q.1 + (i - m) := by field_simp
  have ex : J * (q.2 + i / J) = J * q.2 + i := by field_simp
  have le : q.2 + i / J ≤ q.1 + (i - m) / J := le_of_mul_le_mul_left (by rw [ex, mvpolyPolyMvpolyDef_202]; linarith) hJ'
  have h₃ := mul_lt_mul_of_pos_left (Int.floor_lt.1 (lt_of_le_of_ne (Int.floor_mono le) (Ne.symm h))) hJ'
  have h₄ := mul_le_mul_of_nonneg_left (Int.floor_le (q.1 + (i - m) / J)) hJ'.le
  refine ⟨⌊q.1 + (i - m) / J⌋, ?_, ?_⟩ <;> push_cast <;> linarith

private theorem disjoint_eq_lem_26 {J : ℕ} : Pairwise (Function.onFun Disjoint fun i : Fin J => sumDef_32 J i) := by
  refine fun i i' ne => Set.disjoint_left.2 fun q h h' => ne (Fin.ext ?_)
  obtain ⟨k, h₁, h₂⟩ := convex_measure_lt_lem_256 i.pos h
  obtain ⟨k', h₃, h₄⟩ := convex_measure_lt_lem_256 i.pos h'
  have l₁ : (J * k - i : ℤ) < J * k' - i' + 1 := by exact_mod_cast h₂.trans (add_lt_add_left h₃ 1)
  have l₂ : (J * k' - i' : ℤ) < J * k - i + 1 := by exact_mod_cast h₄.trans (add_lt_add_left h₁ 1)
  have b₁ : ((i : ℕ) : ℤ) < J := by exact_mod_cast i.2
  have b₂ : ((i' : ℕ) : ℤ) < J := by exact_mod_cast i'.2
  have e : k = k' := by
    rcases lt_trichotomy k k' with l | l | l
    · nlinarith [Int.natCast_nonneg i', mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt l) (Int.natCast_nonneg J)]
    · exact l
    · nlinarith [Int.natCast_nonneg i, mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt l) (Int.natCast_nonneg J)]
  subst e
  omega

private theorem zmod_eq_lem_874 {Q ϱ a b : ℝ} {J R R' : ℕ} (hQ : 1 ≤ Q) (hR : (R : ℝ) = ϱ * Q) (hR' : (R' : ℝ) = 2 * J * R)
    (i : Fin J) (ha : |a| ≤ ϱ - 1) (hb : |b| ≤ ϱ - 1) (h : (Q * a, Q * -b) ∉ sumDef_32 J i) {m : ℤ}
    (hm : m = IsConvexMeasureIffPred4 R' (Q * J * (a + b) + 0)) :
    IsConvexMeasureIffPred4 R (Q * a + Int.fract ((((i : ℕ) : ℝ) - m) / J)) + ⌊(((i : ℕ) : ℝ) - m) / J⌋ =
      IsConvexMeasureIffPred4 R (Q * -b + (i : ℕ) / J) := by
  have matrix_eq_zero_lem_168 : (0 : ℝ) < J := Nat.cast_pos.2 i.pos
  have bound : ∀ {x θ : ℝ}, |x| ≤ ϱ - 1 → 0 ≤ θ → θ ≤ 1 → |Q * x + θ| ≤ R := fun {x θ} hx h₀ h₁ => by
    rw [abs_le] at hx ⊢
    constructor <;> nlinarith [hx.1, hx.2]
  have e : Q * J * (a + b) + 0 = J * (Q * a - Q * -b) := by ring
  have hV : |J * (Q * a - Q * -b)| ≤ R' := by
    have h₁ := bound ha le_rfl zero_le_one
    have h₂ := bound (x := -b) (by rwa [abs_neg]) le_rfl zero_le_one
    rw [add_zero] at h₁ h₂
    rw [abs_mul, abs_of_pos matrix_eq_zero_lem_168, hR']
    nlinarith [abs_sub (Q * a) (Q * -b)]
  rw [e, measurable_eq_of_abs_lem hV] at hm
  rw [measurable_eq_of_abs_lem (bound ha (Int.fract_nonneg _) (Int.fract_lt_one _).le),
    measurable_eq_of_abs_lem (bound (by rwa [abs_neg]) (by positivity) ((div_le_one matrix_eq_zero_lem_168).2 (Nat.cast_le.2 i.2.le))),
    ← Int.floor_add_intCast, add_assoc, Int.fract_add_floor, hm]
  exact not_not.1 h

variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {p : ℕ} [Fact p.Prime] {Λ : ConvexMeasureNs412 K} {α α' β β' : M.F}

omit [Infinite K] in
theorem ConvexMeasureFlatNs4.convex_measure_eq_zero_lem_826 (H : ConvexMeasureFlatNs4 α α' β β') : FilteredRingGrading.ConvexMeasureShiftNs (α ⊞₂ β) (α' ⊞₂ β') ∧ FilteredRingGrading.WittSubspacePointsNs4 (α ⊞₂ β) (α' ⊞₂ β') α ∧
    FilteredRingGrading.WittSubspacePointsNs4 (α ⊞₂ β) (α' ⊞₂ β') α' := by
  have k := H.val_fld_2618.convex_measure_prop_lem_1792 H.prop_fld_1302 H.polynomial_rings_prop_lem_2038.1 H.polynomial_rings_prop_lem_2038.2
  have k₁ := (H.val_fld_2618.polynomial_rings_iff_lem_330 _).1 k.1
  have k₂ := (H.val_fld_2618.polynomial_rings_iff_lem_330 _).1 k.2
  obtain ⟨o, par⟩ := CoreArithmeticNs3666.convex_measure_eq_zero_lem_826 H.val_fld_2618 H.prop_fld_1302 k₁ k₂
  exact ⟨o, (FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 o _).2 (par _ k₁ ((H.prop_fld_1302.polynomial_rings_iff_lem_330 _).1 H.prop_fld_1302.convex_measure_eq_lem_3640)),
    (FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 o _).2 (par _ k₂ ((H.prop_fld_1302.polynomial_rings_iff_lem_330 _).1 H.prop_fld_1302.convex_measure_eq_lem_1652))⟩

omit [Infinite K] in
theorem ConvexMeasureFlatNs4.convex_measure_eq_lem_5530 (H : ConvexMeasureFlatNs4 α α' β β') {κ θ R e} (he : ConvexMeasureNs2074 (α ⊞₂ β) (α' ⊞₂ β') κ θ R e) (j τ ϱ) :
    FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' (convexMeasureDef_230 p H.prop_fld_1302 j τ ϱ).z ∧ FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' (convexMeasureDef_230 p H.prop_fld_1302 j τ ϱ).z' :=
  (convex_measure_prop_of_prime_lem_44 p H.prop_fld_1302 j τ ϱ).convex_measure_prop_lem_644 e.matrix_linear_eq_lem_3368 (he.polynomial_rings_prop_lem_2038 H.convex_measure_eq_zero_lem_826.2.1) (he.polynomial_rings_prop_lem_2038 H.convex_measure_eq_zero_lem_826.2.2)

section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {Φ : FilteredRingGrading.Flat (M.Sub Unit) ν} {a b : Ω → ℝ}

private def core_arithmetic_eq_zero_lem_8 (a b : Ω → ℝ) (ϱ : ℕ) : Set Ω := {ω | (ϱ : ℝ) - 1 < |a ω|} ∪ {ω | (ϱ : ℝ) - 1 < |b ω|}

private theorem measurable_tendsto_eq_lem (ha : Measurable a) (hb : Measurable b) (ϱ : ℕ) : MeasurableSet (core_arithmetic_eq_zero_lem_8 a b ϱ) :=
  (measurableSet_lt measurable_const (by fun_prop)).union (measurableSet_lt measurable_const (by fun_prop))

private theorem tendsto_eq_of_measurable_lem (ha : Measurable a) (hb : Measurable b) :
    Tendsto (fun ϱ => ν.real (core_arithmetic_eq_zero_lem_8 a b ϱ)) atTop (𝓝 0) := by
  have anti : Antitone (core_arithmetic_eq_zero_lem_8 a b) := fun m n h =>
    have le : (m : ℝ) - 1 ≤ n - 1 := sub_le_sub_right (Nat.cast_le.2 h) 1
    union_subset_union (fun _ hω => le.trans_lt hω) fun _ hω => le.trans_lt hω
  have lim := tendsto_measure_iInter_atTop (μ := ν) (fun ϱ => (measurable_tendsto_eq_lem ha hb ϱ).nullMeasurableSet) anti
    ⟨0, measure_ne_top _ _⟩
  have empty : ⋂ ϱ, core_arithmetic_eq_zero_lem_8 a b ϱ = ∅ := eq_empty_of_forall_notMem fun ω hω => by
    obtain ⟨n, hn⟩ := exists_nat_ge (|a ω| + |b ω| + 1)
    rcases mem_iInter.1 hω n with h | h <;> linarith [mem_ofPred_eq ▸ h, abs_nonneg (a ω), abs_nonneg (b ω)]
  rw [empty, measure_empty] at lim
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim

private theorem convex_measure_prop_lem_1154 (H : ConvexMeasureFlatNs4 α α' β β') (hβ : FilteredRingGrading.ConvexMeasureShiftNs β' β) (ha : Φ.Rep a α)
    (ha' : Φ.Rep (fun ω => -a ω) α') (hb : Φ.Rep b β) (hb' : Φ.Rep (fun ω => -b ω) β') (ξ : ConvexMeasureNs1422 Λ M)
    (hξ : ∀ t, FilteredRingGrading.WittSubspacePointsNs4 (α ⊞₂ β) (α' ⊞₂ β') (ξ.convex_measure_eq_lem_120 t)) (s : OnePoint K) {J : ℕ} (ϱ j : ℕ) (i : Fin J)
    {e c : ConvexMeasureNs2026.ConvexMeasureNs20 M} (he : ConvexMeasureNs2074 (α ⊞₂ β) (α' ⊞₂ β') ((p : ℝ≥0) ^ j * J) 0 (2 * J * (ϱ * p ^ j)) e)
    (hc : ConvexMeasureNs876 e c fun m => convexMeasureDef_230 p H.prop_fld_1302 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) (t : ℝ) :
    ConvexMeasureNs2062.convexMeasureDef_34 ((ξ.convexMeasureDef_436 j s c).step t) ((ξ.convexMeasureDef_436 j s (convexMeasureDef_230 p hβ j ((i : ℕ) / J) ϱ)).step t) ≤
      4 * ν.real (core_arithmetic_eq_zero_lem_8 a b ϱ ∪ (fun ω => ((p : ℝ) ^ j * a ω, (p : ℝ) ^ j * -b ω)) ⁻¹' sumDef_32 J i) := by
  have matrix_eq_lem_2602 := Φ.measurable_exp_eq_of_cont_lem_2 ha
  have coreArithmeticDef_2492 := Φ.measurable_exp_eq_of_cont_lem_2 hb
  let k : ℤ → ℤ := fun m => if m ∈ IsMatrixLinearLePred72 e then ⌊(((i : ℕ) : ℝ) - m) / J⌋ else 0
  obtain ⟨c', hc'⟩ := convex_measure_exists_lem_108 (R := ϱ * p ^ j + (IsMatrixLinearLePred72 e).sup fun m => (k m).natAbs) e
    (fun m => convexMeasureDef_248 (convexMeasureDef_230 p H.prop_fld_1302 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) (k m))
    (fun m => add_le_add (convex_measure_prop_of_prime_lem_44 p H.prop_fld_1302 j _ ϱ).range.le (by
      by_cases hm : m ∈ IsMatrixLinearLePred72 e
      · exact Finset.le_sup (f := fun m => (k m).natAbs) hm
      · simp [k, hm]))
    fun m => convex_measure_prop_lem_34 (H.convex_measure_eq_lem_5530 he j _ ϱ) _
  rw [← matrix_linear_eq_lem_4110 j s hc hc' ξ (fun t => he.polynomial_rings_prop_lem_2038 (hξ t)) fun m => H.convex_measure_eq_lem_5530 he j _ ϱ]
  have polynomial_rings_prop_lem_952 := he.polynomial_rings_prop_lem_952 (Φ.add ha hb) (by simpa only [neg_add] using Φ.add ha' hb')
  have mem : ∀ x, IsConvexMeasureIffPred4 (2 * J * (ϱ * p ^ j)) x ∈ IsMatrixLinearLePred72 e := fun x => by
    rw [IsMatrixLinearLePred72, he.range]
    exact convex_measure_mem_lem_208 _ x
  refine (hc'.polynomial_rings_prop_lem_952 polynomial_rings_prop_lem_952 (fun ω => mem _) fun m => ((convex_measure_prop_of_prime_lem_44 p H.prop_fld_1302 j _ ϱ).polynomial_rings_prop_lem_952 ha ha').shift (k m)).convex_measure_le_of_measurable_lem_24
    ((convex_measure_prop_of_prime_lem_44 p hβ j _ ϱ).polynomial_rings_prop_lem_952 hb' (by simpa only [neg_neg] using hb))
    ((measurable_tendsto_eq_lem matrix_eq_lem_2602 coreArithmeticDef_2492 ϱ).union ((measurable_eq_lem_16 J i).preimage (by fun_prop))) (fun ω hω => ?_) ξ j s t
  simp only [core_arithmetic_eq_zero_lem_8, mem_union, mem_ofPred_eq, not_or, not_lt, mem_preimage] at hω
  simp only [k, mem, ite_true]
  push_cast
  exact zmod_eq_lem_874 (one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).pos)) (by push_cast; rfl) (by push_cast; rfl) i
    hω.1.1 hω.1.2 hω.2 rfl
end Flat

private theorem core_arithmetic_le_lem_18 {x τ : ℝ} (hx : 0 ≤ x) (hτ : 0 < τ) : √(4 * x) ≤ x / τ + τ := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have : x = x / τ * τ := by field_simp
  nlinarith [sq_nonneg (x / τ - τ)]

theorem sum_exists_lem_186 (hM : M.mass_2 = 1) (H : ConvexMeasureFlatNs4 α α' β β') (hβ : FilteredRingGrading.ConvexMeasureShiftNs β' β) (ξ : ConvexMeasureNs1422 Λ M)
    (hξ : ∀ t, FilteredRingGrading.WittSubspacePointsNs4 (α ⊞₂ β) (α' ⊞₂ β') (ξ.convex_measure_eq_lem_120 t)) (s : OnePoint K) {ε : ℝ} (hε : 0 < ε) :
    ∃ h_step_hyp_9558 J : ℕ, 0 < J ∧ ∀ ϱ ≥ h_step_hyp_9558, ∀ j, ∃ (e : ConvexMeasureNs2026.ConvexMeasureNs20 M) (c : Fin J → ConvexMeasureNs2026.ConvexMeasureNs20 M) (κ : ℝ≥0) (R : ℕ), κ ≠ 0 ∧
      ConvexMeasureNs2074 (α ⊞₂ β) (α' ⊞₂ β') κ 0 R e ∧
      (∀ i, ConvexMeasureNs876 e (c i) fun m => convexMeasureDef_230 p H.prop_fld_1302 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) ∧
      ∑ i, dist (ξ.convexMeasureDef_436 j s (c i)) (ξ.convexMeasureDef_436 j s (convexMeasureDef_230 p hβ j ((i : ℕ) / J) ϱ)) ≤ J * ε := by
  have swap := H.val_fld_2618.convex_measure_prop_lem_1792 H.prop_fld_1302 H.polynomial_rings_prop_lem_2038.1 H.polynomial_rings_prop_lem_2038.2
  have comm : FilteredRingGrading.ConvexMeasureNs1104 (fun i : Bool => cond i α β) fun i => cond i α' β' :=
    ⟨fun i => by cases i; exacts [H.val_fld_2618, H.prop_fld_1302], fun i j => by
      cases i <;> cases j
      exacts [⟨H.val_fld_2618.convex_measure_eq_lem_3640, H.val_fld_2618.convex_measure_eq_lem_1652⟩, swap, H.polynomial_rings_prop_lem_2038, ⟨H.prop_fld_1302.convex_measure_eq_lem_3640, H.prop_fld_1302.convex_measure_eq_lem_1652⟩]⟩
  obtain ⟨Ω, _, ν, _, Φ, f, rep⟩ := comm.MeasurableStruct2
  obtain ⟨ha, ha'⟩ : Φ.Rep (f true) α ∧ Φ.Rep (fun ω => -f true ω) α' := rep true
  obtain ⟨hb, hb'⟩ : Φ.Rep (f false) β ∧ Φ.Rep (fun ω => -f false ω) β' := rep false
  obtain ⟨A, hA⟩ := ((FilteredRingGrading.tendsto_abs_integral_eq_lem_2 ξ).eventually_le_const (show 0 < ε / 4 by positivity)).exists
  obtain ⟨τ, hτ, h_mem_hyp_3518⟩ : ∃ τ : ℝ, 0 < τ ∧ A * τ ≤ ε / 12 := by
    refine ⟨ε / 12 / (A + 1), by positivity, ?_⟩
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := exists_nat_ge (1 / τ ^ 2)
  have hJ₀ : (0 : ℝ) < J := lt_of_lt_of_le (by positivity) matrix_eq_zero_lem_168
  obtain ⟨h_step_hyp_9558, h_step_hyp_61716⟩ := eventually_atTop.1
    ((tendsto_eq_of_measurable_lem (ν := ν) (Φ.measurable_exp_eq_of_cont_lem_2 ha) (Φ.measurable_exp_eq_of_cont_lem_2 hb)).eventually_le_const (show 0 < τ ^ 2 by positivity))
  refine ⟨h_step_hyp_9558, J, Nat.cast_pos.1 hJ₀, fun ϱ h_lt_hyp_82 j => ?_⟩
  have hκ : (p : ℝ≥0) ^ j * J ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) (by exact_mod_cast hJ₀.ne')
  obtain ⟨e, he⟩ := convex_measure_exists_lem_440 H.convex_measure_eq_zero_lem_826.1 hκ 0 (2 * J * (ϱ * p ^ j))
  choose c hc using fun i : Fin J => convex_measure_exists_lem_108 e
    (fun m => convexMeasureDef_230 p H.prop_fld_1302 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) (fun m => (convex_measure_prop_of_prime_lem_44 p H.prop_fld_1302 j _ ϱ).range.le)
    fun m => H.convex_measure_eq_lem_5530 he j _ ϱ
  refine ⟨e, c, _, _, hκ, he, hc, ?_⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin J → Set Ω, ∀ i,
    B i = (fun ω => ((p : ℝ) ^ j * f true ω, (p : ℝ) ^ j * -f false ω)) ⁻¹' sumDef_32 J i := ⟨_, fun _ => rfl⟩
  have sum : ∑ i, ν.real (B i) ≤ 1 := by
    have matrix_eq_lem_2602 := Φ.measurable_exp_eq_of_cont_lem_2 ha
    have coreArithmeticDef_2492 := Φ.measurable_exp_eq_of_cont_lem_2 hb
    have := sum_measureReal_le_measureReal_univ (μ := ν) (s := Finset.univ) (t := B)
      (fun i _ => hB i ▸ (measurable_eq_lem_16 J i).preimage (by fun_prop))
      fun i _ i' _ ne => by simpa only [Function.onFun, hB] using (disjoint_eq_lem_26 ne).preimage _
    rwa [Φ.integral_eq_lem_272, show mass_2 (M.Sub Unit) = 1 from hM] at this
  have term : ∀ i, dist (ξ.convexMeasureDef_436 j s (c i)) (ξ.convexMeasureDef_436 j s (convexMeasureDef_230 p hβ j ((i : ℕ) / J) ϱ)) ≤
      ε / 2 + 2 * A * (2 * τ + ν.real (B i) / τ) := fun i => by
    have h₁ := FilteredRingGrading.convex_measure_le_lem_416 (convex_measure_prop_lem_1154 H hβ ha ha' hb hb' ξ hξ s ϱ j i he (hc i)) A
    rw [FilteredRingGrading.convex_measure_eq_lem_3606 (ξ.convex_measure_eq_lem_3086 j s _), FilteredRingGrading.convex_measure_eq_lem_3606 (ξ.convex_measure_eq_lem_3086 j s _), ← hB] at h₁
    have h₂ : ν.real (core_arithmetic_eq_zero_lem_8 (f true) (f false) ϱ ∪ B i) / τ ≤ (τ ^ 2 + ν.real (B i)) / τ := by
      gcongr
      exact (measureReal_union_le _ _).trans (add_le_add_left (h_step_hyp_61716 ϱ h_lt_hyp_82) _)
    rw [add_div, sq, mul_div_cancel_right₀ _ hτ.ne'] at h₂
    have h₃ := core_arithmetic_le_lem_18 (measureReal_nonneg (μ := ν) (s := core_arithmetic_eq_zero_lem_8 (f true) (f false) ϱ ∪ B i)) hτ
    have h₄ := mul_le_mul_of_nonneg_left (h₃.trans (add_le_add_left h₂ τ)) (show (0 : ℝ) ≤ 2 * A by positivity)
    rw [NNReal.coe_natCast] at h₁
    linarith
  refine (Finset.sum_le_sum fun i _ => term i).trans ?_
  have h₅ : (∑ i, ν.real (B i)) / τ ≤ J * τ := by
    rw [div_le_iff₀ hτ]
    rw [div_le_iff₀ (by positivity)] at matrix_eq_zero_lem_168
    linarith
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left h₅ (show (0 : ℝ) ≤ 2 * A by positivity), mul_le_mul_of_nonneg_left h_mem_hyp_3518 hJ₀.le]

end PlacedTensorLiouville.MatrixLinearNs370
