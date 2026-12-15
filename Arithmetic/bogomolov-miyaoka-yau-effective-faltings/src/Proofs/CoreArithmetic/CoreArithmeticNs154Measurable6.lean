module

public import Proofs.MatrixLinear.CoreArithmeticNs154MatrixLinearIff

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs154
open CoreArithmeticNs3666 ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {I : Type} [Fintype I]

def measurableDef_6 (Q θ : ℝ) : Set ℝ := {t | ∃ v : ℤ, Q * t + θ = v}
theorem sum_exists_lem_106 {Q : ℝ} (hQ : 0 < Q) (θ a b : ℝ) : (measurableDef_6 Q θ ∩ Set.Icc a b).Finite := by
  refine ((Set.finite_Icc ⌈Q * a + θ⌉ ⌊Q * b + θ⌋).image fun v : ℤ => (v - θ) / Q).subset ?_
  rintro t ⟨⟨v, core_arithmetic_eq_lem_15176⟩, h₁, h₂⟩
  refine ⟨v, ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩, ?_⟩
  · rw [← core_arithmetic_eq_lem_15176]; gcongr
  · rw [← core_arithmetic_eq_lem_15176]; gcongr
  · simp only [← core_arithmetic_eq_lem_15176]; field_simp; ring

theorem sum_exists_lem_52 (y : M.F) (G : Finset ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, δ ≤ 1 ∧ ∑ t ∈ G, (val (y.step (t - δ)) - val (y.step t)) ≤ η := by
  have one : ∀ t, Tendsto (fun δ => val (y.step (t - δ)) - val (y.step t)) (𝓝[>] 0) (𝓝 0) := fun t => by
    refine tendsto_order.2 ⟨fun a ha => eventually_mem_nhdsWithin.mono fun δ hδ => ha.trans_le
      (sub_nonneg.2 (ConvexMeasureNs2062.convex_measure_le_lem_2072 (y.anti (sub_le_self t (le_of_lt hδ))))), fun ε hε => ?_⟩
    have cont_mem_lem_26 := CoreArithmeticExtendNs4.convex_measure_eq_lem_1810 (a := fun b : Set.Iio t => y.step b)
      (Antitone.directed_ge fun _ _ h => y.anti h)
    rw [iInf_subtype'', ← y.left] at cont_mem_lem_26
    obtain ⟨_, ⟨b, rfl⟩, -, hb⟩ := cont_mem_lem_26.exists_between (lt_add_of_pos_right _ hε)
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 b.2)] with δ hδ
    linarith [ConvexMeasureNs2062.convex_measure_le_lem_2072 (y.anti (show b.1 ≤ t - δ by linarith [hδ.2]))]
  have := (tendsto_finsetSum G fun t _ => one t).eventually_le_const (by simpa using hη)
  obtain ⟨δ, h, h'⟩ := (this.and (Ioc_mem_nhdsGT one_pos)).exists
  exact ⟨δ, h'.1, h'.2, h⟩

theorem ArtinGaloisNs1612.abs_sum_exists_lem_18 (F : ArtinGaloisNs1612 M I) {J : Type} (G : Finset J) (A : J → Set I) :
    val (F.E {k | ∃ t ∈ G, k ∈ A t}) ≤ ∑ t ∈ G, val (F.E (A t)) := by
  classical
  induction G using Finset.induction_on with
  | empty => rw [F.matrix_linear_eq_lem_12980 (by simp), CoreArithmeticExtendNs4.val_bot, Finset.sum_empty]
  | insert t G ht ih =>
    rw [Finset.sum_insert ht]
    refine le_trans (le_of_eq ?_) ((F.matrix_linear_le_lem_1762 _ _).trans (add_le_add le_rfl ih))
    congr 2
    ext k
    simp

def ComplexAnalyticNs64.IsPolynomialRingsLePred {e : ConvexMeasureNs2026.ConvexMeasureNs20 M} {α α' : M.F} {ϱ : ℕ} {Γ : Set ℝ} (C : ComplexAnalyticNs64 e α α' ϱ Γ I) (Γ₀ : Set ℝ) (δ : ℝ) :
    Set I := {k | ∃ t ∈ Γ₀, t - δ ≤ C.a k ∧ C.a k < t}
theorem val_iff_lem_112 (α α' : M.F) (ϱ : ℕ) {Γ₀ : Set ℝ} (h₀ : (Γ₀ ∩ Set.Icc (-ϱ : ℝ) (ϱ + 1)).Finite) {η : ℝ}
    (hη : 0 < η) : ∃ δ > 0, ∀ (e : ConvexMeasureNs2026.ConvexMeasureNs20 M) (Γ : Set ℝ) (I : Type) [Fintype I] (C : ComplexAnalyticNs64 e α α' ϱ Γ I),
      Γ₀ ⊆ Γ → val (C.E (C.IsPolynomialRingsLePred Γ₀ δ)) ≤ η := by
  obtain ⟨δ, hδ, prop_fld_1140, h⟩ := sum_exists_lem_52 (α.convex_measure_le_lem_8 ϱ) h₀.toFinset hη
  refine ⟨δ, hδ, fun e Γ I _ C hΓ => le_trans ?_ h⟩
  refine le_trans (ConvexMeasureNs2062.convex_measure_le_lem_2072 (ArtinGaloisNs1612.matrix_linear_le_lem_1746 ?_)) ((C.abs_sum_exists_lem_18 h₀.toFinset
    fun t => {k | t - δ ≤ C.a k} ∩ {k | t ≤ C.a k}ᶜ).trans (Finset.sum_le_sum fun t ht => ?_))
  · rintro k ⟨t, ht, h₁, h₂⟩
    have := C.core_arithmetic_mem_lem_340 k
    exact ⟨t, h₀.mem_toFinset.2 ⟨ht, by linarith [this.1], by linarith [this.2]⟩, h₁, h₂.not_ge⟩
  · rw [C.matrix_linear_eq_lem_4068 (A := {k | t - δ ≤ C.a k}) (B := {k | t ≤ C.a k}) fun k hk => (sub_le_self t hδ.le).trans hk,
      C.good t (hΓ (h₀.mem_toFinset.1 ht).1)]
    exact sub_le_sub_right (ConvexMeasureNs2062.convex_measure_le_lem_2072 (C.le _)) _

variable {p : ℕ} [Fact p.Prime] {α α' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs α α')
theorem core_arithmetic_le_lem_4584 (p : ℕ) [Fact p.Prime] (j : ℕ) : (0 : ℝ) < p ^ j := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j
theorem core_arithmetic_eq_lem_19804 (j : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (ϱ : ℕ) (u : ℤ) :
    (convexMeasureDef_230 p h j θ ϱ).z.step u = (α.convex_measure_le_lem_8 ϱ).step ((u - θ) / p ^ j) := by
  have hp := core_arithmetic_le_lem_4584 p j
  have hp' : (p : ℝ≥0) ^ j ≠ 0 := by exact_mod_cast hp.ne'
  rw [convex_measure_eq_lem_5248, convex_measure_eq_lem_3002, FilteredRingGrading.convex_measure_eq_lem_5548, FilteredRingGrading.convex_measure_le_lem_2954, FilteredRingGrading.convex_measure_le_lem_2954, FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_eq_lem_7182 hp']
  simp only [sub_zero, div_one, Int.ceil_intCast, one_mul, zero_add, NNReal.coe_natCast, NNReal.coe_pow,
    div_le_iff₀ hp]
  have key : ∀ v : ℤ, (u - θ ≤ v ↔ (u : ℝ) ≤ v) := fun v =>
    ⟨fun h => Int.cast_le.2 (Int.lt_add_one_iff.1 (by exact_mod_cast (by linarith [hθ.2] : (u : ℝ) < v + 1))),
      fun h => by linarith [hθ.1]⟩
  have e₁ := key (-(ϱ * p ^ j : ℕ))
  have e₂ := key (ϱ * p ^ j : ℕ)
  push_cast at e₁ e₂ ⊢
  simp only [neg_mul, e₁, e₂]

namespace ComplexAnalyticNs64
variable {e : ConvexMeasureNs2026.ConvexMeasureNs20 M} {ϱ : ℕ} {Γ : Set ℝ} (C : ComplexAnalyticNs64 e α α' ϱ Γ I)
theorem core_arithmetic_eq_lem_21464 (h₁ : FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' α) (h₂ : FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' α') (j : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hΓ : measurableDef_6 (p ^ j) θ ⊆ Γ) :
    C.CoreArithmeticNs42 (convexMeasureDef_230 p h j θ ϱ) fun k => ⌊p ^ j * C.a k + θ⌋ := by
  have hp := core_arithmetic_le_lem_4584 p j
  refine C.matrix_linear_prop_of_abs_lem_26 (fun u => ?_)
    (C.schemes_curves_eq_lem_248 _ (convex_measure_prop_lem_816 h j θ ϱ e.matrix_linear_eq_lem_3368 h₁ h₂).2 (convex_measure_eq_lem_5530 h j θ ϱ).2)
  rw [core_arithmetic_eq_lem_19804 h j hθ, ← C.good _ (hΓ ⟨u, by field_simp; ring⟩)]
  simp only [Int.le_floor, div_le_iff₀' hp, sub_le_iff_le_add]
theorem abs_le_lem_984 {S : M.Sub Unit} (hS : FilteredRingGrading.ConvexMeasureShiftNs2 e.z e.z' S) : C.ArtinGaloisNs1492 C.m S := fun n =>
  matrix_linear_iff_lem_682.1 (matrix_linear_iff_lem_248.2 (C.polynomial_rings_prop_lem_2038 n S hS))
theorem core_arithmetic_eq_lem_18836 {c : ConvexMeasureNs2026.ConvexMeasureNs20 M} {cs : ℤ → ConvexMeasureNs2026.ConvexMeasureNs20 M} (hc : ConvexMeasureNs876 e c cs) {f : ℤ → I → ℤ}
    (hf : ∀ k, C.CoreArithmeticNs42 (cs (C.m k)) (f (C.m k))) : C.CoreArithmeticNs42 c fun k => f (C.m k) k := fun a =>
  ⟨C.abs_mem_lem_410 (C.abs_le_lem_984 (hc.polynomial_rings_prop_lem_2038.1 a)) (A := fun m => {k | a ≤ f m k}) fun k => by
      rw [C.matrix_linear_eq_lem_12658, (hc.eq _ a).1, (hf k a).1],
    C.abs_mem_lem_410 (C.abs_le_lem_984 (hc.polynomial_rings_prop_lem_2038.2 a)) (A := fun m => {k | a ≤ -f m k}) fun k => by
      rw [C.matrix_linear_eq_lem_12658, (hc.eq _ a).2, (hf k a).2]⟩
end ComplexAnalyticNs64

def IsCombinatoricsGraphIffPred (r : ℕ) (θ b : ℝ) : ℤ := min ⌊r * Int.fract b + θ⌋ (r - 1)
theorem core_arithmetic_le_lem_2948 (r : ℕ) (θ b : ℝ) : ⌊r * b + θ⌋ = r * ⌊b⌋ + ⌊r * Int.fract b + θ⌋ := by
  rw [← Int.floor_intCast_add]
  congr 1
  push_cast
  rw [← add_assoc, ← mul_add, Int.floor_add_fract]
theorem core_arithmetic_le_lem_6590 {r : ℕ} (hr : 0 < r) {θ : ℝ} (hθ : 0 ≤ θ) (b : ℝ) : 0 ≤ IsCombinatoricsGraphIffPred r θ b ∧ IsCombinatoricsGraphIffPred r θ b < r :=
  ⟨le_min (Int.floor_nonneg.2 (add_nonneg (mul_nonneg r.cast_nonneg (Int.fract_nonneg b)) hθ)) (by omega),
    (min_le_right _ _).trans_lt (by omega)⟩
theorem core_arithmetic_lt_lem_534 {r : ℕ} {θ b : ℝ} (h : r * Int.fract b + θ < r) : ⌊r * b + θ⌋ = r * ⌊b⌋ + IsCombinatoricsGraphIffPred r θ b := by
  have : ⌊r * Int.fract b + θ⌋ < r := Int.floor_lt.2 (by exact_mod_cast h)
  rw [core_arithmetic_le_lem_2948, IsCombinatoricsGraphIffPred, min_eq_left (by omega)]
theorem core_arithmetic_exists_lem_280 {r : ℕ} (hr : 0 < r) (b : ℝ) : ⌊r * b + 0⌋ = r * ⌊b⌋ + IsCombinatoricsGraphIffPred r 0 b :=
  core_arithmetic_lt_lem_534 (by rw [add_zero]; exact mul_lt_of_lt_one_right (Nat.cast_pos.2 hr) (Int.fract_lt_one b))
theorem core_arithmetic_eq_lem_11942 {r : ℕ} (hr : 0 < r) {θ b b' : ℝ} (h : IsCombinatoricsGraphIffPred r θ b < IsCombinatoricsGraphIffPred r θ b') :
    ∃ s, Int.fract b < s ∧ s ≤ Int.fract b' ∧ ∃ v : ℤ, r * s + θ = v := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h₁ : ⌊r * Int.fract b + θ⌋ < IsCombinatoricsGraphIffPred r θ b' := by unfold IsCombinatoricsGraphIffPred at h ⊢; omega
  have h₂ : IsCombinatoricsGraphIffPred r θ b' ≤ ⌊r * Int.fract b' + θ⌋ := min_le_left _ _
  refine ⟨(IsCombinatoricsGraphIffPred r θ b' - θ) / r, ?_, ?_, IsCombinatoricsGraphIffPred r θ b', by field_simp; ring⟩
  · rw [lt_div_iff₀' hr']; linarith [Int.floor_lt.1 h₁]
  · rw [div_le_iff₀' hr']; linarith [Int.le_floor.1 h₂]
theorem core_arithmetic_le_lem_1196 {r : ℕ} (hr : 0 < r) {θ b b' : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (h : IsCombinatoricsGraphIffPred r θ b' ≤ IsCombinatoricsGraphIffPred r θ b) : Int.fract b' - 2 / r ≤ Int.fract b := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h₁ := Int.le_floor.1 (h.trans (min_le_left _ _))
  have h₂ : r * Int.fract b' - 1 ≤ IsCombinatoricsGraphIffPred r θ b' := by
    rw [IsCombinatoricsGraphIffPred, Int.cast_min]
    refine le_min (by linarith [Int.lt_floor_add_one (r * Int.fract b' + θ), hθ.1]) ?_
    push_cast
    nlinarith [Int.fract_lt_one b']
  rw [sub_le_iff_le_add, ← mul_le_mul_iff_right₀ hr', mul_add, mul_div_cancel₀ _ hr'.ne']
  linarith [hθ.2]

namespace ComplexAnalyticNs64
variable {e : ConvexMeasureNs2026.ConvexMeasureNs20 M} {ϱ : ℕ} {Γ Γ₀ : Set ℝ} (C : ComplexAnalyticNs64 e α α' ϱ Γ I) {N : ℝ} {δ : ℝ}
theorem core_arithmetic_mem_lem_160 (hN : 1 ≤ N) (hδ : 0 ≤ δ) {k : I} {s : ℝ} (h₁ : Int.fract (N * C.a k) < s)
    (h₂ : s - δ ≤ Int.fract (N * C.a k)) (h₃ : (⌊N * C.a k⌋ + s) / N ∈ Γ₀) : k ∈ C.IsPolynomialRingsLePred Γ₀ δ := by
  have hN' : 0 < N := by linarith
  have := Int.floor_add_fract (N * C.a k)
  refine ⟨_, h₃, ?_, ?_⟩
  · rw [sub_le_iff_le_add, div_le_iff₀' hN']; nlinarith
  · rw [lt_div_iff₀' hN']; linarith
theorem core_arithmetic_le_lem_6348 (hN : 1 ≤ N) {r r' : ℕ} (hr : 0 < r) (hr' : 0 < r') {θ θ' : ℤ → ℝ}
    (h_step_hyp_27092 : ∀ m, θ' m ∈ Set.Ico (0 : ℝ) 1) (hΓ : ∀ k, measurableDef_6 (N * r) (θ (C.m k)) ⊆ Γ₀) (hδ : 2 / (r' : ℝ) ≤ δ) :
    ∀ k ∉ C.IsPolynomialRingsLePred Γ₀ δ, ∀ l, C.m l = C.m k →
      IsCombinatoricsGraphIffPred r' (θ' (C.m l)) (N * C.a l) ≤ IsCombinatoricsGraphIffPred r' (θ' (C.m k)) (N * C.a k) →
      IsCombinatoricsGraphIffPred r (θ (C.m l)) (N * C.a l) ≤ IsCombinatoricsGraphIffPred r (θ (C.m k)) (N * C.a k) := by
  intro k hk l e h
  rw [e] at h ⊢
  refine not_lt.1 fun lt => hk ?_
  obtain ⟨s, h₁, h₂, v, core_arithmetic_eq_lem_15176⟩ := core_arithmetic_eq_lem_11942 hr lt
  refine C.core_arithmetic_mem_lem_160 hN (le_trans (by positivity) hδ) h₁ (by linarith [core_arithmetic_le_lem_1196 hr' (h_step_hyp_27092 _) h])
    (hΓ k ⟨r * ⌊N * C.a k⌋ + v, ?_⟩)
  have : N ≠ 0 := by positivity
  push_cast
  rw [← core_arithmetic_eq_lem_15176]; field_simp; ring
theorem core_arithmetic_eq_lem_10302 (hN : 1 ≤ N) {r : ℕ} (hr : 0 < r) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hΓ : measurableDef_6 N 0 ⊆ Γ₀)
    (hδ : 2 / (r : ℝ) ≤ δ) {k : I} (hk : k ∉ C.IsPolynomialRingsLePred Γ₀ δ) :
    ⌊r * (N * C.a k) + θ⌋ = r * ⌊N * C.a k⌋ + IsCombinatoricsGraphIffPred r θ (N * C.a k) := by
  refine core_arithmetic_lt_lem_534 (not_le.1 fun h => hk ?_)
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  refine C.core_arithmetic_mem_lem_160 hN (le_trans (by positivity) hδ) (Int.fract_lt_one _) ?_ (hΓ ⟨⌊N * C.a k⌋ + 1, ?_⟩)
  · rw [div_le_iff₀ hr'] at hδ
    nlinarith [hθ.2]
  · have : N ≠ 0 := by positivity
    push_cast; field_simp; ring
theorem abs_le_lem_1666 (f : ℕ) (k : I) : |⌊(p : ℝ) ^ f * C.a k⌋| ≤ (ϱ * p ^ f : ℕ) := by
  have hp := core_arithmetic_le_lem_4584 p f
  refine abs_le.2 ⟨Int.le_floor.2 ?_, Int.cast_le (R := ℝ).1 ((Int.floor_le _).trans ?_)⟩ <;> push_cast <;>
    nlinarith [(C.core_arithmetic_mem_lem_340 k).1, (C.core_arithmetic_mem_lem_340 k).2]
theorem core_arithmetic_eq_lem_12640 (h₁ : FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' α) (h₂ : FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' α') (f i : ℕ)
    (hΓ : measurableDef_6 (p ^ (f + i)) 0 ⊆ Γ) : C.CoreArithmeticNs42 (convexMeasureDef_230 p h (f + i) 0 ϱ) fun k =>
      (p ^ i : ℕ) * ⌊(p : ℝ) ^ f * C.a k⌋ + IsCombinatoricsGraphIffPred (p ^ i) 0 (p ^ f * C.a k) := by
  convert C.core_arithmetic_eq_lem_21464 h h₁ h₂ (f + i) ⟨le_rfl, one_pos⟩ hΓ using 2 with k
  rw [← core_arithmetic_exists_lem_280 (pow_pos (Fact.out : p.Prime).pos i)]
  congr 1
  push_cast; ring
end ComplexAnalyticNs64
theorem core_arithmetic_exists_of_prime_lem_14 (p : ℕ) [Fact p.Prime] {δ : ℝ} (hδ : 0 < δ) : ∃ i₀, ∀ i ≥ i₀, 2 / ((p ^ i : ℕ) : ℝ) ≤ δ := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have := ((tendsto_pow_atTop_atTop_of_one_lt hp).const_div_atTop 2).eventually_le_const hδ
  simpa using this
theorem core_arithmetic_subset_lem_48 (p f i : ℕ) : measurableDef_6 (p ^ f) 0 ⊆ measurableDef_6 (p ^ (f + i)) 0 := by
  rintro t ⟨v, core_arithmetic_eq_lem_15176⟩
  refine ⟨p ^ i * v, ?_⟩
  push_cast
  rw [← core_arithmetic_eq_lem_15176]; ring
end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs154
