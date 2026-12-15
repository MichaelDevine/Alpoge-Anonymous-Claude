import Proofs.CoreArithmetic.OrderCoreArithmeticEq

noncomputable section

open Set Real

namespace Arithmetic2.MilnorWood.Order

private lemma convex_measure_eq_lem_228 {e : ℕ} (he : 0 < e) {r : ℝ} (hr : 0 < r) (α : ℝ) :
    circleMap 0 (r ^ (e : ℝ)⁻¹) α ^ e = circleMap 0 r (e * α) := by
  rw [circleMap_zero_pow, Real.rpow_inv_natCast_pow hr.le he.ne']

private lemma convex_measure_eq_lem_1362 (b : Option ℂ) {e : ℕ} (he : 0 < e) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    convexMeasureDef_864 b e (circleMap 0 (r ^ (e : ℝ)⁻¹) θ) = convexMeasureDef_32 b r (e * θ) := by
  have hc := convex_measure_eq_lem_228 he hr θ
  cases b with
  | none => simp only [convexMeasureDef_864, convexMeasureDef_32, Option.elim, hc]
  | some c =>
    simp only [convexMeasureDef_864, convexMeasureDef_32, Option.elim]
    rw [hc]
    simp [circleMap]

private lemma convex_measure_eq_lem_726 (e : ℕ) (ρ θ : ℝ) (j : ℕ) :
    circleMap 0 ρ ((θ + 2 * π * j) / e) = circleMap 0 ρ (θ / e) * Complex.exp (2 * π * Complex.I / e) ^ j := by
  simp only [circleMap_zero]
  rw [← Complex.exp_nat_mul, mul_assoc (ρ : ℂ), ← Complex.exp_add]
  congr 2
  push_cast
  ring

private lemma convex_measure_exists_lem_270 {e : ℕ} (he : 0 < e) {r : ℝ} (hr : 0 < r) (θ : ℝ) {t : ℂ}
    (ht : t ^ e = circleMap 0 r θ) : ∃ j < e, t = circleMap 0 (r ^ (e : ℝ)⁻¹) ((θ + 2 * π * j) / e) := by
  have hρ : r ^ (e : ℝ)⁻¹ ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have hw : circleMap 0 (r ^ (e : ℝ)⁻¹) (θ / e) ≠ 0 := circleMap_ne_center hρ
  have hwe : circleMap 0 (r ^ (e : ℝ)⁻¹) (θ / e) ^ e = circleMap 0 r θ := by
    rw [convex_measure_eq_lem_228 he hr, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr he.ne')]
  have h1 : (t / circleMap 0 (r ^ (e : ℝ)⁻¹) (θ / e)) ^ e = 1 := by
    rw [div_pow, ht, hwe, div_self (circleMap_ne_center hr.ne')]
  have : NeZero e := ⟨he.ne'⟩
  obtain ⟨j, hj, hζ⟩ := (Complex.isPrimitiveRoot_exp e he.ne').eq_pow_of_pow_eq_one h1
  exact ⟨j, hj, by rw [convex_measure_eq_lem_726, hζ, mul_div_cancel₀ _ hw]⟩

private lemma convex_measure_eq_lem_5540 {X : Type} [TopologicalSpace X] {C : MatrixLinearNs626 X 1} {k : ℕ} {β : Fin k → Option ℂ}
    {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r₀ r : ℝ} {b : Option ℂ} (hE : C.IsConvexMeasurePropPred2 β e σ r₀) (hr : 0 < r)
    (hr₀ : r < r₀) (hb : ∀ c, b = some c → c ∈ InjMvpolyPolyStruct C) (θ : ℝ) (i : Fin k) (t : ℂ)
    (ht : t ∈ IsNormAbsNeZeroPred2 (e i) r₀) (h : convexMeasureDef_864 (β i) (e i) t = convexMeasureDef_32 b r θ) :
    β i = b ∧ t ^ e i = circleMap 0 r θ := by
  obtain ⟨h_lt_hyp_2164, hroots, h_mem_hyp_1056, -⟩ := hE
  obtain ⟨matrix_linear_exists_lem_1318, matrix_linear_mem_lem_1702⟩ := ht
  have hte : ‖t ^ e i‖ < r₀ := by rwa [norm_pow]
  have h_norm_lt_hyp_94 : 0 < ‖t ^ e i‖ := norm_pos_iff.mpr (pow_ne_zero _ matrix_linear_exists_lem_1318)
  have hinv : r₀⁻¹ < ‖(t ^ e i)⁻¹‖ := by
    rw [norm_inv]; exact inv_strictAnti₀ h_norm_lt_hyp_94 hte
  have hnc : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr]
  rcases h_step_hyp_13420 : β i with _ | c' <;> rcases b with _ | c <;>
    simp only [convexMeasureDef_864, convexMeasureDef_32, h_step_hyp_13420, Option.elim] at h ⊢
  · exact ⟨trivial, inv_injective h⟩
  · exfalso
    have hc := (hroots c (hb c rfl)).1
    have abs_eq_lem_1044 : circleMap c r θ = c + circleMap 0 r θ := by rw [← circleMap_sub_center c r θ]; ring
    have : ‖circleMap c r θ‖ ≤ ‖c‖ + r := by
      rw [abs_eq_lem_1044]; exact (norm_add_le _ _).trans_eq (by rw [hnc])
    rw [← h] at this
    linarith
  · exfalso
    have hc := (hroots c' ((h_mem_hyp_1056 i).2.1 c' h_step_hyp_13420)).1
    have h2 : ‖(circleMap 0 r θ)⁻¹‖ = r⁻¹ := by rw [norm_inv, hnc]
    have h3 : ‖c' + t ^ e i‖ ≤ ‖c'‖ + ‖t ^ e i‖ := norm_add_le _ _
    rw [h, h2] at h3
    have : r₀⁻¹ < r⁻¹ := inv_strictAnti₀ hr hr₀
    linarith
  · have h_eq_hyp_2498 := (h_mem_hyp_1056 i).2.1 c' h_step_hyp_13420
    by_cases hcc : c' = c
    · subst hcc
      refine ⟨rfl, ?_⟩
      rw [← circleMap_sub_center c' r θ, ← h]
      ring
    · exfalso
      have h2 := (hroots c (hb c rfl)).2 c' h_eq_hyp_2498 hcc
      have h3 : c' - c = circleMap 0 r θ - t ^ e i := by
        rw [← circleMap_sub_center c r θ, ← h]; ring
      have h4 : ‖circleMap 0 r θ - t ^ e i‖ ≤ r + ‖t ^ e i‖ := (norm_sub_le _ _).trans_eq (by rw [hnc])
      rw [← h3] at h4
      linarith

private lemma sum_mem_lem_1832 {X : Type} [TopologicalSpace X] {C : MatrixLinearNs626 X 1} {k : ℕ} {β : Fin k → Option ℂ}
    {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r₀ r : ℝ} {b : Option ℂ} (hE : C.IsConvexMeasurePropPred2 β e σ r₀) (hr : 0 < r)
    (hr₀ : r < r₀) (hb : ∀ c, b = some c → c ∈ InjMvpolyPolyStruct C) (θ : ℝ) (f : X → ℝ) :
    ∑ᶠ x ∈ C.abs_le_lem_6 (IsConvexMeasureExistsPred2 (convexMeasureDef_32 b r θ)), f x = ∑ i with β i = b, ∑ j ∈ Finset.range (e i),
      f (σ i (circleMap 0 (r ^ (e i : ℝ)⁻¹) ((θ + 2 * π * j) / e i))) := by
  have h_exp_le_hyp_114 := hE
  obtain ⟨h_lt_hyp_2164, hroots, h_mem_hyp_1056, huniq⟩ := h_exp_le_hyp_114
  set S : Finset (Σ _ : Fin k, ℕ) :=
    (Finset.univ.filter fun i => β i = b).sigma fun i => Finset.range (e i) with hS
  set s : Fin k → ℕ → ℂ := fun i j => circleMap 0 (r ^ (e i : ℝ)⁻¹) ((θ + 2 * π * j) / e i) with hs
  set G : (Σ _ : Fin k, ℕ) → X := fun z => σ z.1 (s z.1 z.2) with h_step_hyp_17858
  have hnc : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr]
  have h_step_hyp_7810 : ∀ i j, s i j ^ e i = circleMap 0 r θ := by
    intro i j
    have he : (e i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (h_mem_hyp_1056 i).1.ne'
    simp only [hs]
    rw [convex_measure_eq_lem_228 (h_mem_hyp_1056 i).1 hr, mul_div_cancel₀ _ he, mul_comm (2 * π), ← add_comm,
      ← add_comm θ, (periodic_circleMap 0 r).nat_mul j θ]
  have h_mem_hyp_2246 : ∀ i j, s i j ∈ IsNormAbsNeZeroPred2 (e i) r₀ := by
    intro i j
    refine ⟨fun h0 => circleMap_ne_center (c := 0) (θ := θ) hr.ne' ?_, ?_⟩
    · rw [← h_step_hyp_7810 i j, h0, zero_pow (h_mem_hyp_1056 i).1.ne']
    · rw [← norm_pow, h_step_hyp_7810, hnc]; exact hr₀
  have IsTensorLiouvillePropPred10 : ∀ i, β i = b → ∀ t : ℂ, t ^ e i = circleMap 0 r θ → convexMeasureDef_864 (β i) (e i) t = convexMeasureDef_32 b r θ := by
    intro i hi t ht
    rw [hi]
    rcases b with _ | c
    · simp [convexMeasureDef_864, convexMeasureDef_32, ht]
    · simp only [convexMeasureDef_864, convexMeasureDef_32, Option.elim, ht]
      rw [← circleMap_sub_center c r θ]; ring
  have h_step_hyp_47996 : r₀⁻¹ < ‖convexMeasureDef_32 b r θ‖ ∨ ∃ c, MvPolynomial.eval (fun _ => c) C.Δ = 0 ∧ ‖convexMeasureDef_32 b r θ - c‖ < r₀ := by
    rcases b with _ | c
    · left
      simp only [convexMeasureDef_32, Option.elim, norm_inv, hnc]
      exact inv_strictAnti₀ hr hr₀
    · right
      refine ⟨c, hb c rfl, ?_⟩
      simp only [convexMeasureDef_32, Option.elim, circleMap_sub_center, hnc]
      exact hr₀
  have h_mem_hyp_3954 : ∀ z, z ∈ S ↔ β z.1 = b ∧ z.2 < e z.1 := by
    intro z; simp [hS]
  have hG : ∀ z ∈ S, G z ∈ C.Ω ∧ C.p (G z) 0 = convexMeasureDef_32 b r θ := by
    intro z hz
    obtain ⟨hzb, -⟩ := (h_mem_hyp_3954 z).1 hz
    obtain ⟨h1, h2⟩ := (h_mem_hyp_1056 z.1).2.2.2 _ (h_mem_hyp_2246 z.1 z.2)
    exact ⟨h1, h2.trans (IsTensorLiouvillePropPred10 z.1 hzb _ (h_step_hyp_7810 _ _))⟩
  have hζ : ∀ i j, s i j = circleMap 0 (r ^ (e i : ℝ)⁻¹) (θ / e i) * Complex.exp (2 * π * Complex.I / e i) ^ j :=
    fun i j => convex_measure_eq_lem_726 _ _ _ _
  have hinj : Set.InjOn G S := by
    rintro ⟨i, j⟩ hz ⟨i', j'⟩ hz' h_step_hyp_40434
    have hx := hG _ hz
    have hn : r₀⁻¹ < ‖C.p (G ⟨i, j⟩) 0‖ ∨
        ∃ c, MvPolynomial.eval (fun _ => c) C.Δ = 0 ∧ ‖C.p (G ⟨i, j⟩) 0 - c‖ < r₀ := by
      rw [hx.2]; exact h_step_hyp_47996
    have h_mem_hyp_3092 := (huniq _ hx.1 hn).unique (y₁ := (i, s i j)) (y₂ := (i', s i' j'))
      ⟨h_mem_hyp_2246 i j, rfl⟩ ⟨h_mem_hyp_2246 i' j', h_step_hyp_40434.symm⟩
    simp only [Prod.mk.injEq] at h_mem_hyp_3092
    obtain ⟨rfl, hss⟩ := h_mem_hyp_3092
    have h_step_hyp_38906 : j = j' := by
      have hρ : r ^ (e i : ℝ)⁻¹ ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
      rw [hζ, hζ] at hss
      exact (Complex.isPrimitiveRoot_exp (e i) (h_mem_hyp_1056 i).1.ne').pow_inj ((h_mem_hyp_3954 _).1 hz).2 ((h_mem_hyp_3954 _).1 hz').2
        (mul_left_cancel₀ (circleMap_ne_center hρ) hss)
    rw [h_step_hyp_38906]
  have h_step_hyp_26934 : C.abs_le_lem_6 (IsConvexMeasureExistsPred2 (convexMeasureDef_32 b r θ)) = G '' S := by
    ext x
    constructor
    · rintro ⟨h_mem_hyp_2324, hxp⟩
      have hx0 : C.p x 0 = convexMeasureDef_32 b r θ := congrFun hxp 0
      obtain ⟨⟨i, t⟩, ⟨htd, hσ⟩, -⟩ := huniq x h_mem_hyp_2324 (by rw [hx0]; exact h_step_hyp_47996)
      have hep : convexMeasureDef_864 (β i) (e i) t = convexMeasureDef_32 b r θ := by
        rw [← hx0, ← hσ]; exact ((h_mem_hyp_1056 i).2.2.2 t htd).2.symm
      obtain ⟨hβ, hte⟩ := convex_measure_eq_lem_5540 hE hr hr₀ hb θ i t htd hep
      obtain ⟨j, hj, rfl⟩ := convex_measure_exists_lem_270 (h_mem_hyp_1056 i).1 hr θ hte
      exact ⟨⟨i, j⟩, (h_mem_hyp_3954 _).2 ⟨hβ, hj⟩, hσ⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(hG z hz).1, ?_⟩
      show C.p (G z) = IsConvexMeasureExistsPred2 (convexMeasureDef_32 b r θ)
      funext y
      rw [Subsingleton.elim y 0]
      exact (hG z hz).2
  rw [h_step_hyp_26934, finsum_mem_image hinj, finsum_mem_coe_finset, Finset.sum_sigma]

private lemma sum_integral_mem_of_cont_lem {e : ℕ} (he : 0 < e) (F : ℝ → ℂ → ℝ) (D : ℝ → ℂ)
    (hF : Continuous (Function.uncurry F)) (hhom : ∀ θ v (l : ℝ), 0 ≤ l → F θ (l • v) = l * F θ v)
    (hD : Continuous D) (hper : Function.Periodic D (2 * π)) :
    ∫ θ in (0 : ℝ)..2 * π, F θ ((e : ℝ) • D (e * θ)) =
      ∑ j ∈ Finset.range e, ∫ θ in (0 : ℝ)..2 * π, F ((θ + 2 * π * j) / e) (D θ) := by
  have matrix_linear_eq_zero_lem_1192 : (e : ℝ) ≠ 0 := by positivity
  set G : ℝ → ℝ := fun φ => F (φ / e) (D φ) with hG
  have h_cont_hyp_150 : Continuous G := hF.comp ((continuous_id.div_const _).prodMk hD)
  have h1 : ∀ θ, F θ ((e : ℝ) • D (e * θ)) = e * G (e * θ) := by
    intro θ
    rw [hhom _ _ _ (Nat.cast_nonneg e), hG]
    simp only
    congr 2
    field_simp
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left (fun φ => G φ) matrix_linear_eq_zero_lem_1192,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ matrix_linear_eq_zero_lem_1192, one_mul, mul_zero]
  have h2 := intervalIntegral.sum_integral_adjacent_intervals (f := G) (μ := MeasureTheory.volume)
    (a := fun j : ℕ => 2 * π * j) (n := e) (fun j _ => h_cont_hyp_150.intervalIntegrable _ _)
  simp only [Nat.cast_zero, mul_zero] at h2
  rw [show (e : ℝ) * (2 * π) = 2 * π * e by ring, ← h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h3 : ∀ θ, F ((θ + 2 * π * j) / e) (D θ) = G (θ + 2 * π * j) := by
    intro θ
    rw [hG]
    simp only
    rw [show θ + 2 * π * j = θ + j * (2 * π) by ring, (hper.nat_mul j) θ]
  simp_rw [h3]
  rw [intervalIntegral.integral_comp_add_right G (2 * π * j)]
  congr 1 <;> push_cast <;> ring

private lemma cont_deriv_prop_lem_4 (b : Option ℂ) {r : ℝ} (hr : 0 < r) :
    Continuous (deriv (convexMeasureDef_32 b r)) ∧ Function.Periodic (deriv (convexMeasureDef_32 b r)) (2 * π) := by
  have hsmooth : ContDiff ℝ 1 (convexMeasureDef_32 b r) := by
    cases b with
    | none =>
      exact (contDiff_circleMap 0 r).inv fun θ => by simp [circleMap, hr.ne', Complex.exp_ne_zero]
    | some c => exact contDiff_circleMap c r
  have hper : Function.Periodic (convexMeasureDef_32 b r) (2 * π) := by
    intro θ
    cases b <;> simp [convexMeasureDef_32, periodic_circleMap _ r θ]
  refine ⟨hsmooth.continuous_deriv le_rfl, fun θ => ?_⟩
  rw [← deriv_comp_add_const]
  exact congrArg (deriv · θ) (funext hper)

theorem convex_measure_eq_lem_874 : ContSumIntegralStruct := by
  intro X _ C k β e σ r₀ r Φ b hE hr hr₀ hb hΦ hhom
  obtain ⟨h_step_hyp_3686, h_step_hyp_15138⟩ := cont_deriv_prop_lem_4 b hr
  have IsTensorLiouvillePropPred10 : ∀ i, Continuous (Function.uncurry fun θ v => Φ (σ i (circleMap 0 (r ^ (e i : ℝ)⁻¹) θ)) v) := by
    intro i
    obtain ⟨coreArithmeticDef_1336, -, h_cont_hyp_160, hσ⟩ := hE.2.2.1 i
    have hmem : ∀ θ, circleMap 0 (r ^ (e i : ℝ)⁻¹) θ ∈ IsNormAbsNeZeroPred2 (e i) r₀ := by
      intro θ
      have hρ : 0 < r ^ (e i : ℝ)⁻¹ := Real.rpow_pos_of_pos hr _
      refine ⟨?_, ?_⟩
      · simp [circleMap, hρ.ne', Complex.exp_ne_zero]
      · rw [norm_circleMap_zero, abs_of_pos hρ, Real.rpow_inv_natCast_pow hr.le coreArithmeticDef_1336.ne']
        exact hr₀
    have hcont : Continuous fun z : ℝ × ℂ => (σ i (circleMap 0 (r ^ (e i : ℝ)⁻¹) z.1), z.2) :=
      ((h_cont_hyp_160.comp_continuous (continuous_circleMap _ _) hmem).comp continuous_fst).prodMk continuous_snd
    exact hΦ.comp_continuous hcont fun z => ⟨(hσ _ (hmem z.1)).1, mem_univ _⟩
  have h_abs_hyp_36 : ∀ i (j : ℕ), Continuous fun θ =>
      Φ (σ i (circleMap 0 (r ^ (e i : ℝ)⁻¹) ((θ + 2 * π * j) / e i))) (deriv (convexMeasureDef_32 b r) θ) := fun i j =>
    (IsTensorLiouvillePropPred10 i).comp (((continuous_id.add continuous_const).div_const _).prodMk h_step_hyp_3686)
  unfold core_arithmetic_prop_lem_648
  simp only [sum_mem_lem_1832 hE hr hr₀ hb]
  rw [intervalIntegral.integral_finsetSum fun i _ =>
    (continuous_finsetSum _ fun j _ => h_abs_hyp_36 i j).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  have coreArithmeticDef_1336 := (hE.2.2.1 i).1
  rw [intervalIntegral.integral_finsetSum fun j _ => (h_abs_hyp_36 i j).intervalIntegrable _ _]
  have h_eq_hyp_9734 : (fun θ => convexMeasureDef_864 b (e i) (circleMap 0 (r ^ (e i : ℝ)⁻¹) θ)) = fun θ => convexMeasureDef_32 b r (e i * θ) :=
    funext (convex_measure_eq_lem_1362 b coreArithmeticDef_1336 hr)
  simp only [h_eq_hyp_9734, deriv_comp_mul_left]
  rw [sum_integral_mem_of_cont_lem coreArithmeticDef_1336 (fun θ v => Φ (σ i (circleMap 0 (r ^ (e i : ℝ)⁻¹) θ)) v) _ (IsTensorLiouvillePropPred10 i)
    (fun θ v l hl => hhom _ v l hl) h_step_hyp_3686 h_step_hyp_15138]

end Arithmetic2.MilnorWood.Order
