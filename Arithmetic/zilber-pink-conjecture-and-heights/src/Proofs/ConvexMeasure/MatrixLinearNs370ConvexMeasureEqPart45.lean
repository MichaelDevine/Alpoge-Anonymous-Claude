module
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1026Part2
import Proofs.ConvexMeasure.MatrixLinearNs370ApproxPart2
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

theorem convex_measure_eq_lem_888 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {n n' x : X}
    (h : n ⊞₂ n' = 0) (hx : ConvexMeasureNs1122 n n' x) (a b : ℝ≥0) : norm_integral_eq_of_measurable_lem (x ⊞₂ a • n ⊞₂ b • n') ^ 2 =
      norm_integral_eq_of_measurable_lem x ^ 2 + 2 * (a - b) * tensorLiouvilleDef_126 x n + (a - b) ^ 2 * norm_integral_eq_of_measurable_lem n ^ 2 := by
  obtain ⟨h1, h2, -⟩ := convex_measure_eq_lem_916 h
  have hn' : ConvexMeasureNs1122 n n' n' := (convex_measure_eq_lem_1828 (by rw [convex_measure_eq_lem_5090]; exact h)).symm
  have e := ConvexMeasureNs1122.convex_measure_le_lem_3684 (convex_measure_eq_zero_lem_706 h a) (hx.abs_eq_lem_10 a) (hn'.abs_eq_lem_10 a)
  have hxn : tensorLiouvilleDef_126 x n' = -tensorLiouvilleDef_126 x n := by unfold ConvexMeasureNs1122 at hx; linarith
  rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_500 n' n, h2, convex_measure_eq_lem_500 n' x, hxn] at e
  rw [convex_measure_le_lem_3988, convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, convex_measure_eq_lem_500 _ n', e, h1]
  ring

variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
variable {N : Finset (OnePoint K)} {z y : OnePoint K → CoreArithmeticNs2402 M} {n n' : CoreArithmeticNs2402 M}

omit [Infinite K] in
theorem convex_measure_iff_lem_44 (h : FilteredRingGrading.ConvexMeasureShiftNs n n') {x : CoreArithmeticNs2402 M} : FilteredRingGrading.WittSubspacePointsNs4 n n' x ↔ ConvexMeasureNs1122 n n' x :=
  h.convex_measure_iff_lem_44
omit [Infinite K] in
theorem abs_eq_lem_516 (h : FilteredRingGrading.ConvexMeasureShiftNs n n') : FilteredRingGrading.ConvexMeasureShiftNs n' n := h.symm

theorem sum_mem_lem_1262 (h : FilteredRingGrading.ConvexMeasureShiftNs n n') (hk : ∀ v ∈ N, FilteredRingGrading.WittSubspacePointsNs4 n n' (z v)) (s) :
    tensorLiouvilleDef_126 (convexMeasureDef_844 p N z s) n = ∑ v ∈ N, tensorLiouvilleDef_126 (z v) n := by
  have hp := h.convex_measure_iff_lem_44.1 (convex_measure_prop_lem_498 p N z s h hk)
  have h3 : ∑ v ∈ N, tensorLiouvilleDef_126 (z v) n + ∑ v ∈ N, tensorLiouvilleDef_126 (z v) n' = 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun v core_arithmetic_eq_lem_15176 => h.convex_measure_iff_lem_44.1 (hk v core_arithmetic_eq_lem_15176)
  unfold ConvexMeasureNs1122 at hp; linarith [sum_le_lem_424 p N z s n, sum_le_lem_424 p N z s n']

theorem sum_mem_lem_1980 (h : FilteredRingGrading.ConvexMeasureShiftNs n n') (hk : ∀ v ∈ N, FilteredRingGrading.WittSubspacePointsNs4 n n' (z v))
    (a b : OnePoint K → ℝ≥0) (s) :
    norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N (fun v => z v ⊞₂ a v • n ⊞₂ b v • n') s) ^ 2 = norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N z s) ^ 2 +
      2 * ((∑ v ∈ N, a v : ℝ≥0) - (∑ v ∈ N, b v : ℝ≥0)) * ∑ v ∈ N, tensorLiouvilleDef_126 (z v) n +
      ((∑ v ∈ N, a v : ℝ≥0) - (∑ v ∈ N, b v : ℝ≥0)) ^ 2 * norm_integral_eq_of_measurable_lem n ^ 2 := by
  have hk' : ∀ v ∈ N, FilteredRingGrading.WittSubspacePointsNs4 n' n (z v ⊞₂ a v • n) := fun v core_arithmetic_eq_lem_15176 =>
    (h.convex_measure_eq_lem_6714 (hk v core_arithmetic_eq_lem_15176) (h.convex_measure_eq_lem_3316 h.convex_measure_eq_lem_3640 (a v))).symm
  rw [sum_mem_lem_820 p N _ s h.symm hk' b, sum_mem_lem_820 p N z s h hk a,
    convex_measure_eq_lem_888 h (h.convex_measure_iff_lem_44.1 (convex_measure_prop_lem_498 p N z s h hk)), sum_mem_lem_1262 h hk]

section h_step_hyp_34122
open Classical
variable {a : OnePoint K}
omit [Field K] [Infinite K] in
private theorem card_sum_mem_lem_48 (ha : a ∈ N) : ∑ v ∈ N, (if v = a then 1 else 0 : ℝ≥0) = 1 := by simp [ha]
omit [Field K] [Infinite K] in
private theorem polynomial_rings_prop_of_sum_lem_40 (ha : a ∈ N) (c : ℝ≥0) :
    ((∑ v ∈ N, (if v = a then 0 else c) : ℝ≥0) : ℝ) = (N.card - 1) * c := by
  rw [← Finset.add_sum_erase N _ ha, Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 =>
    show (if v = a then 0 else c) = c by simp [Finset.ne_of_mem_erase core_arithmetic_eq_lem_15176]]
  simp [Finset.card_erase_of_mem ha, NNReal.coe_sub (Nat.one_le_cast.2 (Finset.card_pos.2 ⟨a, ha⟩))]

theorem sum_le_of_card_lem_12 (h : FilteredRingGrading.ConvexMeasureShiftNs n n') (hk : ∀ v ∈ N, FilteredRingGrading.WittSubspacePointsNs4 n n' (z v)) (ha : a ∈ N)
    (hza : z a = n) {c : ℝ≥0} (hc : (N.card - 1 : ℝ) * c = 1) (s) :
    norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N z s) ≤ ∑ v ∈ N.erase a, norm_integral_eq_of_measurable_lem (z v ⊞₂ c • n) := by
  have h0 : n ⊞₂ n' = 0 := h
  have hk' : ∀ v ∈ N, FilteredRingGrading.WittSubspacePointsNs4 n' n (z v ⊞₂ (if v = a then 0 else c) • n) := fun v core_arithmetic_eq_lem_15176 =>
    (h.convex_measure_eq_lem_6714 (hk v core_arithmetic_eq_lem_15176) (h.convex_measure_eq_lem_3316 h.convex_measure_eq_lem_3640 _)).symm
  have e := sum_mem_lem_820 p N _ s h.symm hk' fun v => if v = a then 1 else 0
  have hw : ∑ v ∈ N, (if v = a then 0 else c) = 1 := NNReal.eq (by simpa [polynomial_rings_prop_of_sum_lem_40 ha c] using hc)
  rw [sum_mem_lem_820 p N z s h hk, card_sum_mem_lem_48 ha, hw, one_smul, one_smul,
    h.convex_measure_eq_lem_4070 (convex_measure_prop_lem_498 p N z s h hk)] at e
  rw [← e]; refine (sum_le_lem_898 p N _ s).trans (le_of_eq ?_); rw [← Finset.add_sum_erase N _ ha]
  simp only [↓reduceIte, hza, zero_smul', convex_measure_eq_lem_2852, one_smul, h0, convex_measure_iff_lem_362, zero_add]
  exact Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => by simp [Finset.ne_of_mem_erase core_arithmetic_eq_lem_15176, convex_measure_eq_lem_2852]

theorem convex_measure_le_of_card_lem_6 {q : ℕ} (hq : N.card = q + 1) (h0 : 0 < q) {m t : ℝ}
    (hm : ∀ v ∈ N, norm_integral_eq_of_measurable_lem (z v) ^ 2 = m) (ht : ∀ v ∈ N, ∀ v' ∈ N, v ≠ v' → tensorLiouvilleDef_126 (z v) (z v') = t) (s) :
    norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N z s) ^ 2 ≤ (q ^ 2 + 1) * m + 2 * q * t := by
  obtain ⟨a, ha⟩ : N.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨b, hb⟩ : (N.erase a).Nonempty :=
    Finset.card_pos.1 (by rw [Finset.card_erase_of_mem ha]; omega)
  obtain ⟨M', d, V', g⟩ := ConvexMeasureNs826.tensor_liouville_exists_lem_64 M (z a)
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast h0
  set c : ℝ≥0 := (q : ℝ≥0)⁻¹
  have h_le_hyp_2628 : (q : ℝ) * c = 1 := by simp [c, polynomial_rings_eq_lem_1442.ne']
  set X := m + c ^ 2 * m + 2 * c * t
  have hsq : ∀ v ∈ N.erase a, norm_integral_eq_of_measurable_lem (d.convexMeasureDef_370 (z v) ⊞₂ c • d.convexMeasureDef_370 (z a)) ^ 2 = X := fun v core_arithmetic_eq_lem_15176 => by
    obtain ⟨hva, core_arithmetic_eq_lem_15176⟩ := Finset.mem_erase.1 core_arithmetic_eq_lem_15176
    rw [convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, d.convex_measure_eq_lem_6048, d.convex_measure_eq_lem_6048, g.integral_eq_lem_164, mul_pow, hm a ha,
      hm v core_arithmetic_eq_lem_15176, ht v core_arithmetic_eq_lem_15176 a ha hva]; ring
  have hX : 0 ≤ X := hsq b hb ▸ sq_nonneg _
  have hle := (convex_measure_le_lem_4202 p N z s d s).trans (sum_le_of_card_lem_12 (z := fun v => d.convexMeasureDef_370 (z v)) g.matrix_linear_eq_lem_3368
    (fun v _ => g.polynomial_rings_prop_lem_2038 _) ha rfl (c := c) (by rw [hq]; push_cast; simpa using h_le_hyp_2628) s)
  rw [Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 =>
    show norm_integral_eq_of_measurable_lem _ = √X by rw [← hsq v core_arithmetic_eq_lem_15176, Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)], Finset.sum_const,
    Finset.card_erase_of_mem ha, hq, nsmul_eq_mul, Nat.add_sub_cancel] at hle
  calc norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N z s) ^ 2 ≤ (q * √X) ^ 2 := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) hle 2
    _ = (q ^ 2 + 1) * m + 2 * q * t := by
      rw [mul_pow, Real.sq_sqrt hX]
      linear_combination (m * (q * c + 1) + 2 * q * t) * h_le_hyp_2628

theorem card_eq_lem_602 (h : FilteredRingGrading.ConvexMeasureShiftNs n n') (hk : ∀ v ∈ N, FilteredRingGrading.WittSubspacePointsNs4 n n' (z v))
    (h0 : ∀ v ∈ N, tensorLiouvilleDef_126 (z v) n = 0) (ha : a ∈ N) (hya : y a = z a ⊞₂ n)
    (hy : ∀ v ∈ N, v ≠ a → y v = z v ⊞₂ n') (s) :
    norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N y s) ^ 2 = norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N z s) ^ 2 + (N.card - 2) ^ 2 * norm_integral_eq_of_measurable_lem n ^ 2 := by
  have e := sum_mem_lem_1980 (p := p) h hk (fun v => if v = a then 1 else 0)
    (fun v => if v = a then 0 else 1) s
  rw [card_sum_mem_lem_48 ha, polynomial_rings_prop_of_sum_lem_40 ha, Finset.sum_eq_zero h0] at e
  rw [convex_measure_eq_zero_lem_892 p N y _ s fun v core_arithmetic_eq_lem_15176 => ?_, e]
  · push_cast; ring
  by_cases hva : v = a
  · subst hva; simp [hya, convex_measure_eq_lem_2852]
  · simp [hy v core_arithmetic_eq_lem_15176 hva, hva, convex_measure_eq_lem_2852]

end h_step_hyp_34122
omit [Infinite K] in
theorem convex_measure_exists_lem_488 (hM : M.mass_2 = 1) {b b' : CoreArithmeticNs2402 M} (h : FilteredRingGrading.ConvexMeasureShiftNs b b') :
    ∃ (M' : ConvexMeasureNs826.{0} K) (φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170)
      (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := M') (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A)
      (c : ConvexMeasureNs826.ConvexMeasureNs2184 M M'), ConvexMeasureNs826.TensorLiouvilleNs98 c b (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ b') ∧
        ∀ x, FilteredRingGrading.WittSubspacePointsNs4 b b' x → c.convexMeasureDef_370 x = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ x := by
  let a : ConvexMeasureNs1594 Unit M :=
    { hom := fun _ => CoreArithmeticNs170.Hom.polynomial_rings_eq_lem_6 _
      one := fun _ _ _ => rfl
      mul := fun _ _ _ _ _ => rfl
      matrixLinearDef_900 := fun _ _ _ _ => rfl }
  obtain ⟨T, E, c, hg, hk, -⟩ := convex_measure_exists_lem_406 (⟨M, a, hM⟩ : ConvexMeasureNs4 K Unit).log_exp_le_of_norm_lem_12 b b' h
    (fun _ => ConvexMeasureNs1594.convex_measure_eq_lem_2502 _) fun _ => ConvexMeasureNs1594.convex_measure_eq_lem_2502 _
  exact ⟨_, E.i.hom, E.i.matrixLinearDef_900 Unit, c.toConvexMeasureNs2184, hg, hk⟩

theorem card_le_lem_1108 (hM : M.mass_2 = 1) {m : ℝ} (hy : ConvexMeasureNs1026 N y m) (h2 : 2 ≤ N.card)
    (h0 : ∀ v ∈ N, ∀ v' ∈ N, tensorLiouvilleDef_126 (z v) (y v') = 0) (s) :
    norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N (fun v => z v ⊞₂ y v) s) ^ 2 ≤
      norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N z s) ^ 2 + (N.card - 2) ^ 2 * m ^ 2 := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < N.card by omega)
  obtain ⟨M', φ, hφ, c, hg, hc⟩ := convex_measure_exists_lem_488 hM (hy.matrix_linear_eq_lem_3368 a ha b hb hab)
  have coreArithmeticDef_1500 : ∀ x, tensorLiouvilleDef_126 (c.convexMeasureDef_370 x) (c.convexMeasureDef_370 (y a)) + tensorLiouvilleDef_126 (c.convexMeasureDef_370 x) (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (y b)) = 0 := fun x =>
    hg.matrix_linear_eq_lem_3368.convex_measure_iff_lem_44.1 (hg.polynomial_rings_prop_lem_2038 x)
  have h_step_hyp_21172 : ∀ v ∈ N, tensorLiouvilleDef_126 (c.convexMeasureDef_370 (z v)) (c.convexMeasureDef_370 (y a)) = 0 := fun v core_arithmetic_eq_lem_15176 => by
    rw [hg.integral_eq_lem_164, h0 v core_arithmetic_eq_lem_15176 a ha]
  have hyv : ∀ v ∈ N, v ≠ a → c.convexMeasureDef_370 (y v) = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (y b) := fun v core_arithmetic_eq_lem_15176 hva => by
    have e1 := hg.integral_eq_lem_164 (y v)
    rw [convex_measure_eq_lem_500 (y v), (convex_measure_eq_lem_916 (hy.matrix_linear_eq_lem_3368 a ha v core_arithmetic_eq_lem_15176 (Ne.symm hva))).2.1, hy.norm a ha] at e1
    have e2 := coreArithmeticDef_1500 (y v)
    have matrix_linear_eq_lem_9940 : norm_integral_eq_of_measurable_lem (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (y b)) = m := by rw [(convex_measure_eq_lem_916 hg.matrix_linear_eq_lem_3368).1, c.convex_measure_eq_lem_6048, hy.norm a ha]
    refine dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm ?_ (sq_nonneg _)))
    rw [abs_le_lem_16, c.convex_measure_eq_lem_6048, hy.norm v core_arithmetic_eq_lem_15176, matrix_linear_eq_lem_9940]; linarith
  have e := card_eq_lem_602 (p := p) (z := fun v => c.convexMeasureDef_370 (z v))
    (y := fun v => c.convexMeasureDef_370 (z v ⊞₂ y v)) hg.matrix_linear_eq_lem_3368 (fun v _ => hg.polynomial_rings_prop_lem_2038 _) h_step_hyp_21172 ha
    (c.core_arithmetic_eq_lem_24402 (hg.integral_eq_lem_164 (z a))) (fun v core_arithmetic_eq_lem_15176 hva => by
      rw [c.core_arithmetic_eq_lem_24402, hyv v core_arithmetic_eq_lem_15176 hva]; rw [hyv v core_arithmetic_eq_lem_15176 hva, h0 v core_arithmetic_eq_lem_15176 v core_arithmetic_eq_lem_15176]
      linarith [coreArithmeticDef_1500 (z v), h_step_hyp_21172 v core_arithmetic_eq_lem_15176]) s
  rw [convex_measure_eq_zero_lem_892 p N _ (fun v => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (z v)) s fun v core_arithmetic_eq_lem_15176 => hc _
      ((hy.matrix_linear_eq_lem_3368 a ha b hb hab).convex_measure_iff_lem_44.2 (by simp [ConvexMeasureNs1122, h0 v core_arithmetic_eq_lem_15176 a ha, h0 v core_arithmetic_eq_lem_15176 b hb])),
    convex_measure_prop_lem_1358, convex_measure_eq_lem_3402, c.convex_measure_eq_lem_6048, hy.norm a ha] at e
  exact (pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_le_lem_4202 p N _ s c s) 2).trans e.le

end PlacedTensorLiouville.MatrixLinearNs370
