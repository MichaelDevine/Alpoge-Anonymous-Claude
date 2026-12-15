module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1026
import Proofs.ConvexMeasure.MatrixLinearNs370Approx

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

theorem convex_measure_eq_lem_888 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {n n' x : X} (h : n ⊞₂ n' = 0)
    (hx : ConvexMeasureNs1122 n n' x) (a b : ℝ≥0) :
    norm_integral_eq_of_measurable_lem (x ⊞₂ a • n ⊞₂ b • n') ^ 2 = norm_integral_eq_of_measurable_lem x ^ 2 + 2 * (a - b) * tensorLiouvilleDef_126 x n + (a - b) ^ 2 * norm_integral_eq_of_measurable_lem n ^ 2 := by
  have hn : ConvexMeasureNs1122 n n' (a • n) := (convex_measure_eq_lem_1828 h).smul a
  have h₁ : tensorLiouvilleDef_126 (x ⊞₂ a • n) n + tensorLiouvilleDef_126 (x ⊞₂ a • n) n' = 0 := ConvexMeasureNs1122.box h hx hn
  have h₂ := ConvexMeasureNs1122.convex_measure_eq_lem_5946 h hx hn
  rw [convex_measure_eq_lem_5064, convex_measure_eq_zero_lem_266, convex_measure_eq_lem_500, convex_measure_eq_lem_500 n x] at h₂
  rw [convex_measure_le_lem_3988, convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, (convex_measure_eq_lem_916 h).1,
    show tensorLiouvilleDef_126 (x ⊞₂ a • n) n' = -(tensorLiouvilleDef_126 x n + a * norm_integral_eq_of_measurable_lem n ^ 2) by linarith]
  ring

variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {N : Finset (OnePoint K)} {z y : OnePoint K → CoreArithmeticNs2402 M} {n n' : CoreArithmeticNs2402 M}

omit [Infinite K] in
theorem convex_measure_iff_lem_44 (h : FilteredRingGrading.ConvexMeasureShiftNs n n') {x : CoreArithmeticNs2402 M} : FilteredRingGrading.WittSubspacePointsNs4 n n' x ↔ ConvexMeasureNs1122 n n' x := h.polynomial_rings_iff_lem_330 x
omit [Infinite K] in
theorem abs_eq_lem_516 (h : FilteredRingGrading.ConvexMeasureShiftNs n n') : FilteredRingGrading.ConvexMeasureShiftNs n' n := (convex_measure_eq_lem_5090 _ _).trans h

theorem sum_mem_lem_1262 (h : FilteredRingGrading.ConvexMeasureShiftNs n n') (hk : ∀ v ∈ N, FilteredRingGrading.WittSubspacePointsNs4 n n' (z v)) (s) :
    tensorLiouvilleDef_126 (convexMeasureDef_844 p N z s) n = ∑ v ∈ N, tensorLiouvilleDef_126 (z v) n := by
  have h₁ := sum_le_lem_424 p N z s n
  have h₂ := sum_le_lem_424 p N z s n'
  have h₃ := h.convex_measure_iff_lem_230 (convexMeasureDef_844 p N z s)
  have h₄ : ∑ v ∈ N, tensorLiouvilleDef_126 (z v) n + ∑ v ∈ N, tensorLiouvilleDef_126 (z v) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun v core_arithmetic_eq_lem_15176 => (h.polynomial_rings_iff_lem_330 _).1 (hk v core_arithmetic_eq_lem_15176)
  linarith

theorem sum_mem_lem_1980 (h : FilteredRingGrading.ConvexMeasureShiftNs n n') (hk : ∀ v ∈ N, FilteredRingGrading.WittSubspacePointsNs4 n n' (z v)) (a b : OnePoint K → ℝ≥0) (s) :
    norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N (fun v => z v ⊞₂ a v • n ⊞₂ b v • n') s) ^ 2 = norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N z s) ^ 2 +
      2 * ((∑ v ∈ N, a v : ℝ≥0) - (∑ v ∈ N, b v : ℝ≥0)) * ∑ v ∈ N, tensorLiouvilleDef_126 (z v) n +
      ((∑ v ∈ N, a v : ℝ≥0) - (∑ v ∈ N, b v : ℝ≥0)) ^ 2 * norm_integral_eq_of_measurable_lem n ^ 2 := by
  have hk' : ∀ v ∈ N, FilteredRingGrading.WittSubspacePointsNs4 n' n (z v ⊞₂ a v • n) := fun v core_arithmetic_eq_lem_15176 => (convex_measure_iff_lem_44 (abs_eq_lem_516 h)).2
    (ConvexMeasureNs1122.box h ((convex_measure_iff_lem_44 h).1 (hk v core_arithmetic_eq_lem_15176)) ((convex_measure_eq_lem_1828 h).smul _)).symm
  rw [sum_mem_lem_820 p N _ s (abs_eq_lem_516 h) hk' b, sum_mem_lem_820 p N z s h hk a,
    convex_measure_eq_lem_888 h ((convex_measure_iff_lem_44 h).1 (convex_measure_prop_lem_498 p N z s h hk)), sum_mem_lem_1262 h hk]

section h_step_hyp_34122
open Classical
variable {a : OnePoint K}
omit [Field K] [Infinite K] in
private theorem card_sum_mem_lem_48 (ha : a ∈ N) : ∑ v ∈ N, (if v = a then 1 else 0 : ℝ≥0) = 1 := by simp [ha]
omit [Field K] [Infinite K] in
private theorem polynomial_rings_prop_of_sum_lem_40 (ha : a ∈ N) (c : ℝ≥0) :
    ((∑ v ∈ N, (if v = a then 0 else c) : ℝ≥0) : ℝ) = (N.card - 1) * c := by
  rw [← Finset.add_sum_erase _ _ ha, ite_eq_left rfl, zero_add,
    Finset.sum_congr rfl (g := fun _ => c) fun v core_arithmetic_eq_lem_15176 => ite_eq_right (Finset.ne_of_mem_erase core_arithmetic_eq_lem_15176), Finset.sum_const,
    Finset.card_erase_of_mem ha, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast,
    Nat.cast_sub (Finset.card_pos.2 ⟨a, ha⟩), Nat.cast_one]

theorem sum_le_of_card_lem_12 (h : FilteredRingGrading.ConvexMeasureShiftNs n n') (hk : ∀ v ∈ N, FilteredRingGrading.WittSubspacePointsNs4 n n' (z v)) (ha : a ∈ N) (hza : z a = n)
    {c : ℝ≥0} (hc : (N.card - 1 : ℝ) * c = 1) (s) :
    norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N z s) ≤ ∑ v ∈ N.erase a, norm_integral_eq_of_measurable_lem (z v ⊞₂ c • n) := by
  set u : OnePoint K → CoreArithmeticNs2402 M := fun v => if v = a then 0 else z v ⊞₂ c • n with hu
  have hku : ∀ v ∈ N, FilteredRingGrading.WittSubspacePointsNs4 n n' (u v) := fun v core_arithmetic_eq_lem_15176 => (convex_measure_iff_lem_44 h).2 <| by
    simp only [hu]
    split_ifs
    exacts [convex_measure_eq_zero_lem_1000 _ _, ConvexMeasureNs1122.box h ((convex_measure_iff_lem_44 h).1 (hk v core_arithmetic_eq_lem_15176)) ((convex_measure_eq_lem_1828 h).smul _)]
  have e : ∀ v ∈ N, z v = u v ⊞₂ (if v = a then 1 else 0 : ℝ≥0) • n ⊞₂ (if v = a then 0 else c) • n' := by
    intro v core_arithmetic_eq_lem_15176
    by_cases hva : v = a
    · simp [hu, hva, hza]
    · simpa [hu, hva] using
        (ConvexMeasureNs1122.witt_subspace_prop_lem_2 (convex_measure_eq_zero_lem_706 h c) (x := z v) (((convex_measure_iff_lem_44 h).1 (hk v core_arithmetic_eq_lem_15176)).abs_eq_lem_10 c)).symm
  have h₁ := sum_mem_lem_1980 (p := p) h hku (fun v => if v = a then 1 else 0) (fun v => if v = a then 0 else c) s
  rw [← convex_measure_eq_zero_lem_892 p N z _ s e, card_sum_mem_lem_48 ha, polynomial_rings_prop_of_sum_lem_40 ha, hc] at h₁
  have h₂ : norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N z s) = norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N u s) :=
    (sq_eq_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)).1 (by simpa using h₁)
  refine h₂.trans_le ((sum_le_lem_898 p N u s).trans_eq ?_)
  rw [← Finset.add_sum_erase _ _ ha, show u a = 0 from ite_eq_left rfl, convex_measure_iff_lem_362, zero_add]
  exact Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => congrArg norm_integral_eq_of_measurable_lem (ite_eq_right (Finset.ne_of_mem_erase core_arithmetic_eq_lem_15176))

theorem convex_measure_le_of_card_lem_6 {q : ℕ} (hq : N.card = q + 1) (h0 : 0 < q) {m t : ℝ} (hm : ∀ v ∈ N, norm_integral_eq_of_measurable_lem (z v) ^ 2 = m)
    (ht : ∀ v ∈ N, ∀ v' ∈ N, v ≠ v' → tensorLiouvilleDef_126 (z v) (z v') = t) (s) :
    norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N z s) ^ 2 ≤ (q ^ 2 + 1) * m + 2 * q * t := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < N.card by omega)
  obtain ⟨M', d, V', hd⟩ := ConvexMeasureNs826.tensor_liouville_exists_lem_64 M (z a)
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have h₁ := sum_le_of_card_lem_12 (p := p) (z := fun v => d.convexMeasureDef_370 (z v)) hd.matrix_linear_eq_lem_3368 (fun v _ => hd.polynomial_rings_prop_lem_2038 _) ha rfl
    (c := (q : ℝ≥0)⁻¹) (by rw [hq]; push_cast; field_simp; ring) s
  set r := √(m + m / q ^ 2 + 2 * t / q) with hr
  have artin_galois_eq_lem_548 : ∀ v ∈ N.erase a, norm_integral_eq_of_measurable_lem (d.convexMeasureDef_370 (z v) ⊞₂ (q : ℝ≥0)⁻¹ • d.convexMeasureDef_370 (z a)) ^ 2 = m + m / q ^ 2 + 2 * t / q := by
    intro v core_arithmetic_eq_lem_15176
    have h_card_hyp_180 := Finset.mem_of_mem_erase core_arithmetic_eq_lem_15176
    rw [convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, hd.integral_eq_lem_164, convex_measure_eq_lem_2442, convex_measure_eq_lem_2442, mul_pow, hm v h_card_hyp_180, hm a ha,
      ht v h_card_hyp_180 a ha (Finset.ne_of_mem_erase core_arithmetic_eq_lem_15176)]
    push_cast
    ring
  obtain ⟨b, hb⟩ := Finset.card_pos.1 (show 0 < (N.erase a).card by rw [Finset.card_erase_of_mem ha]; omega)
  have norm_le_lem_480 : r ^ 2 = m + m / q ^ 2 + 2 * t / q := Real.sq_sqrt (artin_galois_eq_lem_548 b hb ▸ sq_nonneg _)
  rw [Finset.sum_congr rfl (g := fun _ => r) fun v core_arithmetic_eq_lem_15176 => by rw [hr, ← artin_galois_eq_lem_548 v core_arithmetic_eq_lem_15176, Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)],
    Finset.sum_const, Finset.card_erase_of_mem ha, hq, Nat.add_sub_cancel, nsmul_eq_mul] at h₁
  calc norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N z s) ^ 2 ≤ (q * r) ^ 2 :=
        pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) ((convex_measure_le_lem_4202 p N z s d s).trans h₁) 2
    _ = (q ^ 2 + 1) * m + 2 * q * t := by rw [mul_pow, norm_le_lem_480]; field_simp

theorem card_eq_lem_602 (h : FilteredRingGrading.ConvexMeasureShiftNs n n') (hk : ∀ v ∈ N, FilteredRingGrading.WittSubspacePointsNs4 n n' (z v)) (h0 : ∀ v ∈ N, tensorLiouvilleDef_126 (z v) n = 0)
    (ha : a ∈ N) (hya : y a = z a ⊞₂ n) (hy : ∀ v ∈ N, v ≠ a → y v = z v ⊞₂ n') (s) :
    norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N y s) ^ 2 = norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N z s) ^ 2 + (N.card - 2) ^ 2 * norm_integral_eq_of_measurable_lem n ^ 2 := by
  have e : ∀ v ∈ N, y v = z v ⊞₂ (if v = a then 1 else 0 : ℝ≥0) • n ⊞₂ (if v = a then 0 else 1 : ℝ≥0) • n' := by
    intro v core_arithmetic_eq_lem_15176
    by_cases hva : v = a
    · simp [hva, hya]
    · simp [hva, hy v core_arithmetic_eq_lem_15176 hva]
  rw [convex_measure_eq_zero_lem_892 p N y _ s e, sum_mem_lem_1980 h hk, card_sum_mem_lem_48 ha, polynomial_rings_prop_of_sum_lem_40 ha, Finset.sum_eq_zero h0]
  push_cast
  ring
end h_step_hyp_34122

omit [Infinite K] in
theorem convex_measure_exists_lem_488 (hM : M.mass_2 = 1) {b b' : CoreArithmeticNs2402 M} (h : FilteredRingGrading.ConvexMeasureShiftNs b b') :
    ∃ (M' : ConvexMeasureNs826.{0} K) (φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170) (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := M') (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A)
      (c : ConvexMeasureNs826.ConvexMeasureNs2184 M M'), ConvexMeasureNs826.TensorLiouvilleNs98 c b (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ b') ∧
        ∀ x, FilteredRingGrading.WittSubspacePointsNs4 b b' x → c.convexMeasureDef_370 x = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ x := by
  let a : ConvexMeasureNs1594 PUnit.{1} M :=
    { hom _ := { app ι _ := BoundedLatticeHom.id _, core_arithmetic_eq_lem_4674 _ _ := rfl, matrix_fld_26 _ _ := rfl }
      one _ _ _ := rfl, mul _ _ _ _ _ := rfl, matrixLinearDef_900 _ _ _ _ := rfl }
  obtain ⟨T, E, c, h₁, h₂, -⟩ := convex_measure_exists_lem_406 (ConvexMeasureNs4.log_exp_le_of_norm_lem_12 ⟨M, a, hM⟩) b b' h (fun _ => rfl) fun _ => rfl
  exact ⟨T.src.M, E.i.hom, E.i.matrixLinearDef_900 Unit, c.toConvexMeasureNs2184, h₁, h₂⟩

theorem card_le_lem_1108 (hM : M.mass_2 = 1) {m : ℝ} (hy : ConvexMeasureNs1026 N y m) (h2 : 2 ≤ N.card)
    (h0 : ∀ v ∈ N, ∀ v' ∈ N, tensorLiouvilleDef_126 (z v) (y v') = 0) (s) :
    norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N (fun v => z v ⊞₂ y v) s) ^ 2 ≤ norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N z s) ^ 2 + (N.card - 2) ^ 2 * m ^ 2 := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < N.card from h2)
  have ho := hy.matrix_linear_eq_lem_3368 a ha b hb hab
  obtain ⟨M', φ, hφ, c, hc, hi⟩ := convex_measure_exists_lem_488 hM ho
  have matrix_le_lem_204 : ∀ v ∈ N, FilteredRingGrading.WittSubspacePointsNs4 (y a) (y b) (z v) := fun v core_arithmetic_eq_lem_15176 =>
    (ho.polynomial_rings_iff_lem_330 _).2 (by rw [h0 v core_arithmetic_eq_lem_15176 a ha, h0 v core_arithmetic_eq_lem_15176 b hb, add_zero])
  have matrix_deriv_coeff_eq_lem : c.convexMeasureDef_370 (y a) = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (y a) := hi _ ((convex_measure_iff_lem_44 ho).2 (convex_measure_eq_lem_1828 ho))
  have IsNormLePred22 : ∀ v ∈ N, v ≠ a → c.convexMeasureDef_370 (y v) = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (y b) := fun v core_arithmetic_eq_lem_15176 hva => by
    have hav := hy.matrix_linear_eq_lem_3368 a ha v core_arithmetic_eq_lem_15176 hva.symm
    have h₁ := (convex_measure_prop_lem_1612 hc hav ((convex_measure_iff_lem_44 hav).2 (convex_measure_eq_lem_1828 hav))).1
    exact hc.matrix_linear_eq_lem_3368.witt_subspace_prop_lem_2 (hc.polynomial_rings_prop_lem_2038 _) ((convex_measure_iff_lem_44 hc.matrix_linear_eq_lem_3368).2 (convex_measure_eq_lem_1828 (abs_eq_lem_516 hc.matrix_linear_eq_lem_3368)).symm)
      (Eq.trans (abs_eq_lem_516 h₁) (Eq.symm (abs_eq_lem_516 hc.matrix_linear_eq_lem_3368)))
  have box : ∀ v ∈ N, ∀ u ∈ N, c.convexMeasureDef_370 (y v) = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (y u) →
      c.convexMeasureDef_370 (z v ⊞₂ y v) = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (z v) ⊞₂ ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (y u) := fun v core_arithmetic_eq_lem_15176 u hu e => by
    rw [convex_measure_eq_lem_5672 c (by rw [hi _ (matrix_le_lem_204 v core_arithmetic_eq_lem_15176), e, convex_measure_eq_lem_2520, h0 v core_arithmetic_eq_lem_15176 u hu, h0 v core_arithmetic_eq_lem_15176 v core_arithmetic_eq_lem_15176]), hi _ (matrix_le_lem_204 v core_arithmetic_eq_lem_15176), e]
  have h₁ := card_eq_lem_602 (p := p) (z := fun v => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (z v)) (y := fun v => c.convexMeasureDef_370 (z v ⊞₂ y v))
    ((convex_measure_eq_lem_2072 φ hφ).2 ho) (fun v core_arithmetic_eq_lem_15176 => (convex_measure_prop_lem_716 φ hφ).2 (matrix_le_lem_204 v core_arithmetic_eq_lem_15176))
    (fun v core_arithmetic_eq_lem_15176 => (convex_measure_eq_lem_2520 φ hφ _ _).trans (h0 v core_arithmetic_eq_lem_15176 a ha)) ha (box a ha a ha matrix_deriv_coeff_eq_lem)
    (fun v core_arithmetic_eq_lem_15176 hva => box v core_arithmetic_eq_lem_15176 b hb (IsNormLePred22 v core_arithmetic_eq_lem_15176 hva)) s
  rw [convex_measure_prop_lem_1358, convex_measure_eq_lem_3402, convex_measure_eq_lem_3402, hy.norm a ha] at h₁
  exact h₁ ▸ pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_le_lem_4202 p N _ s c s) 2

end PlacedTensorLiouville.MatrixLinearNs370
