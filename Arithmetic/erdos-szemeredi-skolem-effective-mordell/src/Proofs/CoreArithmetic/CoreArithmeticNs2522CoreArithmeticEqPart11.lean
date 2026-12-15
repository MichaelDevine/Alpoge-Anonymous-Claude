import Proofs.CoreArithmetic.CoreArithmeticNs2522SurjExists24
import Proofs.ConvexMeasure.CoreArithmeticNs2522ConvexMeasureLe
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522InjSurjStruct

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex Arithmetic2.AbelianHeights

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : MatrixStruct36 g}

theorem CoreArithmeticNs1942.core_arithmetic_eq_lem_7642 : ∃ s : CoreArithmeticNs1942 g M, s.CoreArithmeticNs44 ∧ s.polynomial_rings_eq_lem_4394 = derivAbsDef_20 M := by
  let s : CoreArithmeticNs1942 g M :=
    ⟨id, id, fun _ => 1, Function.surjective_id, Function.surjective_id, fun _ => one_pow _, fun _ h => h⟩
  have h : s.polynomial_rings_eq_lem_4394 = derivAbsDef_20 M := by
    funext P r
    simp [CoreArithmeticNs1942.polynomial_rings_eq_lem_4394, s]
  have k (P) : s.CoreArithmeticNs3616 P P := ⟨1, 1, one_ne_zero, one_ne_zero, 1, CoreArithmeticNs3920.mvpoly_poly_eq_lem, fun r => by simp [h]⟩
  exact ⟨s, ⟨fun P hP => ⟨P, hP, k P⟩, fun P hP => ⟨P, hP, k P⟩⟩, h⟩

theorem CoreArithmeticNs1942.core_arithmetic_prop_lem_3570 (r s : CoreArithmeticNs1942 g M) :
    ∃ u : CoreArithmeticNs1942 g M, ∀ P Q R, r.CoreArithmeticNs3616 P Q → s.CoreArithmeticNs3616 Q R → u.CoreArithmeticNs3616 P R := by
  refine ⟨⟨s.left ∘ r.left, s.right ∘ r.right, fun x => r.phase x * s.phase (x.map r.left r.right),
    s.surj_fld.comp r.surj_fld, s.surj_fld_2.comp r.surj_fld_2,
    fun x => by rw [mul_pow, r.combinatorics_graph_eq_lem_258, s.combinatorics_graph_eq_lem_258, one_mul], fun χ h => s.IsAbsExistsPred210 _ (r.IsAbsExistsPred210 χ h)⟩, ?_⟩
  rintro P Q R ⟨c, d, c0, d0, B, hB, h⟩ ⟨c', d', h_ne_zero_hyp_170, h_finrank_le_hyp_128, B', hB', h'⟩
  refine ⟨c' * c, d' * d, mul_ne_zero h_ne_zero_hyp_170 c0, mul_ne_zero h_finrank_le_hyp_128 d0, B' * B, hB'.mul hB, fun x => ?_⟩
  rw [h, CoreArithmeticNs1942.polynomial_rings_eq_lem_4394, h', CoreArithmeticNs1942.polynomial_rings_eq_lem_4394, CoreArithmeticNs1942.polynomial_rings_eq_lem_4394, Sum.map_map, Sum.isRight_map]
  simp only [smul_vecMul, vecMul_vecMul, smul_smul]
  congr 1
  split_ifs <;> ring

theorem CoreArithmeticNs1942.CoreArithmeticNs44.core_arithmetic_prop_lem_3570 {r s : CoreArithmeticNs1942 g M} (hr : r.CoreArithmeticNs44) (hs : s.CoreArithmeticNs44) :
    ∃ u : CoreArithmeticNs1942 g M, u.CoreArithmeticNs44 ∧ ∀ P Q R, r.CoreArithmeticNs3616 P Q → s.CoreArithmeticNs3616 Q R → u.CoreArithmeticNs3616 P R := by
  obtain ⟨u, hu⟩ := r.core_arithmetic_prop_lem_3570 s
  refine ⟨u, ⟨fun X hX => ?_, fun Z IsConvexMeasureExistsPred82 => ?_⟩, hu⟩
  · obtain ⟨Y, hY, e⟩ := hr.1 X hX
    obtain ⟨Z, IsConvexMeasureExistsPred82, e'⟩ := hs.1 Y hY
    exact ⟨Z, IsConvexMeasureExistsPred82, hu _ _ _ e e'⟩
  · obtain ⟨Y, hY, e'⟩ := hs.2 Z IsConvexMeasureExistsPred82
    obtain ⟨X, hX, e⟩ := hr.2 Y hY
    exact ⟨X, hX, hu _ _ _ e e'⟩

theorem core_arithmetic_le_lem_3644 {K : ℕ} (h : WittSubspaceWeightNs2 K P.1) (hM : M ≠ 0) :
    ∃ n : Fin g → ℤ, ∀ l : Fin g → ℤ, sumDef_88 P (fun i => n i / M) ≤ sumDef_88 P fun i => l i / M := by
  let b : Fin g → ℝ := fun i => K * (P.2 i).im
  have M0 : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero hM)
  obtain ⟨R, hR⟩ := exists_nat_ge (M * (2 * ∑ i, b i ^ 2 + 2))
  have fin : {n : Fin g → ℤ | sumDef_88 P (fun i => n i / M) ≤ 0}.Finite := by
    refine (Set.Finite.pi' fun _ => Set.finite_Icc (-R : ℤ) R).subset fun n hn i => ?_
    set x : Fin g → ℝ := fun i => n i / M with hx
    have h1 := h x
    have h2 : K * sumDef_88 P x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg K) hn
    have h3 : ∑ i, (x i + b i) ^ 2 = ∑ i, x i ^ 2 + K * (2 * ∑ i, x i * (P.2 i).im) + ∑ i, b i ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, b]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h4 : (x i + b i) ^ 2 ≤ ∑ i, (x i + b i) ^ 2 :=
      Finset.single_le_sum (f := fun i => (x i + b i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have h5 : b i ^ 2 ≤ ∑ i, b i ^ 2 :=
      Finset.single_le_sum (f := fun i => b i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [sumDef_88, mul_add] at h2
    have core_arithmetic_eq_lem_23628 : |x i| ≤ 2 * ∑ i, b i ^ 2 + 2 := abs_le.2
      ⟨by nlinarith [sq_nonneg (x i + b i + 1), sq_nonneg (b i - 1)],
        by nlinarith [sq_nonneg (x i + b i - 1), sq_nonneg (b i + 1)]⟩
    have h7 : |(n i : ℝ)| ≤ R := by
      rw [hx, abs_div, abs_of_pos M0, div_le_iff₀' M0] at core_arithmetic_eq_lem_23628
      exact core_arithmetic_eq_lem_23628.trans hR
    exact abs_le.1 (by exact_mod_cast h7)
  have zero : sumDef_88 P (fun i => ((0 : Fin g → ℤ) i : ℝ) / M) = 0 := by simp [sumDef_88, matrixMatrixDef_162]
  obtain ⟨n, hn, min⟩ := Set.exists_min_image _ (fun n : Fin g → ℤ => sumDef_88 P fun i => n i / M) fin
    ⟨0, zero.le⟩
  refine ⟨n, fun l => ?_⟩
  by_cases hl : sumDef_88 P (fun i => l i / M) ≤ 0
  · exact min l hl
  · exact hn.trans (not_le.1 hl).le

theorem core_arithmetic_eq_lem_15826 (h : Ω.IsSymm) (z : Fin g → ℂ) (a : V (Fin g)) (x : Fin g → ℝ) :
    sumDef_88 (Ω, z + convex_measure_exists_lem_240 Ω a) x = sumDef_88 (Ω, z) (x + a.1) - sumDef_88 (Ω, z) a.1 := by
  have e (i) : (convex_measure_exists_lem_240 Ω a i).im = (Ω.map im *ᵥ a.1) i := by
    rw [← matrix_linear_eq_lem_12622]; simp [convex_measure_exists_lem_240, artinGaloisDef_132]
  have s : a.1 ⬝ᵥ Ω.map im *ᵥ x = x ⬝ᵥ Ω.map im *ᵥ a.1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.map im).eq, dotProduct_comm]
  simp only [sumDef_88, matrixMatrixDef_162, Pi.add_apply, add_im, e, mul_add, add_mul, Finset.sum_add_distrib, mulVec_add,
    dotProduct_add, add_dotProduct, s]
  rw [show ∑ i, x i * (Ω.map im *ᵥ a.1) i = x ⬝ᵥ Ω.map im *ᵥ a.1 from rfl]
  ring

theorem CombinatoricsGraphNs10.core_arithmetic_exists_lem_1136 (h : CombinatoricsGraphNs10 Ω) (hM : M ≠ 0) (z : Fin g → ℂ) :
    ∃ l w, CoreArithmeticNs3140 M (Ω, w) ∧ z = w + convex_measure_exists_lem_240 Ω (core_arithmetic_eq_lem_118 M l) := by
  obtain ⟨n, hn⟩ := core_arithmetic_le_lem_3644 (P := (Ω, z)) h.InjSurjStruct hM
  have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  let x : Fin g → ℝ := fun i => n i / M
  let m : Fin g → ℤ := fun i => round ((z + Ω *ᵥ artinGaloisDef_132 x) i).re
  refine ⟨(-n, fun i => M * m i), z + convex_measure_exists_lem_240 Ω (x, fun i => -m i), ⟨h, fun i => ?_, fun l => ?_⟩, ?_⟩
  · have : ((z + convex_measure_exists_lem_240 Ω (x, fun i => -m i)) i).re = ((z + Ω *ᵥ artinGaloisDef_132 x) i).re - m i := by
      simp [convex_measure_exists_lem_240, artinGaloisDef_132]; ring
    rw [this]
    exact (abs_sub_round _).trans (by norm_num)
  · rw [core_arithmetic_eq_lem_15826 h.symm, sub_nonneg]
    convert hn (l + n) using 2
    funext i
    simp [x, add_div]
  · have : core_arithmetic_eq_lem_118 M (-n, fun i => M * m i) = -(x, fun i => -(m i : ℝ)) := by
      ext i <;> simp [core_arithmetic_eq_lem_118, polynomial_rings_ne_zero_of_matrix_abs_lem, x] <;> field_simp
    obtain ⟨E, hE⟩ := h.absDef_314.polynomial_rings_prop_lem_1754
    rw [this, ← hE, map_neg, add_neg_cancel_right]

theorem core_arithmetic_exists_of_matrix_lem_24 (hM : M ≠ 0) (h₂ : Even M) (h : MatrixLinearNs1282 Ω) {W : Matrix (Fin g) (Fin g) ℂ}
    (c : Relation.ReflTransGen CoreArithmeticNs24 Ω W) (z : Fin g → ℂ) :
    ∃ (s : CoreArithmeticNs1942 g M) (w : Fin g → ℂ), s.CoreArithmeticNs44 ∧ s.CoreArithmeticNs3616 (Ω, z) (W, w) := by
  have artin_galois_eq_of_matrix_lem {Z : Matrix (Fin g) (Fin g) ℂ} (k : MatrixLinearNs1282 Z) (w) : ∃ a, convex_measure_exists_lem_240 Z a = w := by
    obtain ⟨E, hE⟩ := k.polynomial_rings_prop_lem_1754
    exact hE ▸ E.surjective w
  induction c with
  | refl =>
    obtain ⟨s, hs, k⟩ := CoreArithmeticNs1942.core_arithmetic_eq_lem_7642 (g := g) (M := M)
    exact ⟨s, z, hs, 1, 1, one_ne_zero, one_ne_zero, 1, CoreArithmeticNs3920.mvpoly_poly_eq_lem, fun r => by simp [k]⟩
  | tail c st ih =>
    obtain ⟨r, w, r₁, r₂⟩ := ih
    obtain ⟨T, f, rfl, hf⟩ := st.matrix_exists_lem_276
    obtain ⟨s, hs⟩ := T.core_arithmetic_exists_of_matrix_lem_24 hM h₂
    have k (Z) (IsConvexMeasureExistsPred82 : MatrixLinearNs1282 Z) (a) : s.CoreArithmeticNs3616 (Z, convex_measure_exists_lem_240 Z a) (f Z, convex_measure_exists_lem_240 (f Z) (T.map a)) :=
      (hf Z IsConvexMeasureExistsPred82).2.2.elim fun κ => hs _ _ κ a IsConvexMeasureExistsPred82 (hf Z IsConvexMeasureExistsPred82).1
    have mod : s.CoreArithmeticNs44 := by
      constructor
      · rintro ⟨Z, v⟩ IsConvexMeasureExistsPred82
        obtain ⟨a, rfl⟩ := artin_galois_eq_of_matrix_lem (Z := Z) IsConvexMeasureExistsPred82 v
        exact ⟨_, (hf Z IsConvexMeasureExistsPred82).1, k Z IsConvexMeasureExistsPred82 a⟩
      · rintro ⟨Z, v⟩ IsConvexMeasureExistsPred82
        obtain ⟨a, rfl⟩ := artin_galois_eq_of_matrix_lem (Z := Z) IsConvexMeasureExistsPred82 v
        obtain ⟨Y, hY, rfl⟩ := (hf Z IsConvexMeasureExistsPred82).2.1
        obtain ⟨a, rfl⟩ := T.map.surjective a
        exact ⟨_, hY, k Y hY a⟩
    obtain ⟨u, u₁, hu⟩ := r₁.core_arithmetic_prop_lem_3570 mod
    obtain ⟨a, rfl⟩ := artin_galois_eq_of_matrix_lem (abs_eq_lem_1432 c h) w
    exact ⟨u, _, u₁, hu _ _ _ r₂ (k _ (abs_eq_lem_1432 c h) a)⟩

theorem core_arithmetic_exists_lem_1136 (hM : M ≠ 0) (h₂ : Even M) (h : MatrixLinearNs1282 P.1) :
    ∃ (s : CoreArithmeticNs1942 g M) (Q : MatrixStruct36 g), s.CoreArithmeticNs44 ∧ CoreArithmeticNs3140 M Q ∧ s.CoreArithmeticNs3616 P Q := by
  obtain ⟨W, hW, c⟩ := witt_subspace_prop_of_prime_spectrum_ideal_lem h
  obtain ⟨r, v, r₁, r₂⟩ := core_arithmetic_exists_of_matrix_lem_24 hM h₂ h c P.2
  obtain ⟨l, w, red, rfl⟩ := hW.core_arithmetic_exists_lem_1136 hM v
  obtain ⟨s, hs⟩ := core_arithmetic_prop_lem_1742 (g := g) hM l
  have mod : s.CoreArithmeticNs44 := by
    refine ⟨fun X hX => ⟨(X.1, X.2 - convex_measure_exists_lem_240 X.1 (core_arithmetic_eq_lem_118 M l)), hX, ?_⟩,
      fun X hX => ⟨(X.1, X.2 + convex_measure_exists_lem_240 X.1 (core_arithmetic_eq_lem_118 M l)), hX, hs X.1 X.2 hX⟩⟩
    simpa using hs X.1 (X.2 - convex_measure_exists_lem_240 X.1 (core_arithmetic_eq_lem_118 M l)) hX
  obtain ⟨u, u₁, hu⟩ := r₁.core_arithmetic_prop_lem_3570 mod
  exact ⟨u, _, u₁, red, hu _ _ _ r₂ (hs W w hW.absDef_314)⟩

end CoreArithmeticNs2522
