import Proofs.MatrixLinear.MatrixLinearNs28SumEqMatrix
import Proofs.ArtinGalois.Data2ConvexMeasureNs74

noncomputable section

namespace Arithmetic2.Parshin.AbelianHeightsNs112.MatrixLinearNs28

open Module CoreArithmeticNs3662 LinearRecurrenceNs8 CoreArithmeticNs48 Data2

variable {k K : Type} [Field k] [Field K] [Algebra k K] {g s M N : ℕ} {D : ArtinGaloisNs2840 k K g s M}

theorem sum_eq_lem_2202 {I : Type} [Fintype I] {r : ℕ} (x : I → k) (α : I → Fin r → k) (p : Fin r → K) :
    ∑ l, (∑ i, x i • α i) l • p l = ∑ i, x i • ∑ l, α i l • p l := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

theorem ArtinGaloisNs2840.matrix_linear_prop_of_sum_lem_52 {I J : Type} [Fintype I] [Fintype J] (x y : I → k) (z : J → k) (α α' : I → Fin (dim g 7) → k)
    (γ : J → Fin (dim g 17) → k) : D.deriv_dvd_lem (∑ i, x i • α i) (∑ i, y i • α' i) (∑ i, z i • γ i) =
      ∑ t : I × I × J, (x t.1 * y t.2.1 * z t.2.2) • D.deriv_dvd_lem (α t.1) (α' t.2.1) (γ t.2.2) := by
  have h1 (a' c) : D.deriv_dvd_lem (∑ i, x i • α i) a' c = ∑ i, x i • D.deriv_dvd_lem (α i) a' c := by
    rw [deriv_dvd_lem, sum_eq_lem_2202, map_sum D.X.D (fun i => x i • _), Finset.sum_mul, Finset.mul_sum _ _ (∑ i, a' i • D.p i),
      ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [deriv_dvd_lem, Derivation.map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_mul_assoc]
  have h2 (a c) : D.deriv_dvd_lem a (∑ i, y i • α' i) c = ∑ i, y i • D.deriv_dvd_lem a (α' i) c := by
    rw [deriv_dvd_lem, sum_eq_lem_2202, map_sum D.X.D (fun i => y i • _), Finset.mul_sum _ _ (∑ i, a i • D.p i),
      Finset.sum_mul _ _ (D.X.D _), ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [deriv_dvd_lem, Derivation.map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_mul_assoc]
  have h3 (a a') : D.deriv_dvd_lem a a' (∑ i, z i • γ i) = ∑ i, z i • D.deriv_dvd_lem a a' (γ i) := by
    rw [deriv_dvd_lem, sum_eq_lem_2202, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [deriv_dvd_lem, mul_smul_comm]
  rw [h1]
  simp only [h2]
  simp only [h3, Fintype.sum_prod_type, Finset.smul_sum, smul_smul, mul_assoc]

theorem ArtinGaloisNs2840.combinatorics_graph_eq_lem_6054 (x y z : k) (a a' : Fin (dim g 7) → k) (c : Fin (dim g 17) → k) :
    D.deriv_dvd_lem (x • a) (y • a') (z • c) = (x * y * z) • D.deriv_dvd_lem a a' c := by
  simpa using D.matrix_linear_prop_of_sum_lem_52 (fun _ : Unit => x) (fun _ => y) (fun _ : Unit => z) (fun _ => a) (fun _ => a') fun _ => c

theorem core_arithmetic_mem_lem_46 {X : Frame k K} {w r : ℕ} {f : Fin r → K} (h : LinearRecurrenceNs4 X w f) (a : Fin r → k) :
    ∑ i, a i • f i ∈ X.R w 0 := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (LinearRecurrenceNs4.convex_measure_mem_lem_12 h i)

theorem sum_eq_lem_2152 {X : Frame k K} {w r : ℕ} {f : Fin r → K} (h : LinearRecurrenceNs4 X w f) {φ : K} (hφ : φ ∈ X.R w 0) :
    ∃ a : Fin r → k, ∑ i, a i • f i = φ := (Submodule.mem_span_range_iff_exists_fun k).mp (h.2 ▸ hφ)

variable [MatrixLinearNs232 k K] (h : D.MatrixLinearNs1792 N) (v : AbsoluteValue k ℝ)
include h

namespace ArtinGaloisNs2840.MatrixLinearNs1792

theorem matrix_linear_exists_lem_1278 (core_arithmetic_eq_lem_16174 : PointBounds) {w : ℕ} (h0 : 0 < w) (h1 : w ≤ 32) (j : Fin M) :
    ∃ c, c ≠ 0 ∧ wt v D.tensor_liouville_eq_lem_910.b D.tensor_liouville_eq_lem_910.ξ w j = v c :=
  ((core_arithmetic_eq_lem_16174 k K D.X s D.b h.branch N w M D.Q 0 Fin.elim0 h0 (h.coreArithmeticDef_826.mono h1) h.measurableDef_6 fun i => i.elim0).2.2 v).1 j

theorem matrix_linear_lt_lem_62 (core_arithmetic_eq_lem_16174 : PointBounds) {w : ℕ} (h0 : 0 < w) (h1 : w ≤ 32) (j : Fin M) : 0 < wt v D.tensor_liouville_eq_lem_910.b D.tensor_liouville_eq_lem_910.ξ w j := by
  obtain ⟨c, h2, h3⟩ := h.matrix_linear_exists_lem_1278 v core_arithmetic_eq_lem_16174 h0 h1 j
  exact h3 ▸ v.pos h2

theorem sum_mem_lem_884 (re : Regular2) (a a' : Fin (dim g 7) → k) (c : Fin (dim g 17) → k) : D.deriv_dvd_lem a a' c ∈ D.X.R (32 : ℕ) 0 :=
  (re k K D.X s D.b h.branch (2 * 7 + 1) _
    ((re k K D.X s D.b h.branch 7 _ (core_arithmetic_mem_lem_46 h.p a)).2.1 _ (core_arithmetic_mem_lem_46 h.p a'))).1 17 _ (core_arithmetic_mem_lem_46 h.q c)

theorem sum_eq_lem_402 (cl : LinearRecurrenceNs64) (re : Regular2) {w r : ℕ} {f : Fin r → K} (hf : LinearRecurrenceNs4 D.X w f) (a : Fin r → k)
    (j : Fin M) : ConvexMeasureNs74 (D.Q j) (∑ i, a i • f i) (∑ i, a i * val_prod_le_lem D.Q f i j) ∧
      ConvexMeasureNs74 (D.Q j) (D.X.D (∑ i, a i • f i)) (∑ i, a i * val_prod_le_lem D.Q (fun i => D.X.D (f i)) i j) := by
  have hj : D.Q j ∈ CoreArithmeticNs48.measurableDef_6 D.X D.b N := h.measurableDef_6 ▸ ⟨j, rfl⟩
  have h1 (i) := (re k K D.X s D.b h.branch w _ (LinearRecurrenceNs4.convex_measure_mem_lem_12 hf i)).2.2.2 _ hj.1 hj.2.1
  simp only [map_sum, Derivation.map_smul]
  exact ⟨ConvexMeasureNs74.core_arithmetic_prop_lem_8 cl _ fun i _ => ConvexMeasureNs74.smul cl ⟨(h1 i).1, rfl⟩ _, ConvexMeasureNs74.core_arithmetic_prop_lem_8 cl _ fun i _ => ConvexMeasureNs74.smul cl ⟨(h1 i).2, rfl⟩ _⟩

theorem matrix_le_lem_24 (cl : LinearRecurrenceNs64) (re : Regular2) (t : CoreArithmeticNs1322 g M) (j : Fin M) : ConvexMeasureNs74 (D.Q j) (D.gen t) (D.tensor_liouville_eq_lem_910.row t j) := by
  simp only [AbelianHeightsNs136.row, Matrix.of_apply, sum_eq_of_matrix_lem_40]
  exact (((h.sum_eq_lem_402 cl re h.p _ j).1.mul cl (h.sum_eq_lem_402 cl re h.p _ j).2).core_arithmetic_prop_lem_12 cl
    ((h.sum_eq_lem_402 cl re h.p _ j).1.mul cl (h.sum_eq_lem_402 cl re h.p _ j).2)).mul cl (h.sum_eq_lem_402 cl re h.q _ j).1

theorem log_le_of_prime_lem_14 (core_arithmetic_eq_lem_16174 : PointBounds) (t : CoreArithmeticNs1322 g M) : 0 ≤ D.tensor_liouville_eq_lem_910.tensorLiouvilleDef_24 v t := by
  obtain ⟨_, h1, -⟩ := poly_deriv_coeff_eq_zero_lem_2 v D.tensor_liouville_eq_lem_910.B (h.matrix_linear_exists_lem_1278 v core_arithmetic_eq_lem_16174 (w := 7) (by omega) (by omega)) t.1
  obtain ⟨_, h2, -⟩ := poly_deriv_coeff_eq_zero_lem_2 v D.tensor_liouville_eq_lem_910.B (h.matrix_linear_exists_lem_1278 v core_arithmetic_eq_lem_16174 (w := 7) (by omega) (by omega)) t.2.1
  obtain ⟨_, h3, -⟩ := poly_deriv_coeff_eq_zero_lem_2 v D.tensor_liouville_eq_lem_910.C (h.matrix_linear_exists_lem_1278 v core_arithmetic_eq_lem_16174 (w := 17) (by omega) (by omega)) t.2.2
  rw [AbelianHeightsNs136.tensorLiouvilleDef_24, h1, h2, h3]
  positivity

theorem matrix_linear_le_lem_336 (core_arithmetic_eq_lem_16174 : PointBounds) : 0 ≤ D.tensor_liouville_eq_lem_910.matrix_linear_mem_of_mvpoly_poly_lem_134 v :=
  Real.iSup_nonneg fun _ => mul_nonneg (Real.iSup_nonneg fun _ => mul_nonneg (v.nonneg _)
    (Finset.prod_nonneg fun _ _ => (h.matrix_linear_lt_lem_62 v core_arithmetic_eq_lem_16174 (by omega) le_rfl _).le))
    (Finset.prod_nonneg fun _ _ => h.log_le_of_prime_lem_14 v core_arithmetic_eq_lem_16174 _)

variable (cl : LinearRecurrenceNs64) (re : Regular2) (core_arithmetic_eq_lem_16174 : PointBounds) (convexMeasureDef_652 : ConvexMeasureNs1754)
include cl re core_arithmetic_eq_lem_16174

theorem log_card_le_of_matrix_lem_8 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {T : Type} [Fintype T] (ι : T → CoreArithmeticNs1322 g M) (c : Fin (dim g 32) → T → k) {t : ℝ}
    (ht : 0 ≤ t) (hc : ∀ i a, v (c i a) ≤ t * D.tensor_liouville_eq_lem_910.tensorLiouvilleDef_24 v (ι a)) :
    detProdDef v (val_prod_le_lem D.Q fun i => ∑ a, c i a • D.gen (ι a)) (wt v D.tensor_liouville_eq_lem_910.b D.tensor_liouville_eq_lem_910.ξ 32) ≤ t ^ dim g 32 * D.tensor_liouville_eq_lem_910.matrix_linear_mem_of_mvpoly_poly_lem_134 v := by
  have e : (val_prod_le_lem D.Q fun i => ∑ a, c i a • D.gen (ι a)) = Matrix.of c * D.tensor_liouville_eq_lem_910.row.submatrix ι id := by
    ext i j
    exact (ConvexMeasureNs74.core_arithmetic_prop_lem_8 cl _ fun a _ => (h.matrix_le_lem_24 cl re (ι a) j).smul cl _).2
  rw [e]
  exact matrix_linear_le_of_matrix_prod_lem v core_arithmetic_eq_lem_15176 (h.matrix_linear_lt_lem_62 v core_arithmetic_eq_lem_16174 (by omega) le_rfl) _ _ (fun a => D.tensor_liouville_eq_lem_910.tensorLiouvilleDef_24 v (ι a)) ht (h.matrix_linear_le_lem_336 v core_arithmetic_eq_lem_16174) hc
    fun a => le_ciSup (f := fun a : Fin (dim g 32) → CoreArithmeticNs1322 g M => detProdDef v (D.tensor_liouville_eq_lem_910.row.submatrix a id)
      (wt v D.tensor_liouville_eq_lem_910.b D.tensor_liouville_eq_lem_910.ξ 32) * ∏ i, D.tensor_liouville_eq_lem_910.tensorLiouvilleDef_24 v (a i)) (Set.finite_range _).bddAbove fun i => ι (a i)

include convexMeasureDef_652

omit cl re in
theorem SchemesCurvesNs32 : ∃ ι : Fin (dim g 7) × Fin (dim g 7) × Fin (dim g 17) → CoreArithmeticNs1322 g M, (∀ t, 0 < D.tensor_liouville_eq_lem_910.tensorLiouvilleDef_24 v (ι t)) ∧
    ∀ a a' c, ∃ x : _ → k, D.deriv_dvd_lem a a' c = ∑ t, x t • D.gen (ι t) ∧ (norm_integral_eq_of_measurable_lem v D.tensor_liouville_eq_lem_910.B (wt v D.tensor_liouville_eq_lem_910.b D.tensor_liouville_eq_lem_910.ξ 7) a ≤ 1 →
      norm_integral_eq_of_measurable_lem v D.tensor_liouville_eq_lem_910.B (wt v D.tensor_liouville_eq_lem_910.b D.tensor_liouville_eq_lem_910.ξ 7) a' ≤ 1 → norm_integral_eq_of_measurable_lem v D.tensor_liouville_eq_lem_910.C (wt v D.tensor_liouville_eq_lem_910.b D.tensor_liouville_eq_lem_910.ξ 17) c ≤ 1 →
        ∀ t, v (x t) ≤ D.tensor_liouville_eq_lem_910.tensorLiouvilleDef_24 v (ι t)) := by
  obtain ⟨σ, p1, p2⟩ := prod_eq_zero_of_coeff_lem v D.tensor_liouville_eq_lem_910.B convexMeasureDef_652 (h.matrix_linear_lt_lem_62 v core_arithmetic_eq_lem_16174 (w := 7) (by omega) (by omega))
    ((core_arithmetic_eq_lem_16174 k K D.X s D.b h.branch N 7 M D.Q _ D.p (by omega) (h.coreArithmeticDef_826.mono (by omega)) h.measurableDef_6 (LinearRecurrenceNs4.convex_measure_mem_lem_12 h.p)).1 h.p.1)
  obtain ⟨σ', witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := prod_eq_zero_of_coeff_lem v D.tensor_liouville_eq_lem_910.C convexMeasureDef_652 (h.matrix_linear_lt_lem_62 v core_arithmetic_eq_lem_16174 (w := 17) (by omega) (by omega))
    ((core_arithmetic_eq_lem_16174 k K D.X s D.b h.branch N 17 M D.Q _ D.q (by omega) (h.coreArithmeticDef_826.mono (by omega)) h.measurableDef_6 (LinearRecurrenceNs4.convex_measure_mem_lem_12 h.q)).1 h.q.1)
  refine ⟨fun t => ((σ, t.1), (σ, t.2.1), (σ', t.2.2)), fun t => mul_pos (mul_pos (p1 _) (p1 _)) (witt_subspace_eq_lem_336 _),
    fun a a' c => ?_⟩
  obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := p2 a
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := p2 a'
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := core_arithmetic_exists_lem_182 c
  refine ⟨fun t => x t.1 * y t.2.1 * z t.2.2, ?_, fun h1 h2 h3 t => ?_⟩
  · rw [x1, core_arithmetic_le_lem_1694, matrix_linear_mem_lem_1776, matrix_linear_prop_of_sum_lem_52]
    rfl
  · rw [map_mul, map_mul]
    exact mul_le_mul (mul_le_mul (core_arithmetic_le_lem_5742 h1 _) (y2 h2 _) (v.nonneg _) (p1 _).le) (matrix_linear_ne_zero_lem_38 h3 _) (v.nonneg _)
      (mul_pos (p1 _) (p1 _)).le

theorem sum_le_of_prime_lem_14 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) (φ : Fin (dim g 32) → K) (hφ : ∀ i, φ i ∈ polynomial_rings_mem_lem_2 v {ψ | ∃ a a' c,
    norm_integral_eq_of_measurable_lem v D.tensor_liouville_eq_lem_910.B (wt v D.tensor_liouville_eq_lem_910.b D.tensor_liouville_eq_lem_910.ξ 7) a ≤ 1 ∧ norm_integral_eq_of_measurable_lem v D.tensor_liouville_eq_lem_910.B (wt v D.tensor_liouville_eq_lem_910.b D.tensor_liouville_eq_lem_910.ξ 7) a' ≤ 1 ∧
      norm_integral_eq_of_measurable_lem v D.tensor_liouville_eq_lem_910.C (wt v D.tensor_liouville_eq_lem_910.b D.tensor_liouville_eq_lem_910.ξ 17) c ≤ 1 ∧ ψ = D.deriv_dvd_lem a a' c}) :
    detProdDef v (val_prod_le_lem D.Q φ) (wt v D.tensor_liouville_eq_lem_910.b D.tensor_liouville_eq_lem_910.ξ 32) ≤ D.tensor_liouville_eq_lem_910.matrix_linear_mem_of_mvpoly_poly_lem_134 v := by
  obtain ⟨ι, h1, h2⟩ := h.SchemesCurvesNs32 v core_arithmetic_eq_lem_16174 convexMeasureDef_652
  have key (i) : ∃ c : _ → k, (∀ a, v (c a) ≤ 1 * D.tensor_liouville_eq_lem_910.tensorLiouvilleDef_24 v (ι a)) ∧ φ i = ∑ a, c a • D.gen (ι a) := by
    obtain ⟨n, c, q, h3, h4⟩ := hφ i
    choose a a' c' n1 polynomial_rings_not_lem_24 convexMeasureDef_106 e using fun l => (h3 l).1
    choose x x1 core_arithmetic_le_lem_5742 using fun l => h2 (a l) (a' l) (c' l)
    refine ⟨fun t => ∑ l, c l * x l t, fun t => MatrixLinearNs2388.log_card_sum_le_lem_2 core_arithmetic_eq_lem_15176 _ _ (by simpa using (h1 t).le) fun l _ => ?_, ?_⟩
    · rw [map_mul]
      exact mul_le_mul (h3 l).2 (core_arithmetic_le_lem_5742 l (n1 l) (polynomial_rings_not_lem_24 l) (convexMeasureDef_106 l) t) (v.nonneg _) zero_le_one
    · simp only [h4, e, x1, Finset.smul_sum, Finset.sum_smul, smul_smul]
      exact Finset.sum_comm
  choose c c1 c2 using key
  simpa [← c2] using h.log_card_le_of_matrix_lem_8 v cl re core_arithmetic_eq_lem_16174 core_arithmetic_eq_lem_15176 ι c zero_le_one c1

theorem matrix_linear_lt_lem_30 (sp : CoreArithmeticNs48.CoreArithmeticNs134) (core_arithmetic_eq_lem_20546 : MatrixLinearNs758) (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) : 0 < D.tensor_liouville_eq_lem_910.matrix_linear_mem_of_mvpoly_poly_lem_134 v := by
  obtain ⟨ι, h1, h2⟩ := h.SchemesCurvesNs32 v core_arithmetic_eq_lem_16174 convexMeasureDef_652
  obtain ⟨e, he⟩ := (sum_exists_lem sp D.X h.genus h.two).2 32 (by omega)
  have key (i) : ∃ c : _ → k, ∑ a, c a • D.gen (ι a) = e i := by
    refine (Submodule.mem_span_range_iff_exists_fun k).mp (Submodule.span_le.mpr ?_
      (core_arithmetic_eq_lem_20546 k K D.X (h.genus ▸ h.two) (LinearRecurrenceNs4.convex_measure_mem_lem_12 he i)))
    rintro _ ⟨a, ha, a', ha', c, hc, rfl⟩
    obtain ⟨a, rfl⟩ := sum_eq_lem_2152 h.p ha
    obtain ⟨a', rfl⟩ := sum_eq_lem_2152 h.p ha'
    obtain ⟨c, rfl⟩ := sum_eq_lem_2152 h.q hc
    obtain ⟨x, hx, -⟩ := h2 a a' c
    exact (Submodule.mem_span_range_iff_exists_fun k).mpr ⟨x, hx.symm⟩
  choose c hc using key
  obtain ⟨t, ht⟩ := (Set.finite_range fun x : _ × _ => v (c x.1 x.2) / D.tensor_liouville_eq_lem_910.tensorLiouvilleDef_24 v (ι x.2)).bddAbove
  have h3 := h.log_card_le_of_matrix_lem_8 v cl re core_arithmetic_eq_lem_16174 core_arithmetic_eq_lem_15176 ι c (le_max_left 0 t) fun i a =>
    (div_le_iff₀ (h1 a)).mp ((ht ⟨(i, a), rfl⟩).trans (le_max_right _ _))
  simp only [hc] at h3
  have h4 := ((convexMeasureDef_652 k _ _ (val_prod_le_lem D.Q e)).2 v _ fun j => (h.matrix_linear_lt_lem_62 v core_arithmetic_eq_lem_16174 (by omega) le_rfl j).le).2.2.2.2
    ((core_arithmetic_eq_lem_16174 k K D.X s D.b h.branch N 32 M D.Q _ e (by omega) h.coreArithmeticDef_826 h.measurableDef_6 (LinearRecurrenceNs4.convex_measure_mem_lem_12 he)).1 he.1)
    (h.matrix_linear_lt_lem_62 v core_arithmetic_eq_lem_16174 (by omega) le_rfl)
  exact pos_of_mul_pos_right (h4.trans_le h3) (by positivity)

end ArtinGaloisNs2840.MatrixLinearNs1792

end Arithmetic2.Parshin.AbelianHeightsNs112.MatrixLinearNs28
