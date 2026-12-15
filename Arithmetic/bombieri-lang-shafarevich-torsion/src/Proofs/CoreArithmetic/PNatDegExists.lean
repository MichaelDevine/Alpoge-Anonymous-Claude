import Proofs.CombinatoricsGraph.CoreArithmeticNs1418Const

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418.P
open MatrixLinearNs2372 Matrix Complex
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 complexAnalyticDef_106 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080)
variable {g : ℕ}

theorem MatrixLinearNs1324.nat_deg_exists_lem_2 {M : ℕ} (h : MatrixLinearNs1324 g M) : 0 < M := lt_of_lt_of_le (Nat.two_pow_pos _) h.1
theorem MatrixLinearNs1324.IsCoreArithmeticEqPred2 {M : ℕ} (h : MatrixLinearNs1324 g M) : 2 ∣ M := dvd_trans ⟨2, rfl⟩ h.2

theorem card_prod_ne_zero_lem (core_arithmetic_iff_lem_726 : IsConvexLtPred) (matrix_linear_mem_lem_244 : IsSumExistsPred40) (core_arithmetic_ne_zero_lem_612 : IsSumExistsPred62) {M : ℕ} (hM : MatrixLinearNs1324 g M) (c : MatrixLinearNs1568 g M) :
    ∃ z : (MatrixLinearNs1568 g M × MatrixLinearNs1568 g M × MatrixLinearNs1568 g M) × (Fin 4 → MatrixLinearNs1568 g M) → ℂ, ∀ v ∈ ArtinGaloisNs2080 g, ∀ s t : MatrixLinearNs774 g,
      sumDef_210 M c (complexAnalyticDef_58 s) v * CoreArithmeticNs1748 M 0 0 (complexAnalyticDef_58 t) v * CoreArithmeticNs1748 M 0 (fun i => c i) 1 v * MatrixLinearNs2180 M v =
      ∑ d, z d * (sumDef_210 M (d.2 0) (complexAnalyticDef_58 ((1 / 2 : ℂ) • (s + t))) v * sumDef_210 M (d.2 1) (complexAnalyticDef_58 ((1 / 2 : ℂ) • (s + t))) v *
        (sumDef_210 M (d.2 2) (complexAnalyticDef_58 ((1 / 2 : ℂ) • (s - t))) v * sumDef_210 M (d.2 3) (complexAnalyticDef_58 ((1 / 2 : ℂ) • (s - t))) v)) := by
  obtain ⟨z0, p0, h0⟩ := matrix_linear_mem_lem_244 g M 0 0 hM.nat_deg_exists_lem_2 hM.IsCoreArithmeticEqPred2
  obtain ⟨matrix_linear_mem_lem_1776, p1, h1⟩ := matrix_linear_mem_lem_244 g M 0 (fun i => c i) hM.nat_deg_exists_lem_2 hM.IsCoreArithmeticEqPred2
  have : ∀ a : MatrixLinearNs1568 g M × MatrixLinearNs1568 g M × MatrixLinearNs1568 g M, ∃ Z : (Fin 4 → MatrixLinearNs1568 g M) → ℂ, ∀ v ∈ ArtinGaloisNs2080 g, ∀ s t : MatrixLinearNs774 g,
      sumDef_210 M c (complexAnalyticDef_58 s) v * (z0 a.1 * sumDef_210 M a.1 (complexAnalyticDef_58 t) v) * (matrix_linear_mem_lem_1776 a.2.1 * sumDef_210 M a.2.1 1 v) * (z0 a.2.2 * sumDef_210 M a.2.2 1 v) =
      ∑ d, Z d * (sumDef_210 M (d 0) (complexAnalyticDef_58 ((1 / 2 : ℂ) • (s + t))) v * sumDef_210 M (d 1) (complexAnalyticDef_58 ((1 / 2 : ℂ) • (s + t))) v *
        (sumDef_210 M (d 2) (complexAnalyticDef_58 ((1 / 2 : ℂ) • (s - t))) v * sumDef_210 M (d 3) (complexAnalyticDef_58 ((1 / 2 : ℂ) • (s - t))) v)) := by
    rintro ⟨a, b, e⟩
    by_cases h : z0 a * matrix_linear_mem_lem_1776 b * z0 e = 0
    · refine ⟨0, fun v _ s t => ?_⟩
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      linear_combination sumDef_210 M c (complexAnalyticDef_58 s) v * sumDef_210 M a (complexAnalyticDef_58 t) v * sumDef_210 M b 1 v * sumDef_210 M e 1 v * h
    · simp only [mul_eq_zero, not_or] at h
      obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := core_arithmetic_ne_zero_lem_612 g M ![c, a, b, e] hM.nat_deg_exists_lem_2 hM.IsCoreArithmeticEqPred2 fun i => by
        have linear_recurrence_eq_lem_486 := p0 a h.1.1 i
        have linear_recurrence_eq_lem_500 := p1 b h.1.2 i
        have linear_recurrence_eq_lem_320 := p0 e h.2 i
        simp only [Fin.sum_univ_four, Pi.zero_apply] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_320 ⊢
        show 2 ∣ (c i : ℕ) + a i + b i + e i
        omega
      refine ⟨fun d => z0 a * matrix_linear_mem_lem_1776 b * z0 e * Z d, fun v core_arithmetic_eq_lem_15176 s t => ?_⟩
      have k : sumDef_210 M c (complexAnalyticDef_58 s) v * sumDef_210 M a (complexAnalyticDef_58 t) v * sumDef_210 M b 1 v * sumDef_210 M e 1 v = _ := IsConvexMeasureExistsPred82 v core_arithmetic_eq_lem_15176 s t
      simp only [mul_assoc (z0 a * matrix_linear_mem_lem_1776 b * z0 e), ← Finset.mul_sum]
      rw [← k]; ring
  choose Z IsConvexMeasureExistsPred82 using this
  refine ⟨fun d => Z d.1 d.2, fun v core_arithmetic_eq_lem_15176 s t => ?_⟩
  rw [Fintype.sum_prod_type, MatrixLinearNs2180, h0 _ (combinatorics_graph_eq_lem_3748 core_arithmetic_iff_lem_726 t) v core_arithmetic_eq_lem_15176, h1 _ (combinatorics_graph_eq_lem_4232 core_arithmetic_iff_lem_726) v core_arithmetic_eq_lem_15176, h0 _ (combinatorics_graph_eq_lem_4232 core_arithmetic_iff_lem_726) v core_arithmetic_eq_lem_15176]
  simp only [← IsConvexMeasureExistsPred82 _ v core_arithmetic_eq_lem_15176 s t, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

variable (M : ℕ)
def coreArithmeticDef_2608 (w : MatrixLinearNs774 g) (v : complexAnalyticDef_90 g) (u : MatrixLinearNs774 g) : ℂ := u ⬝ᵥ (complexAnalyticDef_78 M v)⁻¹ *ᵥ w
def abs_prod_le_lem (w : MatrixLinearNs774 g) (v : complexAnalyticDef_90 g) : ℂ := w ⬝ᵥ complexAnalyticDef_2 M v *ᵥ w
def coreArithmeticDef_1900 (μ : (MatrixLinearNs774 g → ℂ) → complexAnalyticDef_90 g → ℂ) (w : MatrixLinearNs774 g) (v : complexAnalyticDef_90 g) : ℕ → ℂ → ℂ := absDef_14 (abs_prod_le_lem M w v) (MatrixLinearNs2180 M v) fun k x =>
  μ (fun u => (u ⬝ᵥ (complexAnalyticDef_78 M v)⁻¹ *ᵥ w) ^ k * exp (u ⬝ᵥ x • (complexAnalyticDef_78 M v)⁻¹ *ᵥ w)) v
def MatrixLinearNs2648 (w : MatrixLinearNs774 g) (v : complexAnalyticDef_90 g) : ℕ → MatrixLinearNs774 g → ℂ
  | 0 => 1
  | 1 => coreArithmeticDef_2608 M w v
  | 2 => fun u => coreArithmeticDef_2608 M w v u ^ 2 - abs_prod_le_lem M w v * 1
  | 3 => fun u => coreArithmeticDef_2608 M w v u ^ 3 - 3 * abs_prod_le_lem M w v * coreArithmeticDef_2608 M w v u
  | _ + 4 => fun u => coreArithmeticDef_2608 M w v u ^ 4 - 6 * abs_prod_le_lem M w v * coreArithmeticDef_2608 M w v u ^ 2 + 3 * abs_prod_le_lem M w v ^ 2 * 1
variable {M}
theorem abs_eq_lem_968 (core_arithmetic_iff_lem_726 : IsConvexLtPred) (w : MatrixLinearNs774 g) (v : complexAnalyticDef_90 g) : ∀ k, ConvexMeasureDynNs (MatrixLinearNs2648 M w v k)
  | 0 => combinatorics_graph_eq_lem_4232 core_arithmetic_iff_lem_726
  | 1 => combinatorics_graph_eq_lem_1172 core_arithmetic_iff_lem_726 _
  | 2 => combinatorics_graph_eq_lem_5612 core_arithmetic_iff_lem_726 (sum_mem_lem_146 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_1172 core_arithmetic_iff_lem_726 _) 2) (combinatorics_graph_eq_lem_4928 core_arithmetic_iff_lem_726 _)
  | 3 => combinatorics_graph_eq_lem_5612 core_arithmetic_iff_lem_726 (sum_mem_lem_146 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_1172 core_arithmetic_iff_lem_726 _) 3) (combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_4928 core_arithmetic_iff_lem_726 _) (combinatorics_graph_eq_lem_1172 core_arithmetic_iff_lem_726 _))
  | _ + 4 => combinatorics_graph_eq_lem_3012 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_5612 core_arithmetic_iff_lem_726 (sum_mem_lem_146 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_1172 core_arithmetic_iff_lem_726 _) 4) (combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_4928 core_arithmetic_iff_lem_726 _) (sum_mem_lem_146 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_1172 core_arithmetic_iff_lem_726 _) 2)))
      (combinatorics_graph_eq_lem_4928 core_arithmetic_iff_lem_726 _)

theorem core_arithmetic_eq_lem_618 (core_arithmetic_iff_lem_726 : IsConvexLtPred) {μ : (MatrixLinearNs774 g → ℂ) → complexAnalyticDef_90 g → ℂ} (hμ : CombinatoricsGraphNs120 μ) (w : MatrixLinearNs774 g) {v : complexAnalyticDef_90 g} (core_arithmetic_eq_lem_15176 : v ∈ ArtinGaloisNs2080 g) (k : ℕ)
    (hk : k < 5) : coreArithmeticDef_1900 M μ w v k 0 = μ (MatrixLinearNs2648 M w v k) v / MatrixLinearNs2180 M v := by
  have y : ConvexMeasureDynNs (coreArithmeticDef_2608 M w v) := combinatorics_graph_eq_lem_1172 core_arithmetic_iff_lem_726 _
  have c := fun z => combinatorics_graph_eq_lem_4928 (g := g) core_arithmetic_iff_lem_726 z
  have o : μ (fun _ => 1) v = μ 1 v := rfl
  interval_cases k
  · simp [coreArithmeticDef_1900, absDef_14, MatrixLinearNs2648, o]
  · simp only [coreArithmeticDef_1900, absDef_14, MatrixLinearNs2648]; simp; rfl
  · simp only [MatrixLinearNs2648]
    rw [hμ.sub' core_arithmetic_iff_lem_726 core_arithmetic_eq_lem_15176 (sum_mem_lem_146 core_arithmetic_iff_lem_726 y 2) (c _), hμ.matrix_det_eq_zero_lem_2]
    simp only [coreArithmeticDef_1900, absDef_14, coreArithmeticDef_2608]; simp [sub_eq_add_neg]
  · simp only [MatrixLinearNs2648]
    rw [hμ.sub' core_arithmetic_iff_lem_726 core_arithmetic_eq_lem_15176 (sum_mem_lem_146 core_arithmetic_iff_lem_726 y 3) (combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (c _) y), hμ.matrix_det_eq_zero_lem_2]
    simp only [coreArithmeticDef_1900, absDef_14]; simp [sub_eq_add_neg]; rfl
  · simp only [MatrixLinearNs2648]
    rw [hμ.add' core_arithmetic_eq_lem_15176 (combinatorics_graph_eq_lem_5612 core_arithmetic_iff_lem_726 (sum_mem_lem_146 core_arithmetic_iff_lem_726 y 4) (combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (c _) (sum_mem_lem_146 core_arithmetic_iff_lem_726 y 2))) (c _),
      hμ.sub' core_arithmetic_iff_lem_726 core_arithmetic_eq_lem_15176 (sum_mem_lem_146 core_arithmetic_iff_lem_726 y 4) (combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (c _) (sum_mem_lem_146 core_arithmetic_iff_lem_726 y 2)), hμ.matrix_det_eq_zero_lem_2, hμ.matrix_det_eq_zero_lem_2]
    simp only [coreArithmeticDef_1900, absDef_14, coreArithmeticDef_2608]; simp [sub_eq_add_neg]

theorem sum_ne_zero_lem_56 (w : MatrixLinearNs774 g) (v : complexAnalyticDef_90 g) (u : MatrixLinearNs774 g) : coreArithmeticDef_2608 M w v u = ∑ i, w i * complexAnalyticDef_140 M v i u := by
  rw [coreArithmeticDef_2608, dotProduct_mulVec, dotProduct_comm]; rfl

theorem core_arithmetic_ne_zero_lem_236 (sum_eq_lem_1098 : IsDetNeZeroPred8) (hM : MatrixLinearNs1324 g M) {v : complexAnalyticDef_90 g} (core_arithmetic_eq_lem_15176 : v ∈ ConvexMeasureNs1340 g) (c : artinGaloisDef_1040 g → ℕ) : CoreArithmeticNs1748 M 0 c 1 v ≠ 0 := by
  simpa [complexAnalyticDef_42] using ((sum_eq_lem_1098 g M hM).2.2 v core_arithmetic_eq_lem_15176).1 none none c

theorem core_arithmetic_eq_zero_lem_288 (core_arithmetic_iff_lem_726 : IsConvexLtPred) (sum_eq_lem_1098 : IsDetNeZeroPred8) (hM : MatrixLinearNs1324 g M) (w : MatrixLinearNs774 g) {v : complexAnalyticDef_90 g} (core_arithmetic_eq_lem_15176 : v ∈ ConvexMeasureNs1340 g) :
    CoreArithmeticNs1748 M 0 0 (MatrixLinearNs2648 M w v 2) v = 0 := by
  have hH := combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 core_arithmetic_eq_lem_15176
  have f := combinatorics_graph_lt_lem_464 core_arithmetic_iff_lem_726 hM 0 0
  have h0 : MatrixLinearNs2180 M v ≠ 0 := core_arithmetic_ne_zero_lem_236 sum_eq_lem_1098 hM core_arithmetic_eq_lem_15176 0
  set W := (complexAnalyticDef_78 M v)⁻¹ *ᵥ w with hW
  have e1 : (fun u => coreArithmeticDef_2608 M w v u ^ 2) = fun u : MatrixLinearNs774 g => ∑ p : Fin g × Fin g, W p.1 * W p.2 * (u p.1 * u p.2) := by
    funext u
    rw [coreArithmeticDef_2608, ← hW, sq, dotProduct, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : abs_prod_le_lem M w v = W ⬝ᵥ complexAnalyticDef_6 M v *ᵥ W := by
    rw [abs_prod_le_lem, complexAnalyticDef_2, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec w, vecMul_transpose]
  simp only [MatrixLinearNs2648]
  rw [f.sub' core_arithmetic_iff_lem_726 hH (sum_mem_lem_146 core_arithmetic_iff_lem_726 (show ConvexMeasureDynNs (coreArithmeticDef_2608 M w v) from combinatorics_graph_eq_lem_1172 core_arithmetic_iff_lem_726 _) 2) (combinatorics_graph_eq_lem_4928 core_arithmetic_iff_lem_726 _), f.matrix_det_eq_zero_lem_2, e1,
    f.core_arithmetic_prop_lem_8 core_arithmetic_iff_lem_726 hH _ (fun p : Fin g × Fin g => W p.1 * W p.2) fun p => combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_370 core_arithmetic_iff_lem_726 p.1) (combinatorics_graph_eq_lem_370 core_arithmetic_iff_lem_726 p.2), e2, sub_eq_zero, Fintype.sum_prod_type]
  show _ = _ * MatrixLinearNs2180 M v
  simp only [dotProduct, mulVec, complexAnalyticDef_6, of_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by field_simp

theorem core_arithmetic_eq_lem_12798 (core_arithmetic_iff_lem_726 : IsConvexLtPred) (matrix_linear_mem_lem_244 : IsSumExistsPred40) (core_arithmetic_ne_zero_lem_612 : IsSumExistsPred62) (sum_eq_lem_1098 : IsDetNeZeroPred8) (hM : MatrixLinearNs1324 g M) (w : MatrixLinearNs774 g) (c : MatrixLinearNs1568 g M) (k : ℕ) (hk : k < 5) :
    CoreArithmeticNs226 (absDef_232 M) 90 fun v => sumDef_210 M c (MatrixLinearNs2648 M w v k) v / MatrixLinearNs2180 M v := by
  let a : MatrixLinearNs1568 g M → ℕ → complexAnalyticDef_90 g → ℂ := fun c k v => coreArithmeticDef_1900 M (sumDef_210 M c) w v k 0
  have matrix_linear_eq_lem_13958 : ∀ c k, k < 5 → ∀ v ∈ ConvexMeasureNs1340 g, a c k v = sumDef_210 M c (MatrixLinearNs2648 M w v k) v / MatrixLinearNs2180 M v := fun c k hk v core_arithmetic_eq_lem_15176 =>
    core_arithmetic_eq_lem_618 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_1808 core_arithmetic_iff_lem_726 M c) w (combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 core_arithmetic_eq_lem_15176) k hk
  have a0 : ∀ c, CoreArithmeticNs226 (absDef_232 M) 1 (a c 0) := fun c => (CoreArithmeticNs226.polynomialRingsDef_42 (φ := absDef_232 M) (Sum.inl c)).congr fun v core_arithmetic_eq_lem_15176 => matrix_linear_eq_lem_13958 c 0 (by norm_num) v core_arithmetic_eq_lem_15176
  have a1 : ∀ c, CoreArithmeticNs226 (absDef_232 M) 1 (a c 1) := fun c =>
    (CoreArithmeticNs226.core_arithmetic_prop_lem_8 Finset.univ fun i => (CoreArithmeticNs226.polynomialRingsDef_42 (φ := absDef_232 M) (.inr (.inl (c, i)))).matrix_det_eq_zero_lem_2 (w i)).congr fun v core_arithmetic_eq_lem_15176 => by
      rw [matrix_linear_eq_lem_13958 c 1 (by norm_num) v core_arithmetic_eq_lem_15176, MatrixLinearNs2648, funext (sum_ne_zero_lem_56 w v), (combinatorics_graph_eq_lem_1808 core_arithmetic_iff_lem_726 M c).core_arithmetic_prop_lem_8 core_arithmetic_iff_lem_726 (combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 core_arithmetic_eq_lem_15176) _ _ (combinatorics_graph_mem_lem_26 core_arithmetic_iff_lem_726 M v),
        Finset.sum_div]
      simp only [absDef_232, mul_div_assoc]
  have K : ∀ c, ∃ z : (MatrixLinearNs1568 g M × MatrixLinearNs1568 g M × MatrixLinearNs1568 g M) × (Fin 4 → MatrixLinearNs1568 g M) → ℂ, ∀ v ∈ ConvexMeasureNs1340 g,
      let G := fun (d : _ × (Fin 4 → MatrixLinearNs1568 g M)) k => card_abs_prod_le_lem (coreArithmeticDef_1900 M (sumDef_210 M (d.2 0)) w v) (coreArithmeticDef_1900 M (sumDef_210 M (d.2 1)) w v) k 0
      let G' := fun (d : _ × (Fin 4 → MatrixLinearNs1568 g M)) k => card_abs_prod_le_lem (coreArithmeticDef_1900 M (sumDef_210 M (d.2 2)) w v) (coreArithmeticDef_1900 M (sumDef_210 M (d.2 3)) w v) k 0
      let r := absDef_232 M (.inr (.inr ((none, none), c))) v
      a c 2 v = (∑ d, z d * (G d 1 * G' d 1)) * r ∧ a c 3 v = (∑ d, z d * (1 / 2 * (G d 2 * G' d 1 + G d 1 * G' d 2))) * r ∧
        a c 4 v = (∑ d, z d * (1 / 4 * (G d 3 * G' d 1 + 2 * (G d 2 * G' d 2) + G d 1 * G' d 3))) * r := by
    intro c
    obtain ⟨z, hz⟩ := card_prod_ne_zero_lem core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 core_arithmetic_ne_zero_lem_612 hM c
    refine ⟨z, fun v core_arithmetic_eq_lem_15176 => ?_⟩
    have hH := combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 core_arithmetic_eq_lem_15176
    have h0 : MatrixLinearNs2180 M v ≠ 0 := core_arithmetic_ne_zero_lem_236 sum_eq_lem_1098 hM core_arithmetic_eq_lem_15176 0
    have h1 := core_arithmetic_ne_zero_lem_236 sum_eq_lem_1098 hM core_arithmetic_eq_lem_15176 fun i => c i
    have ch : ∀ {μ}, CombinatoricsGraphNs120 μ → CoreArithmeticNs812 (coreArithmeticDef_1900 M μ w v) 4 := fun f => CoreArithmeticNs812.absDef_14 _ _ fun k x => f.gen _ k v hH x
    have convexMeasureDef_830 := fun c => ch (combinatorics_graph_eq_lem_1808 core_arithmetic_iff_lem_726 M c)
    obtain ⟨linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := sum_eq_lem_20 z (CoreArithmeticNs1748 M 0 (fun i => c i) 1 v / MatrixLinearNs2180 M v) (convexMeasureDef_830 c) (ch (combinatorics_graph_lt_lem_464 core_arithmetic_iff_lem_726 hM 0 0))
      (fun d => (convexMeasureDef_830 (d.2 0)).card_abs_prod_le_lem (convexMeasureDef_830 (d.2 1))) (fun d => (convexMeasureDef_830 (d.2 2)).card_abs_prod_le_lem (convexMeasureDef_830 (d.2 3)))
      (by rw [core_arithmetic_eq_lem_618 core_arithmetic_iff_lem_726 (combinatorics_graph_lt_lem_464 core_arithmetic_iff_lem_726 hM 0 0) w hH 0 (by norm_num)]; exact div_self h0)
      (by rw [core_arithmetic_eq_lem_618 core_arithmetic_iff_lem_726 (combinatorics_graph_lt_lem_464 core_arithmetic_iff_lem_726 hM 0 0) w hH 2 (by norm_num), core_arithmetic_eq_zero_lem_288 core_arithmetic_iff_lem_726 sum_eq_lem_1098 hM w core_arithmetic_eq_lem_15176, zero_div]) fun s t => by
        have q := hz v hH (s • (complexAnalyticDef_78 M v)⁻¹ *ᵥ w) (t • (complexAnalyticDef_78 M v)⁻¹ *ᵥ w)
        rw [← add_smul, ← sub_smul, smul_smul, smul_smul, show 1 / 2 * (s + t) = (s + t) / 2 by ring,
          show 1 / 2 * (s - t) = (s + -1 * t) / 2 by ring] at q
        have ge : exp (-abs_prod_le_lem M w v * s ^ 2 / 2) * exp (-abs_prod_le_lem M w v * t ^ 2 / 2) =
            exp (-abs_prod_le_lem M w v * ((s + t) / 2) ^ 2 / 2) ^ 2 * exp (-abs_prod_le_lem M w v * ((s + -1 * t) / 2) ^ 2 / 2) ^ 2 := by
          simp only [sq (exp _), ← exp_add]; congr 1; ring
        have e0 : ∀ μ x, coreArithmeticDef_1900 M μ w v 0 x = exp (-abs_prod_le_lem M w v * x ^ 2 / 2) * μ (complexAnalyticDef_58 (x • (complexAnalyticDef_78 M v)⁻¹ *ᵥ w)) v / MatrixLinearNs2180 M v :=
          fun μ x => by simp only [coreArithmeticDef_1900, absDef_14, pow_zero, one_mul]; rfl
        simp only [card_abs_prod_le_lem, e0]
        calc _ = exp (-abs_prod_le_lem M w v * s ^ 2 / 2) * exp (-abs_prod_le_lem M w v * t ^ 2 / 2) / MatrixLinearNs2180 M v ^ 4 * (_ * _ * _ * MatrixLinearNs2180 M v) := ?_
          _ = _ := by
            rw [q, ge, Finset.mul_sum]
            exact Finset.sum_congr rfl fun d _ => by ring
        field_simp
    have r : ∀ x y : ℂ, x * (CoreArithmeticNs1748 M 0 (fun i => c i) 1 v / MatrixLinearNs2180 M v) = y → x = y * absDef_232 M (.inr (.inr ((none, none), c))) v := by
      rintro x _ rfl
      simp only [absDef_232, complexAnalyticDef_42, Option.elim, add_zero]
      field_simp
    exact ⟨r _ _ linear_recurrence_eq_lem_500, r _ _ (linear_recurrence_eq_lem_320.trans (Finset.sum_congr rfl fun d _ => by ring)),
      r _ _ (linear_recurrence_eq_lem_844.trans (Finset.sum_congr rfl fun d _ => by ring))⟩
  choose z hz using K
  have g1 := fun c d => ((a1 c).mul (a0 d)).add ((a0 c).mul (a1 d))
  have a2 : ∀ c, CoreArithmeticNs226 (absDef_232 M) 5 (a c 2) := fun c =>
    ((CoreArithmeticNs226.core_arithmetic_prop_lem_8 _ fun d => ((g1 _ _).mul (g1 _ _)).matrix_det_eq_zero_lem_2 (z c d)).mul (CoreArithmeticNs226.polynomialRingsDef_42 _)).congr fun v core_arithmetic_eq_lem_15176 => (hz c v core_arithmetic_eq_lem_15176).1
  have g2 := fun c d => (((a2 c).mul (a0 d)).add (((a1 c).mul (a1 d)).matrix_det_eq_zero_lem_2 2).mono).add ((a0 c).mul (a2 d))
  have a3 : ∀ c, CoreArithmeticNs226 (absDef_232 M) 9 (a c 3) := fun c =>
    ((CoreArithmeticNs226.core_arithmetic_prop_lem_8 _ fun d => ((((g2 _ _).mul (g1 _ _)).add ((g1 _ _).mul (g2 _ _))).matrix_det_eq_zero_lem_2 _).matrix_det_eq_zero_lem_2 (z c d)).mul (CoreArithmeticNs226.polynomialRingsDef_42 _)).congr
      fun v core_arithmetic_eq_lem_15176 => (hz c v core_arithmetic_eq_lem_15176).2.1
  have coreArithmeticDef_2204 := fun c d => ((((a3 c).mul (a0 d)).add (((a2 c).mul (a1 d)).matrix_det_eq_zero_lem_2 3).mono).add
    (((a1 c).mul (a2 d)).matrix_det_eq_zero_lem_2 3).mono).add ((a0 c).mul (a3 d))
  have polynomial_rings_le_lem_1128 : CoreArithmeticNs226 (absDef_232 M) 13 (a c 4) :=
    ((CoreArithmeticNs226.core_arithmetic_prop_lem_8 _ fun d => (((((coreArithmeticDef_2204 _ _).mul (g1 _ _)).add (((g2 _ _).mul (g2 _ _)).matrix_det_eq_zero_lem_2 2)).add
      ((g1 _ _).mul (coreArithmeticDef_2204 _ _))).matrix_det_eq_zero_lem_2 _).matrix_det_eq_zero_lem_2 (z c d)).mul (CoreArithmeticNs226.polynomialRingsDef_42 _)).congr fun v core_arithmetic_eq_lem_15176 => (hz c v core_arithmetic_eq_lem_15176).2.2
  refine CoreArithmeticNs226.congr ?_ fun v core_arithmetic_eq_lem_15176 => (matrix_linear_eq_lem_13958 c k hk v core_arithmetic_eq_lem_15176).symm
  interval_cases k
  exacts [(a0 c).mono, (a1 c).mono, (a2 c).mono, (a3 c).mono, polynomial_rings_le_lem_1128.mono]

theorem sum_lt_lem_180 : IsComplexAnalyticEqPred318 := by
  intro core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 core_arithmetic_ne_zero_lem_612 sum_eq_lem_1098 g M hM c i j k l
  have matrix_linear_eq_of_mvpoly_poly_lem_274 : ∀ (n m : ℕ) (z : Fin n → ℂ) (w : Fin n → MatrixLinearNs774 g) (F : complexAnalyticDef_90 g → MatrixLinearNs774 g → ℂ), m < 5 →
      (∀ v u, F v u = ∑ r, z r * MatrixLinearNs2648 M (w r) v m u) → CoreArithmeticNs226 (absDef_232 M) 90 fun v => sumDef_210 M c (F v) v / MatrixLinearNs2180 M v :=
    fun n m z w F hm e => (CoreArithmeticNs226.core_arithmetic_prop_lem_8 Finset.univ fun r => (core_arithmetic_eq_lem_12798 core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 core_arithmetic_ne_zero_lem_612 sum_eq_lem_1098 hM (w r) c m hm).matrix_det_eq_zero_lem_2 (z r)).congr fun v core_arithmetic_eq_lem_15176 => by
      rw [funext (e v), (combinatorics_graph_eq_lem_1808 core_arithmetic_iff_lem_726 M c).core_arithmetic_prop_lem_8 core_arithmetic_iff_lem_726 (combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 core_arithmetic_eq_lem_15176) _ _ fun r => abs_eq_lem_968 core_arithmetic_iff_lem_726 (w r) v m, Finset.sum_div]
      simp only [mul_div_assoc]
  let e : Fin g → MatrixLinearNs774 g := fun i => Pi.single i 1
  have core_arithmetic_le_lem_1694 : ∀ v i u, u ⬝ᵥ (complexAnalyticDef_78 M v)⁻¹ *ᵥ e i = complexAnalyticDef_140 M v i u := fun v i u => by
    rw [dotProduct_mulVec]; simp [e, complexAnalyticDef_140]
  have h1 : ∀ v i j, e i ⬝ᵥ complexAnalyticDef_2 M v *ᵥ e j = complexAnalyticDef_2 M v i j := fun v i j => by simp [e]
  refine ⟨matrix_linear_eq_of_mvpoly_poly_lem_274 2 2 ![1 / 4, -1 / 4] ![e i + e j, e i - e j] _ (by norm_num) fun v u => ?_,
    matrix_linear_eq_of_mvpoly_poly_lem_274 4 3 ![1 / 24, -1 / 24, -1 / 24, 1 / 24] ![e i + e j + e k, e i + e j - e k, e i - e j + e k, e i - e j - e k] _
      (by norm_num) fun v u => ?_,
    matrix_linear_eq_of_mvpoly_poly_lem_274 8 4 ![1 / 192, -1 / 192, -1 / 192, 1 / 192, -1 / 192, 1 / 192, 1 / 192, -1 / 192]
      ![e i + e j + e k + e l, e i + e j + e k - e l, e i + e j - e k + e l, e i + e j - e k - e l,
        e i - e j + e k + e l, e i - e j + e k - e l, e i - e j - e k + e l, e i - e j - e k - e l] _
      (by norm_num) fun v u => ?_⟩
  all_goals
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cons_val_zero, cons_val_succ, MatrixLinearNs2648, coreArithmeticDef_2608, abs_prod_le_lem, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66, mulVec_add,
      mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, core_arithmetic_le_lem_1694, h1, combinatorics_graph_eq_lem_4488 M v i j, combinatorics_graph_eq_lem_4488 M v i k,
      combinatorics_graph_eq_lem_4488 M v i l, combinatorics_graph_eq_lem_4488 M v j k, combinatorics_graph_eq_lem_4488 M v j l, combinatorics_graph_eq_lem_4488 M v k l]
    ring

end CoreArithmeticNs1418.P
