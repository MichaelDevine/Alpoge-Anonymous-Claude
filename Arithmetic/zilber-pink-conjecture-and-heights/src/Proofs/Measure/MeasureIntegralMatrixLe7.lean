module
public import Proofs.Matrix.MatrixIdealAlgHom
public import Proofs.Measure.MeasureIntegralPoly7
public import Proofs.Measure.MeasurePolyMatrix14
public import Proofs.Measure.MeasureIntegrableIntegral112
public import Proofs.Metric.DistNnrealFinsetLe15
public import Proofs.Metric.DistNnreal6

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
open MeasureTheory
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 aux_sym_10033

namespace AuxNs281
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : AuxNs281 𝔽 O M P 𝔓)

theorem integral_dist_le_lem_9 {k : ℕ} (D : AuxStruct29 M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) {s t : O}
    (hst : s ≠ t) (hP : s - t ∈ 𝔓) (ht : D.aux_sym_10349 (algebraMap O 𝔽 t, 1)) :
    dist (B.aux_sym_195.aux_sym_344 ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 (algebraMap O 𝔽 t, 1)).aux_sym_2728))
        (B.aux_sym_195.aux_sym_344 ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 (algebraMap O 𝔽 s, 1)).aux_sym_2728)) ^ 2 ≤
      4 * R₀ + 2 * (∫ a, B.iInfDef_5 (D.aux_sym_228.step a) s (2 * ((R₀ + 1 : ℕ) : ℝ))) / k := by
  have hm : M.aux_sym_127 = 1 := B.aux_sym_1852
  have hm' : aux_sym_127 (M.Sub Unit) = 1 := B.aux_sym_195.aux_sym_1852
  have h_step_17142 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h_step_12211 : ((k : ℝ≥0)) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have aux_sym_8999 : ((k : ℝ≥0)⁻¹) ≠ 0 := inv_ne_zero h_step_12211
  have ht' : (algebraMap O 𝔽 t, (1 : 𝔽)) ≠ 0 := by simp
  have hs' : (algebraMap O 𝔽 s, (1 : 𝔽)) ≠ 0 := by simp
  have hz : AuxNs2652 (aux_decl_664 (R₀ + 1) ((k : ℝ≥0)⁻¹ • D.aux_sym_228.aux_sym_347 (algebraMap O 𝔽 t, 1))) (R₀ + 1) :=
    aux_lem_6400 (R₀ + 1) _
  have htc := B.integral_le_lem_16 D.aux_sym_228 hst hP hz
  rw [D.sum_eq_lem_765 hs'] at htc
  have aux_sym_6395 : (toF (auxDef_653 t) : Matrix (Fin 2) (Fin 2) 𝔽).det ≠ 0 := by
    simp [toF, auxDef_653, Matrix.det_fin_two]
  have h_step_16059 : (-(toF (auxDef_653 t) : Matrix (Fin 2) (Fin 2) 𝔽) 0 1, (toF (auxDef_653 t) : Matrix (Fin 2) (Fin 2) 𝔽) 0 0) =
      (algebraMap O 𝔽 t, (1 : 𝔽)) := by
    simp [toF, auxDef_653]
  have hoff : D.aux_sym_10349 (-(toF (auxDef_653 t) : Matrix (Fin 2) (Fin 2) 𝔽) 0 1,
      (toF (auxDef_653 t) : Matrix (Fin 2) (Fin 2) 𝔽) 0 0) := by rw [h_step_16059]; exact ht
  have hct := aux_sym_10033.aux_sym_1771 hm D hk (toF (auxDef_653 t)) aux_sym_6395 hoff (k : ℝ≥0) (by simp) h_step_12211 _ (R₀ + 1) hz
  dsimp only at hct
  rw [h_step_16059, ← D.aux_eq_lem_13012 ht] at hct
  have aux_sym_1417 := aux_le_lem_7025 hm D ht'
  have h_step_44515 := aux_eq_lem_10444 hm D hs' ht'
  have aux_sym_9320 := D.aux_lem_3719 ht'
  generalize D.aux_sym_228.aux_sym_347 (algebraMap O 𝔽 t, 1) = aux_sym_4554 at hz htc hct aux_sym_1417 h_step_44515 aux_sym_9320 ⊢
  generalize D.aux_sym_228.aux_sym_347 (algebraMap O 𝔽 s, 1) = aux_sym_4240 at htc h_step_44515 ⊢
  generalize h_step_4499 : aux_decl_664 (R₀ + 1) ((k : ℝ≥0)⁻¹ • aux_sym_4554) = z at hz htc hct
  generalize h_step_23368 : (∫ a, B.iInfDef_5 (D.aux_sym_228.step a) s (2 * ((R₀ + 1 : ℕ) : ℝ))) = I at htc ⊢
  set v := B.aux_sym_195 with aux_sym_6589
  have h_step_24425 : ((k : ℝ≥0)⁻¹ • aux_sym_4554.aux_sym_2728).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, aux_sym_6440.aux_eq_zero_lem_991 hm', mul_zero]
  have h_step_13500 : ((k : ℝ≥0)⁻¹ • aux_sym_4240.aux_sym_2728).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, aux_sym_6440.aux_eq_zero_lem_991 hm', mul_zero]
  have hδ : dist z.aux_sym_2728 ((k : ℝ≥0)⁻¹ • aux_sym_4554.aux_sym_2728) ≤ 1 := by
    rw [← eq_of_nnreal_lem_392 aux_sym_8999 aux_sym_4554, ← h_step_4499]
    exact (aux_sym_6440.dist_le_lem_184 hm' _ _).trans (dist_le_lem_372 hm (by omega) aux_sym_9320 (aux_le_lem_4562 D hR))
  have aux_sym_6035 : 0 ≤ dist z.aux_sym_2728 ((k : ℝ≥0)⁻¹ • aux_sym_4554.aux_sym_2728) := dist_nonneg
  have hr : aux_sym_2804 ((k : ℝ≥0)⁻¹ • aux_sym_4554.aux_sym_2728) * k = aux_sym_2804 aux_sym_4554.aux_sym_2728 := by
    rw [aux_eq_lem_14871]; push_cast; field_simp
  have hrs : aux_sym_2804 ((k : ℝ≥0)⁻¹ • aux_sym_4240.aux_sym_2728) = aux_sym_2804 ((k : ℝ≥0)⁻¹ • aux_sym_4554.aux_sym_2728) := by
    rw [aux_eq_lem_14871, aux_eq_lem_14871, h_step_44515]
  have hr0 : 0 ≤ aux_sym_2804 ((k : ℝ≥0)⁻¹ • aux_sym_4554.aux_sym_2728) := aux_sym_6881 _
  have hrR : aux_sym_2804 ((k : ℝ≥0)⁻¹ • aux_sym_4554.aux_sym_2728) ≤ R₀ := by
    have h2 : (D.aux_sym_5734 : ℝ) ≤ k * R₀ := by exact_mod_cast aux_le_lem_4562 D hR
    nlinarith
  generalize h_step_19755 : aux_sym_2804 ((k : ℝ≥0)⁻¹ • aux_sym_4554.aux_sym_2728) = r at hr hrs hr0 hrR
  have aux_sym_6793 : (k : ℝ) * r ^ 2 - dist z.aux_sym_2728 ((k : ℝ≥0)⁻¹ • aux_sym_4554.aux_sym_2728) * ((k : ℝ) * r) - I ≤ v.b aux_sym_4240 (v.aux_sym_344 z) := by
    rw [← hr] at hct
    push_cast at hct
    have e : (r * k) ^ 2 / k = k * r ^ 2 := by field_simp
    nlinarith [hct, htc, e]
  have hb : ∀ n, v.b ((k : ℝ≥0)⁻¹ • aux_sym_4240.aux_sym_2728) n = (k : ℝ)⁻¹ * v.b aux_sym_4240 n := by
    intro n
    rw [← eq_of_nnreal_lem_392 aux_sym_8999 aux_sym_4240]
    show v.b (((k : ℝ≥0)⁻¹ • aux_sym_4240).aux_sym_366 (-((k : ℝ≥0)⁻¹ • aux_sym_4240).aux_sym_181)) n = _
    rw [v.aux_sym_1544]
    push_cast
    rfl
  have aux_sym_4295 : r ^ 2 - dist z.aux_sym_2728 ((k : ℝ≥0)⁻¹ • aux_sym_4554.aux_sym_2728) * r - I / k ≤
      v.b ((k : ℝ≥0)⁻¹ • aux_sym_4240.aux_sym_2728) (v.aux_sym_344 z) := by
    rw [hb]
    have : r ^ 2 - dist z.aux_sym_2728 ((k : ℝ≥0)⁻¹ • aux_sym_4554.aux_sym_2728) * r - I / k =
        (k : ℝ)⁻¹ * ((k : ℝ) * r ^ 2 - dist z.aux_sym_2728 ((k : ℝ≥0)⁻¹ • aux_sym_4554.aux_sym_2728) * ((k : ℝ) * r) - I) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left aux_sym_6793 (inv_nonneg.2 h_step_17142.le)
  have h_step_27208 : v.aux_sym_10069 (v.aux_sym_344 z) = 0 := (v.dist_nnreal_eq_zero_lem z z).2.1
  have hvt : v.aux_sym_10069 (v.aux_sym_344 ((k : ℝ≥0)⁻¹ • aux_sym_4554.aux_sym_2728)) = 0 := (v.dist_nnreal_eq_zero_lem ((k : ℝ≥0)⁻¹ • aux_sym_4554.aux_sym_2728) 0).2.1
  have hν : dist (v.aux_sym_344 z) (v.aux_sym_344 ((k : ℝ≥0)⁻¹ • aux_sym_4554.aux_sym_2728)) ≤ dist z.aux_sym_2728 ((k : ℝ≥0)⁻¹ • aux_sym_4554.aux_sym_2728) := by
    have := (v.dist_nnreal_eq_zero_lem z ((k : ℝ≥0)⁻¹ • aux_sym_4554.aux_sym_2728)).1
    rwa [aux_eq_lem_12444 h_step_24425] at this
  have h_step_3251 : v.b ((k : ℝ≥0)⁻¹ • aux_sym_4240.aux_sym_2728) (v.aux_sym_344 z) - v.b ((k : ℝ≥0)⁻¹ • aux_sym_4240.aux_sym_2728) (v.aux_sym_344 ((k : ℝ≥0)⁻¹ • aux_sym_4554.aux_sym_2728)) ≤
      r * dist z.aux_sym_2728 ((k : ℝ≥0)⁻¹ • aux_sym_4554.aux_sym_2728) := by
    have h := dist_le_lem_36 v h_step_13500 h_step_27208 hvt
    rw [hrs] at h
    calc _ ≤ |v.b ((k : ℝ≥0)⁻¹ • aux_sym_4240.aux_sym_2728) (v.aux_sym_344 z) - v.b ((k : ℝ≥0)⁻¹ • aux_sym_4240.aux_sym_2728) (v.aux_sym_344 ((k : ℝ≥0)⁻¹ • aux_sym_4554.aux_sym_2728))| :=
          le_abs_self _
      _ ≤ r * dist (v.aux_sym_344 z) (v.aux_sym_344 ((k : ℝ≥0)⁻¹ • aux_sym_4554.aux_sym_2728)) := h
      _ ≤ r * dist z.aux_sym_2728 ((k : ℝ≥0)⁻¹ • aux_sym_4554.aux_sym_2728) := mul_le_mul_of_nonneg_left hν hr0
  have h_step_32319 := (v.dist_eq_zero_lem_4 ((k : ℝ≥0)⁻¹ • aux_sym_4240.aux_sym_2728) ((k : ℝ≥0)⁻¹ • aux_sym_4240.aux_sym_2728)).2 _ hvt
  rw [v.dist_eq_lem_21, aux_eq_lem_12444 h_step_24425, aux_eq_lem_12444 h_step_13500, hrs, h_step_19755] at h_step_32319
  have hδr : dist z.aux_sym_2728 ((k : ℝ≥0)⁻¹ • aux_sym_4554.aux_sym_2728) * r ≤ R₀ := by nlinarith
  have e2 : 2 * I / k = 2 * (I / k) := by ring
  rw [e2]
  nlinarith [aux_sym_4295, h_step_3251, h_step_32319, hδr]

end AuxNs281
end aux_sym_9833.Field
