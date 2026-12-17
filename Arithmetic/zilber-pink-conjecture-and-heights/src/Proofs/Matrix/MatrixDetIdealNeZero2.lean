module
public import Proofs.Measure.MeasureIntegrableIntegral85
public import Proofs.Ideal.IdealRingHomFilterEq
public import Proofs.Measure.MeasurePolyMatrixDefs5
import Proofs.Metric.DistNnrealFinsetLe15
import Proofs.Ideal.IdealRingHomDistEq
import Proofs.Ideal.IdealRingHomNnrealEq
import Proofs.Measure.MeasurePolyMatrixLe10
import Proofs.Measure.MeasurePolyMatrixEq20

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 aux_sym_10033

theorem ne_zero_of_matrix_det_lem_12 {K : Type} [Field K] {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) :
    aux_sym_1536 g ≠ 0 := by
  intro h0
  simp only [aux_sym_1536, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h0
  exact hg (by rw [Matrix.det_fin_two, h0.1, h0.2]; ring)

namespace aux_sym_5890
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : AuxNs281 𝔽 O M P 𝔓} {ι : O →+* aux_sym_7243 P} {R : aux_sym_3844.{0} (aux_sym_7243 P)}
  (Z : aux_sym_5890 B ι R)

theorem dist_nnreal_le_of_matrix_lem {k : ℕ} (D : aux_sym_10033.AuxStruct29 M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀)
    {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1) {x : OnePoint (aux_sym_7243 P)} (hgx : g.map ι = aux_sym_439 x)
    (hoff : D.aux_sym_10349 (aux_sym_1536 (toF g))) {q : ℕ} (hq : 2 * (R₀ + 3) ≤ q) :
    dist (Z.auxDef_6224 ((k : ℝ≥0)⁻¹ • D.aux_sym_228.aux_sym_347 (aux_sym_1536 (toF g)))) ((k : ℝ≥0)⁻¹ • Z.aux_sym_6016 D.aux_sym_228 (aux_sym_1536 (aux_sym_439 x))) ^ 2 ≤
      2 * Z.aux_sym_83 D.aux_sym_228 x q / k := by
  have : Infinite 𝔽 := Infinite.of_injective (Nat.cast : ℕ → 𝔽) Nat.cast_injective
  have h_step_23571 : (toF (𝔽 := 𝔽) g).det ≠ 0 := by
    have h := (algebraMap O 𝔽).map_det g
    rw [hg, map_one] at h
    rw [show toF (𝔽 := 𝔽) g = (algebraMap O 𝔽).mapMatrix g from rfl, ← h]
    exact one_ne_zero
  have hd : (aux_sym_439 x).det ≠ 0 := by rw [det_eq_lem_43]; exact one_ne_zero
  have hp0 : aux_sym_1536 (toF (𝔽 := 𝔽) g) ≠ 0 := ne_zero_of_matrix_det_lem_12 h_step_23571
  have aux_sym_2439 : aux_sym_1536 (aux_sym_439 x) ≠ 0 := ne_zero_of_matrix_det_lem_12 hd
  set H := D.aux_sym_228.aux_sym_347 (aux_sym_1536 (toF (𝔽 := 𝔽) g)) with hH
  set F := Z.aux_sym_6016 D.aux_sym_228 (aux_sym_1536 (aux_sym_439 x)) with hF
  have h_step_17142 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have aux_sym_6142 : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have h_step_1452 : (k : ℝ≥0)⁻¹ ≠ 0 := inv_ne_zero aux_sym_6142
  have h1 := aux_le_lem_2016 D hk h_step_23571 hoff (k : ℝ≥0) (by push_cast; linarith) aux_sym_6142 D.aux_sym_228
  have aux_sym_9320 := D.aux_lem_3719 hp0
  have h_step_10213 : (D.aux_sym_5734 : ℝ) ≤ k * R₀ := by exact_mod_cast aux_le_lem_4562 D hR
  have aux_sym_969 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : ∀ a : ℝ, ((k : ℝ≥0)⁻¹ • H).step a = H.step (a * k) := by
    intro a
    rw [aux_sym_6440.aux_sym_10291 h_step_1452]
    congr 1
    simp [div_eq_mul_inv]
  have hlo : ((k : ℝ≥0)⁻¹ • H).step (-((R₀ + 1 : ℕ) : ℝ)) = ⊤ := by
    rw [hs]
    refine top_le_iff.1 ?_
    rw [← aux_sym_9320.2.1]
    apply H.anti
    push_cast
    nlinarith
  have hhi : ((k : ℝ≥0)⁻¹ • H).step ((R₀ + 1 : ℕ) : ℝ) = ⊥ := by
    rw [hs]
    refine le_bot_iff.1 ?_
    rw [← aux_sym_9320.2.2]
    apply H.anti
    push_cast
    nlinarith
  have h2 := Z.le_of_matrix_det_lem_13 D.aux_sym_228 hg hgx hlo hhi (q := q) (by omega)
  have h3 := AuxStruct209.aux_le_lem_9326 hd (Z.auxDef_5548 D.aux_sym_228) (Z.auxDef_6224 ((k : ℝ≥0)⁻¹ • H))
  have h_step_46593 : (Z.auxDef_5548 D.aux_sym_228).aux_sym_347 (aux_sym_1536 (aux_sym_439 x)) = F := rfl
  rw [h_step_46593] at h3
  have h_step_26860 : D.aux_sym_228.auxDef_7978 D.aux_sym_228 = aux_sym_2804 H ^ 2 := AuxStruct209.aux_eq_lem_7502 D.aux_sym_228 hp0
  have h_step_27243 : aux_sym_2804 F ^ 2 = aux_sym_2804 H ^ 2 := by
    rw [aux_sym_6440.integral_eq_lem_94, aux_sym_6440.integral_eq_lem_94, hF, Z.aux_eq_lem_7280 D.aux_sym_228 aux_sym_2439 hp0]
  have hny : aux_sym_2804 (Z.auxDef_6224 ((k : ℝ≥0)⁻¹ • H)) = aux_sym_2804 ((k : ℝ≥0)⁻¹ • H) := (Z.aux_eq_lem_3563 _).2
  rw [aux_sym_10020.dist_lem, hny, aux_eq_lem_14871, aux_eq_lem_14871, eq_of_nnreal_lem_359]
  rw [h_step_26860] at h1
  set y := Z.auxDef_6224 ((k : ℝ≥0)⁻¹ • H)
  have h_step_48542 : (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (k : ℝ)⁻¹ := by push_cast; rfl
  rw [h_step_48542]
  have h_step_36231 : (((k : ℝ≥0) : ℝ≥0) : ℝ) = (k : ℝ) := by push_cast; rfl
  rw [h_step_36231] at h1
  have hip : aux_sym_2804 H ^ 2 / k - Z.aux_sym_83 D.aux_sym_228 x q ≤ aux_sym_6129 y F := by linarith
  have h_step_3248 : (k : ℝ)⁻¹ * k = 1 := inv_mul_cancel₀ h_step_17142.ne'
  have key : ((k : ℝ)⁻¹ * aux_sym_2804 H) ^ 2 + ((k : ℝ)⁻¹ * aux_sym_2804 F) ^ 2 - 2 * ((k : ℝ)⁻¹ * aux_sym_6129 y F) =
      (k : ℝ)⁻¹ * (2 * (aux_sym_2804 H ^ 2 / k - aux_sym_6129 y F)) := by
    rw [mul_pow, mul_pow, h_step_27243]; field_simp; ring
  rw [key]
  have hki : 0 < (k : ℝ)⁻¹ := inv_pos.2 h_step_17142
  calc (k : ℝ)⁻¹ * (2 * (aux_sym_2804 H ^ 2 / k - aux_sym_6129 y F)) ≤ (k : ℝ)⁻¹ * (2 * Z.aux_sym_83 D.aux_sym_228 x q) := by
        apply mul_le_mul_of_nonneg_left _ hki.le; linarith
    _ = 2 * Z.aux_sym_83 D.aux_sym_228 x q / k := by field_simp

end aux_sym_5890

end aux_sym_9833.Field
