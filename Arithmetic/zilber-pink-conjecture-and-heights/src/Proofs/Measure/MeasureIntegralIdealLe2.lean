module
public import Proofs.Matrix.MatrixIdealAlgHom
public import Proofs.Integration.IntegralIdealRingHom
public import Proofs.Measure.MeasureIntegrableIntegralLe88
public import Proofs.Measure.MeasureIntegralMatrixLe7
public import Proofs.Metric.DistNnrealFinsetLe15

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

theorem aux_le_lem_897 (𝔟 : AuxNs4727 M) (s : O) (E : ℝ) : 0 ≤ B.iInfDef_5 𝔟 s E :=
  Real.iInf_nonneg fun _ => ENNReal.toReal_nonneg

theorem dist_nnreal_le_lem_9 {ι : O →+* aux_sym_7243 P} {aux_sym_5292 : aux_sym_3844.{0} (aux_sym_7243 P)} (Z : aux_sym_5890 B ι aux_sym_5292) {k : ℕ} (D : AuxStruct29 M k)
    (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) {q : ℕ} (hq : 1 ≤ q) {u u' : O} (h_step_22072 : u - u' ∈ 𝔓)
    (hu : D.aux_sym_10349 (algebraMap O 𝔽 u, 1)) (hu' : D.aux_sym_10349 (algebraMap O 𝔽 u', 1)) :
    dist (B.aux_sym_195.aux_sym_344 ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 (algebraMap O 𝔽 u, 1)).aux_sym_2728))
        (B.aux_sym_195.aux_sym_344 ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 (algebraMap O 𝔽 u', 1)).aux_sym_2728)) ^ 2 ≤
      4 * (8 * q * R₀ + 4 * (R₀ + 1) * Z.aux_sym_83 D.aux_sym_228 ((ι u : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) q / (q * k) +
        20 * (R₀ + 1)) := by
  obtain ⟨i, hi⟩ := B.integral_le_lem_25 Z D u hq (R₀ + 1)
  set s : O := u + ((P : ℕ) : O) * ((i : ℕ) : O) with hs
  set aux_sym_4312 : ℝ := Z.aux_sym_83 D.aux_sym_228 ((ι u : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) q with h_step_48944
  set I : ℝ := ∫ a, B.iInfDef_5 (D.aux_sym_228.step a) s (2 * ((R₀ + 1 : ℕ) : ℝ)) with hI
  set aux_sym_5701 : ℝ := (4 * q ^ 2 * D.aux_sym_5734 + 2 * ((R₀ + 1 : ℕ) : ℝ) * aux_sym_4312) / q with h_step_14542
  set S : ℝ := 4 * R₀ + 2 * aux_sym_5701 / k with hS
  have hI0 : 0 ≤ I := integral_nonneg fun a => B.aux_le_lem_897 _ _ _
  have h_step_17142 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h_step_27044 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hS0 : 0 ≤ S := by
    have : 0 ≤ aux_sym_5701 := le_trans hI0 hi
    positivity
  have h_step_1237 : ((P : ℕ) : O) ∈ 𝔓 := by
    rw [← Z.ker, RingHom.mem_ker, map_natCast]
    exact CharP.cast_eq_zero _ _
  have side : ∀ t : O, s - t ∈ 𝔓 → D.aux_sym_10349 (algebraMap O 𝔽 t, 1) →
      dist (B.aux_sym_195.aux_sym_344 ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 (algebraMap O 𝔽 t, 1)).aux_sym_2728))
        (B.aux_sym_195.aux_sym_344 ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 (algebraMap O 𝔽 s, 1)).aux_sym_2728)) ^ 2 ≤ S := by
    intro t hP ht
    by_cases hst : s = t
    · rw [hst, dist_self]
      simpa using hS0
    · refine le_trans (B.integral_dist_le_lem_9 D hk hR hst hP ht) ?_
      rw [hS]
      gcongr
  have h1 := side u (by rw [hs]; simpa using Ideal.mul_mem_right _ _ h_step_1237) hu
  have h2 := side u' (by
    have : s - u' = (u - u') + ((P : ℕ) : O) * ((i : ℕ) : O) := by rw [hs]; ring
    rw [this]; exact Ideal.add_mem _ h_step_22072 (Ideal.mul_mem_right _ _ h_step_1237)) hu'
  set aux_sym_8594 := B.aux_sym_195.aux_sym_344 ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 (algebraMap O 𝔽 u, 1)).aux_sym_2728)
  set h_step_30440 := B.aux_sym_195.aux_sym_344 ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 (algebraMap O 𝔽 u', 1)).aux_sym_2728)
  set xs := B.aux_sym_195.aux_sym_344 ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 (algebraMap O 𝔽 s, 1)).aux_sym_2728)
  have h_step_35581 : dist aux_sym_8594 h_step_30440 ≤ dist aux_sym_8594 xs + dist h_step_30440 xs := by
    simpa [dist_comm xs h_step_30440] using dist_triangle aux_sym_8594 xs h_step_30440
  have hsq : dist aux_sym_8594 h_step_30440 ^ 2 ≤ 4 * S := by
    have ha := dist_nonneg (x := aux_sym_8594) (y := xs)
    have hb := dist_nonneg (x := h_step_30440) (y := xs)
    have h0 := dist_nonneg (x := aux_sym_8594) (y := h_step_30440)
    nlinarith [sq_nonneg (dist aux_sym_8594 xs - dist h_step_30440 xs)]
  refine le_trans hsq ?_
  have h_step_10213 : (D.aux_sym_5734 : ℝ) ≤ k * R₀ := by exact_mod_cast aux_le_lem_4562 D hR
  have hsplit : 2 * aux_sym_5701 / k = 8 * q * D.aux_sym_5734 / k + 4 * (R₀ + 1) * aux_sym_4312 / (q * k) := by
    rw [h_step_14542]; push_cast; field_simp; ring
  have h_step_21241 : 8 * q * (D.aux_sym_5734 : ℝ) / k ≤ 8 * q * R₀ := by
    rw [div_le_iff₀ h_step_17142]; nlinarith
  have h_step_12408 : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
  rw [hS, hsplit]
  linarith

end AuxNs281
end aux_sym_9833.Field
