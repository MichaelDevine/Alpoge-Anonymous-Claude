module

public import Proofs.Integration.IntegralGaloisNumberFieldLe5
public import Proofs.Measure.MeasurableMeasureIntegral90
public import Proofs.Galois.GaloisNumberFieldAlgHomLe45
public import Proofs.Galois.GaloisNumberFieldDistLe19
public import Proofs.Measure.MeasureGaloisNumberFieldLe186
public import Proofs.Integration.IntegralGaloisNumberFieldLe2
public import Proofs.Galois.GaloisNumberFieldNnrealLe9
public import Proofs.Galois.GaloisNumberFieldAlgHomLe46

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxNs3715.aux_decl_17 (hH : aux_sym_9833.Field.AuxNs305.expNnrealDef_4 L) (hR : galoisNumberFieldExpDef L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
      ∑ p ∈ R.aux_sym_4293, AuxStruct101.w.logCardDef_9 p.1 * ∑ b, (R.L' p).AuxStruct7 (R.finsetSumDef_23 p.1 p.2 b) ≤
        AuxStruct101.D - R.r' * Real.log Q * AuxStruct101.a₀ * ∑ b, integralSumDef_3 (Real.log AuxStruct101.x) (AuxStruct101.aux_sym_7528 b) +
          Real.log Q / 2 * AuxStruct101.a₀ * (∑ ν : Fin AuxStruct101.N, ∑ τ,
            ∫ u in (0 : ℝ)..Real.log AuxStruct101.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) +
          AuxStruct101.I * AuxStruct101.a₀ / (3 * Real.sqrt AuxStruct101.x) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c1, hW⟩ := AuxNs3715.aux_sym_4681 hH β₀ A a K₀ Q cH
  obtain ⟨c2, hG⟩ := AuxNs3715.aux_sym_6923 hH β₀ A a K₀ Q cH
  obtain ⟨aux_sym_10146, hC⟩ := AuxNs3715.aux_lem_8406 hH β₀ A a K₀ Q cH
  obtain ⟨aux_sym_10046, hF⟩ := AuxNs3715.aux_sym_84 hH β₀ A a K₀ Q cH
  obtain ⟨aux_sym_4544, hN⟩ := AuxNs3715.aux_eq_zero_lem_1461 (L := L) β₀ A a K₀ Q cH
  obtain ⟨aux_sym_6327, hP⟩ := AuxNs3715.sqrt_sum_le_lem_4 (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max (max c1 c2) (max aux_sym_10146 aux_sym_10046)) (max (max aux_sym_4544 aux_sym_6327) 1), fun h_step_22687 h_step_21470 aux_sym_10075 aux_sym_1105 c B => ?_⟩
  simp only [max_le_iff] at h_step_21470
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, aux_sym_10106⟩, h7⟩ := h_step_21470
  obtain ⟨x1, hx1⟩ := hW h_step_22687 h1 aux_sym_10075 aux_sym_1105 c B
  obtain ⟨aux_sym_9368, hx2⟩ := hG h_step_22687 h2 aux_sym_10075 aux_sym_1105 c B
  obtain ⟨aux_sym_9616, hx3⟩ := hC h_step_22687 h3 aux_sym_10075 aux_sym_1105 c B
  obtain ⟨aux_sym_647, h_step_28230⟩ := hF h_step_22687 h4 aux_sym_10075 aux_sym_1105 c B
  obtain ⟨aux_sym_3929, h_step_13333⟩ := hN h_step_22687 h5 aux_sym_10075 aux_sym_1105 c B
  obtain ⟨aux_sym_3541, h_step_15339⟩ := hP h_step_22687 aux_sym_10106 aux_sym_10075 aux_sym_1105 c B
  obtain ⟨aux_sym_3114, h_step_55260⟩ := AuxNs3715.sum_le_lem_98 (L := L) β₀ A a K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 c B
  obtain ⟨aux_sym_8301, h_step_23563⟩ := AuxNs3715.log_sqrt_le_lem_8 (L := L) (AuxNs2966.dist_log_eq_zero_lem (L := L)).choose β₀ A a K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 c B
  refine ⟨max (max (max x1 aux_sym_9368) (max aux_sym_9616 aux_sym_647)) (max (max aux_sym_3929 aux_sym_3541) (max (max aux_sym_3114 aux_sym_8301) ((99 + 18 * Real.log Q) ^ 2))),
    fun AuxStruct101 R hx => ?_⟩
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨h_step_7377, h_step_5980⟩, h_step_26044, h_step_8874⟩, ⟨h_step_31932, h_step_42794⟩, ⟨h_step_21114, h_step_50234⟩, h_step_9024⟩ := hx
  obtain ⟨v, aux_sym_6589, h_step_13826⟩ := hx2 AuxStruct101 R h_step_5980
  obtain ⟨X, aux_sym_7894, h_step_4137⟩ := R.aux_exists_lem_23
  obtain ⟨aux_sym_8786, hgq⟩ := h_step_13826 X aux_sym_7894 h_step_4137
  obtain ⟨hcc, h_step_9736⟩ := hx3 AuxStruct101 R h_step_26044 v aux_sym_6589 X aux_sym_7894 h_step_4137
  obtain ⟨hm1, aux_sym_3668, aux_sym_1236, h_step_12318, hn1, -⟩ := h_step_13333 AuxStruct101 R h_step_31932 X aux_sym_7894 h_step_4137
  obtain ⟨yp, aux_sym_10926, y2, ⟨hyp, h_step_1830, h_step_18252⟩, ⟨hyA, h_step_12226, h_step_25387⟩, ⟨hy2, h_step_18993, h_step_7578⟩⟩ := hx1 AuxStruct101 R h_step_7377 X aux_sym_7894 h_step_4137
  exact IntegralGaloisNs2.integral_exp_le_of_dist_lem AuxStruct101 R h7 h_step_9024 (h_step_23563 AuxStruct101 R h_step_50234) (h_step_55260 AuxStruct101 R h_step_21114) R.log_sum_eq_lem_16 R.log_sum_eq_lem_26
    v X aux_sym_7894 aux_sym_8786 hgq hcc h_step_9736 (h_step_28230 AuxStruct101 R h_step_8874 X aux_sym_7894 h_step_4137) hm1 aux_sym_3668 aux_sym_1236 (h_step_12318 v aux_sym_6589) hn1 (h_step_15339 AuxStruct101 R h_step_42794 v aux_sym_6589 X aux_sym_7894 h_step_4137)
    yp aux_sym_10926 y2 hyp h_step_1830 h_step_18252 hyA h_step_12226 h_step_25387 hy2 h_step_18993 h_step_7578

theorem AuxNs3715.log_le_lem_15 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {AuxStruct101 : aux_sym_2318 L β₀ A a c B} {K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 : ℕ}
    (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105) (hlo : 1 ≤ AuxStruct101.sc.lo) :
    Real.log AuxStruct101.q - AuxStruct101.sc.n * Real.log R.q₀ - 3 * Real.log AuxStruct101.sc.lo - Real.log Q ≤ R.r' * Real.log Q := by
  have hQ : (0 : ℝ) < Q := by exact_mod_cast R.prime_fld.pos
  have hq₀ : (0 : ℝ) < R.q₀ := by exact_mod_cast R.prime_fld_3.pos
  have h_step_54627 : (0 : ℝ) < AuxStruct101.sc.lo := by linarith
  have hq : (0 : ℝ) < AuxStruct101.q := by
    haveI := AuxStruct101.fld_337
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have h1 := Real.log_le_log hq R.fld_747.le
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at h1
  push_cast at h1
  nlinarith [h1]

end aux_sym_10207
