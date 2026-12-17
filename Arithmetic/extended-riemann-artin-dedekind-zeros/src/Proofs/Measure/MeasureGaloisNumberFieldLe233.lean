module

public import Proofs.Measure.MeasureGaloisNumberField221
public import Proofs.Measure.MeasureGaloisNumberFieldEq95
public import Proofs.Measure.MeasureGaloisNumberFieldLe39
public import Proofs.Measure.MeasureGaloisNumberFieldLt9
public import Proofs.Measure.MeasurableMeasureIntegrableEq32
public import Proofs.Measure.MeasureGaloisNumberFieldLe125
public import Proofs.Measure.MeasureGaloisNumberFieldEq2
public import Proofs.Measure.MeasureGaloisNumberFieldEq
public import Proofs.Metric.ZmodDistLogLe8

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs3204.AuxNs4248
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_5735 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ F : E.AuxNs6642, (F.M : ℝ) ≤ E.Z ^ κ →
      (E.A : ℝ) * aux_sym_2804 F.aux_sym_7479 ^ 2 - E.g.β * (E.Z ^ k)⁻¹ ≤ (E.A : ℝ) * aux_sym_6129 F.aux_sym_7479 (finsetDef_124 F) := by
  intro κ k
  obtain ⟨c₁, hc₁⟩ := AuxNs6324.aux_lem_3488 (L := L)
  obtain ⟨c₂, hc₂⟩ := AuxNs3431.aux_le_lem_5603 hH (k + κ + 1)
  refine ⟨c₁ + c₂, ?_⟩
  intro E hE F hM
  classical
  have hq₁ : aux_sym_10207.aux_sym_7570 E.w E.sc F.m F.q₁ := hc₁ E (hE.mono (by omega)) F
  have h_step_32201 := hc₂ E (hE.mono (by omega)) F
  have hXs : AuxNs2909 (fun ω k' => F.aux_sym_2741 k' ω) :=
    aux_sym_1069.aux_sym_10511 (E := F.X) (E' := fun ω k' => F.aux_sym_2741 k' ω) F.aux_sym_4795
  have h_step_6856 : ∀ k', AuxNs2909 (F.aux_sym_2741 k') := (aux_iff_lem_1763 (E := F.aux_sym_2741)).mp hXs |>.1
  have aux_sym_939 : ∀ a : aux_sym_4209 L, aux_sym_4209.aux_sym_7508 E.g F.m a → aux_sym_10207.AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m a :=
    fun a h => ⟨F.fld_1701, F.m_le_n, E.g, E.aux_sym_7415, E.fld_2971, h⟩
  have h_step_4636 := aux_sym_939 _ (AuxNs6324.aux_sym_2173 F)
  have hTs := aux_sym_939 _ (AuxNs6324.aux_lem_33306 F)
  have h_step_18367 : ∀ j, AuxNs3846 (E.ℛ.aux_sym_3555 F.y F.q₁ (F.aux_sym_2741 j)) := fun j => E.ℛ.aux_sym_3123 _ h_step_4636 hq₁ (h_step_6856 j)
  have aux_sym_8175 : ∀ j, aux_sym_34 (F.aux_sym_2741 j) (E.ℛ.aux_sym_3555 F.y F.q₁ (F.aux_sym_2741 j)) := fun j => E.ℛ.fix _ h_step_4636 hq₁ (h_step_6856 j)
  have hsN : ∀ j, AuxNs3846 (E.ℛ.aux_sym_3555 F.s F.q₁ (F.aux_sym_2741 j)) := fun j => E.ℛ.aux_sym_3123 _ hTs hq₁ (h_step_6856 j)
  have hsF : ∀ j, aux_sym_34 (F.aux_sym_2741 j) (E.ℛ.aux_sym_3555 F.s F.q₁ (F.aux_sym_2741 j)) := fun j => E.ℛ.fix _ hTs hq₁ (h_step_6856 j)
  have h1 : aux_sym_6129 F.aux_sym_7479 (finsetDef_124 F) =
      ∑ j, aux_sym_6129 (E.ℛ.aux_sym_3555 F.y F.q₁ (F.aux_sym_2741 j)) (E.ℛ.aux_sym_3555 F.s F.q₁ (F.aux_sym_2741 j)) :=
    aux_sym_10207.AuxNs205.sum_eq_lem_800 hXs _ _ h_step_18367 hsN aux_sym_8175 hsF
  have h2 : aux_sym_2804 F.aux_sym_7479 ^ 2 = ∑ j, aux_sym_2804 (E.ℛ.aux_sym_3555 F.y F.q₁ (F.aux_sym_2741 j)) ^ 2 := by
    rw [← aux_sym_10020.aux_sym_2604]
    rw [show F.aux_sym_7479 = aux_sym_4518 Finset.univ fun j => E.ℛ.aux_sym_3555 F.y F.q₁ (F.aux_sym_2741 j) from rfl]
    rw [aux_sym_10207.AuxNs205.sum_eq_lem_800 hXs _ _ h_step_18367 h_step_18367 aux_sym_8175 aux_sym_8175]
    simp only [aux_sym_10020.aux_sym_2604]
  have h3 : ∑ j, aux_sym_2804 (E.ℛ.aux_sym_3555 F.y F.q₁ (F.aux_sym_2741 j)) ^ 2 ≤
      ∑ j, aux_sym_6129 (E.ℛ.aux_sym_3555 F.y F.q₁ (F.aux_sym_2741 j)) (E.ℛ.aux_sym_3555 F.s F.q₁ (F.aux_sym_2741 j)) +
        (F.M : ℝ) * (E.Z ^ (k + κ + 1))⁻¹ := by
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h_step_32201 j
    rw [Finset.sum_sub_distrib] at hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := by linarith [E.aux_sym_5516]
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith
  have h_step_45916 : 0 < E.g.β := E.g.fld_2271
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have h_step_45489 : 0 < E.Z ^ k := pow_pos h_step_1054 k
  have h_step_10123 : 0 < E.Z ^ κ := pow_pos h_step_1054 κ
  have h_step_2030 : E.Z * ((F.M : ℝ) * (E.Z ^ (k + κ + 1))⁻¹) ≤ (E.Z ^ k)⁻¹ := by
    have he : E.Z * ((F.M : ℝ) * (E.Z ^ (k + κ + 1))⁻¹) = (F.M : ℝ) / E.Z ^ κ * (E.Z ^ k)⁻¹ := by
      rw [pow_add, pow_add, pow_one]
      field_simp
    rw [he]
    calc (F.M : ℝ) / E.Z ^ κ * (E.Z ^ k)⁻¹ ≤ 1 * (E.Z ^ k)⁻¹ := by
          gcongr
          exact (div_le_one h_step_10123).2 hM
      _ = (E.Z ^ k)⁻¹ := one_mul _
  rw [h1, h2, hA]
  have e1 := mul_le_mul_of_nonneg_left h3 (le_of_lt (mul_pos h_step_45916 h_step_1054))
  have e2 := mul_le_mul_of_nonneg_left h_step_2030 h_step_45916.le
  nlinarith [e1, e2]

end aux_sym_10207.AuxNs3964.AuxNs3204.AuxNs4248

end
