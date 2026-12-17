module
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Matrix.MatrixEnnrealNnrealLe5
public import Proofs.Galois.GaloisNumberFieldLog9
public import Proofs.Integration.IntegralGaloisNumberFieldMem2
public import Proofs.Measure.MeasureIntegrableIntegralLe81
public import Proofs.Galois.GaloisNumberFieldAlgHomLe68

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256

namespace AuxStruct6
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

end AuxStruct6

namespace AuxStruct6
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem aux_exists_lem_357 : ∃ c : ℝ, ∀ aux_sym_9065 ≥ c, h.logCardSumDef_3 aux_sym_9065 := by
  classical
  obtain ⟨c1, hc1, aux_sym_5024⟩ := GaloisNumberFieldNs64.log_card_le_lem_53 h
  obtain ⟨c2, aux_sym_514, htop⟩ := GaloisNumberFieldNs70.log_sum_le_lem h
  refine ⟨c2 + 8 * c1, fun aux_sym_9065 aux_sym_10160 => ?_⟩
  intro k E R Q hk hR1 hQ hR hH hg
  set d : ℝ := (Fintype.card h.D : ℝ) with hd
  have aux_sym_1538 : (1 : ℝ) ≤ d := by
    have : 0 < Fintype.card h.D := by rw [← Module.finrank_eq_card_basis h.b]; exact Module.finrank_pos
    rw [hd]; exact_mod_cast this
  have h_step_10213 : E.aux_sym_5734 = k * R := by
    simp [aux_sym_10033.AuxStruct29.aux_sym_5734, hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hL : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
  set m : ℝ := c1 * ((E.aux_sym_5734 : ℝ) + 1) * Real.log (4 * d * ((E.aux_sym_5734 : ℝ) + 1)) with hm
  have hD := IntegralGaloisNs3.finset_sum_mem_lem_56 h E hQ hg
  have hsum : ∑ j ∈ Finset.range (2 * E.aux_sym_5734), -h.auxDef_6549 ((E.aux_sym_347 ((Q : L), 1)).step ((E.aux_sym_5734 : ℝ) - j)) ≤
      ∑ j ∈ Finset.range (2 * E.aux_sym_5734), (-(h.auxDef_6549 (E.aux_decl_973 (j + 1)) - h.auxDef_6549 (E.aux_decl_973 j)) +
        Real.log Q * (E.toAuxStruct29.aux_sym_7152 (j + 1)).aux_sym_92 + m) :=
    Finset.sum_le_sum fun j hj => by
      have := aux_sym_5024 E hQ hg (Finset.mem_range.1 hj)
      rw [hm]; linarith
  have h_step_24092 : ∑ j ∈ Finset.range (2 * E.aux_sym_5734), (h.auxDef_6549 (E.aux_decl_973 (j + 1)) - h.auxDef_6549 (E.aux_decl_973 j)) =
      h.auxDef_6549 (E.aux_decl_973 (2 * E.aux_sym_5734)) - h.auxDef_6549 (E.aux_decl_973 0) := Finset.sum_range_sub (fun j => h.auxDef_6549 (E.aux_decl_973 j)) _
  have hrhs : ∑ j ∈ Finset.range (2 * E.aux_sym_5734), (-(h.auxDef_6549 (E.aux_decl_973 (j + 1)) - h.auxDef_6549 (E.aux_decl_973 j)) +
        Real.log Q * (E.toAuxStruct29.aux_sym_7152 (j + 1)).aux_sym_92 + m) =
      -(h.auxDef_6549 (E.aux_decl_973 (2 * E.aux_sym_5734)) - h.auxDef_6549 (E.aux_decl_973 0)) +
        Real.log Q * ∑ j ∈ Finset.range (2 * E.aux_sym_5734), (E.toAuxStruct29.aux_sym_7152 (j + 1)).aux_sym_92 +
        ((2 * E.aux_sym_5734 : ℕ) : ℝ) * m := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, h_step_24092, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hrhs, ← hD, MeasureIntegrableNs47.aux_eq_zero_lem_2170 h E] at hsum
  have hΓ := htop E
  have aux_sym_4448 := MeasureIntegrableNs47.finset_sum_le_lem_48 h E
  have hoff := MeasureIntegrableNs47.aux_lem_30265 h E hg hQ
  have h_step_24058 := MeasureIntegrableNs47.sum_le_lem_13 h E (p := ((Q : L), 1)) hoff.1
  rw [E.toAuxStruct29.aux_eq_lem_13012 hoff] at h_step_24058
  have aux_sym_10268 : ∀ v, (-(E.g v 0 1), E.g v 0 0) = (-((v : ℕ) : L), (1 : L)) := fun v => by
    simp [MeasureIntegrableNs47.aux_sym_3134 h E hg]
  simp only [aux_sym_10268] at h_step_24058
  have h_step_37786 := mul_le_mul_of_nonneg_left (aux_sym_4448.trans h_step_24058) hL
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_46246 : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have h_step_22889 : (E.aux_sym_5734 : ℝ) = k * R := by exact_mod_cast h_step_10213
  have h_step_5067 : (E.H : ℝ) = k := by exact_mod_cast hH
  obtain ⟨h_step_6280, h_step_37854, hB0, aux_sym_9068, h_step_2433, h_step_53081⟩ := MeasureIntegrableNs47.aux_le_lem_7005 aux_sym_1538 aux_sym_6640 h_step_46246
  set Λ : ℝ := Real.log (4 * d * (k : ℝ) ^ 2 * R) with hΛ
  have h_step_24673 : 0 ≤ Λ := Real.log_nonneg h_step_6280
  have h_step_46586 : Real.log (2 * E.H * ((E.aux_sym_5734 : ℝ) + 1)) ≤ Λ := by
    rw [h_step_5067, h_step_22889]; exact Real.log_le_log (by positivity) h_step_37854
  have h_step_47213 : Real.log (4 * d * ((E.aux_sym_5734 : ℝ) + 1)) ≤ 2 * Λ := by
    rw [h_step_22889, hΛ, ← Real.log_rpow (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact hB0
  have hcast : ((2 * E.aux_sym_5734 : ℕ) : ℝ) = 2 * (E.aux_sym_5734 : ℝ) := by push_cast; ring
  rw [hcast] at hsum
  have hsq : (E.aux_sym_5734 : ℝ) ^ 2 = (k : ℝ) ^ 2 * (R : ℝ) ^ 2 := by rw [h_step_22889]; ring
  have h_step_54353 : 0 ≤ (k : ℝ) ^ 2 * (R : ℝ) ^ 2 := by positivity
  have hX : (k : ℝ) ^ 2 * (R : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 * (R : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right aux_sym_9068 (by positivity)
  have hA : c2 * (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * E.H * ((E.aux_sym_5734 : ℝ) + 1)) ≤ c2 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ := by
    rw [hsq]
    calc c2 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) * Real.log (2 * E.H * ((E.aux_sym_5734 : ℝ) + 1))
        ≤ c2 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) * Λ := mul_le_mul_of_nonneg_left h_step_46586 (mul_nonneg aux_sym_514 h_step_54353)
      _ ≤ c2 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX aux_sym_514) h_step_24673
  have h_step_46413 : 0 ≤ Real.log (4 * d * ((E.aux_sym_5734 : ℝ) + 1)) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ E.aux_sym_5734 := Nat.cast_nonneg _
    nlinarith)
  have hB1 := MeasureIntegrableNs47.aux_le_lem_8105 hc1 (by positivity) h_step_22889 (by rw [h_step_22889]; exact h_step_2433) h_step_46413 h_step_47213
  have h_step_48583 : ((k : ℝ) * R) ^ 2 = (k : ℝ) ^ 2 * (R : ℝ) ^ 2 := by ring
  rw [h_step_48583] at hB1
  have hB : 2 * (E.aux_sym_5734 : ℝ) * m ≤ 8 * c1 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ := by
    rw [hm]
    refine hB1.trans ?_
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX (by linarith : (0 : ℝ) ≤ 8 * c1)) h_step_24673
    linarith [this]
  have hC : (c2 + 8 * c1) * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ ≤ aux_sym_9065 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right aux_sym_10160 (by positivity)) h_step_24673
  have hC' : aux_sym_9065 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ = aux_sym_9065 * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 * Λ := by ring
  have hAB : c2 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ + 8 * c1 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ =
      (c2 + 8 * c1) * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ := by ring
  show h.aux_decl_136 (E.aux_sym_347 ((Q : L), 1)) ≤ ∑ v, h.aux_decl_136 (E.z v) +
      Real.log Q * (∑ v, aux_sym_6129 (E.z v) (E.aux_sym_228.aux_sym_347 (-((v : ℕ) : L), 1)) - aux_sym_2804 (E.aux_sym_347 ((Q : L), 1)) ^ 2) +
      aux_sym_9065 * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 * Λ
  linarith

end AuxStruct6

end aux_sym_9833.Field
