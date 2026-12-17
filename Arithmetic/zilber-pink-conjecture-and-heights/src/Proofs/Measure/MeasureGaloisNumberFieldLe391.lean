module
public import Proofs.Measure.MeasureIntegralGaloisEq6
public import Proofs.Galois.GaloisNumberFieldMatrix42
public import Proofs.Galois.GaloisNumberFieldMatrix45
public import Proofs.Galois.GaloisNumberFieldAlgHomLe68
public import Proofs.Measure.MeasureIntegralMatrixEq5
public import Proofs.Measure.MeasureIntegrableIntegralLe35

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256
namespace AuxNs6195
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem log_sum_le_lem_44 : ∃ c : ℝ, ∀ {k : ℕ} (E : h.AuxNs4061 k), E.aux_sym_10349 (0, 1) →
    h.aux_decl_136 (E.aux_sym_347 (0, 1)) ≤ ∑ v, h.aux_decl_136 (E.z v) + c * (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * E.H * (E.aux_sym_5734 + 1)) := by
  obtain ⟨c₁, hc₁, aux_sym_5024⟩ := GaloisNumberFieldNs18.log_le_lem_536 h
  obtain ⟨c₂, hc₂, htop⟩ := GaloisNumberFieldNs70.log_sum_le_lem h
  refine ⟨c₂ + 8 * c₁, fun {k} E h₀ => ?_⟩
  set X : ℝ := Real.log (2 * E.H * (E.aux_sym_5734 + 1)) with hX
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have h_step_12408 : (0 : ℝ) ≤ E.aux_sym_5734 := Nat.cast_nonneg _
  have hA : 2 * ((E.aux_sym_5734 : ℝ) + 1) ≤ 2 * E.H * (E.aux_sym_5734 + 1) := by nlinarith
  have hB : (0 : ℝ) ≤ 2 * ((E.aux_sym_5734 : ℝ) + 1) := by positivity
  have hsq := pow_le_pow_left₀ hB hA 2
  have hsum : h.aux_decl_136 (E.aux_sym_347 (0, 1)) =
      ∑ j ∈ Finset.range (2 * E.aux_sym_5734), -h.auxDef_6549 ((E.aux_decl_973 (j + 1)).map (aux_sym_10033.aux_sym_8762 ((0 : L), (1 : L)) (j + 1))) := by
    have h1 := AuxNs4978.finset_sum_eq_lem_122 h E h₀.1
    rw [aux_sym_10033.AuxStruct29.aux_eq_lem_13012 E.toAuxStruct29 h₀] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [AuxNs6798.aux_eq_lem_7220 E.toAuxStruct29 h₀ j]
  have h0 : h.auxDef_6549 (E.aux_decl_973 0) = 0 := by
    have : E.aux_decl_973 0 = ⊤ := Subtype.ext (Subsingleton.elim _ _)
    rw [this]
    exact Ext.aux_eq_zero_lem_958 h.toExt
  have h_step_12338 : ∀ j ∈ Finset.range (2 * E.aux_sym_5734),
      -h.auxDef_6549 ((E.aux_decl_973 (j + 1)).map (aux_sym_10033.aux_sym_8762 ((0 : L), (1 : L)) (j + 1))) ≤
        (h.auxDef_6549 (E.aux_decl_973 j) - h.auxDef_6549 (E.aux_decl_973 (j + 1))) + c₁ * (2 * (E.aux_sym_5734 : ℝ)) * (2 * X) := by
    intro j hj
    have hj' : j + 1 ≤ 2 * E.aux_sym_5734 := Finset.mem_range.1 hj
    have h_step_35353 : (j : ℝ) + 1 ≤ 2 * (E.aux_sym_5734 : ℝ) := by exact_mod_cast hj'
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have hpos : 0 < 2 * ((j : ℝ) + 1) := by positivity
    have aux_sym_5417 : Real.log (2 * ((j : ℝ) + 1)) ≤ 2 * X := by
      calc Real.log (2 * ((j : ℝ) + 1)) ≤ Real.log ((2 * E.H * (E.aux_sym_5734 + 1)) ^ 2) :=
            Real.log_le_log hpos (by nlinarith)
        _ = 2 * X := by rw [Real.log_pow, hX]; push_cast; ring
    have h_step_17229 : 0 ≤ Real.log (2 * ((j : ℝ) + 1)) := Real.log_nonneg (by linarith)
    have hm : c₁ * ((j : ℝ) + 1) * Real.log (2 * ((j : ℝ) + 1)) ≤ c₁ * (2 * (E.aux_sym_5734 : ℝ)) * (2 * X) := by
      have hmm := mul_le_mul h_step_35353 aux_sym_5417 h_step_17229 (by positivity)
      calc c₁ * ((j : ℝ) + 1) * Real.log (2 * ((j : ℝ) + 1))
          = c₁ * (((j : ℝ) + 1) * Real.log (2 * ((j : ℝ) + 1))) := by ring
        _ ≤ c₁ * ((2 * (E.aux_sym_5734 : ℝ)) * (2 * X)) := mul_le_mul_of_nonneg_left hmm hc₁
        _ = c₁ * (2 * (E.aux_sym_5734 : ℝ)) * (2 * X) := by ring
    have hs := aux_sym_5024 E h₀ j
    linarith
  have h_step_24092 : ∑ j ∈ Finset.range (2 * E.aux_sym_5734), (h.auxDef_6549 (E.aux_decl_973 j) - h.auxDef_6549 (E.aux_decl_973 (j + 1))) =
      h.auxDef_6549 (E.aux_decl_973 0) - h.auxDef_6549 (E.aux_decl_973 (2 * E.aux_sym_5734)) :=
    Finset.sum_range_sub' (fun j => h.auxDef_6549 (E.aux_decl_973 j)) _
  have hle := Finset.sum_le_sum h_step_12338
  rw [Finset.sum_add_distrib, h_step_24092, Finset.sum_const, Finset.card_range, nsmul_eq_mul, h0] at hle
  have hcast : ((2 * E.aux_sym_5734 : ℕ) : ℝ) = 2 * (E.aux_sym_5734 : ℝ) := by push_cast; ring
  rw [hcast] at hle
  have ht := htop E
  have e1 : 2 * (E.aux_sym_5734 : ℝ) * (c₁ * (2 * (E.aux_sym_5734 : ℝ)) * (2 * X)) = 8 * c₁ * ((E.aux_sym_5734 : ℝ) ^ 2 * X) := by ring
  have e2 : (c₂ + 8 * c₁) * (E.aux_sym_5734 : ℝ) ^ 2 * X = c₂ * ((E.aux_sym_5734 : ℝ) ^ 2 * X) + 8 * c₁ * ((E.aux_sym_5734 : ℝ) ^ 2 * X) := by
    ring
  have aux_sym_7858 : c₂ * (E.aux_sym_5734 : ℝ) ^ 2 * X = c₂ * ((E.aux_sym_5734 : ℝ) ^ 2 * X) := by ring
  rw [hsum, e2]
  rw [e1] at hle
  rw [aux_sym_7858] at ht
  linarith

end AuxNs6195
end aux_sym_9833.Field
