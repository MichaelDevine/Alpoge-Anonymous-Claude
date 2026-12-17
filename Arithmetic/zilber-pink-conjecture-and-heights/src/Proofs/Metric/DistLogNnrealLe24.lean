module

public import Proofs.Measure.MeasureDistExpLe6
public import Proofs.Measure.MeasureDistNnreal21
public import Proofs.Measure.MeasureDistNnreal23

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033

variable {A : aux_sym_279} {d : AuxNs273 A}

theorem dist_le_of_log_lem_2 (hA : d.aux_decl_646 2000) {Γ : Type} {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) {σ t : ℝ} (hσ : 1 ≤ σ)
    (hH : aux_sym_4249.aux_sym_1256.H Z ≤ σ ^ 2) (ht : 1 ≤ t) {R₀ : ℕ}
    (hR₀ : t * 20 * σ * (1 + Real.log (σ * t)) + 3 ≤ R₀) :
    ∃ y : A.M.F, A.AuxNs1526 y ∧ AuxNs2652 y R₀ ∧ d.D y ≤ 2000 * (t * σ + t + 1) ∧
      dist y (t.toNNReal • aux_sym_9505 A.toAuxStruct53 Z) ≤ 3 ∧
      ∀ P : Nat.Primes, dist (A.auxDef_6224 P y) (t.toNNReal • aux_sym_9505 (A.res P) Z) ≤ 3 := by
  have aux_sym_9449 : (0 : ℝ) < t := by linarith
  have hδ : (0 : ℝ) < 1 / t := by positivity
  have hδ₁ : 1 / t ≤ 1 := by rw [div_le_one aux_sym_9449]; exact ht
  obtain ⟨y₀, hy₀, hd₀, hP₀⟩ := dist_log_le_lem_12 (A := A) hA aux_sym_5944 hσ hδ hδ₁ hH
  obtain ⟨z, N, hf, hN, h_step_41110, -, hD, h_step_24935⟩ := dist_le_lem_293 hA hy₀ ht
  have aux_sym_5417 : σ / (1 / t) = σ * t := by field_simp
  rw [aux_sym_5417] at h_step_41110
  have h_step_42370 : N ≤ R₀ := by
    have : (N : ℝ) ≤ R₀ := by nlinarith
    exact_mod_cast this
  have h_step_36891 : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ aux_sym_9449.le
  have aux_sym_3753 : t * (1 / t) = 1 := by field_simp
  have aux_sym_1270 : dist (t.toNNReal • y₀) (t.toNNReal • aux_sym_9505 A.toAuxStruct53 Z) ≤ 1 := by
    rw [aux_sym_10020.dist_eq_of_nnreal_lem, h_step_36891]
    calc t * dist y₀ (aux_sym_9505 A.toAuxStruct53 Z) ≤ t * (1 / t) := mul_le_mul_of_nonneg_left hd₀ aux_sym_9449.le
      _ = 1 := aux_sym_3753
  refine ⟨z, hf, hN.mono h_step_42370, ?_, ?_, fun P => ?_⟩
  · nlinarith
  · calc dist z (t.toNNReal • aux_sym_9505 A.toAuxStruct53 Z)
          ≤ dist z (t.toNNReal • y₀) + dist (t.toNNReal • y₀) (t.toNNReal • aux_sym_9505 A.toAuxStruct53 Z) :=
            dist_triangle _ _ _
      _ ≤ 2 + 1 := add_le_add h_step_24935 aux_sym_1270
      _ = 3 := by norm_num
  · have h1 : dist (A.auxDef_6224 P z) (A.auxDef_6224 P (t.toNNReal • y₀)) ≤ 2 := by
      have := (aux_sym_279.aux_lem_20003 P).dist_le_mul z (t.toNNReal • y₀)
      simp only [NNReal.coe_one, one_mul] at this
      linarith
    have h2 : dist (A.auxDef_6224 P (t.toNNReal • y₀)) (t.toNNReal • aux_sym_9505 (A.res P) Z) ≤ 1 := by
      rw [aux_sym_279.eq_of_nnreal_lem_449, aux_sym_10020.dist_eq_of_nnreal_lem, h_step_36891]
      calc t * dist (A.auxDef_6224 P y₀) (aux_sym_9505 (A.res P) Z) ≤ t * (1 / t) := mul_le_mul_of_nonneg_left (hP₀ P) aux_sym_9449.le
        _ = 1 := aux_sym_3753
    calc dist (A.auxDef_6224 P z) (t.toNNReal • aux_sym_9505 (A.res P) Z)
          ≤ dist (A.auxDef_6224 P z) (A.auxDef_6224 P (t.toNNReal • y₀)) +
            dist (A.auxDef_6224 P (t.toNNReal • y₀)) (t.toNNReal • aux_sym_9505 (A.res P) Z) := dist_triangle _ _ _
      _ ≤ 2 + 1 := add_le_add h1 h2
      _ = 3 := by norm_num

end aux_sym_9833
