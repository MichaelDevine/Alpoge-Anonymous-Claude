module
public import Proofs.Integration.IntegralGaloisNumberField4
public import Proofs.Galois.GaloisNumberFieldDistLe39
public import Proofs.Measure.MeasureLogFinsetEq2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs4686
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_le_of_exp_card_lem (w : AuxNs1686 L) {T aux_sym_1872 t : ℝ} (hT : 100 ≤ T) (aux_sym_4053 : 100 ≤ aux_sym_1872) (aux_sym_10160 : w.aux_sym_9065 ≤ T)
    (aux_sym_799 : 1 ≤ t) (ht : t ≤ aux_sym_1872) {Θ : Type} [Fintype Θ] (Z : aux_sym_1797 → Θ) (aux_sym_5944 : AuxNs2909 Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) :
    ∃ y : w.W.M.F, w.AuxNs1526 y ∧ AuxNs2652 y (auxDef_4286 aux_sym_1872 T) ∧ w.aux_decl_136 y ≤ aux_sym_1872 ^ 2 * T ^ 2 ∧
      dist y (t.toNNReal • aux_sym_9505 w.W Z) ≤ 3 ∧
      (∀ P ∈ w.aux_sym_5458, dist (w.aux_sym_27 P y) (t.toNNReal • aux_sym_9505 (w.A.res P) Z) ≤ 3) ∧
      aux_sym_2804 y ^ 2 ≤ 10 * aux_sym_1872 ^ 2 * T := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have h_step_46249 : Loc Z := aux_sym_5944.1
  have h_step_29535 : aux_sym_4249.aux_sym_1256.H Z ≤ 2 * T := by
    rw [AuxNs2909.H aux_sym_5944]
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card Θ)).eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero]; linarith
    · exact (Real.log_le_iff_le_exp h0).mpr hΘ
  have h_step_47210 : aux_sym_4249.aux_sym_1256.H Z ≤ T ^ 2 := by nlinarith
  have h_step_8625 : Real.log T ≤ T := (Real.log_le_sub_one_of_pos aux_sym_4786).trans (by linarith)
  have h_step_15171 : Real.log t ≤ aux_sym_1872 := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have aux_sym_5417 : Real.log (T * t) ≤ T + aux_sym_1872 := by
    rw [Real.log_mul (by linarith) (by linarith)]; linarith
  have hR₀ : t * 20 * T * (1 + Real.log (T * t)) + 3 ≤ (auxDef_4286 aux_sym_1872 T : ℝ) := by
    have h1 : t * 20 * T * (1 + Real.log (T * t)) ≤ aux_sym_1872 * 20 * T * (1 + T + aux_sym_1872) := by
      have h_step_17229 : 0 ≤ 1 + Real.log (T * t) := by
        have := Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ T * t); linarith
      calc t * 20 * T * (1 + Real.log (T * t)) ≤ aux_sym_1872 * 20 * T * (1 + Real.log (T * t)) := by
            apply mul_le_mul_of_nonneg_right _ h_step_17229
            nlinarith
        _ ≤ aux_sym_1872 * 20 * T * (1 + T + aux_sym_1872) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
    have h2 : aux_sym_1872 * 20 * T * (1 + T + aux_sym_1872) + 3 ≤ aux_sym_1872 ^ 2 * T ^ 2 := by
      have a1 : 20 * aux_sym_1872 * T ^ 2 ≤ aux_sym_1872 ^ 2 * T ^ 2 / 5 := by
        have := mul_le_mul_of_nonneg_right aux_sym_4053 (by positivity : (0:ℝ) ≤ aux_sym_1872 * T ^ 2)
        nlinarith [this]
      have a2 : 20 * aux_sym_1872 ^ 2 * T ≤ aux_sym_1872 ^ 2 * T ^ 2 / 5 := by
        have := mul_le_mul_of_nonneg_right hT (by positivity : (0:ℝ) ≤ aux_sym_1872 ^ 2 * T)
        nlinarith [this]
      have a3 : 20 * aux_sym_1872 * T + 3 ≤ aux_sym_1872 ^ 2 * T ^ 2 / 5 := by
        have hbt : 10000 ≤ aux_sym_1872 * T := by nlinarith
        have := mul_le_mul_of_nonneg_right hbt (by positivity : (0:ℝ) ≤ aux_sym_1872 * T)
        nlinarith [this]
      nlinarith
    have h3 : aux_sym_1872 ^ 2 * T ^ 2 ≤ (auxDef_4286 aux_sym_1872 T : ℝ) := Nat.le_ceil _
    linarith
  obtain ⟨y, hf, hint, hD, hd, -, hP⟩ := dist_le_of_log_lem_2 w h_step_46249 aux_sym_9572 h_step_47210 aux_sym_799 hR₀
  refine ⟨y, hf, hint, ?_, hd, hP, ?_⟩
  · have hX : 0 ≤ t * T + t + 1 := by positivity
    have e1 : w.aux_sym_9065 * (t * T + t + 1) ≤ T * (t * T + t + 1) := mul_le_mul_of_nonneg_right aux_sym_10160 hX
    have e2 : T * (t * T + t + 1) ≤ aux_sym_1872 ^ 2 * T ^ 2 := by
      have aux_sym_8407 : t * T ≤ aux_sym_1872 * T := mul_le_mul_of_nonneg_right ht aux_sym_4786.le
      have aux_sym_6691 : aux_sym_1872 * T + aux_sym_1872 + 1 ≤ aux_sym_1872 ^ 2 * T := by nlinarith
      nlinarith
    linarith
  · have h_step_27243 : aux_sym_2804 (aux_sym_9505 w.W Z) ^ 2 = aux_sym_4249.aux_sym_1256.H Z := aux_eq_lem_12804 h_step_46249
    have h_step_1937 : aux_sym_2804 (aux_sym_9505 w.W Z) ≤ 2 * √T := by
      have h0 : 0 ≤ aux_sym_2804 (aux_sym_9505 w.W Z) := dist_nonneg
      have hs : (2 * √T) ^ 2 = 4 * T := by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
      nlinarith [Real.sqrt_nonneg T]
    have hny : aux_sym_2804 y ≤ 3 + t * (2 * √T) := by
      have h1 : aux_sym_2804 y ≤ dist y (t.toNNReal • aux_sym_9505 w.W Z) + aux_sym_2804 (t.toNNReal • aux_sym_9505 w.W Z) :=
        dist_triangle _ _ _
      rw [aux_sym_10020.aux_eq_lem_14871, Real.coe_toNNReal _ (by linarith)] at h1
      have : t * aux_sym_2804 (aux_sym_9505 w.W Z) ≤ t * (2 * √T) := mul_le_mul_of_nonneg_left h_step_1937 (by linarith)
      linarith
    have hy0 : 0 ≤ aux_sym_2804 y := dist_nonneg
    have h_step_53037 : √T ^ 2 = T := Real.sq_sqrt (by linarith)
    have hb : t * (2 * √T) ≤ aux_sym_1872 * (2 * √T) := mul_le_mul_of_nonneg_right ht (by positivity)
    have hsq : (3 + aux_sym_1872 * (2 * √T)) ^ 2 ≤ 10 * aux_sym_1872 ^ 2 * T := by
      nlinarith [Real.sqrt_nonneg T, sq_nonneg (3 - aux_sym_1872 * (2 * √T)), Real.sqrt_le_sqrt (show (100:ℝ) ≤ T from hT)]
    nlinarith

end aux_sym_9833.Field.AuxNs305.AuxNs4686
