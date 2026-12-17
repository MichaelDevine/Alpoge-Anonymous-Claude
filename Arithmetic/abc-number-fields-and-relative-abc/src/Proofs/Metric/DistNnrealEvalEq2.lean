import Proofs.General.AuxLemmas1399
import Proofs.General.CardLe14
import Proofs.Measure.MeasureFilterContinuousEq
import Proofs.Measure.MeasurableMeasureIntegrable2
import Proofs.Measure.MeasureMatrixFilterDefs3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020
open aux_sym_5167.G (aux_sym_788 AuxStruct196)
open aux_sym_4249.AuxNs4096 (aux_sym_7815)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

namespace AuxNs4399

theorem aux_eq_lem_13833 {F' : Type} [Field F'] (B : AuxStruct53 F') (g : aux_sym_4202)
    {S : B.M.Sub Unit} (hS : (B.act.hom g).app Unit S = S) : B.aux_sym_192 g (aux_sym_6440.aux_sym_294 S) = aux_sym_6440.aux_sym_294 S := by
  refine aux_sym_6440.ext (funext fun c => ?_)
  rw [AuxStruct53.aux_sym_4406, aux_sym_6440.aux_sym_4019]
  split_ifs
  · simp
  · exact hS
  · simp

theorem aux_le_lem_5978 {A : AuxStruct6} {n : ℕ} {K : aux_sym_190 A n} (hK : K.AuxNs2514) {α : Type} (x : aux_sym_7815 α)
    (aux_sym_2965 : aux_decl_877 x ≤ K.Q) :
    (aux_decl_877 x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60) ≤ (1 / (K.Q : ℝ) ^ 15) ^ 2 := by
  have hsz' : (aux_decl_877 x : ℝ) ≤ K.Q := by exact_mod_cast aux_sym_2965
  have e₁ : (1 : ℝ) / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    one_div_le_one_div_of_le (hK.aux_lt_lem_883 32) (hK.aux_le_lem_42 (by norm_num))
  have e₂ : (aux_decl_877 x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60) ≤
      (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) := by
    calc (aux_decl_877 x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60)
        ≤ (aux_decl_877 x : ℝ) * (2 / (K.Q : ℝ) ^ 32) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          rw [show (2 : ℝ) / (K.Q : ℝ) ^ 32 = 1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 32 by ring]
          linarith
      _ ≤ (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) := by
          rw [pow_one]
          exact mul_le_mul_of_nonneg_right hsz' (by positivity)
  have e₃ : (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) = 2 / (K.Q : ℝ) ^ 31 := hK.aux_lem_21413 2 rfl
  have e₄ : 100 * (1 / (K.Q : ℝ) ^ 31) ≤ 1 / (K.Q : ℝ) ^ 30 :=
    hK.aux_le_lem_17 zero_le_one (by norm_num)
  have e₅ : (1 / (K.Q : ℝ) ^ 15) ^ 2 = 1 / (K.Q : ℝ) ^ 30 := by
    rw [div_pow, one_pow, ← pow_mul]
  have e₆ : (2 : ℝ) / (K.Q : ℝ) ^ 31 = 2 * (1 / (K.Q : ℝ) ^ 31) := by ring
  have h_step_32392 : (0 : ℝ) < 1 / (K.Q : ℝ) ^ 31 := one_div_pos.2 (hK.aux_lt_lem_883 31)
  rw [e₅]
  linarith

end AuxNs4399

open AuxNs4399 in
theorem aux_lem_19339 : auxDef_4404 := by
  intro _ fix aux_sym_9546 aux_sym_8871 A n ι _ _ K dep τ a hK hS V x hx aux_sym_2965
  have hat : x.AuxNs366 fun i => a.AuxNs915 (V.val i) (V.aux_sym_3124 i) (1 / (K.Q : ℝ) ^ 32) 3 :=
    aux_sym_7815.AuxNs366.mono (fun i hi => ((aux_sym_8871 a hK hS V).2 i hi).1) hx
  have hc : aux_decl_877 x * (3 + 1) ≤ K.Q ^ 9 := by
    have h₁ := hK.aux_le_lem_7539 (i := 1) (j := 9) (by norm_num)
    rw [pow_one] at h₁
    generalize K.Q ^ 9 = M at h₁ ⊢
    omega
  have hc' : ((aux_decl_877 x * (3 + 1) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hc
  obtain ⟨h_step_33896, aux_sym_8921, B, hB, h_step_50292⟩ := (aux_sym_9546 a hK hS).1 V.val V.aux_sym_3124 _ _ x hat hc
  have hfix : auxDef_594 (K := K) (dep := dep) fun P E => x.eval fun i => V.aux_sym_3124 i P E :=
    (fix K dep).2 V.aux_sym_3124 x fun i => (fix K dep).1 _ _ _ _
  have hdim : (0 : ℝ) ≤ A.dim := zero_le_one.trans A.aux_sym_10455
  refine ⟨h_step_33896, ?_, fun N => ⟨B, hB.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc' hK.aux_le_lem_9047) hdim), fun P hP h_step_55255 E hE => ?_⟩⟩
  · have := mul_le_mul_of_nonneg_right hc' hK.aux_lt_lem_780.le
    linarith
  have hd := h_step_50292 P hP h_step_55255
  refine ⟨(N : ℝ≥0) • aux_sym_6440.aux_sym_294 (x.eval fun i => V.aux_sym_3124 i P E), fun h hh => ?_, ?_⟩
  · change (A.aux_sym_81 P).aux_sym_192 h _ = _
    rw [AuxStruct53.eq_of_nnreal_lem_290, aux_eq_lem_13833 _ h (hfix P hP E hE.1 h hh)]
  · rw [AuxStruct6.eq_of_nnreal_lem_449, aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem, AuxStruct6.aux_eq_lem_400, NNReal.coe_natCast, div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
    have key : dist (aux_sym_6440.aux_sym_294 (A.aux_sym_27 P (x.eval V.val))) (aux_sym_6440.aux_sym_294 (x.eval fun i => V.aux_sym_3124 i P E)) ^ 2
        ≤ (1 / (K.Q : ℝ) ^ 15) ^ 2 := by
      rw [aux_sym_4249.aux_sym_6440.AuxNs820.dist_eq_lem_60]
      exact (hd E hE).trans (aux_le_lem_5978 hK x aux_sym_2965)
    have h₀ : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 15 := (one_div_pos.2 (hK.aux_lt_lem_883 15)).le
    have h₁ := dist_nonneg (x := aux_sym_6440.aux_sym_294 (A.aux_sym_27 P (x.eval V.val)))
      (y := aux_sym_6440.aux_sym_294 (x.eval fun i => V.aux_sym_3124 i P E))
    generalize (1 : ℝ) / (K.Q : ℝ) ^ 15 = r at key h₀ ⊢
    generalize dist (aux_sym_6440.aux_sym_294 (A.aux_sym_27 P (x.eval V.val)))
      (aux_sym_6440.aux_sym_294 (x.eval fun i => V.aux_sym_3124 i P E)) = δ at key h₁ ⊢
    nlinarith

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
