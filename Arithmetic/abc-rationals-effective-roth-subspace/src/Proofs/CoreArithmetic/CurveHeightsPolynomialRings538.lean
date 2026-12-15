import Proofs.CoreArithmetic.EffectiveAbcEngineCoreArithmeticLePart10
import Proofs.CoreArithmetic.EffectiveAbcEngineCoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs3914CoreArithmeticEqPart7

namespace Arithmetic2.CurveHeights
def polynomialRingsDef_538 (m : ℕ) : ℕ := (100 * m ^ 3) ^ 12
def polynomialRingsDef_632 (c n E k : ℕ) : ℕ := (k + 1) * EffectiveAbcEngine.coreArithmeticDef_2604 c n E ^ 2
def polynomialRingsDef_524 (a s n k : ℕ) : ℕ :=
  polynomialRingsDef_632 ((2 * s + 3) * a) n (EffectiveAbcEngine.coreArithmeticDef_2032 s k) (MatrixLinearNs1664.coreArithmeticDef_2322 a s n k)
def IsMvpolyPolyCardLePred12 (a s n k : ℕ) : ℕ := (polynomialRingsDef_538 (polynomialRingsDef_524 a s n k) + 1) * MatrixLinearNs1664.coreArithmeticDef_2322 a s n k
end Arithmetic2.CurveHeights

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.CurveHeights
open EffectiveAbcEngine

section
open PlacedTensorLiouville PlacedTensorLiouville.Heights E E.CoreArithmeticNs3914

theorem polynomial_rings_prop_lem_970 (T : WittSubspaceNs848) (polynomial_rings_prop_lem_952 : T.V → ℝ) (s : MatrixLinearNs1650.CoreArithmeticNs3364) (m : ℕ) (J : ℝ) (hyp : CoreArithmeticNs2322.MatrixLinearNs104 T s m)
    (hl : ∀ r ∈ T.rules, 0 ≤ polynomial_rings_prop_lem_952 r.z ∧ polynomial_rings_prop_lem_952 r.z ≤ T.k) (matrix_eq_zero_lem_168 : coreArithmeticDef_850 T.n m ≤ J) :
    IsPrimeZmodExistsPred8 T polynomial_rings_prop_lem_952 s m (polynomialRingsDef_538 m) J :=
  core_arithmetic_prop_lem_1198 core_arithmetic_eq_lem_18876 (core_arithmetic_eq_lem_5848 @core_arithmetic_eq_lem_8736) hyp hl matrix_eq_zero_lem_168 le_rfl
end

section
open PlacedTensorLiouville PlacedTensorLiouville.Heights E

theorem polynomial_rings_prop_of_card_lem_12 (T : WittSubspaceNs848) (polynomial_rings_prop_lem_952 : T.V → ℝ) (c E : ℕ) (wf : T.MatrixLinearNs126) (hτ : ∀ l, T.τ l ≤ 1)
    (hc : Fintype.card T.ι ≤ c) (hE : 4 ≤ E) (sp : IsCoreArithmeticLePred260 T polynomial_rings_prop_lem_952 (1 / E)) :
    IsPrimeExistsPred30 T polynomial_rings_prop_lem_952 (1 / E) (coreArithmeticDef_850 T.n (polynomialRingsDef_632 c T.n E T.k)) (polynomialRingsDef_538 (polynomialRingsDef_632 c T.n E T.k)) := by
  intro J matrix_eq_zero_lem_168 M hM h_matrix_hyp_10
  obtain ⟨s, coreArithmeticDef_2880, h_step_hyp_6876, convexMeasureDef_132, sF, witt_subspace_eq_of_mvpoly_poly_lem_350⟩ := core_arithmetic_eq_lem_12134 T.dep T.n c E wf.ne wf.dep hc hE
  have MatrixLinearNs1284 : 4 ≤ coreArithmeticDef_2604 c T.n E := by
    have pos : 0 < coreArithmeticDef_2604 c T.n E := Nat.pos_of_ne_zero fun h => by
      rw [h, Nat.cast_zero, zero_mul] at sF
      exact absurd sF (by norm_num)
    exact Nat.le_of_dvd pos ((Dvd.intro _ rfl).mul_right _)
  unfold polynomialRingsDef_632 at matrix_eq_zero_lem_168 ⊢
  generalize coreArithmeticDef_2604 c T.n E = F at *
  have CoreArithmeticNs2568 : (4 : ℝ) ≤ E := by exact_mod_cast hE
  have he : (0 : ℝ) ≤ 1 / E := by positivity
  have matrix_linear_eq_zero_lem_1192 : (1 : ℝ) / E ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) CoreArithmeticNs2568
  generalize (1 : ℝ) / E = e at *
  have linear_recurrence_eq_lem_476 : (0 : ℝ) < T.k := Nat.cast_pos.2 wf.card.2.2
  have h_le_hyp_10682 : (4 : ℝ) ≤ F := by exact_mod_cast MatrixLinearNs1284
  have hm : (((T.k + 1) * F ^ 2 : ℕ) : ℝ) = (T.k + 1) * F * F := by push_cast; ring
  have h_lt_hyp_1158 : 4 * ((T.k : ℝ) + 1) ≤ (T.k + 1) * F := by nlinarith
  have ArtinGaloisNs1316 : (F : ℝ) ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have km : (T.k : ℝ) + 1 ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have ConvexMeasureNs1902 : 0 ≤ J := (Nat.cast_nonneg _).trans matrix_eq_zero_lem_168
  obtain ⟨q, hq, h_dvd_hyp_212, norm_le_lem_540, hy⟩ :=
    polynomial_rings_prop_lem_970 (IsCoreArithmeticLePred212 e T) (fun v => (1 - e) * polynomial_rings_prop_lem_952 v - e) s ((T.k + 1) * F ^ 2) J
    ⟨card_eq_lem_666 wf he matrix_linear_eq_zero_lem_1192 sp, hτ, Nat.cast_le.1 ((le_add_of_nonneg_right zero_le_one).trans km), coreArithmeticDef_2880.trans ArtinGaloisNs1316, h_step_hyp_6876, convexMeasureDef_132,
      sF.trans (mul_le_mul_of_nonneg_right ArtinGaloisNs1316 s.convex_measure_le_lem_744.le)⟩
    (fun r' hr' => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
      exact core_arithmetic_le_lem_216 he matrix_linear_eq_zero_lem_1192 (sp r hr).1 (sp r hr).2.1)
    matrix_eq_zero_lem_168 M hM (h_matrix_hyp_10.trans (mul_le_mul_of_nonneg_right (by linarith) ConvexMeasureNs1902))
  refine ⟨q, hq, h_dvd_hyp_212, norm_le_lem_540, fun y a hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, X, h_not_hyp_164, ex, un, h_mem_hyp_2170, h_step_hyp_48762, rules⟩ := hy y a (core_arithmetic_prop_lem_1648 hV)
  have σ1 : 1 ≤ σ := by linarith
  have MatrixLinearNs996 := s.convex_measure_le_lem_744
  have low : ((T.k : ℝ) + 1) * F ≤ s.N * σ :=
    calc ((T.k : ℝ) + 1) * F ≤ (T.k + 1) * F * (F * s.N) := le_mul_of_one_le_right (by positivity) sF
      _ = s.N * ((T.k + 1) * F * F) := by ring
      _ ≤ s.N * σ := mul_le_mul_of_nonneg_left (hm ▸ h_mem_hyp_2170) MatrixLinearNs996.le
  have high : s.N * σ ≤ σ := mul_le_of_le_one_left (by linarith) convexMeasureDef_132
  refine ⟨p, hp, (1 - e) * (s.N * σ), h_not_hyp_164, ?_, by nlinarith, ?_, fun y' hy' => ?_⟩
  · exact_mod_cast (km.trans h_mem_hyp_2170).trans ((le_self_pow₀ σ1 (by norm_num)).trans h_step_hyp_48762)
  · exact (pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) (by nlinarith) 3).trans h_step_hyp_48762
  · have law := witt_subspace_eq_of_mvpoly_poly_lem_350 p W ζ σ X y' T.k wf.card.2.2 ex un h_mem_hyp_2170 h_step_hyp_48762
    refine ⟨_, law, core_arithmetic_eq_lem_3106 he matrix_linear_eq_zero_lem_1192 (by linarith) ?_ law.nonneg (rules y' hy')⟩
    rw [hm, mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) linear_recurrence_eq_lem_476, ← mul_assoc, mul_comm (F : ℝ)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
end

end Arithmetic2.CurveHeights
