module
public import Proofs.Matrix.MatrixIdealAlgHom
public import Proofs.Measure.MeasureIntegralPoly7
public import Proofs.Measure.MeasurePolyMatrix14
public import Proofs.Matrix.MatrixIdealAlgHomLe
public import Proofs.Polynomial.PolyMatrixDet44
public import Proofs.Metric.DistNnrealLe19
public import Proofs.Measure.MeasureIntegralFilterExists2
public import Proofs.Measure.MeasureMatrixTendsto15
public import Proofs.Measure.MeasurableMeasureIntegrableEq39
public import Proofs.Measure.MeasurableMeasureIntegrableLe64
public import Proofs.Measure.MeasureFilterDistEqZero4
public import Proofs.Measure.MeasurableMeasureIntegrableDefs4
public import Proofs.Measure.MeasureIntegrableIntegralEq64
public import Proofs.Measure.MeasurePolySubmoduleLe

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped ENNReal NNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 aux_sym_10033

namespace AuxNs281
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : AuxNs281 𝔽 O M P 𝔓)

theorem measure_integrable_lem_2 (c : AuxStruct209 M) (s : O) (E : ℝ) :
    MeasureTheory.Integrable fun a => B.iInfDef_5 (c.step a) s E := by
  have h := aux_sym_10033.AuxNs784.integrable_lem_91 c (fun 𝔟 => B.iInfDef_5 𝔟 s E) (B.aux_eq_zero_lem_43 s E)
    (B.aux_eq_zero_lem_1446 s E)
  simpa using h

theorem integral_le_lem_16 (c : AuxStruct209 M) {s u : O} (aux_sym_10045 : s ≠ u) (hP : s - u ∈ 𝔓) {z : M.F} {R : ℕ}
    (hz : AuxNs2652 z R) :
    c.matrixDef_241 (toF (auxDef_653 u)) z R - z.aux_sym_181 * (c.aux_sym_347 (algebraMap O 𝔽 s, 1)).aux_sym_181 -
        ∫ a, B.iInfDef_5 (c.step a) s (2 * R) ≤
      B.aux_sym_195.b (c.aux_sym_347 (algebraMap O 𝔽 s, 1)) (B.aux_sym_195.aux_sym_344 z) := by
  classical
  set p : 𝔽 × 𝔽 := (algebraMap O 𝔽 s, 1) with h_step_12248
  have hp : p ≠ 0 := by simp [h_step_12248, Prod.ext_iff]
  have h_step_34699 : s - u ≠ 0 := sub_ne_zero.2 aux_sym_10045
  have hw1 : 1 ≤ B.val (s - u) := (B.aux_sym_1310 (s - u) h_step_34699 1).1 (by simpa using hP)
  set aux_sym_521 : ℝ≥0 := (B.val (s - u) : ℝ≥0) with aux_sym_5980
  set w : ℝ := (B.val (s - u) : ℝ) with hw
  have h_step_22472 : 0 < w := by rw [hw]; exact_mod_cast hw1
  have hqr : ((aux_sym_521 : ℝ≥0) : ℝ) = w := by simp [aux_sym_5980, hw]
  have hm : aux_sym_127 (M.Sub Unit) = 1 := B.aux_sym_1852
  set y := c.aux_sym_347 p with hy
  have aux_sym_5024 : ∀ a, y.step a = (c.step a).aux_sym_347 p := fun a => AuxNs639.aux_sym_1662 _ a
  have h_step_8513 : (Set.range y.step).Finite := by
    have hsub : Set.range y.step ⊆ (fun 𝔟 : AuxNs4727 M => 𝔟.aux_sym_347 p) '' Set.range c.step := by
      rintro _ ⟨a, rfl⟩
      exact ⟨c.step a, ⟨a, rfl⟩, (aux_sym_5024 a).symm⟩
    exact (c.fin.image _).subset hsub
  set n0 := B.aux_sym_195.aux_sym_344 (aux_sym_521 • z) with aux_sym_1930
  have h_step_53565 : B.aux_sym_195.aux_sym_10069 n0 = 0 := (B.aux_sym_195.dist_nnreal_eq_zero_lem (aux_sym_521 • z) 0).2.1
  have hg : (toF (auxDef_653 u) : Matrix (Fin 2) (Fin 2) 𝔽).det ≠ 0 := by
    simp [auxDef_653, Matrix.det_fin_two]
  set f : AuxNs4727 M → ℝ := fun 𝔟 =>
    𝔟.matrixDef_241 (toF (auxDef_653 u)) z R - z.aux_sym_181 * 𝔟.aux_sym_332 - B.iInfDef_5 𝔟 s (2 * R) with hf
  have hI1 : MeasureTheory.Integrable fun a =>
      (c.step a).matrixDef_241 (toF (auxDef_653 u)) z R - if a < 0 then z.aux_sym_181 else 0 :=
    aux_sym_10033.AuxNs784.integrable_lem_91 c (fun 𝔟 => 𝔟.matrixDef_241 (toF (auxDef_653 u)) z R)
      (by simp only [aux_sym_10033.AuxNs784.eq_of_matrix_det_lem_94 hg hz, aux_sym_6440.aux_eq_zero_lem_892, aux_eq_zero_lem_1076])
      (by simp only [aux_sym_10033.AuxNs784.eq_of_matrix_det_lem_94 hg hz, aux_sym_6440.aux_eq_lem_4633])
  have hI2 := aux_sym_6440.integrable_lt_lem y
  have aux_sym_6526 := B.measure_integrable_lem_2 c s (2 * R)
  have hfeq : (fun a => f (c.step a)) = fun a =>
      ((c.step a).matrixDef_241 (toF (auxDef_653 u)) z R - if a < 0 then z.aux_sym_181 else 0) -
        z.aux_sym_181 * (AuxStruct315.val (y.step a) - if a < 0 then aux_sym_127 (M.Sub Unit) else 0) -
          B.iInfDef_5 (c.step a) s (2 * R) := by
    funext a
    rw [aux_sym_5024 a, aux_sym_3844.aux_eq_lem_4150, AuxNs4727.aux_sym_5305 _ hp, hm]
    simp only [hf]
    split_ifs <;> ring
  have aux_sym_5952 : MeasureTheory.Integrable fun a =>
      ((c.step a).matrixDef_241 (toF (auxDef_653 u)) z R - if a < 0 then z.aux_sym_181 else 0) -
        z.aux_sym_181 * (AuxStruct315.val (y.step a) - if a < 0 then aux_sym_127 (M.Sub Unit) else 0) :=
    hI1.sub (hI2.const_mul _)
  have h_step_21752 : ∫ a, f (c.step a) =
      c.matrixDef_241 (toF (auxDef_653 u)) z R - z.aux_sym_181 * y.aux_sym_181 - ∫ a, B.iInfDef_5 (c.step a) s (2 * R) := by
    rw [hfeq, MeasureTheory.integral_sub aux_sym_5952 aux_sym_6526,
      MeasureTheory.integral_sub hI1 (hI2.const_mul _), MeasureTheory.integral_const_mul,
      ← aux_sym_6440.integral_lt_lem_2]
    rfl
  have hfint : MeasureTheory.Integrable fun a => f (c.step a) := by
    rw [hfeq]
    exact aux_sym_5952.sub aux_sym_6526
  have hgint : MeasureTheory.Integrable fun a => B.aux_sym_195.T.aux_sym_6907 (B.aux_sym_195.aux_sym_2528 ((c.step a).aux_sym_347 p)) n0.pt.1 := by
    have h' := aux_sym_10033.AuxNs784.integrable_lem_91 (r := 0) c (fun 𝔟 => B.aux_sym_195.T.aux_sym_6907 (B.aux_sym_195.aux_sym_2528 (𝔟.aux_sym_347 p)) n0.pt.1)
      (by
        simp only [AuxNs4727.aux_eq_lem_3140]
        rw [B.aux_sym_195.aux_eq_lem_7196]
        exact aux_sym_223.aux_eq_zero_lem_1671 n0.pt.2)
      (by
        simp only [AuxNs4727.aux_eq_lem_3140]
        rw [B.aux_sym_195.aux_eq_lem_9487, aux_sym_223.AuxNs2376.aux_eq_lem_6685 n0.pt.2]
        exact h_step_53565)
    simp only [ite_self, sub_zero] at h'
    exact h'
  have aux_sym_2202 : ∀ a, w * f (c.step a) ≤ B.aux_sym_195.T.aux_sym_6907 (B.aux_sym_195.aux_sym_2528 ((c.step a).aux_sym_347 p)) n0.pt.1 :=
    fun a => B.nnreal_le_lem_79 (c.deg a) aux_sym_10045 hP hz
  have hmono : ∫ a, w * f (c.step a) ≤ ∫ a, B.aux_sym_195.T.aux_sym_6907 (B.aux_sym_195.aux_sym_2528 ((c.step a).aux_sym_347 p)) n0.pt.1 :=
    MeasureTheory.integral_mono (hfint.const_mul w) hgint aux_sym_2202
  rw [MeasureTheory.integral_const_mul, h_step_21752] at hmono
  have hby : B.aux_sym_195.b y n0 = ∫ a, B.aux_sym_195.T.aux_sym_6907 (B.aux_sym_195.aux_sym_2528 ((c.step a).aux_sym_347 p)) n0.pt.1 := by
    rw [B.aux_sym_195.integral_eq_lem_105 y h_step_8513 n0 h_step_53565]
    simp_rw [aux_sym_5024]
  rw [← hby] at hmono
  have h_step_25184 : ∀ n, B.aux_sym_195.b y n = B.aux_sym_195.b y.aux_sym_2728 n := fun n => by
    have h' := B.aux_sym_195.aux_sym_1544 1 (-y.aux_sym_181) y n
    rw [one_smul, NNReal.coe_one, one_mul] at h'
    exact h'.symm
  have h_step_13830 : ∀ (x : M.F) (t : ℝ≥0), B.aux_sym_195.aux_sym_344 (t • x) = B.aux_sym_195.aux_sym_344 (t • x.aux_sym_2728) := by
    intro x t
    show B.aux_sym_195.fld_2693 (t • x).aux_sym_2728 = B.aux_sym_195.fld_2693 (t • x.aux_sym_2728).aux_sym_2728
    rw [aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_6440.aux_eq_lem_9342 hm]
  have hy0 : y.aux_sym_2728.aux_sym_181 = 0 := aux_sym_6440.aux_eq_zero_lem_991 hm y
  have hx0 : (aux_sym_521 • z.aux_sym_2728).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, aux_sym_6440.aux_eq_zero_lem_991 hm, mul_zero]
  have aux_sym_1386 : (1 : ℝ≥0) ≤ aux_sym_521 := by rw [aux_sym_5980]; exact_mod_cast hw1
  have h_step_44071 : aux_sym_521⁻¹ ≤ 1 := inv_le_one_of_one_le₀ aux_sym_1386
  have aux_sym_9897 := le_of_nnreal_lem_52 B.aux_sym_195 hy0 hx0 h_step_44071
  have aux_sym_2439 : aux_sym_521 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos aux_sym_1386)
  have h_step_55426 : aux_sym_521⁻¹ • aux_sym_521 • z.aux_sym_2728 = z.aux_sym_2728 := by rw [smul_smul, inv_mul_cancel₀ aux_sym_2439, one_smul]
  rw [h_step_55426] at aux_sym_9897
  have e1 : B.aux_sym_195.b y n0 = B.aux_sym_195.b y.aux_sym_2728 (B.aux_sym_195.aux_sym_344 (aux_sym_521 • z.aux_sym_2728)) := by
    rw [h_step_25184, aux_sym_1930, h_step_13830]
  have e2 : B.aux_sym_195.b y (B.aux_sym_195.aux_sym_344 z) = B.aux_sym_195.b y.aux_sym_2728 (B.aux_sym_195.aux_sym_344 z.aux_sym_2728) := by
    rw [h_step_25184]
    have h' := h_step_13830 z 1
    rw [one_smul, one_smul] at h'
    rw [h']
  rw [e2]
  have h_step_13440 : ((aux_sym_521⁻¹ : ℝ≥0) : ℝ) = 1 / w := by rw [NNReal.coe_inv, hqr, one_div]
  rw [h_step_13440, ← e1] at aux_sym_9897
  calc _ = 1 / w * (w * (c.matrixDef_241 (toF (auxDef_653 u)) z R - z.aux_sym_181 * y.aux_sym_181 -
          ∫ a, B.iInfDef_5 (c.step a) s (2 * R))) := by field_simp
    _ ≤ 1 / w * B.aux_sym_195.b y n0 := by gcongr
    _ ≤ _ := aux_sym_9897

end AuxNs281
end aux_sym_9833.Field
