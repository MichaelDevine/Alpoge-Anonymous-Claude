module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.ArtinGaloisNs36ArtinGalois1838
public import Proofs.CombinatoricsGraph.ArtinGaloisNs3154SumExists126

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2470
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.SchemesCurvesNs564

variable {D : Type} [Fintype D] [DecidableEq D]

def IsZmodPropPred14 (q s : ℕ) : convexMeasureDef_696 D q × convexMeasureDef_696 D s ≃ convexMeasureDef_696 D q × convexMeasureDef_696 D s where
  toFun p := (fun j => p.1 j - (((p.2 j).val : ℕ) : ZMod q), p.2)
  invFun p := (fun j => p.1 j + (((p.2 j).val : ℕ) : ZMod q), p.2)
  left_inv p := by ext j <;> simp
  right_inv p := by ext j <;> simp

theorem convex_measure_eq_lem_1114 {q s : ℕ} [NeZero q] [NeZero s] {X : towerBound → convexMeasureDef_696 D q} {Y : towerBound → convexMeasureDef_696 D s}
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) : MatrixLinearNs1134 (fun ω j => X ω j - (((Y ω j).val : ℕ) : ZMod q)) := by
  have h2 := convex_measure_eq_lem_4042 h (IsZmodPropPred14 q s)
  exact convex_measure_eq_lem_6298 (E' := fun ω => Y ω) h2

omit [DecidableEq D] in
theorem artin_galois_eq_lem_4944 {O : Type} [CommRing O] (bs : Module.Basis D ℤ O) {s : ℕ} (x : convexMeasureDef_696 D s) (j : D) :
    bs.repr (AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 bs x) j = ((x j).val : ℤ) := by
  unfold AnalyticZeroFree.Field.core_arithmetic_iff_lem_206
  rw [Module.Basis.repr_sum_self]

omit [DecidableEq D] in
theorem zmod_eq_lem_1014 {O : Type} [CommRing O] (bs : Module.Basis D ℤ O) {q s : ℕ} (x : convexMeasureDef_696 D q) (d : convexMeasureDef_696 D s) :
    (fun j => x j - (((d j).val : ℕ) : ZMod q)) = coreArithmeticDef_818 bs x (-(AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 bs d)) := by
  funext j
  simp [coreArithmeticDef_818, zmodDef_370, artin_galois_eq_lem_4944, sub_eq_add_neg]

theorem core_arithmetic_le_lem_3886 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : SchemesCurvesNs564 L) {m r q : ℕ}
    (hS : E.SchemesCurvesNs40 m r q) (hc : 1 ≤ E.matrixDef_284) (hZT : E.Z ≤ E.sc.T) :
    (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / q ≤ E.sc.τ / 8 := by
  obtain ⟨⟨⟨-, h_mem_hyp_2884⟩, h_eq_hyp_6304⟩, -⟩ := E.exp_eventually_lem_18
  obtain ⟨-, -, h_step_hyp_55652, h_le_hyp_10894, -⟩ := h_eq_hyp_6304
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) hT
  have h1 : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ val_fld_5822 (by omega)) h_step_hyp_55652
  have h_ne_zero_hyp_1696 : 0 < E.g.β := by linarith
  have h_mem_hyp_3552 : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have h2 : E.g.β * E.sc.T ≤ E.sc.lo := le_trans (le_self_pow₀ h_mem_hyp_3552 (by omega)) h_le_hyp_10894
  have h3 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.prop_fld_1228
    simpa [SchemesCurvesNs564.Υ, SchemesCurvesNs564.P] using this
  have h_lt_hyp_598 : 0 < (E.Υ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hP2 : 2 ≤ E.P := le_trans (by norm_num) E.core_arithmetic_le_lem_6742
  have hD : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have deriv_coeff_nat_deg_le_lem_6 := E.pow_le
    have : (Fintype.card E.w.D : ℝ) ≤ ((E.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by
      have h := Nat.lt_pow_self (n := Fintype.card E.w.D) (by omega : 1 < E.P)
      exact_mod_cast h.le
    exact le_trans this (by simpa [SchemesCurvesNs564.P] using deriv_coeff_nat_deg_le_lem_6)
  have hq : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 ≤ q := by exact_mod_cast hS.2.1
  have h_prod_le_hyp_18 : 0 < ((E.P ^ r : ℕ) : ℝ) := by
    have : 0 < E.P ^ r := pow_pos (by omega) r
    exact_mod_cast this
  have h_le_hyp_8702 : 0 ≤ E.sc.τ := E.sc.core_arithmetic_lt_lem_244.le
  have h_le_hyp_4162 : (E.g.β * E.sc.T) ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by
    have ha : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    calc (E.g.β * E.sc.T) ^ 4 = ((E.g.β * E.sc.T) ^ 2) ^ 2 := by ring
      _ ≤ (E.sc.lo ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) ha 2
      _ ≤ (E.Υ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
  have schemes_curves_mem_lem_272 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 4 ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 :=
    mul_le_mul h_mem_hyp_2884 h_le_hyp_4162 (by positivity) h_le_hyp_8702
  have core_arithmetic_eq_lem_1694 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 4 = E.g.β ^ 3 * E.sc.T ^ 4 := by
    field_simp
  have prop_fld_1940 : E.sc.T ^ 3 * E.sc.T ^ 4 ≤ E.g.β ^ 3 * E.sc.T ^ 4 := by
    have := pow_le_pow_left₀ (by positivity) h1 3
    nlinarith [pow_pos (by positivity : (0:ℝ) < E.sc.T) 4]
  have h_le_hyp_14932 : 8 * E.sc.T ≤ E.sc.T ^ 3 * E.sc.T ^ 4 := by
    have core_arithmetic_eq_lem_23628 : (8 : ℝ) ≤ E.sc.T ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 6)
    nlinarith
  have key : (Fintype.card E.w.D : ℝ) * 8 ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 := by linarith
  calc (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / q
      ≤ (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / (((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hq
    _ = (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) ^ 2 := by field_simp
    _ ≤ E.sc.τ / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        exact key

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2470

end
