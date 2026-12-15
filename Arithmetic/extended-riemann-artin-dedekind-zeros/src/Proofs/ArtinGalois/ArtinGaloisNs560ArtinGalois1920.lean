module
public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.CoreArithmetic.FieldRingArtinGaloisEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs560
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_1920 {E : SchemesCurvesNs564 L} {m r e : ℕ} (h0 : E.SchemesCurvesNs40 m r (E.P ^ e))
    (h4 : E.SchemesCurvesNs40 m r (E.P ^ e * E.Υ ^ 4)) : E.SchemesCurvesNs40 m r (E.P ^ e * E.Υ ^ 2) := by
  obtain ⟨a1, a2, -⟩ := h0
  obtain ⟨-, -, a3⟩ := h4
  have h_le_hyp_814 : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne _)
  have hle : E.P ^ e ≤ E.P ^ e * E.Υ ^ 2 := Nat.le_mul_of_pos_right _ (pow_pos h_le_hyp_814 2)
  refine ⟨a1.trans (by exact_mod_cast hle), a2.trans hle, Or.inl ?_⟩
  have h23 : E.P ^ e * E.Υ ^ 2 * E.Υ ≤ E.P ^ e * E.Υ ^ 4 := by
    rw [mul_assoc, ← pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h_le_hyp_814 (by norm_num))
  rcases a3 with a3 | a3
  · exact h23.trans ((Nat.le_mul_of_pos_right _ h_le_hyp_814).trans a3)
  · exact h23.trans a3.le

theorem artin_galois_prop_lem_870 {E : SchemesCurvesNs564 L} {m q q' : ℕ} {a b : ConvexMeasureNs884 L} (ha : E.ArtinGaloisNs1154 m a q) (hb : E.ArtinGaloisNs1154 m b q') :
    E.ArtinGaloisNs1154 m a q' :=
  ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, hb.2.2.2.2⟩

theorem zmod_eq_lem_760 (E : SchemesCurvesNs564 L) (r : ℕ) {q : ℕ} (X : towerBound → convexMeasureDef_696 E.w.D q) (o : towerBound) (j : E.w.D) :
    E.tensor_liouville_le_lem_2 r X o j = (((X o j).val : ℕ) : ZMod (E.P ^ r)) := by
  simp only [SchemesCurvesNs564.tensor_liouville_le_lem_2, zmodDef_370, artin_galois_eq_lem_6138]
  push_cast
  rfl

theorem zmod_eq_lem_466 {n q : ℕ} [NeZero q] (h : n ∣ q) (x : ZMod q) :
    ((x.val : ℕ) : ZMod n) = ZMod.castHom h (ZMod n) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

theorem zmod_eq_lem_602 (E : SchemesCurvesNs564 L) (r : ℕ) {q : ℕ} [NeZero q] (d : E.P ^ r ∣ q) (X : towerBound → convexMeasureDef_696 E.w.D q)
    (o : towerBound) (j : E.w.D) : E.tensor_liouville_le_lem_2 r X o j = ZMod.castHom d (ZMod (E.P ^ r)) (X o j) := by
  rw [zmod_eq_lem_760, zmod_eq_lem_466 d]

theorem artin_galois_eq_lem_9778 (E : SchemesCurvesNs564 L) {r e : ℕ} (hr : r ≤ e) {q₂ h_step_hyp_62198 q₀ coeff_sum_mem_lem_80 : ℕ} [NeZero q₂] [NeZero h_step_hyp_62198]
    (h₂ : E.P ^ e ∣ q₂) (h₄ : E.P ^ e ∣ h_step_hyp_62198)
    (X : towerBound → convexMeasureDef_696 E.w.D q₂) (Y : towerBound → convexMeasureDef_696 E.w.D q₀) (H' : towerBound → convexMeasureDef_696 E.w.D coeff_sum_mem_lem_80) :
    E.tensor_liouville_le_lem_2 r (E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r (fun ω j => -X ω j) H' h_step_hyp_62198) (E.mvpoly_poly_deriv_exists_lem_52 X Y)) = E.tensor_liouville_le_lem_2 r Y := by
  have h_prod_le_hyp_18 : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ hr
  have d₂ : E.P ^ r ∣ q₂ := h_prod_le_hyp_18.trans h₂
  have h_step_hyp_28846 : E.P ^ r ∣ h_step_hyp_62198 := h_prod_le_hyp_18.trans h₄
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  funext o j
  rw [zmod_eq_lem_602 E r h_step_hyp_28846, zmod_eq_lem_760]
  simp only [SchemesCurvesNs564.mvpoly_poly_deriv_exists_lem_52, SchemesCurvesNs564.zmodDef_134, map_add, map_natCast]
  rw [zmod_eq_lem_466 d₂, map_add, map_natCast, zmod_eq_lem_602 E r d₂, map_neg]
  push_cast
  have hz : ((E.P : ZMod (E.P ^ r))) ^ r = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [ZMod.natCast_zmod_val, hz, zero_mul, add_zero]
  abel

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs560

end
