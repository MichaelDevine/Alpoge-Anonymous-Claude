module
public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.SchemesCurvesNs564Star
public import Proofs.ArtinGalois.ArtinGaloisNs1098ArtinGalois1956
public import Proofs.ArtinGalois.ArtinGaloisNs560ArtinGalois1920

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2994
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field
open PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_le_lem_466 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r e : ℕ) (c₁ c₀ : ConvexMeasureNs884 L) (c : ν → ConvexMeasureNs884 L)
      (X : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e))
      (H : towerBound → convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ν → towerBound → convexMeasureDef_696 E.w.D (E.P ^ e)),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e →
      E.ArtinGaloisNs1154 m c₁ (E.P ^ e * E.Υ ^ 2) → E.ArtinGaloisNs1154 m c₀ (E.P ^ e) → E.ArtinGaloisNs1154 m c₀ (E.P ^ e * E.Υ ^ 4) →
      (∀ z, E.ArtinGaloisNs1154 m (c z) (E.P ^ e)) →
      E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ c₁ → E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ c₀ → (∀ z, E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ (c z)) →
      E.SchemesCurvesNs40 m r (E.P ^ e) → E.SchemesCurvesNs40 m r (E.P ^ e * E.Υ ^ 2) → E.SchemesCurvesNs40 m r (E.P ^ e * E.Υ ^ 4) →
      MatrixLinearNs1134 (fun ω => (X ω, Y ω, H ω, fun z => T z ω)) →
      dist (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 c₁ _ X ⊞₂ E.ℛ.matrix_linear_exists_lem_470 c₀ _ Y ⊞₂ E.artinGaloisDef_332 c (fun _ => E.P ^ e) T))
        (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 c₁ _ X ⊞₂ E.ℛ.matrix_linear_exists_lem_470 c₀ _ (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) ⊞₂
          E.artinGaloisDef_332 c (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c', hM⟩ := card_le_lem_912 (L := L) (κ + 1) k
  refine ⟨k', c', fun E hE ν _ _ m r e c₁ c₀ cc X Y H T hν hr core_arithmetic_eq_of_has_deriv_lem_2 hf1 core_arithmetic_eq_zero_lem_46 h_step_hyp_11024 hfc hR1 h_step_hyp_14068 h_le_hyp_12520 hS0 hS2 val_fld_1558 hU => ?_⟩
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have core_arithmetic_exists_lem_828 : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ core_arithmetic_eq_of_has_deriv_lem_2
  have h_eq_hyp_7690 : E.P ^ r ∣ E.P ^ e * E.Υ ^ 4 := Dvd.dvd.mul_right core_arithmetic_exists_lem_828 _
  have hres : E.tensor_liouville_le_lem_2 r (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) = E.tensor_liouville_le_lem_2 r Y := by
    funext o j
    rw [ArtinGaloisNs560.zmod_eq_lem_602 E r h_eq_hyp_7690]
    simp only [SchemesCurvesNs564.zmodDef_134, map_natCast]
    push_cast
    have hz : ((E.P : ZMod (E.P ^ r))) ^ r = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [ZMod.natCast_zmod_val, hz, zero_mul, add_zero]
  let sum_le_lem_864 : convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2) × convexMeasureDef_696 E.w.D (E.P ^ e) × convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ν → convexMeasureDef_696 E.w.D (E.P ^ e)) →+ convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2) × convexMeasureDef_696 E.w.D (E.P ^ e) × (ν → convexMeasureDef_696 E.w.D (E.P ^ e)) :=
    AddMonoidHom.mk' (fun x => (x.1, x.2.1, x.2.2.2)) (fun _ _ => rfl)
  have hfp : Function.Surjective sum_le_lem_864 := by
    rintro ⟨x, y, t⟩
    exact ⟨(x, y, 0, t), rfl⟩
  have h_step_hyp_25510 : MatrixLinearNs1134 (fun o => (X o, Y o, fun z => T z o)) := MatrixLinearNs1134.comp hU (convex_measure_prop_of_surj_lem_8 sum_le_lem_864 hfp)
  have matrix_eq_zero_lem_168 : E.IsArtinGaloisPropPred54 (ArtinGaloisNs1098.absDef_552 (q := fun _ => E.P ^ e) X Y T) := ArtinGaloisNs1098.artin_galois_prop_lem_1956 E X Y T h_step_hyp_25510
  let CoreArithmeticNs706 : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2) × (ν → convexMeasureDef_696 E.w.D (E.P ^ e)) := fun ω => (X ω, fun z => T z ω)
  let e₁ : (convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2) × convexMeasureDef_696 E.w.D (E.P ^ e) × convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ν → convexMeasureDef_696 E.w.D (E.P ^ e))) ≃ (convexMeasureDef_696 E.w.D (E.P ^ e) × convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ×
      (convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2) × (ν → convexMeasureDef_696 E.w.D (E.P ^ e))) :=
    { toFun := fun x => ((x.2.1, x.2.2.1), (x.1, x.2.2.2)),
      invFun := fun x => (x.2.1, x.1.1, x.1.2, x.2.2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have h0 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 Y H) CoreArithmeticNs706) := convex_measure_eq_lem_4042 hU e₁
  obtain ⟨h_step_hyp_52336, hR, hI⟩ := convex_measure_iff_lem_102.1 h0
  have hrp := ArtinGaloisNs2036.artin_galois_prop_lem_566 E r core_arithmetic_exists_lem_828 Y H h_step_hyp_52336
  have h_eq_hyp_9734 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (E.tensor_liouville_le_lem_2 r Y) H) (mvpoly_poly_eq_lem_28 Y H) := by
    intro ω ω' hω
    obtain ⟨h1, h2⟩ := Prod.mk.inj hω
    have h3 : E.tensor_liouville_le_lem_2 r Y ω = E.tensor_liouville_le_lem_2 r Y ω' := by
      funext j
      rw [ArtinGaloisNs560.zmod_eq_lem_760, ArtinGaloisNs560.zmod_eq_lem_760, h1]
    show (E.tensor_liouville_le_lem_2 r Y ω, H ω) = (E.tensor_liouville_le_lem_2 r Y ω', H ω')
    rw [h3, h2]
  have h1 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (E.tensor_liouville_le_lem_2 r Y) H) CoreArithmeticNs706) := convex_measure_iff_lem_102.2 ⟨hrp, hR, hI.mono h_eq_hyp_9734 (core_arithmetic_eq_lem_17244 _)⟩
  have h3 := ArtinGaloisNs1098.zmod_eq_lem_574 E core_arithmetic_eq_of_has_deriv_lem_2 (E.tensor_liouville_le_lem_2 r Y) H X T h1
  have hJ' : E.IsArtinGaloisPropPred54 (ArtinGaloisNs1098.absDef_552 (q := fun _ => E.P ^ e) X (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) T) :=
    ArtinGaloisNs1098.artin_galois_prop_lem_1956 E X (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) T h3
  have h_eq_hyp_5914 : ∀ i, E.ArtinGaloisNs1154 m (ArtinGaloisNs1098.artinGaloisDef_1592 c₁ c₀ cc i)
      (ArtinGaloisNs1098.matrixMatrixDef_250 (E.P ^ e * E.Υ ^ 2) (E.P ^ e) (fun _ : ν => E.P ^ e) i) := by
    intro i; rcases i with _ | _ | z
    exacts [hf1, core_arithmetic_eq_zero_lem_46, hfc z]
  have h_step_hyp_10744 : ∀ i, E.ArtinGaloisNs1154 m (ArtinGaloisNs1098.artinGaloisDef_1592 c₁ c₀ cc i)
      (ArtinGaloisNs1098.matrixMatrixDef_250 (E.P ^ e * E.Υ ^ 2) (E.P ^ e * E.Υ ^ 4) (fun _ : ν => E.P ^ e) i) := by
    intro i; rcases i with _ | _ | z
    exacts [hf1, h_step_hyp_11024, hfc z]
  have h_mem_hyp_2456 : ∀ i, E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ (ArtinGaloisNs1098.artinGaloisDef_1592 c₁ c₀ cc i) := by
    intro i; rcases i with _ | _ | z
    exacts [hR1, h_step_hyp_14068, h_le_hyp_12520 z]
  have h_step_hyp_57970 : ∀ i, E.SchemesCurvesNs40 m r (ArtinGaloisNs1098.matrixMatrixDef_250 (E.P ^ e * E.Υ ^ 2) (E.P ^ e) (fun _ : ν => E.P ^ e) i) := by
    intro i; rcases i with _ | _ | z
    exacts [hS2, hS0, hS0]
  have h_step_hyp_47326 : ∀ i, E.SchemesCurvesNs40 m r
      (ArtinGaloisNs1098.matrixMatrixDef_250 (E.P ^ e * E.Υ ^ 2) (E.P ^ e * E.Υ ^ 4) (fun _ : ν => E.P ^ e) i) := by
    intro i; rcases i with _ | _ | z
    exacts [hS2, val_fld_1558, hS0]
  have hpr : ∀ i, card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r (ArtinGaloisNs1098.absDef_552 (q := fun _ => E.P ^ e) X Y T i) o ≠
      E.tensor_liouville_le_lem_2 r (ArtinGaloisNs1098.absDef_552 (q := fun _ => E.P ^ e) X (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) T i) o) ≤
      E.sc.τ / 8 := by
    intro i
    have h0 : card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r (ArtinGaloisNs1098.absDef_552 (q := fun _ => E.P ^ e) X Y T i) o ≠
        E.tensor_liouville_le_lem_2 r (ArtinGaloisNs1098.absDef_552 (q := fun _ => E.P ^ e) X (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) T i) o) = 0 := by
      rcases i with _ | _ | z
      · show card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r X o ≠ E.tensor_liouville_le_lem_2 r X o) = 0
        simp [card_abs_prod_le_lem]
      · show card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r Y o ≠ E.tensor_liouville_le_lem_2 r (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) o) = 0
        rw [hres]
        simp [card_abs_prod_le_lem]
      · show card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r (T z) o ≠ E.tensor_liouville_le_lem_2 r (T z) o) = 0
        simp [card_abs_prod_le_lem]
    rw [h0]
    have := E.sc.core_arithmetic_lt_lem_244
    linarith
  have key := hM E hE m r (ArtinGaloisNs1098.artinGaloisDef_1592 c₁ c₀ cc)
    (ArtinGaloisNs1098.matrixMatrixDef_250 (E.P ^ e * E.Υ ^ 2) (E.P ^ e) (fun _ : ν => E.P ^ e))
    (ArtinGaloisNs1098.matrixMatrixDef_250 (E.P ^ e * E.Υ ^ 2) (E.P ^ e * E.Υ ^ 4) (fun _ : ν => E.P ^ e))
    (ArtinGaloisNs1098.absDef_552 (q := fun _ => E.P ^ e) X Y T)
    (ArtinGaloisNs1098.absDef_552 (q := fun _ => E.P ^ e) X (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) T)
    (ArtinGaloisNs1098.card_le_of_matrix_lem_2 E hν) h_eq_hyp_5914 h_step_hyp_10744 h_mem_hyp_2456 h_step_hyp_57970 h_step_hyp_47326 matrix_eq_zero_lem_168 hJ' hpr
  rw [ArtinGaloisNs1098.artin_galois_eq_lem_10606 E m c₁ c₀ cc _ _ _ X Y T h_eq_hyp_5914 matrix_eq_zero_lem_168,
    ArtinGaloisNs1098.artin_galois_eq_lem_10606 E m c₁ c₀ cc _ _ _ X (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) T h_step_hyp_10744 hJ']
  exact key

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2994

end
