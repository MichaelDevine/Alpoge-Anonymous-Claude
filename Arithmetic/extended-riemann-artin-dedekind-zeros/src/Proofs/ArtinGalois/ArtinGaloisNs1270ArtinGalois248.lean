module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois652
public import Proofs.ArtinGalois.ArtinGaloisNs1888CoreArithmeticInj

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs1270

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.SchemesCurvesNs564

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def artinGaloisDef_248 (E : SchemesCurvesNs564 L) {ι κ : Type} (core_arithmetic_eq_lem_17920 : κ → ι) (r : ℕ) {q q' : ℕ} (X : κ → towerBound → convexMeasureDef_696 E.w.D q)
    (artinGaloisDef_1172 : ι → towerBound → convexMeasureDef_696 E.w.D q') (k₁ : κ) : towerBound → convexMeasureDef_696 E.w.D (E.P ^ r) :=
  fun o => E.tensor_liouville_le_lem_2 r (artinGaloisDef_1172 (core_arithmetic_eq_lem_17920 k₁)) o + E.tensor_liouville_le_lem_2 r (E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k₁) o

def zmodDef_220 (E : SchemesCurvesNs564 L) {ι κ : Type} (core_arithmetic_eq_lem_17920 : κ → ι) (r : ℕ) {q q' : ℕ} (X : κ → towerBound → convexMeasureDef_696 E.w.D q)
    (artinGaloisDef_1172 : ι → towerBound → convexMeasureDef_696 E.w.D q') (k₁ : κ) :
    towerBound → (κ → convexMeasureDef_696 E.w.D q) × ({b : ι // b ≠ core_arithmetic_eq_lem_17920 k₁} → convexMeasureDef_696 E.w.D (E.P ^ r)) :=
  fun o => (fun k => E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k o, fun b => E.tensor_liouville_le_lem_2 r (artinGaloisDef_1172 b.1) o)

theorem coreArithmeticDef_646 (E : SchemesCurvesNs564 L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (core_arithmetic_eq_lem_17920 : κ → ι) (m q q' : ℕ) [NeZero q] [NeZero q'] (X : κ → towerBound → convexMeasureDef_696 E.w.D q)
    (artinGaloisDef_1172 : ι → towerBound → convexMeasureDef_696 E.w.D q') (inf_place_fld_8 : ℕ) (hF : E.IsArtinGaloisPropPred136 inf_place_fld_8 core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172) (r : ℕ)
    (hr : E.P ^ r ∣ q') (h_lin_indep_hyp_70 : (r : ℝ) ≤ E.Z ^ 3) (k₁ : κ) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (artinGaloisDef_248 E core_arithmetic_eq_lem_17920 r X artinGaloisDef_1172 k₁) (zmodDef_220 E core_arithmetic_eq_lem_17920 r X artinGaloisDef_1172 k₁)) ∧
      card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r (X k₁) o ≠ artinGaloisDef_248 E core_arithmetic_eq_lem_17920 r X artinGaloisDef_1172 k₁ o) ≤ E.sc.τ / 32 ∧
      IsMvpolyPolyIdealEqZeroPred12 E.w.W (mvpoly_poly_eq_lem_28 (artinGaloisDef_248 E core_arithmetic_eq_lem_17920 r X artinGaloisDef_1172 k₁) (zmodDef_220 E core_arithmetic_eq_lem_17920 r X artinGaloisDef_1172 k₁)) = E.artinGaloisDef_602 core_arithmetic_eq_lem_17920 (E.P ^ r) X artinGaloisDef_1172 ∧
      Loc (E.tensor_liouville_le_lem_2 r (X k₁)) ∧
      Real.log (Fintype.card (convexMeasureDef_696 E.w.D (E.P ^ r))) ≤ E.Z ^ 4 ∧
      Real.log (Fintype.card ((κ → convexMeasureDef_696 E.w.D q) × ({b : ι // b ≠ core_arithmetic_eq_lem_17920 k₁} → convexMeasureDef_696 E.w.D (E.P ^ r)))) ≤
        2 * E.Z ^ (inf_place_fld_8 + 4) := by
  classical
  have hV := ArtinDedekindLSeries.ArtinGaloisNs1888.core_arithmetic_prop_of_inj_lem_2 E core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 inf_place_fld_8 hF
  set b₀ := core_arithmetic_eq_lem_17920 k₁ with hb₀
  have hρ : ∀ {n : ℕ} (x : convexMeasureDef_696 E.w.D n) (j : E.w.D),
      AnalyticZeroFree.Field.zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (E.P ^ r) (AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) x) j = (((x j).val : ℤ) : ZMod (E.P ^ r)) := by
    intro n x j
    show (((E.w.matrix_linear_eq_of_mvpoly_poly_lem 1).repr (AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) x) j : ℤ) : ZMod (E.P ^ r)) = _
    rw [AnalyticZeroFree.Field.core_arithmetic_iff_lem_206, Module.Basis.repr_sum_self]
  let φ : convexMeasureDef_696 E.w.D q' →+ convexMeasureDef_696 E.w.D (E.P ^ r) :=
    AddMonoidHom.compLeft (ZMod.castHom hr (ZMod (E.P ^ r))).toAddMonoidHom E.w.D
  have hφ : ∀ x : convexMeasureDef_696 E.w.D q', AnalyticZeroFree.Field.zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (E.P ^ r) (AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) x) = φ x := by
    intro x
    funext j
    rw [hρ]
    show (((x j).val : ℤ) : ZMod (E.P ^ r)) = ZMod.castHom hr (ZMod (E.P ^ r)) (x j)
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, Int.cast_natCast]
  have h_card_le_hyp_416 : Function.Surjective φ := by
    intro z
    have hs := ZMod.ringHom_surjective (ZMod.castHom hr (ZMod (E.P ^ r)))
    refine ⟨fun j => Classical.choose (hs (z j)), funext fun j => ?_⟩
    exact Classical.choose_spec (hs (z j))
  let h : (ι → convexMeasureDef_696 E.w.D q') × (κ → convexMeasureDef_696 E.w.D q) →+
      convexMeasureDef_696 E.w.D (E.P ^ r) × ((κ → convexMeasureDef_696 E.w.D q) × ({b : ι // b ≠ b₀} → convexMeasureDef_696 E.w.D (E.P ^ r))) :=
    { toFun := fun z => (AnalyticZeroFree.Field.zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (E.P ^ r) (AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (z.1 b₀)),
        (z.2, fun b => AnalyticZeroFree.Field.zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (E.P ^ r) (AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (z.1 b.1))))
      map_zero' := by
        simp only [hφ, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, map_zero] <;> rfl
      map_add' := by
        intro z z'
        simp only [hφ, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, Prod.mk_add_mk] <;> rfl }
  have h_coeff_eq_hyp_48 : Function.Surjective h := by
    rintro ⟨e, a, w⟩
    let g := Function.surjInv h_card_le_hyp_416
    let coreArithmeticDef_2134 : ι → convexMeasureDef_696 E.w.D q' := fun b => if hb : b = b₀ then g e else g (w ⟨b, hb⟩)
    refine ⟨(coreArithmeticDef_2134, a), ?_⟩
    show (AnalyticZeroFree.Field.zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (E.P ^ r) (AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (coreArithmeticDef_2134 b₀)),
        (a, fun b => AnalyticZeroFree.Field.zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (E.P ^ r) (AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (coreArithmeticDef_2134 b.1)))) = (e, a, w)
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · show AnalyticZeroFree.Field.zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (E.P ^ r) (AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (coreArithmeticDef_2134 b₀)) = e
      rw [hφ]
      simp only [coreArithmeticDef_2134, dif_pos rfl]
      exact Function.surjInv_eq h_card_le_hyp_416 e
    · funext b
      show AnalyticZeroFree.Field.zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (E.P ^ r) (AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (coreArithmeticDef_2134 b.1)) = w b
      rw [hφ]
      simp only [coreArithmeticDef_2134, dif_neg b.2]
      exact Function.surjInv_eq h_card_le_hyp_416 _
  let c : (κ → convexMeasureDef_696 E.w.D q) → convexMeasureDef_696 E.w.D (E.P ^ r) := fun a =>
    AnalyticZeroFree.Field.zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (E.P ^ r) (AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (a k₁))
  let g2 : convexMeasureDef_696 E.w.D (E.P ^ r) × ((κ → convexMeasureDef_696 E.w.D q) × ({b : ι // b ≠ b₀} → convexMeasureDef_696 E.w.D (E.P ^ r))) ≃
      convexMeasureDef_696 E.w.D (E.P ^ r) × ((κ → convexMeasureDef_696 E.w.D q) × ({b : ι // b ≠ b₀} → convexMeasureDef_696 E.w.D (E.P ^ r))) :=
    { toFun := fun z => (z.1 + c z.2.1, z.2)
      invFun := fun z => (z.1 - c z.2.1, z.2)
      left_inv := fun z => Prod.ext (add_sub_cancel_right _ _) rfl
      right_inv := fun z => Prod.ext (sub_add_cancel _ _) rfl }
  have val_fld_4958 := MatrixLinearNs1134.comp hV.1 (convex_measure_prop_of_surj_lem_8 h h_coeff_eq_hyp_48)
  have polynomial_rings_le_lem_644 := convex_measure_eq_lem_4042 val_fld_4958 g2
  have h_step_hyp_18170 : mvpoly_poly_eq_lem_28 (artinGaloisDef_248 E core_arithmetic_eq_lem_17920 r X artinGaloisDef_1172 k₁) (zmodDef_220 E core_arithmetic_eq_lem_17920 r X artinGaloisDef_1172 k₁) =
      fun o => g2 (h ((fun b => artinGaloisDef_1172 b o), fun k => E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k o)) := rfl
  have h_step_hyp_7792 : MatrixLinearNs1134 (X k₁) := (convex_measure_iff_lem_316.1 (convex_measure_eq_lem_6298 hF.2.2.1)).1 k₁
  have h_log_le_hyp_12 : ∀ (n : ℕ) [NeZero n], Real.log (Fintype.card (convexMeasureDef_696 E.w.D n)) = Fintype.card E.w.D * Real.log n := by
    intro n _
    rw [Fintype.card_fun, Nat.cast_pow, Real.log_pow, ZMod.card]
  have h_step_hyp_920 : 0 ≤ Real.log (E.P : ℝ) := Real.log_natCast_nonneg _
  have h_log_card_le_hyp_12 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ E.Z := by
    have h_diff_hyp : 0 < E.Z := by linarith [E.prop_fld_1142]
    rw [← Real.log_pow]
    have hP0 : (0 : ℝ) < E.P := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) E.core_arithmetic_le_lem_6742)
    refine (Real.log_le_log (pow_pos hP0 _) E.pow_le).trans ?_
    exact (Real.log_le_sub_one_of_pos h_diff_hyp).trans (by linarith)
  have val_fld_2596 : Real.log (Fintype.card (convexMeasureDef_696 E.w.D (E.P ^ r))) ≤ E.Z ^ 4 := by
    rw [h_log_le_hyp_12, Nat.cast_pow, Real.log_pow]
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    calc (Fintype.card E.w.D : ℝ) * (r * Real.log (E.P : ℝ)) = r * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
      _ ≤ E.Z ^ 3 * E.Z := mul_le_mul h_lin_indep_hyp_70 h_log_card_le_hyp_12 (mul_nonneg (Nat.cast_nonneg _) h_step_hyp_920)
          (pow_nonneg (by linarith [E.prop_fld_1142]) 3)
      _ = E.Z ^ 4 := by ring
  refine ⟨by rw [h_step_hyp_18170]; exact polynomial_rings_le_lem_644, (hV.2 k₁).2.2 r, ?_, h_step_hyp_7792.1.comp (fun x => AnalyticZeroFree.Field.zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (E.P ^ r) (AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) x)), val_fld_2596, ?_⟩
  ·
    unfold SchemesCurvesNs564.artinGaloisDef_602
    apply convex_measure_eq_lem_5488
    · intro o o' he
      have hb := congrArg Prod.fst he
      have ha := congrArg Prod.snd he
      refine Prod.ext ?_ (Prod.ext ha ?_)
      · have h1 : E.tensor_liouville_le_lem_2 r (artinGaloisDef_1172 b₀) o = E.tensor_liouville_le_lem_2 r (artinGaloisDef_1172 b₀) o' := congrFun hb b₀
        have h2 : E.tensor_liouville_le_lem_2 r (E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k₁) o = E.tensor_liouville_le_lem_2 r (E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k₁) o' :=
          congrArg (fun z => AnalyticZeroFree.Field.zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (E.P ^ r) (AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) z)) (congrFun ha k₁)
        show E.tensor_liouville_le_lem_2 r (artinGaloisDef_1172 b₀) o + E.tensor_liouville_le_lem_2 r (E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k₁) o =
          E.tensor_liouville_le_lem_2 r (artinGaloisDef_1172 b₀) o' + E.tensor_liouville_le_lem_2 r (E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k₁) o'
        rw [h1, h2]
      · funext b
        exact congrFun hb b.1
    · intro o o' he
      have hE := congrArg Prod.fst he
      have hA := congrArg (fun z => z.2.1) he
      have hR := congrArg (fun z => z.2.2) he
      refine Prod.ext (funext fun b => ?_) hA
      by_cases hb : b = b₀
      · subst hb
        have h2 : E.tensor_liouville_le_lem_2 r (E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k₁) o = E.tensor_liouville_le_lem_2 r (E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k₁) o' :=
          congrArg (fun z => AnalyticZeroFree.Field.zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (E.P ^ r) (AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) z)) (congrFun hA k₁)
        have h_exp_le_hyp_114 : E.tensor_liouville_le_lem_2 r (artinGaloisDef_1172 b₀) o + E.tensor_liouville_le_lem_2 r (E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k₁) o =
            E.tensor_liouville_le_lem_2 r (artinGaloisDef_1172 b₀) o' + E.tensor_liouville_le_lem_2 r (E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k₁) o' := hE
        rw [h2] at h_exp_le_hyp_114
        exact add_right_cancel h_exp_le_hyp_114
      · exact congrFun hR ⟨b, hb⟩
  ·
    rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Fintype.card_fun (α := κ) (β := convexMeasureDef_696 E.w.D q),
      Fintype.card_fun (α := {b : ι // b ≠ b₀}) (β := convexMeasureDef_696 E.w.D (E.P ^ r)), Nat.cast_pow, Nat.cast_pow,
      Real.log_pow, Real.log_pow]
    have val_fld_588 : (1 : ℝ) ≤ E.Z := by linarith [E.prop_fld_1142]
    have hq : (Fintype.card κ : ℝ) * Real.log (Fintype.card (convexMeasureDef_696 E.w.D q)) ≤ E.Z ^ inf_place_fld_8 := by
      rw [h_log_le_hyp_12]
      have := hF.2.2.2.2.2.1
      unfold SchemesCurvesNs564.logCardDef_2 at this
      linarith [mul_assoc (Fintype.card κ : ℝ) (Fintype.card E.w.D) (Real.log q)]
    have hsub : (Fintype.card {b : ι // b ≠ b₀} : ℝ) ≤ E.Z ^ inf_place_fld_8 :=
      (Nat.cast_le.2 (Fintype.card_subtype_le _)).trans hF.2.2.2.1
    have hs : (Fintype.card {b : ι // b ≠ b₀} : ℝ) * Real.log (Fintype.card (convexMeasureDef_696 E.w.D (E.P ^ r))) ≤
        E.Z ^ (inf_place_fld_8 + 4) := by
      rw [pow_add]
      exact mul_le_mul hsub val_fld_2596 (Real.log_natCast_nonneg _) (by positivity)
    have h4 : E.Z ^ inf_place_fld_8 ≤ E.Z ^ (inf_place_fld_8 + 4) := pow_le_pow_right₀ val_fld_588 (by omega)
    linarith

end ArtinDedekindLSeries.ArtinGaloisNs1270

end
