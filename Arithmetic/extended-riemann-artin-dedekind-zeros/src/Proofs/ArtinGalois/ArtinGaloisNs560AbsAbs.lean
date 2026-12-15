module
public import Proofs.ArtinGalois.ArtinGaloisNs2142ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs560ArtinGalois1920

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs560
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def absAbsDef {ι : Type} (norm_le_lem matrix_linear_le_lem_1332 matrix_linear_le_lem_2276 : ℕ) : Option (Option ι) → ℕ
  | none => norm_le_lem
  | some none => matrix_linear_le_lem_1332
  | some (some _) => matrix_linear_le_lem_2276

instance h_step_hyp_44616 {ι : Type} {norm_le_lem matrix_linear_le_lem_1332 matrix_linear_le_lem_2276 : ℕ} [NeZero norm_le_lem] [NeZero matrix_linear_le_lem_1332] [NeZero matrix_linear_le_lem_2276] :
    ∀ i : Option (Option ι), NeZero (absAbsDef norm_le_lem matrix_linear_le_lem_1332 matrix_linear_le_lem_2276 i)
  | none => ‹_›
  | some none => ‹_›
  | some (some _) => ‹_›

def absDef_176 {D ι : Type} {norm_le_lem matrix_linear_le_lem_1332 matrix_linear_le_lem_2276 : ℕ} (U : towerBound → convexMeasureDef_696 D norm_le_lem) (Y : towerBound → convexMeasureDef_696 D matrix_linear_le_lem_1332) (T : ι → towerBound → convexMeasureDef_696 D matrix_linear_le_lem_2276) :
    ∀ i : Option (Option ι), towerBound → convexMeasureDef_696 D (absAbsDef norm_le_lem matrix_linear_le_lem_1332 matrix_linear_le_lem_2276 i)
  | none => U
  | some none => Y
  | some (some z) => T z

def IsBijNePred (D ι : Type) (norm_le_lem matrix_linear_le_lem_1332 matrix_linear_le_lem_2276 : ℕ) :
    (convexMeasureDef_696 D norm_le_lem × convexMeasureDef_696 D matrix_linear_le_lem_1332 × (ι → convexMeasureDef_696 D matrix_linear_le_lem_2276)) ≃ ∀ i : Option (Option ι), convexMeasureDef_696 D (absAbsDef norm_le_lem matrix_linear_le_lem_1332 matrix_linear_le_lem_2276 i) where
  toFun p i := match i with
    | none => p.1
    | some none => p.2.1
    | some (some z) => p.2.2 z
  invFun c := (c none, c (some none), fun z => c (some (some z)))
  left_inv _ := rfl
  right_inv c := by funext i; rcases i with _ | _ | _ <;> rfl

theorem artin_galois_eq_lem_7410 {D ι : Type} [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι] {norm_le_lem matrix_linear_le_lem_1332 matrix_linear_le_lem_2276 : ℕ}
    [NeZero norm_le_lem] [NeZero matrix_linear_le_lem_1332] [NeZero matrix_linear_le_lem_2276] (U : towerBound → convexMeasureDef_696 D norm_le_lem) (Y : towerBound → convexMeasureDef_696 D matrix_linear_le_lem_1332) (T : ι → towerBound → convexMeasureDef_696 D matrix_linear_le_lem_2276)
    (h : MatrixLinearNs1134 fun ω => (U ω, Y ω, fun z => T z ω)) : MatrixLinearNs1134 fun ω i => absDef_176 U Y T i ω := by
  have h' := convex_measure_eq_lem_4042 h (IsBijNePred D ι norm_le_lem matrix_linear_le_lem_1332 matrix_linear_le_lem_2276)
  convert h' using 2 with ω
  funext i
  rcases i with _ | _ | _ <;> rfl

theorem zmod_eq_lem_44 {n N : ℕ} [NeZero n] (d : n ∣ N) (y : ZMod n) :
    ZMod.castHom d (ZMod n) ((y.val : ℕ) : ZMod N) = y := by
  rw [map_natCast, ZMod.natCast_zmod_val]

theorem artin_galois_eq_lem_7548 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] [DecidableEq ι] {prop_fld_2348 coreArithmeticDef_1150 coreArithmeticDef_438 : ℕ}
    [NeZero prop_fld_2348] [NeZero coreArithmeticDef_1150] [NeZero coreArithmeticDef_438] (X : towerBound → convexMeasureDef_696 E.w.D prop_fld_2348) (Y : towerBound → convexMeasureDef_696 E.w.D coreArithmeticDef_1150)
    (H H' : towerBound → convexMeasureDef_696 E.w.D coreArithmeticDef_438) (T : ι → towerBound → convexMeasureDef_696 E.w.D coreArithmeticDef_1150)
    (hU : MatrixLinearNs1134 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    MatrixLinearNs1134 fun ω => (E.mvpoly_poly_deriv_exists_lem_52 X Y ω, Y ω, fun z => T z ω) := by
  let e : ((convexMeasureDef_696 E.w.D prop_fld_2348 × convexMeasureDef_696 E.w.D coreArithmeticDef_1150 × convexMeasureDef_696 E.w.D coreArithmeticDef_438 × (ι → convexMeasureDef_696 E.w.D coreArithmeticDef_1150)) × convexMeasureDef_696 E.w.D coreArithmeticDef_438) ≃
      ((convexMeasureDef_696 E.w.D prop_fld_2348 × convexMeasureDef_696 E.w.D coreArithmeticDef_1150 × (ι → convexMeasureDef_696 E.w.D coreArithmeticDef_1150)) × (convexMeasureDef_696 E.w.D coreArithmeticDef_438 × convexMeasureDef_696 E.w.D coreArithmeticDef_438)) :=
    { toFun := fun p => ((fun j => p.1.1 j + (((p.1.2.1 j).val : ℕ) : ZMod prop_fld_2348), p.1.2.1, p.1.2.2.2),
        (p.1.2.2.1, p.2))
      invFun := fun p => ((fun j => p.1.1 j - (((p.1.2.1 j).val : ℕ) : ZMod prop_fld_2348), p.1.2.1, p.2.1, p.1.2.2), p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h := convex_measure_eq_lem_4042 hU e
  exact convex_measure_eq_lem_6298 (E' := fun ω => (e ((X ω, Y ω, H ω, fun z => T z ω), H' ω)).2) h

theorem artin_galois_eq_lem_3750 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] [DecidableEq ι] (r e : ℕ) (core_arithmetic_eq_of_has_deriv_lem_2 : r ≤ e)
    (X : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e))
    (H H' : towerBound → convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → towerBound → convexMeasureDef_696 E.w.D (E.P ^ e))
    (hU : MatrixLinearNs1134 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    MatrixLinearNs1134 fun ω => (E.mvpoly_poly_deriv_exists_lem_52 X Y ω,
      E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.mvpoly_poly_deriv_exists_lem_52 X Y) ω, fun z => T z ω) := by
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  have d : E.P ^ e ∣ E.P ^ e * E.Υ ^ 2 := Dvd.intro _ rfl
  let Y₀ : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e) := fun ω j => ZMod.castHom d _ (-(X ω j))
  have key : ∀ (x : ZMod (E.P ^ e * E.Υ ^ 2)) (y : ZMod (E.P ^ e)),
      ZMod.castHom d _ (-x) + ZMod.castHom d _ (x + ((y.val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 2))) = y := by
    intro x y
    rw [map_add, map_neg, zmod_eq_lem_44 d]
    abel
  let e₂ : ((convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2) × convexMeasureDef_696 E.w.D (E.P ^ e) × convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
        (ι → convexMeasureDef_696 E.w.D (E.P ^ e))) × convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ≃
      ((convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2) × convexMeasureDef_696 E.w.D (E.P ^ e) × convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
        (ι → convexMeasureDef_696 E.w.D (E.P ^ e))) × convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) :=
    { toFun := fun p => ((fun j => p.1.1 j + (((p.1.2.1 j).val : ℕ) : ZMod _),
          fun j => ZMod.castHom d _ (-(p.1.1 j)), p.2, p.1.2.2.2), p.1.2.2.1)
      invFun := fun p =>
        ((fun j => p.1.1 j - (((p.1.2.1 j + ZMod.castHom d _ (p.1.1 j)).val : ℕ) : ZMod _),
          fun j => p.1.2.1 j + ZMod.castHom d _ (p.1.1 j), p.2, p.1.2.2.2), p.1.2.2.1)
      left_inv := fun p => by
        obtain ⟨⟨x, y, h, t⟩, h'⟩ := p
        simp only [key, add_sub_cancel_right]
      right_inv := fun p => by
        obtain ⟨⟨u, w, h, t⟩, h'⟩ := p
        have hw : (fun j => ZMod.castHom d _ (-(u j - (((w j + ZMod.castHom d _ (u j)).val : ℕ) : ZMod _)))) = w := by
          funext j
          rw [neg_sub, map_sub, zmod_eq_lem_44 d]
          abel
        simp only [sub_add_cancel, hw] }
  have h₁ := convex_measure_eq_lem_4042 hU e₂
  have h₂ : MatrixLinearNs1134 fun ω => (E.mvpoly_poly_deriv_exists_lem_52 X Y ω, Y₀ ω, H' ω, fun z => T z ω) :=
    convex_measure_eq_lem_6298 (E' := fun ω => (e₂ ((X ω, Y ω, H ω, fun z => T z ω), H' ω)).2) h₁
  have h₃ := ArtinGaloisNs2142.artin_galois_eq_lem_7572 E r e (E.mvpoly_poly_deriv_exists_lem_52 X Y) Y₀ H' T core_arithmetic_eq_of_has_deriv_lem_2 h₂
  have hr : E.zmodDef_134 r Y₀ H' (E.P ^ e * E.Υ ^ 4) = E.zmodDef_134 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4) := by
    have IsConvexMeasureLePred102 : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ core_arithmetic_eq_of_has_deriv_lem_2
    have hres : E.tensor_liouville_le_lem_2 r Y₀ = E.tensor_liouville_le_lem_2 r (fun ω j => -X ω j) := by
      have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
      funext o j
      rw [zmod_eq_lem_602 E r IsConvexMeasureLePred102, zmod_eq_lem_602 E r (IsConvexMeasureLePred102.trans d)]
      simp only [Y₀]
      rw [← RingHom.comp_apply, ZMod.castHom_comp]
    funext ω j
    show (((E.tensor_liouville_le_lem_2 r Y₀ ω j).val + E.P ^ r * (H' ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) =
      (((E.tensor_liouville_le_lem_2 r (fun ω j => -X ω j) ω j).val + E.P ^ r * (H' ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4))
    rw [hres]
  rw [hr] at h₃
  exact h₃

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs560

end
