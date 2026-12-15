module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisMemPart9
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLtPart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart55
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ArtinGaloisEqPart3
public import Proofs.CoreArithmetic.FieldRingArtinGaloisEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2280
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zmod_eq_lem_258 (w : CombinatoricsGraphNs232 L) {κ ν : Type} {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)]
    (X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)) (pos : κ → ν) {ω : ℕ} [NeZero ω] (W : κ → towerBound → convexMeasureDef_696 w.D ω) {s : ℕ}
    (α : κ) (hs : s ∣ AlgebraicNumbers (pos α)) (h_step_hyp_52650 : s ∣ ω) (o : towerBound) (j : w.D) :
    (artinGaloisDef_1612 w X pos W α o j).val % s =
      (ZMod.castHom h_step_hyp_52650 (ZMod s) ((((X (pos α) o j).val : ℕ) : ZMod ω) - W α o j)).val := by
  have e1 : artinGaloisDef_1612 w X pos W α o j = X (pos α) o j - ((((W α o j).val : ℕ)) : ZMod (AlgebraicNumbers (pos α))) := by
    simp [artinGaloisDef_1612, coreArithmeticDef_818, zmodDef_370, artin_galois_eq_lem_6138, sub_eq_add_neg]
  have key : ∀ {Q : ℕ} [NeZero Q] (h : s ∣ Q) (y : ZMod Q), y.val % s = (ZMod.castHom h (ZMod s) y).val := by
    intro Q _ h y
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  rw [e1, key hs]
  congr 1
  simp only [map_sub, map_natCast, ZMod.castHom_apply, ZMod.cast_eq_val]

theorem artin_galois_prop_of_inj_lem_30 (w : CombinatoricsGraphNs232 L) {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (AlgebraicNumbers : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)] (X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)) (pos scheme_eq_lem_284 : κ → ν)
    (hpos : Function.Injective pos) (hft : Function.Injective scheme_eq_lem_284) (hdisj : ∀ α β, pos α ≠ scheme_eq_lem_284 β) (s : ℕ)
    (hs : ∀ α, s ∣ AlgebraicNumbers (pos α) ∧ s ∣ AlgebraicNumbers (scheme_eq_lem_284 α)) [∀ α, NeZero (AlgebraicNumbers (pos α) / s)] (ω : ℕ) [NeZero ω]
    (W : κ → towerBound → convexMeasureDef_696 w.D ω) (h_le_hyp_4652 : MatrixLinearNs1134 (fun o => ((fun γ => X γ o), (fun α => W α o)))) (h_step_hyp_52650 : s ∣ ω) :
    ∃ (X₀ : ∀ α, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers (scheme_eq_lem_284 α))) (Z : ∀ α, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers (pos α) / s)),
      MatrixLinearNs1134 (fun o => ((fun γ => X γ o), fun α => X₀ α o)) ∧
      (∀ (S : Finset κ) (α₀ : κ), α₀ ∉ S →
        MatrixLinearNs1134 (fun o => ((fun α => IsArtinGaloisPropPred112 w S X₀ (artinGaloisDef_1612 w X pos W) α o), Z α₀ o))) ∧
      (∀ S : Finset κ, MatrixLinearNs1134 (fun o α => IsArtinGaloisPropPred112 w S X₀ (artinGaloisDef_1612 w X pos W) α o)) ∧
      ∀ α, card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (artinGaloisDef_1612 w X pos W α) o ≠ w.artinGaloisDef_1058 1 (X₀ α) o + (s : 𝓞 L) * w.artinGaloisDef_1058 1 (Z α) o) ≤
        Fintype.card w.D * (AlgebraicNumbers (scheme_eq_lem_284 α) : ℝ) / AlgebraicNumbers (pos α) := by
  classical
  have h_step_hyp_14068 : ∀ α, NeZero (AlgebraicNumbers (scheme_eq_lem_284 α) / s) := fun α => ⟨by
    have h1 := (hs α).2
    have hq : 0 < AlgebraicNumbers (scheme_eq_lem_284 α) := Nat.pos_of_ne_zero (NeZero.ne _)
    have hs' : 0 < s := Nat.pos_of_ne_zero (by
      rintro rfl
      exact (NeZero.ne (AlgebraicNumbers (scheme_eq_lem_284 α))) (zero_dvd_iff.mp h1))
    exact (Nat.div_pos (Nat.le_of_dvd hq h1) hs').ne'⟩
  have h_eq_hyp_9058 := (convex_measure_iff_lem_102 (E := fun o γ => X γ o) (E' := fun o α => W α o)).mp h_le_hyp_4652
  obtain ⟨h_det_hyp_82, h_le_hyp_8298, h_step_hyp_48880⟩ := h_eq_hyp_9058
  obtain ⟨ArtinGaloisNs2632, h_step_hyp_18228, h_integrable_hyp_56⟩ := sum_eq_zero_of_submodule_card_lem (∀ α, convexMeasureDef_696 w.D (AlgebraicNumbers (scheme_eq_lem_284 α) / s))
    (Z := mvpoly_poly_eq_lem_28 (fun o γ => X γ o) (fun o α => W α o)) h_le_hyp_4652.1
  have h_le_hyp_5738 : Indep ArtinGaloisNs2632 (fun o γ => X γ o) := h_integrable_hyp_56.mono (core_arithmetic_eq_lem_17244 _) (convex_measure_eq_lem_7102 _ _)
  have h_step_hyp_32752 : Indep ArtinGaloisNs2632 (fun o α => W α o) := h_integrable_hyp_56.mono (core_arithmetic_eq_lem_17244 _) (inj_eq_lem_156 _ _)
  have h_step_hyp_40254 : MatrixLinearNs1134 (fun o α => X (pos α) o) := ConvexMeasureNs2178.artin_galois_eq_of_inj_lem_6 AlgebraicNumbers pos hpos X h_det_hyp_82
  have h_eq_hyp_9734 : IsConvexMeasureEqPred184 (fun o α => X (pos α) o) (fun o γ => X γ o) := fun o o' h =>
    funext fun α => congrFun h (pos α)
  have h_step_hyp_37978 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o α => X (pos α) o) ArtinGaloisNs2632) :=
    convex_measure_iff_lem_102.mpr ⟨h_step_hyp_40254, h_step_hyp_18228, (h_le_hyp_5738.mono (core_arithmetic_eq_lem_17244 _) h_eq_hyp_9734).symm⟩
  have h_step_hyp_40952 : Indep (mvpoly_poly_eq_lem_28 ArtinGaloisNs2632 (fun o γ => X γ o)) (fun o α => W α o) := (Indep.convex_measure_eq_lem_18 h_integrable_hyp_56 h_step_hyp_48880).1
  have h_step_hyp_38346 : Indep (mvpoly_poly_eq_lem_28 (fun o α => X (pos α) o) ArtinGaloisNs2632) (fun o α => W α o) :=
    h_step_hyp_40952.mono (fun o o' h => by
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
      exact ⟨funext fun α => congrFun h.2 (pos α), h.1⟩) (core_arithmetic_eq_lem_17244 _)
  have hTR : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o α => artinGaloisDef_1612 w X pos W α o) ArtinGaloisNs2632) := by
    have := (Indep.wittSubspaceDef_454 h_step_hyp_37978 h_step_hyp_38346 (fun v => Equiv.prodCongr
      (Equiv.addRight (fun α => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (AlgebraicNumbers (pos α)) (-(core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (v α))))) (Equiv.refl _))).1
    exact this
  obtain ⟨h_step_hyp_98, -, h_step_hyp_57194⟩ := convex_measure_iff_lem_102.mp hTR
  have hXZ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o α => (zmodDef_366 s (artinGaloisDef_1612 w X pos W α o) (ArtinGaloisNs2632 o α) : convexMeasureDef_696 w.D (AlgebraicNumbers (scheme_eq_lem_284 α))))
      (fun o α => (IsZmodLtPred10 s (artinGaloisDef_1612 w X pos W α o) (ArtinGaloisNs2632 o α) : convexMeasureDef_696 w.D (AlgebraicNumbers (pos α) / s)))) :=
    ConvexMeasureNs2178.convex_measure_eq_lem_7082 s (fun α => AlgebraicNumbers (pos α)) (fun α => AlgebraicNumbers (scheme_eq_lem_284 α)) hs
      (T := artinGaloisDef_1612 w X pos W) (R := fun α o => ArtinGaloisNs2632 o α) hTR
  have h_eq_hyp_244 : ∀ S : Finset κ, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o (a : {α // α ∈ S}) => artinGaloisDef_1612 w X pos W a o)
      (mvpoly_poly_eq_lem_28 (fun o (a : {α // α ∉ S}) => (zmodDef_366 s (artinGaloisDef_1612 w X pos W a o) (ArtinGaloisNs2632 o a) : convexMeasureDef_696 w.D (AlgebraicNumbers (scheme_eq_lem_284 a))))
        (fun o (a : {α // α ∉ S}) =>
          (IsZmodLtPred10 s (artinGaloisDef_1612 w X pos W a o) (ArtinGaloisNs2632 o a) : convexMeasureDef_696 w.D (AlgebraicNumbers (pos a) / s))))) := by
    intro S
    have hP : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o (a : {α // α ∈ S}) => artinGaloisDef_1612 w X pos W a o)
        (mvpoly_poly_eq_lem_28 (fun o (a : {α // α ∉ S}) => artinGaloisDef_1612 w X pos W a o) (fun o (a : {α // α ∉ S}) => ArtinGaloisNs2632 o a))) := by
      let p : ((∀ α, convexMeasureDef_696 w.D (AlgebraicNumbers (pos α))) × (∀ α, convexMeasureDef_696 w.D (AlgebraicNumbers (scheme_eq_lem_284 α) / s))) →+
          ((∀ a : {α // α ∈ S}, convexMeasureDef_696 w.D (AlgebraicNumbers (pos a))) × ((∀ a : {α // α ∉ S}, convexMeasureDef_696 w.D (AlgebraicNumbers (pos a))) ×
            (∀ a : {α // α ∉ S}, convexMeasureDef_696 w.D (AlgebraicNumbers (scheme_eq_lem_284 a) / s)))) :=
        { toFun := fun y => (fun a => y.1 a, (fun a => y.1 a, fun a => y.2 a)), map_zero' := rfl,
          map_add' := fun _ _ => rfl }
      have hp : Function.Surjective p := by
        intro z
        refine ⟨(fun α => if h : α ∈ S then z.1 ⟨α, h⟩ else z.2.1 ⟨α, h⟩,
          fun α => if h : α ∈ S then 0 else z.2.2 ⟨α, h⟩), ?_⟩
        refine Prod.ext (funext fun a => ?_) (Prod.ext (funext fun a => ?_) (funext fun a => ?_))
        · simp [p, a.2]
        · simp [p, a.2]
        · simp [p, a.2]
      have := hTR.comp (convex_measure_prop_of_surj_lem_8 p hp)
      exact this
    exact ConvexMeasureNs2178.convex_measure_eq_lem_4122 s (fun a : {α // α ∉ S} => AlgebraicNumbers (pos a)) (fun a => AlgebraicNumbers (scheme_eq_lem_284 a))
      (fun a => hs a) (T := fun a o => artinGaloisDef_1612 w X pos W a o) (R := fun a o => ArtinGaloisNs2632 o a) _ hP
  refine ⟨fun α o => zmodDef_366 s (artinGaloisDef_1612 w X pos W α o) (ArtinGaloisNs2632 o α),
    fun α o => IsZmodLtPred10 s (artinGaloisDef_1612 w X pos W α o) (ArtinGaloisNs2632 o α), ?_, ?_, ?_, ?_⟩
  ·
    have val_fld_4384 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o α => W α o) ArtinGaloisNs2632) := convex_measure_iff_lem_102.mpr ⟨h_le_hyp_8298, h_step_hyp_18228, h_step_hyp_32752.symm⟩
    have h_step_hyp_52632 : Indep (mvpoly_poly_eq_lem_28 (fun o α => W α o) ArtinGaloisNs2632) (fun o γ => X γ o) := by
      have h1 : Indep ArtinGaloisNs2632 (mvpoly_poly_eq_lem_28 (fun o α => W α o) (fun o γ => X γ o)) :=
        h_integrable_hyp_56.mono (core_arithmetic_eq_lem_17244 _) (fun o o' h => by
          simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
          exact ⟨h.2, h.1⟩)
      exact (Indep.convex_measure_eq_lem_18 h1 h_step_hyp_48880.symm).1.mono (fun o o' h => by
        simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
        exact ⟨h.2, h.1⟩) (core_arithmetic_eq_lem_17244 _)
    have h_coeff_eq_hyp_48 := (Indep.wittSubspaceDef_454 val_fld_4384 h_step_hyp_52632 (fun x => Equiv.prodCongr
      (Equiv.subLeft (fun α j => ((((x (pos α) j).val : ℕ)) : ZMod ω))) (Equiv.refl _))).2
    have hind : Indep (fun o γ => X γ o)
        (fun o α => (zmodDef_366 s (artinGaloisDef_1612 w X pos W α o) (ArtinGaloisNs2632 o α) : convexMeasureDef_696 w.D (AlgebraicNumbers (scheme_eq_lem_284 α)))) := by
      refine (h_coeff_eq_hyp_48.mono ?_ (core_arithmetic_eq_lem_17244 _)).symm
      intro o o' h
      simp only [mvpoly_poly_eq_lem_28, Equiv.prodCongr_apply, Prod.map, Equiv.subLeft_apply, Equiv.refl_apply,
        Prod.mk.injEq] at h
      funext α j
      have h1 : ((((X (pos α) o j).val : ℕ)) : ZMod ω) - W α o j =
          ((((X (pos α) o' j).val : ℕ)) : ZMod ω) - W α o' j := congrFun (congrFun h.1 α) j
      simp only [zmodDef_366]
      rw [zmod_eq_lem_258 w X pos W α (hs α).1 h_step_hyp_52650 o j, zmod_eq_lem_258 w X pos W α (hs α).1 h_step_hyp_52650 o' j, h1, h.2]
    exact convex_measure_iff_lem_102.mpr ⟨h_det_hyp_82, convex_measure_eq_lem_6298 hXZ, hind⟩
  · intro S α₀ hα₀
    have hV := h_eq_hyp_244 S
    let q : ((∀ a : {α // α ∈ S}, convexMeasureDef_696 w.D (AlgebraicNumbers (pos a))) × ((∀ a : {α // α ∉ S}, convexMeasureDef_696 w.D (AlgebraicNumbers (scheme_eq_lem_284 a))) ×
        (∀ a : {α // α ∉ S}, convexMeasureDef_696 w.D (AlgebraicNumbers (pos a) / s)))) →+
        (((∀ a : {α // α ∈ S}, convexMeasureDef_696 w.D (AlgebraicNumbers (pos a))) × (∀ a : {α // α ∉ S}, convexMeasureDef_696 w.D (AlgebraicNumbers (scheme_eq_lem_284 a)))) ×
          convexMeasureDef_696 w.D (AlgebraicNumbers (pos α₀) / s)) :=
      { toFun := fun y => ((y.1, y.2.1), y.2.2 ⟨α₀, hα₀⟩), map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hq : Function.Surjective q := fun z =>
      ⟨(z.1.1, (z.1.2, Pi.single (⟨α₀, hα₀⟩ : {α // α ∉ S}) z.2)), by simp [q]⟩
    have h2 := hV.comp (convex_measure_prop_of_surj_lem_8 q hq)
    exact ConvexMeasureNs2178.artin_galois_eq_lem_8768 w S (fun α o => zmodDef_366 s (artinGaloisDef_1612 w X pos W α o) (ArtinGaloisNs2632 o α))
      (artinGaloisDef_1612 w X pos W) (fun o => IsZmodLtPred10 s (artinGaloisDef_1612 w X pos W α₀ o) (ArtinGaloisNs2632 o α₀)) h2
  · intro S
    have hV := h_eq_hyp_244 S
    let q : ((∀ a : {α // α ∈ S}, convexMeasureDef_696 w.D (AlgebraicNumbers (pos a))) × ((∀ a : {α // α ∉ S}, convexMeasureDef_696 w.D (AlgebraicNumbers (scheme_eq_lem_284 a))) ×
        (∀ a : {α // α ∉ S}, convexMeasureDef_696 w.D (AlgebraicNumbers (pos a) / s)))) →+
        ((∀ a : {α // α ∈ S}, convexMeasureDef_696 w.D (AlgebraicNumbers (pos a))) × (∀ a : {α // α ∉ S}, convexMeasureDef_696 w.D (AlgebraicNumbers (scheme_eq_lem_284 a)))) :=
      { toFun := fun y => (y.1, y.2.1), map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hq : Function.Surjective q := fun z => ⟨(z.1, (z.2, 0)), rfl⟩
    have h2 := hV.comp (convex_measure_prop_of_surj_lem_8 q hq)
    exact ConvexMeasureNs2178.artin_galois_eq_lem_1218 w S (fun α o => zmodDef_366 s (artinGaloisDef_1612 w X pos W α o) (ArtinGaloisNs2632 o α))
      (artinGaloisDef_1612 w X pos W) h2
  · intro α
    have h_eq_hyp_7582 : MatrixLinearNs1134 (artinGaloisDef_1612 w X pos W α) := (convex_measure_iff_lem_316.mp h_step_hyp_98).1 α
    have h_step_hyp_17410 : MatrixLinearNs1134 (fun o => ArtinGaloisNs2632 o α) := (convex_measure_iff_lem_316 (E := fun α o => ArtinGaloisNs2632 o α)).mp h_step_hyp_18228 |>.1 α
    have h_step_hyp_264 : Indep (artinGaloisDef_1612 w X pos W α) (fun o => ArtinGaloisNs2632 o α) :=
      h_step_hyp_57194.mono (fun o o' h => congrFun h α) (fun o o' h => congrFun h α)
    exact card_ne_lem_24 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (hs α).1 (hs α).2 h_eq_hyp_7582 h_step_hyp_17410 h_step_hyp_264

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2280
