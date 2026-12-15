module
public import Proofs.ArtinGalois.ArtinGaloisNs1098MatrixMatrix250
public import Proofs.ArtinGalois.ArtinGaloisNs2036ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs36ZmodIff8

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1098
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field
open PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_1956 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] [DecidableEq ι] {q₀ q₁ : ℕ} [NeZero q₀]
    [NeZero q₁] {q : ι → ℕ} [∀ z, NeZero (q z)] (X₀ : towerBound → convexMeasureDef_696 E.w.D q₀) (X₁ : towerBound → convexMeasureDef_696 E.w.D q₁)
    (X : ∀ z, towerBound → convexMeasureDef_696 E.w.D (q z)) (h : MatrixLinearNs1134 (fun o => (X₀ o, X₁ o, fun z => X z o))) :
    E.IsArtinGaloisPropPred54 (absDef_552 X₀ X₁ X) := by
  let e : (∀ i, convexMeasureDef_696 E.w.D (matrixMatrixDef_250 q₀ q₁ q i)) ≃ convexMeasureDef_696 E.w.D q₀ × convexMeasureDef_696 E.w.D q₁ × (∀ z, convexMeasureDef_696 E.w.D (q z)) :=
    Equiv.piOptionEquivProd.trans (Equiv.prodCongr (Equiv.refl _) Equiv.piOptionEquivProd)
  have hu := convex_measure_eq_lem_4042 h e.symm
  unfold SchemesCurvesNs564.IsArtinGaloisPropPred54
  convert hu using 2 with o
  funext i
  rcases i with _ | _ | z <;> rfl

theorem zmod_eq_lem_574 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] [DecidableEq ι] {r e N : ℕ} [NeZero N] (core_arithmetic_eq_of_has_deriv_lem_2 : r ≤ e)
    (A : towerBound → convexMeasureDef_696 E.w.D (E.P ^ r)) (H' : towerBound → convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (V : towerBound → convexMeasureDef_696 E.w.D N)
    (T : ι → towerBound → convexMeasureDef_696 E.w.D (E.P ^ e)) (h : MatrixLinearNs1134 (fun o => ((A o, H' o), (V o, fun z => T z o)))) :
    MatrixLinearNs1134 (fun o => (V o, (fun j => (((A o j).val + E.P ^ r * (H' o j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4))),
      fun z => T z o)) := by
  obtain ⟨h_le_hyp_2816, h_mem_hyp_3372, hI⟩ := convex_measure_iff_lem_102.1 h
  have key : ∀ (N' : ℕ) [NeZero N'], E.P ^ r * (E.P ^ (e - r) * E.Υ ^ 4) = N' →
      MatrixLinearNs1134 (fun o (j : E.w.D) => (((A o j).val + E.P ^ r * (H' o j).val : ℕ) : ZMod N')) := by
    intro N' _ hN
    subst hN
    exact (ArtinGaloisNs36.artin_galois_prop_of_card_lem_82 A H' h_le_hyp_2816).1
  have hW := key (E.P ^ e * E.Υ ^ 4) (by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' core_arithmetic_eq_of_has_deriv_lem_2])
  have h_eq_hyp_9734 : IsConvexMeasureEqPred184 (fun o (j : E.w.D) => (((A o j).val + E.P ^ r * (H' o j).val : ℕ) :
      ZMod (E.P ^ e * E.Υ ^ 4))) (mvpoly_poly_eq_lem_28 A H') := by
    intro ω ω' hω
    obtain ⟨h1, h2⟩ := Prod.mk.inj hω
    simp only [h1, h2]
  have h_le_hyp_7218 := hI.mono h_eq_hyp_9734 (core_arithmetic_eq_lem_17244 _)
  have hp := convex_measure_iff_lem_102.2 ⟨hW, h_mem_hyp_3372, h_le_hyp_7218⟩
  let e' : convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 4) × (convexMeasureDef_696 E.w.D N × (ι → convexMeasureDef_696 E.w.D (E.P ^ e))) ≃
      convexMeasureDef_696 E.w.D N × convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 4) × (ι → convexMeasureDef_696 E.w.D (E.P ^ e)) :=
    { toFun := fun x => (x.2.1, x.1, x.2.2), invFun := fun x => (x.2.1, x.1, x.2.2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  exact convex_measure_eq_lem_4042 hp e'

theorem zmod_eq_lem_482 (E : SchemesCurvesNs564 L) {r q : ℕ} [NeZero q] (hd : E.P ^ r ∣ q) (X : towerBound → convexMeasureDef_696 E.w.D q) (o : towerBound)
    (j : E.w.D) : E.tensor_liouville_le_lem_2 r (fun ω j => -X ω j) o j = -ZMod.castHom hd (ZMod (E.P ^ r)) (X o j) := by
  rw [ArtinGaloisNs1206.zmod_eq_lem_760, polynomial_rings_eq_lem_36 hd, map_neg]

theorem artin_galois_prop_lem_2924 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] [DecidableEq ι] {r e : ℕ} (core_arithmetic_eq_of_has_deriv_lem_2 : r ≤ e)
    (X : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e))
    (H H' : towerBound → convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → towerBound → convexMeasureDef_696 E.w.D (E.P ^ e))
    (hU : MatrixLinearNs1134 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    E.IsArtinGaloisPropPred54 (absDef_552 (q := fun _ => E.P ^ e) (E.mvpoly_poly_deriv_exists_lem_52 X Y)
        (E.zmodDef_134 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T) := by
  have has_deriv_eq_lem_62 : E.P ^ r ∣ E.P ^ e * E.Υ ^ 2 := Dvd.dvd.mul_right (pow_dvd_pow _ core_arithmetic_eq_of_has_deriv_lem_2) _
  have core_arithmetic_exists_lem_828 : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ core_arithmetic_eq_of_has_deriv_lem_2
  let lift : convexMeasureDef_696 E.w.D (E.P ^ e) → convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2) := fun y j => (((y j).val : ℕ) : ZMod _)
  let CoreArithmeticNs706 : towerBound → (convexMeasureDef_696 E.w.D (E.P ^ e) × convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) × (ι → convexMeasureDef_696 E.w.D (E.P ^ e))) ×
      convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) := fun ω => ((Y ω, H ω, fun z => T z ω), H' ω)
  have h0 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X CoreArithmeticNs706) := convex_measure_eq_lem_4042 hU (Equiv.prodAssoc _ _ _)
  obtain ⟨hX, hR, hI⟩ := convex_measure_iff_lem_102.1 h0
  obtain ⟨hU', hI'⟩ := hI.wittSubspaceDef_454 hX (fun x => Equiv.addRight (lift x.1.1))
  have h1 := convex_measure_iff_lem_102.2 ⟨hU', hR, hI'⟩
  let c2 : convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2) →+ convexMeasureDef_696 E.w.D (E.P ^ r) :=
    AddMonoidHom.compLeft (ZMod.castHom has_deriv_eq_lem_62 (ZMod (E.P ^ r))).toAddMonoidHom E.w.D
  let c0 : convexMeasureDef_696 E.w.D (E.P ^ e) →+ convexMeasureDef_696 E.w.D (E.P ^ r) :=
    AddMonoidHom.compLeft (ZMod.castHom core_arithmetic_exists_lem_828 (ZMod (E.P ^ r))).toAddMonoidHom E.w.D
  let f : convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2) × ((convexMeasureDef_696 E.w.D (E.P ^ e) × convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ι → convexMeasureDef_696 E.w.D (E.P ^ e))) × convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) →+
      (convexMeasureDef_696 E.w.D (E.P ^ r) × convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ×
      (convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2) × (ι → convexMeasureDef_696 E.w.D (E.P ^ e))) :=
    AddMonoidHom.mk' (fun x => ((-c2 x.1 + c0 x.2.1.1, x.2.2), (x.1, x.2.1.2.2))) (fun a b => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, neg_add, Prod.mk_add_mk, Prod.mk.injEq, and_true]
      abel)
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨a, h'⟩, u, t⟩
    have hs : ∀ j, ∃ y, ZMod.castHom core_arithmetic_exists_lem_828 (ZMod (E.P ^ r)) y = a j + c2 u j := fun j =>
      ZMod.ringHom_surjective _ _
    choose y hy using hs
    refine ⟨(u, ((y, 0, t), h')), ?_⟩
    have hc : c0 y = a + c2 u := funext hy
    show ((-c2 u + c0 y, h'), (u, t)) = ((a, h'), (u, t))
    rw [hc]
    congr 2
    abel
  have h2 := MatrixLinearNs1134.comp h1 (convex_measure_prop_of_surj_lem_8 f hsurj)
  have h3 : MatrixLinearNs1134 (fun o => ((E.tensor_liouville_le_lem_2 r (fun ω j => -X ω j) o, H' o), (E.mvpoly_poly_deriv_exists_lem_52 X Y o, fun z => T z o))) := by
    convert h2 using 2 with o
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext rfl rfl)
    funext j
    show E.tensor_liouville_le_lem_2 r (fun ω j => -X ω j) o j =
      -ZMod.castHom has_deriv_eq_lem_62 (ZMod (E.P ^ r)) (X o j + (((Y o j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 2))) +
      ZMod.castHom core_arithmetic_exists_lem_828 (ZMod (E.P ^ r)) (Y o j)
    rw [zmod_eq_lem_482 E has_deriv_eq_lem_62, map_add, map_natCast, polynomial_rings_eq_lem_36 core_arithmetic_exists_lem_828]
    ring
  exact artin_galois_prop_lem_1956 E _ _ T (zmod_eq_lem_574 E core_arithmetic_eq_of_has_deriv_lem_2 _ H' _ T h3)

theorem artin_galois_prop_lem_1752 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] [DecidableEq ι] {r e : ℕ} (core_arithmetic_eq_of_has_deriv_lem_2 : r ≤ e)
    (X : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e))
    (H H' : towerBound → convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → towerBound → convexMeasureDef_696 E.w.D (E.P ^ e))
    (hU : MatrixLinearNs1134 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    E.IsArtinGaloisPropPred54 (absDef_552 (q := fun _ => E.P ^ e) (E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) X)
        (E.zmodDef_134 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T) := by
  have has_deriv_eq_lem_62 : E.P ^ r ∣ E.P ^ e * E.Υ ^ 2 := Dvd.dvd.mul_right (pow_dvd_pow _ core_arithmetic_eq_of_has_deriv_lem_2) _
  have core_arithmetic_exists_lem_828 : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ core_arithmetic_eq_of_has_deriv_lem_2
  let lift : convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2) → convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 4) :=
    fun x j => (((x j).val : ℕ) : ZMod _)
  let CoreArithmeticNs706 : towerBound → (convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2) × (ι → convexMeasureDef_696 E.w.D (E.P ^ e))) ×
      convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) := fun ω => ((X ω, fun z => T z ω), H' ω)
  let e₁ : ((convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2) × convexMeasureDef_696 E.w.D (E.P ^ e) × convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ι → convexMeasureDef_696 E.w.D (E.P ^ e))) × convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ≃
      (convexMeasureDef_696 E.w.D (E.P ^ e) × convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ×
      ((convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2) × (ι → convexMeasureDef_696 E.w.D (E.P ^ e))) × convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) :=
    { toFun := fun x => ((x.1.2.1, x.1.2.2.1), ((x.1.1, x.1.2.2.2), x.2)),
      invFun := fun x => ((x.2.1.1, x.1.1, x.1.2, x.2.1.2), x.2.2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have h0 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 Y H) CoreArithmeticNs706) := convex_measure_eq_lem_4042 hU e₁
  obtain ⟨h_step_hyp_52336, hR, hI⟩ := convex_measure_iff_lem_102.1 h0
  have hres := ArtinGaloisNs2036.artin_galois_prop_lem_566 E r core_arithmetic_exists_lem_828 Y H h_step_hyp_52336
  have key : ∀ (N' : ℕ) [NeZero N'], E.P ^ r * (E.P ^ (e - r) * E.Υ ^ 4) = N' →
      MatrixLinearNs1134 (fun o (j : E.w.D) => (((E.tensor_liouville_le_lem_2 r Y o j).val + E.P ^ r * (H o j).val : ℕ) : ZMod N')) := by
    intro N' _ hN
    subst hN
    exact (ArtinGaloisNs36.artin_galois_prop_of_card_lem_82 (E.tensor_liouville_le_lem_2 r Y) H hres).1
  have h_mem_hyp_2592 : MatrixLinearNs1134 (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) :=
    key (E.P ^ e * E.Υ ^ 4) (by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' core_arithmetic_eq_of_has_deriv_lem_2])
  have h_eq_hyp_9734 : IsConvexMeasureEqPred184 (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) (mvpoly_poly_eq_lem_28 Y H) := by
    intro ω ω' hω
    obtain ⟨h1, h2⟩ := Prod.mk.inj hω
    have h3 : E.tensor_liouville_le_lem_2 r Y ω = E.tensor_liouville_le_lem_2 r Y ω' := by
      funext j
      rw [ArtinGaloisNs1206.zmod_eq_lem_760, ArtinGaloisNs1206.zmod_eq_lem_760, h1]
    funext j
    show (((E.tensor_liouville_le_lem_2 r Y ω j).val + E.P ^ r * (H ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) =
      (((E.tensor_liouville_le_lem_2 r Y ω' j).val + E.P ^ r * (H ω' j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4))
    rw [h3, h2]
  have hI2 := hI.mono h_eq_hyp_9734 (core_arithmetic_eq_lem_17244 _)
  obtain ⟨hV, has_deriv_eq_lem_70⟩ := hI2.wittSubspaceDef_454 h_mem_hyp_2592 (fun x => Equiv.addRight (lift x.1.1))
  have h1 := convex_measure_iff_lem_102.2 ⟨hV, hR, has_deriv_eq_lem_70⟩
  let c2 : convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2) →+ convexMeasureDef_696 E.w.D (E.P ^ r) :=
    AddMonoidHom.compLeft (ZMod.castHom has_deriv_eq_lem_62 (ZMod (E.P ^ r))).toAddMonoidHom E.w.D
  let f : convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 4) × ((convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2) × (ι → convexMeasureDef_696 E.w.D (E.P ^ e))) ×
      convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) →+
      (convexMeasureDef_696 E.w.D (E.P ^ r) × convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ×
      (convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 4) × (ι → convexMeasureDef_696 E.w.D (E.P ^ e))) :=
    AddMonoidHom.mk' (fun x => ((-c2 x.2.1.1, x.2.2), (x.1, x.2.1.2))) (fun a b => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, neg_add, Prod.mk_add_mk])
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨a, h'⟩, v, t⟩
    have hs : ∀ j, ∃ x, ZMod.castHom has_deriv_eq_lem_62 (ZMod (E.P ^ r)) x = -a j := fun j => ZMod.ringHom_surjective _ _
    choose x hx using hs
    refine ⟨(v, ((x, t), h')), ?_⟩
    have hc : c2 x = -a := funext hx
    show ((-c2 x, h'), (v, t)) = ((a, h'), (v, t))
    rw [hc, neg_neg]
  have h2 := MatrixLinearNs1134.comp h1 (convex_measure_prop_of_surj_lem_8 f hsurj)
  have h3 : MatrixLinearNs1134 (fun o => ((E.tensor_liouville_le_lem_2 r (fun ω j => -X ω j) o, H' o),
      (E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) X o, fun z => T z o))) := by
    convert h2 using 2 with o
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext rfl rfl)
    funext j
    show E.tensor_liouville_le_lem_2 r (fun ω j => -X ω j) o j = -ZMod.castHom has_deriv_eq_lem_62 (ZMod (E.P ^ r)) (X o j)
    exact zmod_eq_lem_482 E has_deriv_eq_lem_62 X o j
  exact artin_galois_prop_lem_1956 E _ _ T (zmod_eq_lem_574 E core_arithmetic_eq_of_has_deriv_lem_2 _ H' _ T h3)

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1098

end
