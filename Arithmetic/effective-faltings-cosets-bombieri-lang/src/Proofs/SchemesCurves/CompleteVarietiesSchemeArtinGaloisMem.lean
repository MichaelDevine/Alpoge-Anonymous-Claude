module
public import Proofs.WittSubspace.CompleteVarietiesWittSubspace994
public import Proofs.SchemesCurves.CompleteVarietiesSchemeLocalRing

@[expose] public section

namespace Arithmetic2.CompleteVarieties
open AlgebraicGeometry CategoryTheory Arithmetic2.V.SchemeSetting SchemesCurvesPointsNs

namespace SchemesCurvesSchemeNs2

section Scheme
variable {X : Scheme.{0}} [IsIntegral X] {D : X.IdealSheafData}

omit [IsIntegral X] in
private theorem artin_galois_mem_of_mvpoly_poly_lem (hD : SchemesCurvesNs636 D) (x : X) :
    ∃ (U : X.affineOpens) (_ : x ∈ U.1) (g : Γ(X, U.1)), D.ideal U = Ideal.span {g} := by
  obtain ⟨-, U, hx, n, f, J, -, matrix_eq_zero_lem_168⟩ := hD x
  exact ⟨U, hx, _, matrix_eq_zero_lem_168⟩

private theorem supp_eq_lem_18 (hD : SchemesCurvesNs636 D) : genericPoint X ∉ D.support := by
  obtain ⟨-, U, hU, n, f, J, ⟨-, hdim⟩, matrix_eq_zero_lem_168⟩ := hD (genericPoint X)
  have hn : n = 0 := by
    have h0 : ringKrullDim (X.presheaf.stalk (genericPoint X)) = 0 :=
      ringKrullDim_eq_zero_of_field X.functionField
    rw [h0] at hdim
    exact_mod_cast hdim
  subst hn
  rw [Finset.eq_empty_of_isEmpty J, Finset.prod_empty, Ideal.span_singleton_one] at matrix_eq_zero_lem_168
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hU, Scheme.mem_zeroLocus_iff]
  intro h
  exact h 1 (by rw [SetLike.mem_coe, matrix_eq_zero_lem_168]; exact Submodule.mem_top)
    (by rwa [X.basicOpen_of_isUnit isUnit_one])

private theorem schemes_curves_ne_zero_of_ideal_lem (hD : SchemesCurvesNs636 D) {U : X.affineOpens} {g : Γ(X, U.1)}
    (hg : D.ideal U = Ideal.span {g}) {x : X} (hx : x ∈ U.1) :
    algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U.1 x hx g) ≠ 0 := by
  have : Nonempty U.1 := ⟨⟨x, hx⟩⟩
  intro h
  rw [Scheme.algebraMap_germ_eq_germToFunctionField] at h
  have hg0 : g = 0 := Scheme.germToFunctionField_injective X U.1 (by rw [h, map_zero])
  apply supp_eq_lem_18 hD
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (schemes_curves_exists_lem_304 hx), Scheme.mem_zeroLocus_iff]
  intro f hf
  rw [SetLike.mem_coe, hg, hg0, Ideal.mem_span_singleton'] at hf
  obtain ⟨c, rfl⟩ := hf
  rw [mul_zero, Scheme.basicOpen_zero]
  exact id

private theorem schemes_curves_eq_lem_3364 {U : X.Opens} (s : Γ(X, U)) {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U x hx s) =
      algebraMap (X.presheaf.stalk y) X.functionField (X.presheaf.germ U y hy s) := by
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField, Scheme.algebraMap_germ_eq_germToFunctionField]

omit [IsIntegral X] in
private theorem schemes_curves_eq_of_ideal_lem_350 {U W : X.affineOpens} {g : Γ(X, U.1)} {h : Γ(X, W.1)}
    (hg : D.ideal U = Ideal.span {g}) (hh : D.ideal W = Ideal.span {h}) {x : X} (hxU : x ∈ U.1)
    (hxW : x ∈ W.1) :
    ∃ c : X.presheaf.stalk x, X.presheaf.germ U.1 x hxU g = c * X.presheaf.germ W.1 x hxW h := by
  obtain ⟨f, f', hff', hxf⟩ := exists_basicOpen_le_affine_inter U.2 W.2 x ⟨hxU, hxW⟩
  have h_supp_subset_hyp_34 : X.affineBasicOpen f ≤ U := X.affineBasicOpen_le f
  have h_mem_hyp_3230 : X.affineBasicOpen f ≤ W := by
    change X.basicOpen f ≤ W.1
    rw [hff']
    exact X.basicOpen_le f'
  have hU' := D.map_ideal h_supp_subset_hyp_34
  have hW' := D.map_ideal h_mem_hyp_3230
  rw [hg, Ideal.map_span, Set.image_singleton] at hU'
  rw [hh, Ideal.map_span, Set.image_singleton] at hW'
  have hmem := hU'.le.trans hW'.ge (Ideal.mem_span_singleton_self _)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hmem
  refine ⟨X.presheaf.germ (X.affineBasicOpen f).1 x hxf c, ?_⟩
  have := congrArg (X.presheaf.germ (X.affineBasicOpen f).1 x hxf) hc
  simp only [map_mul] at this
  convert this.symm using 2 <;> exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm

omit [IsIntegral X] in
private theorem supp_iff_of_ideal_lem {U : X.affineOpens} {g : Γ(X, U.1)}
    (hg : D.ideal U = Ideal.span {g}) {x : X} (hx : x ∈ U.1) : x ∈ D.support ↔ ¬ IsUnit (X.presheaf.germ U.1 x hx g) := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hx, Scheme.mem_zeroLocus_iff, hg,
    ← X.mem_basicOpen g x hx]
  constructor
  · exact fun H => H g (Ideal.mem_span_singleton_self g)
  · intro H f hf hxf
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hf
    rw [X.basicOpen_mul] at hxf
    exact H hxf.2

end Scheme

private theorem core_arithmetic_prop_lem_3926 {k : Type} [Field k] {V : SchemesCurvesPointsNs k} {D : V.X.IdealSheafData}
    (hD : SchemesCurvesNs636 D) {U W : V.X.affineOpens} {g : Γ(V.X, U.1)} {h : Γ(V.X, W.1)}
    (hg : D.ideal U = Ideal.span {g}) (hh : D.ideal W = Ideal.span {h}) {x : V.X} (hxU : x ∈ U.1)
    (hxW : x ∈ W.1) :
    IsUnitAt x (algebraMap _ V.K (V.X.presheaf.germ U.1 x hxU g) /
      algebraMap _ V.K (V.X.presheaf.germ W.1 x hxW h)) := by
  have ha := schemes_curves_ne_zero_of_ideal_lem hD hg hxU
  have hb := schemes_curves_ne_zero_of_ideal_lem hD hh hxW
  obtain ⟨c, hc⟩ := schemes_curves_eq_of_ideal_lem_350 hg hh hxU hxW
  obtain ⟨d, hd⟩ := schemes_curves_eq_of_ideal_lem_350 hh hg hxW hxU
  refine ⟨div_ne_zero ha hb, ⟨c, ?_⟩, ⟨d, ?_⟩⟩
  · rw [eq_div_iff hb, ← map_mul, ← hc]
  · rw [inv_div, eq_div_iff ha, ← map_mul, ← hd]

end SchemesCurvesSchemeNs2

open SchemesCurvesSchemeNs2 in
theorem schemes_curves_eq_lem_3628 : SchemesCurvesSchemeNs2 := by
  intro h_step_hyp_35400 k _ V D hD
  choose U hU g hg using artin_galois_mem_of_mvpoly_poly_lem hD
  let D' : V.SchemesCurvesNs8 :=
    { eqn := fun x => algebraMap _ V.K (V.X.presheaf.germ (U x).1 x (hU x) (g x))
      locally := fun x => ⟨(U x).1, hU x, fun y hy => by
        rw [schemes_curves_eq_lem_3364 (g x) (hU x) hy]
        exact core_arithmetic_prop_lem_3926 hD (hg x) (hg y) hy (hU y)⟩ }
  refine ⟨D', fun W h x hx hW => core_arithmetic_prop_lem_3926 hD hW (hg x) hx (hU x), ?_, ?_⟩
  · refine h_step_hyp_35400 k V D' V.X (𝟙 V.X) D (fun y => ⟨y, rfl⟩) hD fun y =>
      ⟨V.X.presheaf.germ (U y).1 y (hU y) (g y), U y, hU y, rfl, ?_⟩
    rw [hg y, Ideal.map_span, Set.image_singleton, Scheme.Hom.stalkMap_id]
    rfl
  · ext x
    change ¬ IsUnitAt x (algebraMap _ V.K (V.X.presheaf.germ (U x).1 x (hU x) (g x))) ↔ _
    rw [schemes_curves_iff_lem_42, SetLike.mem_coe, supp_iff_of_ideal_lem (hg x) (hU x)]

end Arithmetic2.CompleteVarieties
