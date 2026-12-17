module
public import Proofs.Sheaf.SheafNumberFieldPlace
public import Proofs.Scheme.SchemeSheafNumberField2

@[expose] public section

namespace aux_sym_5167.AuxNs416
open AlgebraicGeometry CategoryTheory aux_sym_5167.V.aux_sym_956 AuxNs4790

namespace AuxNs6124

section Scheme
variable {X : Scheme.{0}} [IsIntegral X] {D : X.IdealSheafData}

omit [IsIntegral X] in
private theorem aux_lem_41 (hD : AuxNs4531 D) (x : X) :
    ∃ (U : X.affineOpens) (_ : x ∈ U.1) (g : Γ(X, U.1)), D.ideal U = Ideal.span {g} := by
  obtain ⟨-, U, hx, n, f, J, -, aux_sym_5952⟩ := hD x
  exact ⟨U, hx, _, aux_sym_5952⟩

private theorem aux_lem_6206 (hD : AuxNs4531 D) : genericPoint X ∉ D.support := by
  obtain ⟨-, U, hU, n, f, J, ⟨-, hdim⟩, aux_sym_5952⟩ := hD (genericPoint X)
  have hn : n = 0 := by
    have h0 : ringKrullDim (X.presheaf.stalk (genericPoint X)) = 0 :=
      ringKrullDim_eq_zero_of_field X.functionField
    rw [h0] at hdim
    exact_mod_cast hdim
  subst hn
  rw [Finset.eq_empty_of_isEmpty J, Finset.prod_empty, Ideal.span_singleton_one] at aux_sym_5952
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hU, Scheme.mem_zeroLocus_iff]
  intro h
  exact h 1 (by rw [SetLike.mem_coe, aux_sym_5952]; exact Submodule.mem_top)
    (by rwa [X.basicOpen_of_isUnit isUnit_one])

private theorem alg_hom_ne_zero_of_ideal_lem (hD : AuxNs4531 D) {U : X.affineOpens} {g : Γ(X, U.1)}
    (hg : D.ideal U = Ideal.span {g}) {x : X} (hx : x ∈ U.1) :
    algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U.1 x hx g) ≠ 0 := by
  have : Nonempty U.1 := ⟨⟨x, hx⟩⟩
  intro h
  rw [Scheme.algebraMap_germ_eq_germToFunctionField] at h
  have hg0 : g = 0 := Scheme.germToFunctionField_injective X U.1 (by rw [h, map_zero])
  apply aux_lem_6206 hD
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (aux_mem_lem_2726 hx), Scheme.mem_zeroLocus_iff]
  intro f hf
  rw [SetLike.mem_coe, hg, hg0, Ideal.mem_span_singleton'] at hf
  obtain ⟨c, rfl⟩ := hf
  rw [mul_zero, Scheme.basicOpen_zero]
  exact id

private theorem alg_hom_lem_181 {U : X.Opens} (s : Γ(X, U)) {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U x hx s) =
      algebraMap (X.presheaf.stalk y) X.functionField (X.presheaf.germ U y hy s) := by
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField, Scheme.algebraMap_germ_eq_germToFunctionField]

omit [IsIntegral X] in
private theorem eq_of_ideal_lem_71 {U W : X.affineOpens} {g : Γ(X, U.1)} {h : Γ(X, W.1)}
    (hg : D.ideal U = Ideal.span {g}) (hh : D.ideal W = Ideal.span {h}) {x : X} (hxU : x ∈ U.1)
    (hxW : x ∈ W.1) :
    ∃ c : X.presheaf.stalk x, X.presheaf.germ U.1 x hxU g = c * X.presheaf.germ W.1 x hxW h := by
  obtain ⟨f, f', hff', hxf⟩ := exists_basicOpen_le_affine_inter U.2 W.2 x ⟨hxU, hxW⟩
  have h_step_49234 : X.affineBasicOpen f ≤ U := X.affineBasicOpen_le f
  have h_step_41714 : X.affineBasicOpen f ≤ W := by
    change X.basicOpen f ≤ W.1
    rw [hff']
    exact X.basicOpen_le f'
  have hU' := D.map_ideal h_step_49234
  have hW' := D.map_ideal h_step_41714
  rw [hg, Ideal.map_span, Set.image_singleton] at hU'
  rw [hh, Ideal.map_span, Set.image_singleton] at hW'
  have hmem := hU'.le.trans hW'.ge (Ideal.mem_span_singleton_self _)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hmem
  refine ⟨X.presheaf.germ (X.affineBasicOpen f).1 x hxf c, ?_⟩
  have := congrArg (X.presheaf.germ (X.affineBasicOpen f).1 x hxf) hc
  simp only [map_mul] at this
  convert this.symm using 2 <;> exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm

omit [IsIntegral X] in
private theorem iff_of_ideal_lem_2 {U : X.affineOpens} {g : Γ(X, U.1)}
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

private theorem aux_lem_33093 {k : Type} [Field k] {V : AuxNs4790 k} {D : V.X.IdealSheafData}
    (hD : AuxNs4531 D) {U W : V.X.affineOpens} {g : Γ(V.X, U.1)} {h : Γ(V.X, W.1)}
    (hg : D.ideal U = Ideal.span {g}) (hh : D.ideal W = Ideal.span {h}) {x : V.X} (hxU : x ∈ U.1)
    (hxW : x ∈ W.1) :
    AuxNs5534 x (algebraMap _ V.K (V.X.presheaf.germ U.1 x hxU g) /
      algebraMap _ V.K (V.X.presheaf.germ W.1 x hxW h)) := by
  have ha := alg_hom_ne_zero_of_ideal_lem hD hg hxU
  have hb := alg_hom_ne_zero_of_ideal_lem hD hh hxW
  obtain ⟨c, hc⟩ := eq_of_ideal_lem_71 hg hh hxU hxW
  obtain ⟨d, hd⟩ := eq_of_ideal_lem_71 hh hg hxW hxU
  refine ⟨div_ne_zero ha hb, ⟨c, ?_⟩, ⟨d, ?_⟩⟩
  · rw [eq_div_iff hb, ← map_mul, ← hc]
  · rw [inv_div, eq_div_iff ha, ← map_mul, ← hd]

end AuxNs6124

open AuxNs6124 in
theorem aux_lem_29626 : AuxNs6124 := by
  intro h_step_31211 k _ V D hD
  choose U hU g hg using aux_lem_41 hD
  let D' : V.AuxNs84 :=
    { eqn := fun x => algebraMap _ V.K (V.X.presheaf.germ (U x).1 x (hU x) (g x))
      locally := fun x => ⟨(U x).1, hU x, fun y hy => by
        rw [alg_hom_lem_181 (g x) (hU x) hy]
        exact aux_lem_33093 hD (hg x) (hg y) hy (hU y)⟩ }
  refine ⟨D', fun W h x hx hW => aux_lem_33093 hD hW (hg x) hx (hU x), ?_, ?_⟩
  · refine h_step_31211 k V D' V.X (𝟙 V.X) D (fun y => ⟨y, rfl⟩) hD fun y =>
      ⟨V.X.presheaf.germ (U y).1 y (hU y) (g y), U y, hU y, rfl, ?_⟩
    rw [hg y, Ideal.map_span, Set.image_singleton, Scheme.Hom.stalkMap_id]
    rfl
  · ext x
    change ¬ AuxNs5534 x (algebraMap _ V.K (V.X.presheaf.germ (U x).1 x (hU x) (g x))) ↔ _
    rw [alg_hom_iff_lem_8, SetLike.mem_coe, iff_of_ideal_lem_2 (hg x) (hU x)]

end aux_sym_5167.AuxNs416
