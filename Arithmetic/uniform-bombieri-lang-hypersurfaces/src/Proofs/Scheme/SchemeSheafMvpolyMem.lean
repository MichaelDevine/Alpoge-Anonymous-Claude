module
public import Proofs.MvPolynomial.MvpolyIdealFinsupp

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma aux_mem_lem_2780 {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U)
    (p : PrimeSpectrum Γ(X, U)) : hU.fromSpec p ∈ U := by
  rw [← SetLike.mem_coe, ← hU.range_fromSpec]
  exact ⟨p, rfl⟩

private lemma of_mvpoly_lem_160 {f : MvPolynomial (Fin 2) ℚ} (hf : f ≠ 0) :
    Nontrivial (Away aux_sym_8591 f) := by
  have := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
  have h' := congrArg HomogeneousLocalization.val h
  rw [val_zero, val_one] at h'
  exact zero_ne_one h'

private lemma nonempty_of_mvpoly_lem {f : MvPolynomial (Fin 2) ℚ} {m : ℕ} (hf : f ∈ aux_sym_8591 m)
    (hm : 0 < m) (aux_sym_706 : f ≠ 0) : Nonempty (Proj.basicOpen aux_sym_8591 f) := by
  have := of_mvpoly_lem_160 aux_sym_706
  have hU := Proj.isAffineOpen_basicOpen aux_sym_8591 f hf hm
  obtain ⟨q⟩ : Nonempty (PrimeSpectrum (Away aux_sym_8591 f)) := inferInstance
  exact ⟨⟨_, aux_mem_lem_2780 hU
    (PrimeSpectrum.comap (Proj.basicOpenIsoAway aux_sym_8591 f hf hm).inv.hom q)⟩⟩

private lemma aux_nonempty_lem_43 (i : Fin 2) : Nonempty (auxDef_10157 i) :=
  nonempty_of_mvpoly_lem (aux_sym_3373 i) one_pos (X_ne_zero i)

private noncomputable def auxDef_10895 [IsIntegral aux_sym_3157] (i : Fin 2) :
    Away aux_sym_8591 (X i) →+* aux_sym_3157.functionField :=
  haveI := aux_nonempty_lem_43 i
  (aux_sym_3157.germToFunctionField (auxDef_10157 i)).hom.comp
    (Proj.awayToSection aux_sym_8591 (X i)).hom

private noncomputable def aux_sym_8349 (i j : Fin 2) : Away aux_sym_8591 (X i) :=
  Away.mk aux_sym_8591 (aux_sym_3373 i) 1 (X j) (by simpa using aux_sym_3373 j)

private lemma aux_eq_lem_12758 [IsIntegral aux_sym_3157] [Nonempty (auxDef_10157 0)] :
    auxDef_1694 = auxDef_10895 0 (aux_sym_8349 0 1) := rfl

private lemma aux_nonempty_lem_35 : Nonempty (Proj.basicOpen aux_sym_8591 (X 0 * X 1)) :=
  nonempty_of_mvpoly_lem (SetLike.mul_mem_graded (aux_sym_3373 0) (aux_sym_3373 1))
    (by norm_num) (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1))

private lemma of_mvpoly_lem_304 [IsIntegral aux_sym_3157] (i : Fin 2)
    {g : MvPolynomial (Fin 2) ℚ} (hg : g ∈ aux_sym_8591 1) (hx : X 0 * X 1 = X i * g)
    (a : Away aux_sym_8591 (X i)) :
    haveI := aux_nonempty_lem_35
    auxDef_10895 i a = aux_sym_3157.germToFunctionField (Proj.basicOpen aux_sym_8591 (X 0 * X 1))
      (Proj.awayToSection aux_sym_8591 (X 0 * X 1) (awayMap aux_sym_8591 hg hx a)) := by
  have h := congrArg (fun φ ↦ φ.hom a) (Proj.awayMap_awayToSection aux_sym_8591 hg hx)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom] at h
  simp only [auxDef_10895, RingHom.coe_comp, Function.comp_apply]
  rw [h]
  exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm

private lemma aux_eq_lem_1142 :
    awayMap aux_sym_8591 (aux_sym_3373 1) (x := X 0 * X 1) rfl (aux_sym_8349 0 1) *
      awayMap aux_sym_8591 (aux_sym_3373 0) (x := X 0 * X 1) (mul_comm _ _)
        (aux_sym_8349 1 0) = 1 := by
  apply val_injective
  rw [val_mul, aux_sym_8349, aux_sym_8349, awayMap_mk, awayMap_mk, Away.val_mk, Away.val_mk, val_one,
    Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

private instance h_step_31401 (x : aux_sym_3157) : x.asHomogeneousIdeal.toIdeal.IsPrime :=
  x.isPrime

private lemma submonoid_mem_lem_2 (i j : Fin 2) (x : aux_sym_3157) (hx : x ∈ auxDef_10157 i) :
    Proj.stalkIso' aux_sym_8591 x (aux_sym_3157.presheaf.germ (auxDef_10157 i) x hx
      (Proj.awayToSection aux_sym_8591 (X i) (aux_sym_8349 i j))) =
      mapId aux_sym_8591 (Submonoid.powers_le.mpr
        (show X i ∈ x.asHomogeneousIdeal.toIdeal.primeCompl from hx)) (aux_sym_8349 i j) :=
  Proj.stalkIso'_germ aux_sym_8591 _ x hx _

private lemma aux_lem_21392 (i j : Fin 2) (x : aux_sym_3157) (hx : x ∈ auxDef_10157 i)
    (h : IsUnit (aux_sym_3157.presheaf.germ (auxDef_10157 i) x hx
      (Proj.awayToSection aux_sym_8591 (X i) (aux_sym_8349 i j)))) :
    X j ∉ x.asHomogeneousIdeal := by
  have h1 : IsUnit (mapId aux_sym_8591 (Submonoid.powers_le.mpr
        (show X i ∈ x.asHomogeneousIdeal.toIdeal.primeCompl from hx)) (aux_sym_8349 i j)) := by
    convert h.map (Proj.stalkIso' aux_sym_8591 x) using 1
    exact (submonoid_mem_lem_2 i j x hx).symm
  replace h1 :=
    (isUnit_iff_isUnit_val (𝒜 := aux_sym_8591) (𝔭 := x.asHomogeneousIdeal.toIdeal) _).2 h1
  have h2 : (mapId aux_sym_8591 (Submonoid.powers_le.mpr
        (show X i ∈ x.asHomogeneousIdeal.toIdeal.primeCompl from hx)) (aux_sym_8349 i j)).val =
      IsLocalization.mk' (Localization.AtPrime x.asHomogeneousIdeal.toIdeal) (X j)
        (⟨X i ^ 1, by simpa using hx⟩ : x.asHomogeneousIdeal.toIdeal.primeCompl) := by
    rw [← Localization.mk_eq_mk']
    rfl
  rw [h2, IsLocalization.AtPrime.isUnit_mk'_iff] at h1
  exact h1

private lemma aux_eq_lem_11829 [IsIntegral aux_sym_3157] :
    auxDef_10895 0 (aux_sym_8349 0 1) * auxDef_10895 1 (aux_sym_8349 1 0) = 1 := by
  have := aux_nonempty_lem_35
  rw [of_mvpoly_lem_304 0 (aux_sym_3373 1) rfl,
    of_mvpoly_lem_304 1 (aux_sym_3373 0) (mul_comm _ _), ← map_mul, ← map_mul,
    aux_eq_lem_1142, map_one, map_one]

private lemma aux_eq_lem_13065 [IsIntegral aux_sym_3157] [Nonempty (auxDef_10157 0)] :
    auxDef_1694⁻¹ = auxDef_10895 1 (aux_sym_8349 1 0) := by
  rw [aux_eq_lem_12758]
  exact (eq_inv_of_mul_eq_one_right aux_eq_lem_11829).symm

theorem aux_lem_16601 : auxDef_4988 := by
  intro _ _ x
  have hreg : ∀ (i j : Fin 2) (hx : x ∈ auxDef_10157 i),
      algebraMap (aux_sym_3157.presheaf.stalk x) aux_sym_3157.functionField
        (aux_sym_3157.presheaf.germ (auxDef_10157 i) x hx
          (Proj.awayToSection aux_sym_8591 (X i) (aux_sym_8349 i j))) =
        auxDef_10895 i (aux_sym_8349 i j) := by
    intro i j hx
    have := aux_nonempty_lem_43 i
    exact Scheme.algebraMap_germ_eq_germToFunctionField (X := aux_sym_3157) hx _
  have key : ∀ (i j : Fin 2) (hx : x ∈ auxDef_10157 i) (a : aux_sym_3157.presheaf.stalk x),
      algebraMap (aux_sym_3157.presheaf.stalk x) aux_sym_3157.functionField a *
        auxDef_10895 i (aux_sym_8349 i j) = 1 → X j ∉ x.asHomogeneousIdeal := by
    intro i j hx a ha
    apply aux_lem_21392 i j x hx
    refine isUnit_iff_exists_inv.2 ⟨a, ?_⟩
    apply IsFractionRing.injective (aux_sym_3157.presheaf.stalk x) aux_sym_3157.functionField
    rw [map_mul, hreg, map_one, mul_comm, ha]
  rw [aux_eq_lem_13065, aux_eq_lem_12758]
  refine ⟨⟨fun hx => ⟨_, hreg 0 1 hx⟩, ?_⟩, ⟨fun hx => ⟨_, hreg 1 0 hx⟩, ?_⟩⟩
  · rintro ⟨a, ha⟩
    by_contra hx0
    have hx1 := (aux_sym_5552 x).resolve_left hx0
    exact hx0 (key 1 0 hx1 a (by rw [ha]; exact aux_eq_lem_11829))
  · rintro ⟨a, ha⟩
    by_contra hx1
    have hx0 := (aux_sym_5552 x).resolve_right hx1
    exact hx1 (key 0 1 hx0 a (by rw [ha, mul_comm]; exact aux_eq_lem_11829))

end aux_sym_5167.V.aux_sym_956
