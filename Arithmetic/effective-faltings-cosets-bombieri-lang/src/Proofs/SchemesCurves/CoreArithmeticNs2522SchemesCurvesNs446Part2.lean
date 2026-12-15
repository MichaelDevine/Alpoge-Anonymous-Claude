import Proofs.SchemesCurves.AffineGaloisSchemesCurves170
import Proofs.SchemesCurves.ArtinGaloisNs2366MvpolyPolyMvpoly

open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.ArtinGaloisNs2366
namespace CoreArithmeticNs2522

open CategoryTheory Limits AlgebraicGeometry MvPolynomial HomogeneousLocalization

structure SchemesCurvesNs446 {O ι : Type} [CommRing O] (I : Ideal (MvPolynomial ι O)) where
  space : Over (Spec (.of O))
  ring : ι → Type
  [commRing : ∀ k, CommRing (ring k)]
  artin_galois_eq_lem_7100 : ∀ k, Spec (.of (ring k)) ⟶ space.left
  [prop_fld_1634 : ∀ k, IsOpenImmersion (artin_galois_eq_lem_7100 k)]
  polynomial_rings_eq_of_mvpoly_poly_lem_1040 : ∀ k, MvPolynomial ι O →+* ring k
  proper : IsProper space.hom
  cover : ∀ y, ∃ k z, artin_galois_eq_lem_7100 k z = y
  prop_fld_1150 : ∀ k, artin_galois_eq_lem_7100 k ≫ space.hom = schemesCurvesDef_142 ((polynomial_rings_eq_of_mvpoly_poly_lem_1040 k).comp C)
  preimage : ∀ k l, artin_galois_eq_lem_7100 l ⁻¹ᵁ (artin_galois_eq_lem_7100 k).opensRange = PrimeSpectrum.basicOpen (polynomial_rings_eq_of_mvpoly_poly_lem_1040 l (X k))
  combinatorics_graph_eq_lem_462 : ∀ k s, ∃ n p, IsHomogeneous p n ∧ polynomial_rings_eq_of_mvpoly_poly_lem_1040 k p = s
  prop_fld_1554 : ∀ k, polynomial_rings_eq_of_mvpoly_poly_lem_1040 k (X k) = 1
  polynomial_rings_le_lem_78 : ∀ k, ∀ p ∈ I, polynomial_rings_eq_of_mvpoly_poly_lem_1040 k p = 0
  lift : ∀ k (R : Type) [CommRing R] (ψ : MvPolynomial ι O →+* R), ψ (X k) = 1 →
    (∀ p ∈ I, ψ p = 0) →
    ∃ α : ring k →+* R, α.comp (polynomial_rings_eq_of_mvpoly_poly_lem_1040 k) = ψ
  glue : ∀ k l (R : Type) [CommRing R] (a : ring k →+* R) (b : ring l →+* R) (u : R), IsUnit u →
    (∀ o, a (polynomial_rings_eq_of_mvpoly_poly_lem_1040 k (C o)) = b (polynomial_rings_eq_of_mvpoly_poly_lem_1040 l (C o))) →
      (∀ i, a (polynomial_rings_eq_of_mvpoly_poly_lem_1040 k (X i)) = u * b (polynomial_rings_eq_of_mvpoly_poly_lem_1040 l (X i))) →
    schemesCurvesDef_142 a ≫ artin_galois_eq_lem_7100 k = schemesCurvesDef_142 b ≫ artin_galois_eq_lem_7100 l

attribute [instance] SchemesCurvesNs446.commRing SchemesCurvesNs446.prop_fld_1634

namespace SchemesCurvesNs446

variable {O B ι R : Type} [CommRing O] [CommRing B] [CommRing R] [Algebra O B]

private theorem submodule_eq_of_mvpoly_poly_lem {π : MvPolynomial ι O →ₐ[O] B} (hπ : Function.Surjective π)
    (hk : ∀ p n, π p = 0 → π (homogeneousComponent n p) = 0) :
    Nonempty (GradedAlgebra fun n => (homogeneousSubmodule ι O n).map π.toLinearMap) := by
  classical
  have h : DirectSum.IsInternal fun n => (homogeneousSubmodule ι O n).map π.toLinearMap := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => DFinsupp.ext fun m => Subtype.ext ?_,
      fun a => ?_⟩
    · choose p hp e using fun n => (z n).2
      by_contra c
      have h1 := hk (∑ n ∈ DFinsupp.support z, p n) m (by
        rw [map_sum, ← hz, DirectSum.coeAddMonoidHom_eq_dfinsuppSum]
        exact Finset.sum_congr rfl fun n _ => e n)
      simp only [map_sum, fun n => homogeneousComponent_of_mem (m := m) (hp n), apply_ite π,
        map_zero, Finset.sum_ite_eq] at h1
      rw [ite_eq_left (DFinsupp.mem_support_iff.2 fun k => c (congrArg _ k))] at h1
      exact c ((e m).symm.trans h1)
    · obtain ⟨p, rfl⟩ := hπ a
      refine ⟨∑ n ∈ Finset.range (p.totalDegree + 1), DirectSum.of _ n
        ⟨_, _, homogeneousComponent_mem n p, rfl⟩, ?_⟩
      rw [map_sum, ← congrArg π (sum_homogeneousComponent p), map_sum]
      exact Finset.sum_congr rfl fun n _ => DirectSum.coeAddMonoidHom_of _ _ _
  exact ⟨{ h.chooseDecomposition with
    one_mem := ⟨1, isHomogeneous_one ι O, map_one π⟩
    mul_mem := fun _ _ _ _ ⟨p, hp, e⟩ ⟨q, hq, e'⟩ => ⟨p * q, IsHomogeneous.mul hp hq,
      e ▸ e' ▸ map_mul π p q⟩ }⟩

variable (𝒜 : ℕ → Submodule O B) [GradedAlgebra 𝒜]

private noncomputable def schemesCurvesDef_24 (ψ : B →+* R) {f : B} (u : IsUnit (ψ f)) : Away 𝒜 f →+* R :=
  (IsLocalization.Away.lift (S := Localization.Away f) f u).comp (algebraMap _ _)

private theorem schemes_curves_eq_lem_1374 (ψ : B →+* R) {f : B} (u : IsUnit (ψ f)) {d : ℕ} (hf : f ∈ 𝒜 d) (n : ℕ)
    (a : B) (ha) :
    ψ f ^ n * schemesCurvesDef_24 𝒜 ψ u (Away.mk 𝒜 hf n a ha) = ψ a := by
  have := congrArg (IsLocalization.Away.lift (S := Localization.Away f) f u)
    (IsLocalization.mk'_spec' (Localization.Away f) a (⟨f ^ n, n, rfl⟩ : Submonoid.powers f))
  rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq, map_pow] at this
  rw [schemesCurvesDef_24, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk,
    Localization.mk_eq_mk']
  exact this

private noncomputable def schemesCurvesDef_556 (f : B) : O →+* Away 𝒜 f :=
  (fromZeroRingHom 𝒜 _).comp (algebraMap O (𝒜 0))

private theorem schemes_curves_eq_lem_3128 (ψ : B →+* R) {f : B} (u : IsUnit (ψ f)) (o : O) :
    schemesCurvesDef_24 𝒜 ψ u (schemesCurvesDef_556 𝒜 f o) = ψ (algebraMap O B o) :=
  (congrArg (IsLocalization.Away.lift (S := Localization.Away f) f u)
    (Localization.mk_one_eq_algebraMap _)).trans
    (IsLocalization.Away.lift_eq f u _)

variable {𝒜} {π : MvPolynomial ι O →ₐ[O] B}
  (h : ∀ n a, a ∈ 𝒜 n ↔ ∃ p : MvPolynomial ι O, p.IsHomogeneous n ∧ π p = a)
include h

omit [GradedAlgebra 𝒜] in
private theorem mvpoly_poly_mem_lem_184 (i : ι) : π (X i) ∈ 𝒜 1 := (h _ _).2 ⟨_, isHomogeneous_X O i, rfl⟩

private noncomputable def WittSubspaceNs356 (k : ι) : MvPolynomial ι O →+* Away 𝒜 (π (X k)) :=
  eval₂Hom (schemesCurvesDef_556 𝒜 _) fun i => Away.isLocalizationElem (mvpoly_poly_mem_lem_184 h k) (mvpoly_poly_mem_lem_184 h i)

private theorem schemes_curves_eq_lem_3674 (ψ : B →+* R) {k : ι} (u : IsUnit (ψ (π (X k)))) (i : ι) :
    ψ (π (X k)) * schemesCurvesDef_24 𝒜 ψ u (WittSubspaceNs356 h k (X i)) = ψ (π (X i)) := by
  have := schemes_curves_eq_lem_1374 𝒜 ψ u (mvpoly_poly_mem_lem_184 h k) 1 (π (X i) ^ 1) (by simpa using mvpoly_poly_mem_lem_184 h i)
  rw [pow_one] at this
  rw [WittSubspaceNs356, coe_eval₂Hom, eval₂_X]
  exact this.trans (by rw [pow_one])

private theorem schemes_curves_eq_of_mvpoly_poly_lem_82 (k : ι) {p : MvPolynomial ι O} {n : ℕ} (hp : p.IsHomogeneous n) (ha) :
    WittSubspaceNs356 h k p = Away.mk 𝒜 (mvpoly_poly_mem_lem_184 h k) n (π p) ha := by
  have u := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (π (X k))) (π (X k))
  have e : schemesCurvesDef_24 𝒜 _ u = algebraMap _ _ := by
    ext s
    exact IsLocalization.lift_id _
  refine val_injective _ ((u.pow n).mul_left_cancel ?_)
  rw [← HomogeneousLocalization.algebraMap_apply, ← HomogeneousLocalization.algebraMap_apply, ← e,
    schemes_curves_eq_lem_1374,
    WittSubspaceNs356, coe_eval₂Hom, eval₂_comp_left, ← schemes_curves_eq_of_mvpoly_poly_lem_150 hp,
    show π p = eval₂ (algebraMap O B) (π ∘ X) p from AlgHom.congr_fun (aeval_unique π) p,
      eval₂_comp_left]
  congr 1
  · exact RingHom.ext (schemes_curves_eq_lem_3128 𝒜 _ u)
  · funext i
    simpa [WittSubspaceNs356] using schemes_curves_eq_lem_3674 h _ u i

private theorem schemes_curves_eq_zero_of_mvpoly_poly_lem_8 (hk : ∀ p n, π p = 0 → π (homogeneousComponent n p) = 0) (k : ι)
    {p : MvPolynomial ι O} (hp : π p = 0) : WittSubspaceNs356 h k p = 0 := by
  rw [← sum_homogeneousComponent p, map_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [schemes_curves_eq_of_mvpoly_poly_lem_82 h k (homogeneousComponent_isHomogeneous n p) (hk p n hp ▸ zero_mem _)]
  exact val_injective _ (by simp [hk p n hp, Localization.mk_zero])

private theorem schemes_curves_exists_lem_220 (k : ι) (s : Away 𝒜 (π (X k))) :
    ∃ n p, IsHomogeneous p n ∧ WittSubspaceNs356 h k p = s := by
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 (mvpoly_poly_mem_lem_184 h k) s
  obtain ⟨p, hp, rfl⟩ := (h n a).1 (by simpa using ha)
  exact ⟨n, p, hp, schemes_curves_eq_of_mvpoly_poly_lem_82 h k hp ha⟩

private theorem schemes_curves_eq_lem_684 (k : ι) : WittSubspaceNs356 h k (X k) = 1 := by
  rw [WittSubspaceNs356, coe_eval₂Hom, eval₂_X]
  exact val_injective _ ((Localization.mk_self (⟨_, 1, rfl⟩ : Submonoid.powers (π (X k)))).trans
    val_one.symm)

private theorem inj_eq_of_mvpoly_poly_lem {k : ι} {a b : Away 𝒜 (π (X k)) →+* R} (hC : ∀ o,
    a (schemesCurvesDef_556 𝒜 _ o) = b (schemesCurvesDef_556 𝒜 _ o))
    (hX : ∀ i, a (WittSubspaceNs356 h k (X i)) = b (WittSubspaceNs356 h k (X i))) : a = b := by
  have : a.comp (WittSubspaceNs356 h k) = b.comp (WittSubspaceNs356 h k) :=
    ringHom_ext (fun o => by simpa [WittSubspaceNs356] using hC o) hX
  ext s
  obtain ⟨n, p, -, rfl⟩ := schemes_curves_exists_lem_220 h k s
  exact RingHom.congr_fun this p

private theorem schemes_curves_prop_of_surj_lem [Finite ι] (hπ : Function.Surjective π) :
    IsProper (Proj.toSpecZero 𝒜 ≫ schemesCurvesDef_142 (algebraMap O (𝒜 0))) := by
  have : Algebra.FiniteType O B := .of_surjective π hπ
  have : IsScalarTower O (𝒜 0) B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType (𝒜 0) B := .of_restrictScalars_finiteType O _ _
  have : IsClosedImmersion (schemesCurvesDef_142 (algebraMap O (𝒜 0))) :=
    IsClosedImmersion.spec_of_surjective _ fun a => by
      obtain ⟨p, hp, e⟩ := (h _ _).1 a.2
      rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hp
      exact ⟨_, Subtype.ext ((π.commutes _).symm.trans ((congrArg π hp.symm).trans e))⟩
  infer_instance

private theorem schemes_curves_eq_of_surj_lem_6 (hπ : Function.Surjective π) :
    ⨆ k, Proj.basicOpen 𝒜 (π (X k)) = ⊤ := by
  refine Proj.iSup_basicOpen_eq_top' 𝒜 _ (fun i => ⟨1, mvpoly_poly_mem_lem_184 h i⟩) (eq_top_iff.2 fun a _ => ?_)
  obtain ⟨p, rfl⟩ := hπ a
  induction p using MvPolynomial.induction_on with
  | C a => exact (π.commutes a).symm ▸ Subalgebra.algebraMap_mem _ (algebraMap O (𝒜 0) a)
  | add p q hp hq => exact map_add π p q ▸ add_mem (hp trivial) (hq trivial)
  | mul_X p i hp => exact map_mul π p _ ▸ mul_mem (hp trivial) (Algebra.subset_adjoin ⟨i, rfl⟩)

private theorem schemes_curves_eq_lem_3096 (ψ : B →+* R) {k l : ι} {x : B} (hx : x = π (X k) * π (X l))
    (u : IsUnit (ψ x)) {a : Away 𝒜 (π (X k)) →+* R} (hC : ∀ o,
      a (schemesCurvesDef_556 𝒜 _ o) = ψ (algebraMap O B o))
    (hX : ∀ i, ψ (π (X k)) * a (WittSubspaceNs356 h k (X i)) = ψ (π (X i))) :
    (schemesCurvesDef_24 𝒜 ψ u).comp (awayMap 𝒜 (mvpoly_poly_mem_lem_184 h l) hx) = a := by
  refine inj_eq_of_mvpoly_poly_lem h (fun o => ?_) fun i => u.mul_left_cancel ?_
  · rw [hC, ← schemes_curves_eq_lem_3128 𝒜 ψ u]
    exact congrArg (schemesCurvesDef_24 𝒜 ψ u) (awayMap_fromZeroRingHom 𝒜 (mvpoly_poly_mem_lem_184 h l) hx _)
  · have := schemes_curves_eq_lem_1374 𝒜 ψ u (hx ▸ SetLike.mul_mem_graded (mvpoly_poly_mem_lem_184 h k) (mvpoly_poly_mem_lem_184 h l)) 1
      (π (X i) * π (X l) ^ 1)
      (by simpa using SetLike.mul_mem_graded (mvpoly_poly_mem_lem_184 h i) (mvpoly_poly_mem_lem_184 h l))
    rw [← awayMap_mk 𝒜 (mvpoly_poly_mem_lem_184 h l) hx 1 (mvpoly_poly_mem_lem_184 h k) _ (by simpa using mvpoly_poly_mem_lem_184 h i),
      ← schemes_curves_eq_of_mvpoly_poly_lem_82 h k (isHomogeneous_X O i), pow_one] at this
    rw [RingHom.comp_apply, this, pow_one, hx, map_mul, map_mul, ← hX i]
    ring

omit h in
theorem schemes_curves_nonempty_of_mvpoly_poly_lem [Finite ι] (I : Ideal (MvPolynomial ι O)) (hI : ∀ p ∈ I, ∀ n,
    homogeneousComponent n p ∈ I) :
    Nonempty (SchemesCurvesNs446 I) := by
  let π := Ideal.Quotient.mkₐ O I
  have hπ : Function.Surjective π := Ideal.Quotient.mkₐ_surjective O I
  have h0 : ∀ p, π p = 0 ↔ p ∈ I := fun p => Ideal.Quotient.eq_zero_iff_mem
  have hk : ∀ p n, π p = 0 → π (homogeneousComponent n p) = 0 :=
    fun p n e => (h0 _).2 (hI p ((h0 p).1 e) n)
  obtain ⟨inst⟩ := submodule_eq_of_mvpoly_poly_lem hπ hk
  generalize hA : (fun n => (homogeneousSubmodule ι O n).map π.toLinearMap) = 𝒜 at inst
  have h : ∀ n a, a ∈ 𝒜 n ↔ ∃ p : MvPolynomial ι O, p.IsHomogeneous n ∧ π p = a :=
    hA ▸ fun _ _ => Iff.rfl
  refine ⟨{
    space := Over.mk (Proj.toSpecZero 𝒜 ≫ schemesCurvesDef_142 (algebraMap O (𝒜 0)))
    ring := fun k => Away 𝒜 (π (X k))
    artin_galois_eq_lem_7100 := fun k => Proj.awayι 𝒜 _ (mvpoly_poly_mem_lem_184 h k) one_pos
    prop_fld_1634 :=
      fun k => inferInstanceAs (IsOpenImmersion (Proj.awayι 𝒜 _ (mvpoly_poly_mem_lem_184 h k) one_pos))
    polynomial_rings_eq_of_mvpoly_poly_lem_1040 := WittSubspaceNs356 h
    proper := schemes_curves_prop_of_surj_lem h hπ
    cover := fun y => ?_
    prop_fld_1150 := fun k => ?_
    preimage := fun k l => ?_
    combinatorics_graph_eq_lem_462 := schemes_curves_exists_lem_220 h
    prop_fld_1554 := schemes_curves_eq_lem_684 h
    polynomial_rings_le_lem_78 := fun k p hp => schemes_curves_eq_zero_of_mvpoly_poly_lem_8 h hk k ((h0 p).2 hp)
    lift := fun k R _ ψ h1 hψ => ?_
    glue := fun k l R _ a b u hu hC hX => ?_ }⟩
  · obtain ⟨k, hy⟩ := TopologicalSpace.Opens.mem_iSup.1 ((schemes_curves_eq_of_surj_lem_6 h hπ).ge (Set.mem_univ y))
    exact ⟨k, (Proj.opensRange_awayι 𝒜 _ (mvpoly_poly_mem_lem_184 h k) one_pos).ge hy⟩
  · refine (Proj.awayι_toSpecZero_assoc 𝒜 _ (mvpoly_poly_mem_lem_184 h k) one_pos _).trans
      ((Spec.map_comp _ _).symm.trans ?_)
    exact congrArg schemesCurvesDef_142 (RingHom.ext fun o => (eval₂Hom_C _ _ o).symm)
  · refine (congrArg _ (Proj.opensRange_awayι 𝒜 _ (mvpoly_poly_mem_lem_184 h k) one_pos)).trans
      ((Proj.awayι_preimage_basicOpen 𝒜 (mvpoly_poly_mem_lem_184 h l) one_pos (mvpoly_poly_mem_lem_184 h k) one_pos).trans ?_)
    rw [WittSubspaceNs356, coe_eval₂Hom, eval₂_X]
  · have u : IsUnit (Ideal.Quotient.lift I ψ hψ (π (X k))) :=
      (show ψ (X k) = 1 from h1) ▸ isUnit_one
    refine ⟨schemesCurvesDef_24 𝒜 _ u, ringHom_ext (fun o => ?_) fun i => ?_⟩
    · rw [RingHom.comp_apply, WittSubspaceNs356, eval₂Hom_C, schemes_curves_eq_lem_3128]
      rfl
    · have : ψ (X k) * _ = ψ (X i) := schemes_curves_eq_lem_3674 h _ u i
      rwa [h1, one_mul] at this
  · let ψ := Ideal.Quotient.lift I (a.comp (WittSubspaceNs356 h k)) fun p hp => by
      rw [RingHom.comp_apply, schemes_curves_eq_zero_of_mvpoly_poly_lem_8 h hk k ((h0 p).2 hp), map_zero]
    have hψ : ∀ p, ψ (π p) = a (WittSubspaceNs356 h k p) := fun _ => rfl
    have h1 : ψ (π (X k)) = 1 := by rw [hψ, schemes_curves_eq_lem_684, map_one]
    have h2 : ψ (π (X l)) = u := by rw [hψ, hX, schemes_curves_eq_lem_684, map_one, mul_one]
    have hc : ∀ o, a (schemesCurvesDef_556 𝒜 _ o) = ψ (algebraMap O _ o) :=
      fun o => congrArg a (eval₂Hom_C _ _ o).symm
    have v : IsUnit (ψ (π (X k) * π (X l))) := by rwa [map_mul, h1, h2, one_mul]
    have e1 := schemes_curves_eq_lem_3096 h ψ rfl v hc fun i => by rw [h1, one_mul, hψ]
    have e2 := schemes_curves_eq_lem_3096 h ψ (mul_comm _ _) v (a := b)
      (fun o => ((congrArg b (eval₂Hom_C _ _ o)).symm.trans (hC o).symm).trans
        ((congrArg a (eval₂Hom_C _ _ o)).trans (hc o))) fun i => by rw [h2, hψ, hX]
    rw [← e1, ← e2]
    simp only [schemesCurvesDef_142, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    exact congrArg _ ((Proj.SpecMap_awayMap_awayι 𝒜 (mvpoly_poly_mem_lem_184 h k) one_pos (mvpoly_poly_mem_lem_184 h l) rfl).trans
      (Proj.SpecMap_awayMap_awayι 𝒜 (mvpoly_poly_mem_lem_184 h l) one_pos (mvpoly_poly_mem_lem_184 h k) (mul_comm _ _)).symm)

end SchemesCurvesNs446

end CoreArithmeticNs2522
