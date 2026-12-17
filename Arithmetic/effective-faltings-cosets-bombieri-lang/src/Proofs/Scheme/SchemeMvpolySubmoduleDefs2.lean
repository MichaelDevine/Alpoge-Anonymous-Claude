import Proofs.Scheme.SchemeGaloisIntermediateField4
import Proofs.Scheme.SchemeMvpolySubmodule5

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs5197
namespace AuxNs4304

open CategoryTheory Limits AlgebraicGeometry MvPolynomial HomogeneousLocalization

structure AuxNs3132 {O ι : Type} [CommRing O] (I : Ideal (MvPolynomial ι O)) where
  space : Over (Spec (.of O))
  ring : ι → Type
  [commRing : ∀ k, CommRing (ring k)]
  aux_sym_7565 : ∀ k, Spec (.of (ring k)) ⟶ space.left
  [h_step_38814 : ∀ k, IsOpenImmersion (aux_sym_7565 k)]
  aux_sym_8476 : ∀ k, MvPolynomial ι O →+* ring k
  proper : IsProper space.hom
  cover : ∀ y, ∃ k z, aux_sym_7565 k z = y
  fld_1467 : ∀ k, aux_sym_7565 k ≫ space.hom = schemeRingHomDef_6 ((aux_sym_8476 k).comp C)
  preimage : ∀ k l, aux_sym_7565 l ⁻¹ᵁ (aux_sym_7565 k).opensRange = PrimeSpectrum.basicOpen (aux_sym_8476 l (X k))
  aux_sym_1139 : ∀ k s, ∃ n p, IsHomogeneous p n ∧ aux_sym_8476 k p = s
  fld_1987 : ∀ k, aux_sym_8476 k (X k) = 1
  aux_sym_597 : ∀ k, ∀ p ∈ I, aux_sym_8476 k p = 0
  lift : ∀ k (R : Type) [CommRing R] (ψ : MvPolynomial ι O →+* R), ψ (X k) = 1 →
    (∀ p ∈ I, ψ p = 0) →
    ∃ α : ring k →+* R, α.comp (aux_sym_8476 k) = ψ
  glue : ∀ k l (R : Type) [CommRing R] (a : ring k →+* R) (b : ring l →+* R) (u : R), IsUnit u →
    (∀ o, a (aux_sym_8476 k (C o)) = b (aux_sym_8476 l (C o))) →
      (∀ i, a (aux_sym_8476 k (X i)) = u * b (aux_sym_8476 l (X i))) →
    schemeRingHomDef_6 a ≫ aux_sym_7565 k = schemeRingHomDef_6 b ≫ aux_sym_7565 l

attribute [instance] AuxNs3132.commRing AuxNs3132.h_step_38814

namespace AuxNs3132

variable {O B ι R : Type} [CommRing O] [CommRing B] [CommRing R] [Algebra O B]

private theorem nonempty_of_mvpoly_alg_hom_lem {π : MvPolynomial ι O →ₐ[O] B} (hπ : Function.Surjective π)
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

private noncomputable def localizationRingHomAlgHomDef (ψ : B →+* R) {f : B} (u : IsUnit (ψ f)) : Away 𝒜 f →+* R :=
  (IsLocalization.Away.lift (S := Localization.Away f) f u).comp (algebraMap _ _)

private theorem eq_of_ring_hom_lem_164 (ψ : B →+* R) {f : B} (u : IsUnit (ψ f)) {d : ℕ} (hf : f ∈ 𝒜 d) (n : ℕ)
    (a : B) (ha) :
    ψ f ^ n * localizationRingHomAlgHomDef 𝒜 ψ u (Away.mk 𝒜 hf n a ha) = ψ a := by
  have := congrArg (IsLocalization.Away.lift (S := Localization.Away f) f u)
    (IsLocalization.mk'_spec' (Localization.Away f) a (⟨f ^ n, n, rfl⟩ : Submonoid.powers f))
  rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq, map_pow] at this
  rw [localizationRingHomAlgHomDef, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk,
    Localization.mk_eq_mk']
  exact this

private noncomputable def ringHomAlgHomDef_50 (f : B) : O →+* Away 𝒜 f :=
  (fromZeroRingHom 𝒜 _).comp (algebraMap O (𝒜 0))

private theorem alg_hom_eq_of_ring_hom_lem_9 (ψ : B →+* R) {f : B} (u : IsUnit (ψ f)) (o : O) :
    localizationRingHomAlgHomDef 𝒜 ψ u (ringHomAlgHomDef_50 𝒜 f o) = ψ (algebraMap O B o) :=
  (congrArg (IsLocalization.Away.lift (S := Localization.Away f) f u)
    (Localization.mk_one_eq_algebraMap _)).trans
    (IsLocalization.Away.lift_eq f u _)

variable {𝒜} {π : MvPolynomial ι O →ₐ[O] B}
  (h : ∀ n a, a ∈ 𝒜 n ↔ ∃ p : MvPolynomial ι O, p.IsHomogeneous n ∧ π p = a)
include h

omit [GradedAlgebra 𝒜] in
private theorem aux_mem_lem_1690 (i : ι) : π (X i) ∈ 𝒜 1 := (h _ _).2 ⟨_, isHomogeneous_X O i, rfl⟩

private noncomputable def aux_sym_3186 (k : ι) : MvPolynomial ι O →+* Away 𝒜 (π (X k)) :=
  eval₂Hom (ringHomAlgHomDef_50 𝒜 _) fun i => Away.isLocalizationElem (aux_mem_lem_1690 h k) (aux_mem_lem_1690 h i)

private theorem eq_of_ring_hom_lem_403 (ψ : B →+* R) {k : ι} (u : IsUnit (ψ (π (X k)))) (i : ι) :
    ψ (π (X k)) * localizationRingHomAlgHomDef 𝒜 ψ u (aux_sym_3186 h k (X i)) = ψ (π (X i)) := by
  have := eq_of_ring_hom_lem_164 𝒜 ψ u (aux_mem_lem_1690 h k) 1 (π (X i) ^ 1) (by simpa using aux_mem_lem_1690 h i)
  rw [pow_one] at this
  rw [aux_sym_3186, coe_eval₂Hom, eval₂_X]
  exact this.trans (by rw [pow_one])

private theorem eq_of_mvpoly_lem_172 (k : ι) {p : MvPolynomial ι O} {n : ℕ} (hp : p.IsHomogeneous n) (ha) :
    aux_sym_3186 h k p = Away.mk 𝒜 (aux_mem_lem_1690 h k) n (π p) ha := by
  have u := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (π (X k))) (π (X k))
  have e : localizationRingHomAlgHomDef 𝒜 _ u = algebraMap _ _ := by
    ext s
    exact IsLocalization.lift_id _
  refine val_injective _ ((u.pow n).mul_left_cancel ?_)
  rw [← HomogeneousLocalization.algebraMap_apply, ← HomogeneousLocalization.algebraMap_apply, ← e,
    eq_of_ring_hom_lem_164,
    aux_sym_3186, coe_eval₂Hom, eval₂_comp_left, ← eval_eq_of_mvpoly_ring_hom_lem_36 hp,
    show π p = eval₂ (algebraMap O B) (π ∘ X) p from AlgHom.congr_fun (aeval_unique π) p,
      eval₂_comp_left]
  congr 1
  · exact RingHom.ext (alg_hom_eq_of_ring_hom_lem_9 𝒜 _ u)
  · funext i
    simpa [aux_sym_3186] using eq_of_ring_hom_lem_403 h _ u i

private theorem eq_zero_of_mvpoly_lem_17 (hk : ∀ p n, π p = 0 → π (homogeneousComponent n p) = 0) (k : ι)
    {p : MvPolynomial ι O} (hp : π p = 0) : aux_sym_3186 h k p = 0 := by
  rw [← sum_homogeneousComponent p, map_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [eq_of_mvpoly_lem_172 h k (homogeneousComponent_isHomogeneous n p) (hk p n hp ▸ zero_mem _)]
  exact val_injective _ (by simp [hk p n hp, Localization.mk_zero])

private theorem aux_eq_lem_11429 (k : ι) (s : Away 𝒜 (π (X k))) :
    ∃ n p, IsHomogeneous p n ∧ aux_sym_3186 h k p = s := by
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 (aux_mem_lem_1690 h k) s
  obtain ⟨p, hp, rfl⟩ := (h n a).1 (by simpa using ha)
  exact ⟨n, p, hp, eq_of_mvpoly_lem_172 h k hp ha⟩

private theorem aux_eq_lem_3045 (k : ι) : aux_sym_3186 h k (X k) = 1 := by
  rw [aux_sym_3186, coe_eval₂Hom, eval₂_X]
  exact val_injective _ ((Localization.mk_self (⟨_, 1, rfl⟩ : Submonoid.powers (π (X k)))).trans
    val_one.symm)

private theorem aux_eq_lem_244 {k : ι} {a b : Away 𝒜 (π (X k)) →+* R} (hC : ∀ o,
    a (ringHomAlgHomDef_50 𝒜 _ o) = b (ringHomAlgHomDef_50 𝒜 _ o))
    (hX : ∀ i, a (aux_sym_3186 h k (X i)) = b (aux_sym_3186 h k (X i))) : a = b := by
  have : a.comp (aux_sym_3186 h k) = b.comp (aux_sym_3186 h k) :=
    ringHom_ext (fun o => by simpa [aux_sym_3186] using hC o) hX
  ext s
  obtain ⟨n, p, -, rfl⟩ := aux_eq_lem_11429 h k s
  exact RingHom.congr_fun this p

private theorem alg_hom_lem_4 [Finite ι] (hπ : Function.Surjective π) :
    IsProper (Proj.toSpecZero 𝒜 ≫ schemeRingHomDef_6 (algebraMap O (𝒜 0))) := by
  have : Algebra.FiniteType O B := .of_surjective π hπ
  have : IsScalarTower O (𝒜 0) B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType (𝒜 0) B := .of_restrictScalars_finiteType O _ _
  have : IsClosedImmersion (schemeRingHomDef_6 (algebraMap O (𝒜 0))) :=
    IsClosedImmersion.spec_of_surjective _ fun a => by
      obtain ⟨p, hp, e⟩ := (h _ _).1 a.2
      rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hp
      exact ⟨_, Subtype.ext ((π.commutes _).symm.trans ((congrArg π hp.symm).trans e))⟩
  infer_instance

private theorem i_sup_eq_lem_34 (hπ : Function.Surjective π) :
    ⨆ k, Proj.basicOpen 𝒜 (π (X k)) = ⊤ := by
  refine Proj.iSup_basicOpen_eq_top' 𝒜 _ (fun i => ⟨1, aux_mem_lem_1690 h i⟩) (eq_top_iff.2 fun a _ => ?_)
  obtain ⟨p, rfl⟩ := hπ a
  induction p using MvPolynomial.induction_on with
  | C a => exact (π.commutes a).symm ▸ Subalgebra.algebraMap_mem _ (algebraMap O (𝒜 0) a)
  | add p q hp hq => exact map_add π p q ▸ add_mem (hp trivial) (hq trivial)
  | mul_X p i hp => exact map_mul π p _ ▸ mul_mem (hp trivial) (Algebra.subset_adjoin ⟨i, rfl⟩)

private theorem eq_of_ring_hom_alg_hom_lem_39 (ψ : B →+* R) {k l : ι} {x : B} (hx : x = π (X k) * π (X l))
    (u : IsUnit (ψ x)) {a : Away 𝒜 (π (X k)) →+* R} (hC : ∀ o,
      a (ringHomAlgHomDef_50 𝒜 _ o) = ψ (algebraMap O B o))
    (hX : ∀ i, ψ (π (X k)) * a (aux_sym_3186 h k (X i)) = ψ (π (X i))) :
    (localizationRingHomAlgHomDef 𝒜 ψ u).comp (awayMap 𝒜 (aux_mem_lem_1690 h l) hx) = a := by
  refine aux_eq_lem_244 h (fun o => ?_) fun i => u.mul_left_cancel ?_
  · rw [hC, ← alg_hom_eq_of_ring_hom_lem_9 𝒜 ψ u]
    exact congrArg (localizationRingHomAlgHomDef 𝒜 ψ u) (awayMap_fromZeroRingHom 𝒜 (aux_mem_lem_1690 h l) hx _)
  · have := eq_of_ring_hom_lem_164 𝒜 ψ u (hx ▸ SetLike.mul_mem_graded (aux_mem_lem_1690 h k) (aux_mem_lem_1690 h l)) 1
      (π (X i) * π (X l) ^ 1)
      (by simpa using SetLike.mul_mem_graded (aux_mem_lem_1690 h i) (aux_mem_lem_1690 h l))
    rw [← awayMap_mk 𝒜 (aux_mem_lem_1690 h l) hx 1 (aux_mem_lem_1690 h k) _ (by simpa using aux_mem_lem_1690 h i),
      ← eq_of_mvpoly_lem_172 h k (isHomogeneous_X O i), pow_one] at this
    rw [RingHom.comp_apply, this, pow_one, hx, map_mul, map_mul, ← hX i]
    ring

omit h in
theorem aux_nonempty_lem [Finite ι] (I : Ideal (MvPolynomial ι O)) (hI : ∀ p ∈ I, ∀ n,
    homogeneousComponent n p ∈ I) :
    Nonempty (AuxNs3132 I) := by
  let π := Ideal.Quotient.mkₐ O I
  have hπ : Function.Surjective π := Ideal.Quotient.mkₐ_surjective O I
  have h0 : ∀ p, π p = 0 ↔ p ∈ I := fun p => Ideal.Quotient.eq_zero_iff_mem
  have hk : ∀ p n, π p = 0 → π (homogeneousComponent n p) = 0 :=
    fun p n e => (h0 _).2 (hI p ((h0 p).1 e) n)
  obtain ⟨inst⟩ := nonempty_of_mvpoly_alg_hom_lem hπ hk
  generalize hA : (fun n => (homogeneousSubmodule ι O n).map π.toLinearMap) = 𝒜 at inst
  have h : ∀ n a, a ∈ 𝒜 n ↔ ∃ p : MvPolynomial ι O, p.IsHomogeneous n ∧ π p = a :=
    hA ▸ fun _ _ => Iff.rfl
  refine ⟨{
    space := Over.mk (Proj.toSpecZero 𝒜 ≫ schemeRingHomDef_6 (algebraMap O (𝒜 0)))
    ring := fun k => Away 𝒜 (π (X k))
    aux_sym_7565 := fun k => Proj.awayι 𝒜 _ (aux_mem_lem_1690 h k) one_pos
    h_step_38814 :=
      fun k => inferInstanceAs (IsOpenImmersion (Proj.awayι 𝒜 _ (aux_mem_lem_1690 h k) one_pos))
    aux_sym_8476 := aux_sym_3186 h
    proper := alg_hom_lem_4 h hπ
    cover := fun y => ?_
    fld_1467 := fun k => ?_
    preimage := fun k l => ?_
    aux_sym_1139 := aux_eq_lem_11429 h
    fld_1987 := aux_eq_lem_3045 h
    aux_sym_597 := fun k p hp => eq_zero_of_mvpoly_lem_17 h hk k ((h0 p).2 hp)
    lift := fun k R _ ψ h1 hψ => ?_
    glue := fun k l R _ a b u hu hC hX => ?_ }⟩
  · obtain ⟨k, hy⟩ := TopologicalSpace.Opens.mem_iSup.1 ((i_sup_eq_lem_34 h hπ).ge (Set.mem_univ y))
    exact ⟨k, (Proj.opensRange_awayι 𝒜 _ (aux_mem_lem_1690 h k) one_pos).ge hy⟩
  · refine (Proj.awayι_toSpecZero_assoc 𝒜 _ (aux_mem_lem_1690 h k) one_pos _).trans
      ((Spec.map_comp _ _).symm.trans ?_)
    exact congrArg schemeRingHomDef_6 (RingHom.ext fun o => (eval₂Hom_C _ _ o).symm)
  · refine (congrArg _ (Proj.opensRange_awayι 𝒜 _ (aux_mem_lem_1690 h k) one_pos)).trans
      ((Proj.awayι_preimage_basicOpen 𝒜 (aux_mem_lem_1690 h l) one_pos (aux_mem_lem_1690 h k) one_pos).trans ?_)
    rw [aux_sym_3186, coe_eval₂Hom, eval₂_X]
  · have u : IsUnit (Ideal.Quotient.lift I ψ hψ (π (X k))) :=
      (show ψ (X k) = 1 from h1) ▸ isUnit_one
    refine ⟨localizationRingHomAlgHomDef 𝒜 _ u, ringHom_ext (fun o => ?_) fun i => ?_⟩
    · rw [RingHom.comp_apply, aux_sym_3186, eval₂Hom_C, alg_hom_eq_of_ring_hom_lem_9]
      rfl
    · have : ψ (X k) * _ = ψ (X i) := eq_of_ring_hom_lem_403 h _ u i
      rwa [h1, one_mul] at this
  · let ψ := Ideal.Quotient.lift I (a.comp (aux_sym_3186 h k)) fun p hp => by
      rw [RingHom.comp_apply, eq_zero_of_mvpoly_lem_17 h hk k ((h0 p).2 hp), map_zero]
    have hψ : ∀ p, ψ (π p) = a (aux_sym_3186 h k p) := fun _ => rfl
    have h1 : ψ (π (X k)) = 1 := by rw [hψ, aux_eq_lem_3045, map_one]
    have h2 : ψ (π (X l)) = u := by rw [hψ, hX, aux_eq_lem_3045, map_one, mul_one]
    have hc : ∀ o, a (ringHomAlgHomDef_50 𝒜 _ o) = ψ (algebraMap O _ o) :=
      fun o => congrArg a (eval₂Hom_C _ _ o).symm
    have v : IsUnit (ψ (π (X k) * π (X l))) := by rwa [map_mul, h1, h2, one_mul]
    have e1 := eq_of_ring_hom_alg_hom_lem_39 h ψ rfl v hc fun i => by rw [h1, one_mul, hψ]
    have e2 := eq_of_ring_hom_alg_hom_lem_39 h ψ (mul_comm _ _) v (a := b)
      (fun o => ((congrArg b (eval₂Hom_C _ _ o)).symm.trans (hC o).symm).trans
        ((congrArg a (eval₂Hom_C _ _ o)).trans (hc o))) fun i => by rw [h2, hψ, hX]
    rw [← e1, ← e2]
    simp only [schemeRingHomDef_6, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    exact congrArg _ ((Proj.SpecMap_awayMap_awayι 𝒜 (aux_mem_lem_1690 h k) one_pos (aux_mem_lem_1690 h l) rfl).trans
      (Proj.SpecMap_awayMap_awayι 𝒜 (aux_mem_lem_1690 h l) one_pos (aux_mem_lem_1690 h k) (mul_comm _ _)).symm)

end AuxNs3132

end AuxNs4304
