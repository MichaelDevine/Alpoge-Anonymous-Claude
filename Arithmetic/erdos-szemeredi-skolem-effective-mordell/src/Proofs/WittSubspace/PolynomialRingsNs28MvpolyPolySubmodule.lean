module
public import Proofs.WittSubspace.PolynomialRingsNs28SubmoduleSumStruct4

@[expose] public section

namespace Arithmetic2.AbelianHeights.PolynomialRingsNs28

open MvPolynomial DirectSum IsLocalization

attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {σ : Type} (w : σ → ℕ)

private noncomputable def mvpolyPolySubmoduleDef_24 (c : ℚ) : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial σ ℚ :=
  (toAlgebra ℚ (fun m ↦ weightedHomogeneousSubmodule ℚ w m)
    (fun m ↦ c ^ m • (weightedHomogeneousSubmodule ℚ w m).subtype)
    (by simp [SetLike.coe_gOne])
    (fun a b ↦ by
      simp only [LinearMap.smul_apply, Submodule.subtype_apply, SetLike.coe_gMul, pow_add]
      rw [smul_mul_smul_comm])).comp
    (decomposeAlgEquiv (weightedHomogeneousSubmodule ℚ w)).toAlgHom

private lemma witt_subspace_eq_of_mvpoly_poly_lem_10 (c : ℚ) {m : ℕ} {P : MvPolynomial σ ℚ}
    (hP : P.IsWeightedHomogeneous w m) : mvpolyPolySubmoduleDef_24 w c P = c ^ m • P := by
  have hmem : P ∈ weightedHomogeneousSubmodule ℚ w m := hP
  simp only [mvpolyPolySubmoduleDef_24, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
    decomposeAlgEquiv_apply, decompose_of_mem _ hmem, toAlgebra_apply]
  exact toSemiring_of
    (fun i ↦ (c ^ i • (weightedHomogeneousSubmodule ℚ w i).subtype).toAddMonoidHom) _ _ m _

private lemma supp_sum_mem_of_mvpoly_poly_lem (P : MvPolynomial σ ℚ) :
    ∑ m ∈ P.support.image (Finsupp.weight w), weightedHomogeneousComponent w m P = P := by
  classical
  conv_rhs => rw [← sum_weightedHomogeneousComponent w P]
  refine (finsum_eq_sum_of_support_subset _ fun m hm ↦ ?_).symm
  by_contra h
  refine hm (weightedHomogeneousComponent_eq_zero' m P fun d hd hdm ↦ h ?_)
  exact Finset.mem_image.2 ⟨d, hd, hdm⟩

private lemma supp_sum_mem_of_mvpoly_poly_lem_8 (c : ℚ) (P : MvPolynomial σ ℚ) :
    mvpolyPolySubmoduleDef_24 w c P = ∑ m ∈ P.support.image (Finsupp.weight w),
      c ^ m • weightedHomogeneousComponent w m P := by
  conv_lhs => rw [← supp_sum_mem_of_mvpoly_poly_lem w P]
  rw [map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ witt_subspace_eq_of_mvpoly_poly_lem_10 w c
    (weightedHomogeneousComponent_isWeightedHomogeneous m P)

private lemma witt_subspace_eq_of_mvpoly_poly_lem_156 {c : ℚ} (hc : c ≠ 0) (P : MvPolynomial σ ℚ) :
    mvpolyPolySubmoduleDef_24 w c (mvpolyPolySubmoduleDef_24 w c⁻¹ P) = P := by
  have h : (mvpolyPolySubmoduleDef_24 w c).comp (mvpolyPolySubmoduleDef_24 w c⁻¹) = AlgHom.id ℚ _ := by
    ext s
    have hX := isWeightedHomogeneous_X ℚ w s
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq,
      witt_subspace_eq_of_mvpoly_poly_lem_10 w _ hX, map_smul, smul_smul, ← mul_pow,
      inv_mul_cancel₀ hc, one_pow, one_smul]
  exact DFunLike.congr_fun h P

variable (𝔭 : Ideal (MvPolynomial σ ℚ)) in
private def conductor_2 : Ideal (MvPolynomial σ ℚ) where
  carrier := {P | ∀ y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭), IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) y →
    IsInteger (MvPolynomial σ ℚ ⧸ 𝔭) (algebraMap _ _ (Ideal.Quotient.mk 𝔭 P) * y)}
  add_mem' {P Q} hP hQ y hy := by
    simpa [add_mul] using isInteger_add (hP y hy) (hQ y hy)
  zero_mem' y _ := by simpa using isInteger_zero
  smul_mem' Q P hP y hy := by
    rw [smul_eq_mul, map_mul, map_mul, mul_assoc]
    exact isInteger_mul ⟨_, rfl⟩ (hP y hy)

private lemma mvpoly_poly_ideal_eq_lem_6 (𝔭 : Ideal (MvPolynomial σ ℚ)) (q : ℚ) :
    algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 (C q)) =
      algebraMap ℚ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) q := by
  rw [IsScalarTower.algebraMap_apply ℚ (MvPolynomial σ ℚ ⧸ 𝔭)]
  rfl

private lemma witt_subspace_mem_of_submodule_sum_lem (hV : SubmoduleSumStruct4) {V : Type} [AddCommGroup V]
    [Module ℚ V] (U : Submodule ℚ V) (T : Finset ℕ) (x : ℕ → V)
    (hx : ∀ c : ℚ, c ≠ 0 → ∑ m ∈ T, c ^ m • x m ∈ U) : ∀ m ∈ T, x m ∈ U := by
  intro m hm
  have := hV ℚ V U (T.image (↑)) (fun i ↦ x i.toNat) (fun c hc ↦ by
    rw [Finset.sum_image fun _ _ _ _ h ↦ Nat.cast_injective h]
    simpa using hx c hc) m (Finset.mem_image_of_mem _ hm)
  simpa using this

section MatrixLinearNs2736

variable {w} {𝔭 : Ideal (MvPolynomial σ ℚ)}
  (h_step_hyp_14842 : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
include h_step_hyp_14842

private lemma witt_subspace_mem_of_mvpoly_poly_lem_102 (c : ℚ) {P : MvPolynomial σ ℚ} (hP : P ∈ 𝔭) :
    mvpolyPolySubmoduleDef_24 w c P ∈ 𝔭 := by
  rw [supp_sum_mem_of_mvpoly_poly_lem_8]
  exact Ideal.sum_mem _ fun m _ ↦ Submodule.smul_of_tower_mem _ _ (h_step_hyp_14842 P hP m)

private noncomputable def mvpolyPolyDef_814 (c : ℚ) :
    MvPolynomial σ ℚ ⧸ 𝔭 →ₐ[ℚ] MvPolynomial σ ℚ ⧸ 𝔭 :=
  Ideal.quotientMapₐ 𝔭 (mvpolyPolySubmoduleDef_24 w c) fun _ hP ↦ witt_subspace_mem_of_mvpoly_poly_lem_102 h_step_hyp_14842 c hP

private lemma ideal_eq_of_mvpoly_poly_lem_36 (c : ℚ) (P : MvPolynomial σ ℚ) :
    mvpolyPolyDef_814 h_step_hyp_14842 c (Ideal.Quotient.mk 𝔭 P) = Ideal.Quotient.mk 𝔭 (mvpolyPolySubmoduleDef_24 w c P) :=
  rfl

private lemma witt_subspace_eq_of_mvpoly_poly_lem_30 {c : ℚ} (hc : c ≠ 0) (a : MvPolynomial σ ℚ ⧸ 𝔭) :
    mvpolyPolyDef_814 h_step_hyp_14842 c (mvpolyPolyDef_814 h_step_hyp_14842 c⁻¹ a) = a := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [ideal_eq_of_mvpoly_poly_lem_36, ideal_eq_of_mvpoly_poly_lem_36, witt_subspace_eq_of_mvpoly_poly_lem_156 w hc]

private lemma inj_prop_lem_52 {c : ℚ} (hc : c ≠ 0) :
    Function.Injective (mvpolyPolyDef_814 h_step_hyp_14842 c) := by
  refine Function.LeftInverse.injective (g := mvpolyPolyDef_814 h_step_hyp_14842 c⁻¹) fun a ↦ ?_
  simpa using witt_subspace_eq_of_mvpoly_poly_lem_30 h_step_hyp_14842 (inv_ne_zero hc) a

variable [𝔭.IsPrime]

private noncomputable def mvpolyPolyDef_752 {c : ℚ} (hc : c ≠ 0) :
    FractionRing (MvPolynomial σ ℚ ⧸ 𝔭) →+* FractionRing (MvPolynomial σ ℚ ⧸ 𝔭) :=
  IsFractionRing.lift (g := (algebraMap _ _).comp (mvpolyPolyDef_814 h_step_hyp_14842 c).toRingHom)
    fun _ _ hab ↦ inj_prop_lem_52 h_step_hyp_14842 hc (IsFractionRing.injective _
      (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) hab)

private lemma mvpoly_poly_eq_lem_1734 {c : ℚ} (hc : c ≠ 0) (a : MvPolynomial σ ℚ ⧸ 𝔭) :
    mvpolyPolyDef_752 h_step_hyp_14842 hc (algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) a) =
      algebraMap _ _ (mvpolyPolyDef_814 h_step_hyp_14842 c a) :=
  IsFractionRing.lift_algebraMap _ _

private lemma witt_subspace_eq_of_mvpoly_poly_lem_354 {c : ℚ} (hc : c ≠ 0) (y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) :
    mvpolyPolyDef_752 h_step_hyp_14842 hc (mvpolyPolyDef_752 h_step_hyp_14842 (inv_ne_zero hc) y) = y := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ ℚ ⧸ 𝔭) y
  simp only [map_div₀, mvpoly_poly_eq_lem_1734, witt_subspace_eq_of_mvpoly_poly_lem_30 h_step_hyp_14842 hc]

private lemma mvpoly_poly_prop_lem_270 {c : ℚ} (hc : c ≠ 0)
    {y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)} (hy : IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) y) :
    IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) (mvpolyPolyDef_752 h_step_hyp_14842 hc y) :=
  hy.map_of_comp_eq (mvpolyPolyDef_814 h_step_hyp_14842 c).toRingHom (mvpolyPolyDef_752 h_step_hyp_14842 hc)
    (RingHom.ext fun a ↦ (mvpoly_poly_eq_lem_1734 h_step_hyp_14842 hc a).symm)

private lemma witt_subspace_mem_of_mvpoly_poly_lem_82 {c : ℚ} (hc : c ≠ 0) {P : MvPolynomial σ ℚ}
    (hP : P ∈ conductor_2 𝔭) : mvpolyPolySubmoduleDef_24 w c P ∈ conductor_2 𝔭 := by
  intro y hy
  obtain ⟨s, hs⟩ := hP _ (mvpoly_poly_prop_lem_270 h_step_hyp_14842 (inv_ne_zero hc) hy)
  refine ⟨mvpolyPolyDef_814 h_step_hyp_14842 c s, ?_⟩
  have := congrArg (mvpolyPolyDef_752 h_step_hyp_14842 hc) hs
  rwa [mvpoly_poly_eq_lem_1734, map_mul, mvpoly_poly_eq_lem_1734, witt_subspace_eq_of_mvpoly_poly_lem_354,
    ideal_eq_of_mvpoly_poly_lem_36] at this

end MatrixLinearNs2736

theorem mvpoly_poly_eq_lem_248 : IsWittSubspaceEqPred1534 := by
  intro cardDef_78 hV σ _ w 𝔭 _ h_step_hyp_14842 x hx
  have : Algebra.FiniteType ℚ (MvPolynomial σ ℚ ⧸ 𝔭) :=
    .of_surjective (Ideal.Quotient.mkₐ ℚ 𝔭) (Ideal.Quotient.mkₐ_surjective ℚ 𝔭)
  have hfin := (cardDef_78 ℚ (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))
    (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))).1
  obtain ⟨t, ht⟩ := hfin.fg_top
  obtain ⟨⟨b, hb⟩, hbt⟩ := exist_integer_multiples (nonZeroDivisors (MvPolynomial σ ℚ ⧸ 𝔭)) t
    (fun y : integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) ↦
      (y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)))
  have h_integral_eq_hyp (y : integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))) :
      IsInteger (MvPolynomial σ ℚ ⧸ 𝔭)
        (algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) b * (y : FractionRing _)) := by
    have hy : y ∈ Submodule.span _ (t : Set _) := ht ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem z hz => simpa [Algebra.smul_def] using hbt z hz
    | zero => simpa using isInteger_zero
    | add z z' _ _ h h' => simpa [mul_add] using isInteger_add h h'
    | smul r z _ h =>
      rw [Subalgebra.coe_smul, mul_smul_comm]
      exact isInteger_smul h
  obtain ⟨B, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hB : B ∈ conductor_2 𝔭 := fun y hy ↦ h_integral_eq_hyp ⟨y, hy⟩
  have h_step_hyp_46292 : B ∉ 𝔭 := fun h ↦
    nonZeroDivisors.ne_zero hb (Ideal.Quotient.eq_zero_iff_mem.2 h)
  have hcomp := witt_subspace_mem_of_submodule_sum_lem hV ((conductor_2 𝔭).restrictScalars ℚ)
    (B.support.image (Finsupp.weight w)) (fun m ↦ weightedHomogeneousComponent w m B)
    fun c hc ↦ by
      rw [← supp_sum_mem_of_mvpoly_poly_lem_8]
      exact witt_subspace_mem_of_mvpoly_poly_lem_82 h_step_hyp_14842 hc hB
  obtain ⟨d, h_step_hyp_60940, h_step_hyp_44260⟩ : ∃ d ∈ B.support.image (Finsupp.weight w),
      weightedHomogeneousComponent w d B ∉ 𝔭 := by
    by_contra! h
    exact h_step_hyp_46292 (supp_sum_mem_of_mvpoly_poly_lem w B ▸ Ideal.sum_mem _ h)
  set h := weightedHomogeneousComponent w d B
  have h_weighted_homog_hyp_4 : h.IsWeightedHomogeneous w d := weightedHomogeneousComponent_isWeightedHomogeneous _ _
  have ha0 : algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 h) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2
      fun h0 ↦ h_step_hyp_44260 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  obtain ⟨s₀, hs₀⟩ := hcomp d h_step_hyp_60940 x hx
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective s₀
  have hxe : x = ∑ m ∈ P.support.image (Finsupp.weight w),
      algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))
        (Ideal.Quotient.mk 𝔭 (weightedHomogeneousComponent w m P)) /
      algebraMap _ _ (Ideal.Quotient.mk 𝔭 h) := by
    rw [← Finset.sum_div, ← map_sum, ← map_sum, supp_sum_mem_of_mvpoly_poly_lem, hs₀,
      mul_div_cancel_left₀ _ ha0]
  refine ⟨h, d, h_weighted_homog_hyp_4, h_step_hyp_44260, P.support.image (Finsupp.weight w),
    fun m ↦ weightedHomogeneousComponent w m P,
    fun m ↦ weightedHomogeneousComponent_isWeightedHomogeneous _ _, hxe, ?_⟩
  let U : Submodule ℚ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) :=
    { carrier := {z | IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) z}
      add_mem' := IsIntegral.add
      zero_mem' := isIntegral_zero
      smul_mem' := fun q z hz ↦ by
        change IsIntegral _ (q • z)
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℚ (MvPolynomial σ ℚ ⧸ 𝔭)]
        exact isIntegral_algebraMap.mul hz }
  refine witt_subspace_mem_of_submodule_sum_lem hV U _ _ fun c hc ↦ ?_
  have key : ∑ m ∈ P.support.image (Finsupp.weight w), c ^ m •
      (algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))
        (Ideal.Quotient.mk 𝔭 (weightedHomogeneousComponent w m P)) /
      algebraMap _ _ (Ideal.Quotient.mk 𝔭 h)) = c ^ d • mvpolyPolyDef_752 h_step_hyp_14842 hc x := by
    have hc' : algebraMap ℚ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) c ≠ 0 := (map_ne_zero _).2 hc
    rw [hxe, map_sum]
    simp only [Algebra.smul_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_div₀, mvpoly_poly_eq_lem_1734, mvpoly_poly_eq_lem_1734, ideal_eq_of_mvpoly_poly_lem_36,
      ideal_eq_of_mvpoly_poly_lem_36, witt_subspace_eq_of_mvpoly_poly_lem_10 w c h_weighted_homog_hyp_4,
      witt_subspace_eq_of_mvpoly_poly_lem_10 w c
        (weightedHomogeneousComponent_isWeightedHomogeneous m P), smul_eq_C_mul, smul_eq_C_mul]
    simp only [map_mul, mvpoly_poly_ideal_eq_lem_6, map_pow]
    field_simp
  exact key ▸ U.smul_mem _ (mvpoly_poly_prop_lem_270 h_step_hyp_14842 hc hx)

end Arithmetic2.AbelianHeights.PolynomialRingsNs28
