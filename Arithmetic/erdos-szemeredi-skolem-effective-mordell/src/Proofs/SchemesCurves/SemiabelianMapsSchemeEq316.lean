import Proofs.SchemesCurves.SemiabelianSpec

noncomputable section

namespace Arithmetic2.AbelianHeights.Semiabelian

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron

namespace Tangent2

open IsLocalRing

lemma scheme_eq_lem_316 {X : Scheme.{0}} {A B : CommRingCat.{0}} [IsLocalRing A] [IsLocalRing B]
    (π : A ⟶ B) [IsLocalHom π.hom] (f : Spec A ⟶ X) :
    SpecToEquivOfLocalRing X B (Spec.map π ≫ f) =
      ⟨f (closedPoint A), Scheme.stalkClosedPointTo f ≫ π, by
        rw [CommRingCat.hom_comp]; infer_instance⟩ := by
  rw [← Equiv.eq_symm_apply, SpecToEquivOfLocalRing_symm_apply, Spec.map_comp,
    Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]

lemma schemes_curves_eq_of_scheme_lem_998 {X : Scheme.{0}} {A B₁ B₂ : CommRingCat.{0}} [IsLocalRing A] [IsLocalRing B₁]
    [IsLocalRing B₂] (π₁ : A ⟶ B₁) (π₂ : A ⟶ B₂) [IsLocalHom π₁.hom] [IsLocalHom π₂.hom]
    (hπ : ∀ a b : A, π₁ a = π₁ b → π₂ a = π₂ b → a = b) {f g : Spec A ⟶ X}
    (h₁ : Spec.map π₁ ≫ f = Spec.map π₁ ≫ g) (h₂ : Spec.map π₂ ≫ f = Spec.map π₂ ≫ g) :
    f = g := by
  have e₁ := congrArg (SpecToEquivOfLocalRing X B₁) h₁
  have e₂ := congrArg (SpecToEquivOfLocalRing X B₂) h₂
  rw [scheme_eq_lem_316, scheme_eq_lem_316, SpecToEquivOfLocalRing_eq_iff] at e₁ e₂
  obtain ⟨hx, k₁⟩ := e₁
  obtain ⟨_, k₂⟩ := e₂
  apply (SpecToEquivOfLocalRing X A).injective
  rw [SpecToEquivOfLocalRing_eq_iff]
  refine ⟨hx, ?_⟩
  ext a
  apply hπ
  · have h := congrArg (fun φ => CommRingCat.Hom.hom φ a) k₁
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h ⊢
    exact h
  · have h := congrArg (fun φ => CommRingCat.Hom.hom φ a) k₂
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h ⊢
    exact h

variable (k K : Type) [CommRing k] [Field K] [Algebra k K]

instance h_step_hyp_1786 : IsLocalRing (TrivSqZeroExt K (K × K)) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => by
    simp only [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.fst_sub,
      TrivSqZeroExt.fst_one, isUnit_iff_ne_zero]
    by_cases h : x.fst = 0 <;> simp [h]

abbrev witt_subspace_eq_lem_6 {M N : Type} [AddCommGroup M] [Module K M] [Module Kᵐᵒᵖ M] [IsCentralScalar K M]
    [Module k M] [IsScalarTower k K M] [AddCommGroup N] [Module K N] [Module Kᵐᵒᵖ N]
    [IsCentralScalar K N] [Module k N] [IsScalarTower k K N] (f : M →ₗ[K] N) :
    TrivSqZeroExt K M →ₐ[k] TrivSqZeroExt K N :=
  (TrivSqZeroExt.map f).restrictScalars k

section maps

variable {M N P : Type} [AddCommGroup M] [Module K M] [Module Kᵐᵒᵖ M] [IsCentralScalar K M]
  [Module k M] [IsScalarTower k K M] [AddCommGroup N] [Module K N] [Module Kᵐᵒᵖ N]
  [IsCentralScalar K N] [Module k N] [IsScalarTower k K N] [AddCommGroup P] [Module K P]
  [Module Kᵐᵒᵖ P] [IsCentralScalar K P] [Module k P] [IsScalarTower k K P]

lemma schemes_curves_eq_lem_712 (f : M →ₗ[K] N) (g : N →ₗ[K] P) : (witt_subspace_eq_lem_6 k K g).comp (witt_subspace_eq_lem_6 k K f) = witt_subspace_eq_lem_6 k K (g ∘ₗ f) :=
  AlgHom.ext fun x => TrivSqZeroExt.ext (by simp) (by simp)

lemma cont_matrix_exists_lem : witt_subspace_eq_lem_6 k K (LinearMap.id : M →ₗ[K] M) = AlgHom.id k _ :=
  AlgHom.ext fun x => TrivSqZeroExt.ext (by simp) (by simp)

lemma schemes_curves_eq_lem_768 : witt_subspace_eq_lem_6 k K (0 : M →ₗ[K] N) =
    (TrivSqZeroExt.inlAlgHom k K N).comp (TrivSqZeroExt.fstHom k K M) :=
  AlgHom.ext fun x => TrivSqZeroExt.ext (by simp) (by simp)

instance h_step_hyp_16374 (f : M →ₗ[K] N) :
    IsLocalHom ((witt_subspace_eq_lem_6 k K f : TrivSqZeroExt K M →ₐ[k] TrivSqZeroExt K N) :
      TrivSqZeroExt K M →+* TrivSqZeroExt K N) :=
  ⟨fun x hx => by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst] at hx ⊢
    simpa using hx⟩

end maps

lemma schemes_curves_eq_lem_1962 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra k R]
    [Algebra k S] [Algebra k T] (ψ : R →ₐ[k] S) (χ : S →ₐ[k] T) :
    specMap (χ.comp ψ) = specMap χ ≫ specMap ψ := by
  ext1
  simp [specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

lemma scheme_eq_lem_82 {R : Type} [CommRing R] [Algebra k R] : specMap (AlgHom.id k R) = 𝟙 _ := by
  ext1
  simp [specMap]

lemma schemes_curves_eq_lem_2012 {X : Over (Spec (.of k))} {f g : spec k (TrivSqZeroExt K (K × K)) ⟶ X}
    (h₁ : specMap (witt_subspace_eq_lem_6 k K (LinearMap.fst K K K)) ≫ f = specMap (witt_subspace_eq_lem_6 k K (LinearMap.fst K K K)) ≫ g)
    (h₂ : specMap (witt_subspace_eq_lem_6 k K (LinearMap.snd K K K)) ≫ f = specMap (witt_subspace_eq_lem_6 k K (LinearMap.snd K K K)) ≫ g) :
    f = g := by
  ext1
  let π₁ : CommRingCat.of (TrivSqZeroExt K (K × K)) ⟶ CommRingCat.of (DualNumber K) :=
    CommRingCat.ofHom ((witt_subspace_eq_lem_6 k K (LinearMap.fst K K K) : _ →ₐ[k] DualNumber K) : _ →+* DualNumber K)
  let π₂ : CommRingCat.of (TrivSqZeroExt K (K × K)) ⟶ CommRingCat.of (DualNumber K) :=
    CommRingCat.ofHom ((witt_subspace_eq_lem_6 k K (LinearMap.snd K K K) : _ →ₐ[k] DualNumber K) : _ →+* DualNumber K)
  have i₁ : IsLocalHom π₁.hom := h_step_hyp_16374 k K _
  have i₂ : IsLocalHom π₂.hom := h_step_hyp_16374 k K _
  refine schemes_curves_eq_of_scheme_lem_998 π₁ π₂ ?_ ?_ ?_
  · intro a b ha hb
    have e₁ := congrArg TrivSqZeroExt.fst ha
    have e₂ := congrArg TrivSqZeroExt.snd ha
    have e₃ := congrArg TrivSqZeroExt.snd hb
    simp [π₁, π₂] at e₁ e₂ e₃
    exact TrivSqZeroExt.ext e₁ (Prod.ext e₂ e₃)
  · have h := congrArg CommaMorphism.left h₁
    simp only [specMap, Over.comp_left, Over.homMk_left] at h
    exact h
  · have h := congrArg CommaMorphism.left h₂
    simp only [specMap, Over.comp_left, Over.homMk_left] at h
    exact h

lemma pull {X : Over (Spec (.of k))} {M N P : Type} [AddCommGroup M] [Module K M]
    [Module Kᵐᵒᵖ M] [IsCentralScalar K M] [Module k M] [IsScalarTower k K M] [AddCommGroup N]
    [Module K N] [Module Kᵐᵒᵖ N] [IsCentralScalar K N] [Module k N] [IsScalarTower k K N]
    [AddCommGroup P] [Module K P] [Module Kᵐᵒᵖ P] [IsCentralScalar K P] [Module k P]
    [IsScalarTower k K P] (f : M →ₗ[K] N) (g : N →ₗ[K] P) (v : spec k (TrivSqZeroExt K M) ⟶ X) :
    specMap (witt_subspace_eq_lem_6 k K g) ≫ specMap (witt_subspace_eq_lem_6 k K f) ≫ v = specMap (witt_subspace_eq_lem_6 k K (g ∘ₗ f)) ≫ v := by
  rw [← Category.assoc, ← schemes_curves_eq_lem_1962, schemes_curves_eq_lem_712]

section point

variable {k K} (G : ArtinGaloisStruct584 k) (v : spec k (DualNumber K) ⟶ G.X)

lemma mvpoly_poly_eq_lem : specMap (witt_subspace_eq_lem_6 k K (LinearMap.id : K →ₗ[K] K)) ≫ v = v := by
  rw [cont_matrix_exists_lem, scheme_eq_lem_82, Category.id_comp]

variable (core_arithmetic_eq_lem_15176 : specMap (TrivSqZeroExt.fstHom k K K) ≫ v = 1)
include core_arithmetic_eq_lem_15176

lemma polynomial_rings_le_lem_78 : specMap (witt_subspace_eq_lem_6 k K (0 : K →ₗ[K] K)) ≫ v = 1 := by
  rw [schemes_curves_eq_lem_768, schemes_curves_eq_lem_1962, Category.assoc, core_arithmetic_eq_lem_15176, MonObj.comp_one]

lemma add (c d : K) : specMap (witt_subspace_eq_lem_6 k K ((c + d) • LinearMap.id : K →ₗ[K] K)) ≫ v =
    (specMap (witt_subspace_eq_lem_6 k K (c • LinearMap.id : K →ₗ[K] K)) ≫ v) *
      (specMap (witt_subspace_eq_lem_6 k K (d • LinearMap.id : K →ₗ[K] K)) ≫ v) := by
  have key : specMap (witt_subspace_eq_lem_6 k K (LinearMap.prod LinearMap.id LinearMap.id)) ≫ v =
      (specMap (witt_subspace_eq_lem_6 k K (LinearMap.inl K K K)) ≫ v) *
        (specMap (witt_subspace_eq_lem_6 k K (LinearMap.inr K K K)) ≫ v) := by
    apply schemes_curves_eq_lem_2012
    · rw [MonObj.comp_mul, pull, pull, pull]
      have e₁ : LinearMap.fst K K K ∘ₗ LinearMap.prod LinearMap.id LinearMap.id = LinearMap.id := by
        ext; simp
      have e₂ : LinearMap.fst K K K ∘ₗ LinearMap.inl K K K = LinearMap.id := by ext; simp
      have e₃ : LinearMap.fst K K K ∘ₗ LinearMap.inr K K K = 0 := by ext; simp
      rw [e₁, e₂, e₃, mvpoly_poly_eq_lem, polynomial_rings_le_lem_78 G v core_arithmetic_eq_lem_15176, _root_.mul_one]
    · rw [MonObj.comp_mul, pull, pull, pull]
      have e₁ : LinearMap.snd K K K ∘ₗ LinearMap.prod LinearMap.id LinearMap.id = LinearMap.id := by
        ext; simp
      have e₂ : LinearMap.snd K K K ∘ₗ LinearMap.inl K K K = 0 := by ext; simp
      have e₃ : LinearMap.snd K K K ∘ₗ LinearMap.inr K K K = LinearMap.id := by ext; simp
      rw [e₁, e₂, e₃, mvpoly_poly_eq_lem, polynomial_rings_le_lem_78 G v core_arithmetic_eq_lem_15176, _root_.one_mul]
  have h := congrArg
    (specMap (witt_subspace_eq_lem_6 k K (LinearMap.coprod (c • LinearMap.id) (d • LinearMap.id) : K × K →ₗ[K] K)) ≫ ·)
    key
  simp only [MonObj.comp_mul, pull] at h
  have f₁ : LinearMap.coprod (c • LinearMap.id) (d • LinearMap.id) ∘ₗ
      LinearMap.prod LinearMap.id LinearMap.id = (c + d) • (LinearMap.id : K →ₗ[K] K) := by
    ext; simp [add_smul]
  have f₂ : LinearMap.coprod (c • LinearMap.id) (d • LinearMap.id) ∘ₗ LinearMap.inl K K K =
      c • (LinearMap.id : K →ₗ[K] K) := by ext; simp
  have f₃ : LinearMap.coprod (c • LinearMap.id) (d • LinearMap.id) ∘ₗ LinearMap.inr K K K =
      d • (LinearMap.id : K →ₗ[K] K) := by ext; simp
  rwa [f₁, f₂, f₃] at h

lemma pow (n : ℕ) : specMap (witt_subspace_eq_lem_6 k K ((n : K) • LinearMap.id : K →ₗ[K] K)) ≫ v = v ^ n := by
  induction n with
  | zero => simpa using polynomial_rings_le_lem_78 G v core_arithmetic_eq_lem_15176
  | succ n ih => rw [Nat.cast_succ, add G v core_arithmetic_eq_lem_15176, ih, one_smul, mvpoly_poly_eq_lem, pow_succ]

end point

end Tangent2

theorem SchemesCurvesNs58 : Tangent2 := by
  intro k K _ _ _ G n v hn core_arithmetic_eq_lem_15176 h_eq_hyp_8526
  have h := Tangent2.pow G v core_arithmetic_eq_lem_15176 n
  rw [h_eq_hyp_8526] at h
  have e : ((n : K)⁻¹ • LinearMap.id) ∘ₗ ((n : K) • LinearMap.id) = (LinearMap.id : K →ₗ[K] K) := by
    ext; simp [hn]
  rw [← Tangent2.mvpoly_poly_eq_lem G v, ← e, ← Tangent2.pull, h, MonObj.comp_one]

end Arithmetic2.AbelianHeights.Semiabelian
