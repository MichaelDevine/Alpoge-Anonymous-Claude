import Proofs.Scheme.SchemeIdealLocalRing
import Proofs.MvPolynomial.MvpolyPolyLinearMap2
import Proofs.Scheme.SchemeLinearMapLocalRingMem

namespace AuxNs1944.AuxNs774

open CategoryTheory AlgebraicGeometry MonObj AuxNs3187 Filter Topology TensorProduct
open Algebra.TensorProduct (productMap)
variable {F : Type} [Field F] [Algebra F ℂ]

theorem scheme_mvpoly_eq_lem (A : AuxNs4256 F) : ∃ (S : Type) (_ : CommRing S) (_ : Algebra F S) (n : ℕ)
    (_ : Algebra (MvPolynomial (Fin n) F) S) (_ : IsScalarTower F (MvPolynomial (Fin n) F) S)
    (_ : Algebra.IsStandardEtale (MvPolynomial (Fin n) F) S) (θ : aux_sym_2887 F S ⟶ A.X)
    (_ : IsOpenImmersion (aux_sym_4565 θ)) (o : S →ₐ[F] ℂ), 1 = aux_sym_79 o ≫ θ := by
  obtain ⟨R, _, _, θ, _, w, hw⟩ := aux_lem_5001 (1 : aux_sym_2887 F ℂ ⟶ A.X)
  let _ : GrpObj (Over.mk A.X.hom) := A.grp
  have := smooth_of_grpObj A.X.hom
  have h0 : aux_sym_4565 θ ≫ A.X.hom = aux_sym_251 (algebraMap F R) := Over.w θ
  have h1 : Smooth (aux_sym_251 (algebraMap F R)) := h0 ▸ inferInstance
  have : Algebra.Smooth F R :=
    RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth)).1 h1)
  have := RingHom.ker_isPrime w
  obtain ⟨f, hf, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := F) (p := RingHom.ker w)
  refine ⟨Localization.Away f, _, _, n, _, ‹_›, ‹_›, aux_sym_79 (IsScalarTower.toAlgHom F R _) ≫ θ,
    inferInstanceAs (IsOpenImmersion (aux_sym_251 (algebraMap R (Localization.Away f)) ≫ aux_sym_4565 θ)),
    IsLocalization.Away.liftAlgHom f (f := w) (Ne.isUnit hf), ?_⟩
  rw [hw, ← Category.assoc, ← aux_lem_11040]
  congr 2
  ext a
  simp

theorem aux_decl_21 (A : AuxNs4256 F) : ∃ (g : ℕ) (e : OpenPartialHomeomorph (aux_sym_2887 F ℂ ⟶ A.X) (Fin g → ℂ)),
    AuxStruct170 e ∧ (∀ N : ℕ, N ≠ 0 → Function.Surjective fun x : aux_sym_2887 F ℂ ⟶ A.X => x ^ N) ∧
    (∀ φ : A.X ⟶ A.X, IsMonHom φ → DifferentiableAt ℂ (fun x => e (e.symm x ≫ φ)) 0) ∧
    ∀ c : (aux_sym_2887 F ℂ ⟶ A.X) → (aux_sym_2887 F ℂ ⟶ A.X), (∀ P, aux_sym_251 (starRingEnd ℂ) ≫ aux_sym_4565 P = aux_sym_4565 (c P)) →
      Continuous c ∧ DifferentiableAt ℂ (fun x => star (e (c (e.symm x)))) 0 := by
  obtain ⟨S, _, _, n, _, _, _, θ, _, o, ho⟩ := scheme_mvpoly_eq_lem A
  obtain ⟨t, e₀, a1, a2, a3, aux_sym_6438⟩ := aux_lem_7318 (n := n) o
  have aux_sym_3389 : e₀ o = 0 := funext fun l => by simp [a2]
  have aux_sym_8407 : e₀.symm 0 = o := by rw [← aux_sym_3389, e₀.left_inv a1]
  obtain ⟨e, e1, e2, aux_sym_7858⟩ : ∃ e : OpenPartialHomeomorph (aux_sym_2887 F ℂ ⟶ A.X) (Fin n → ℂ), 1 ∈ e.source ∧
      (∀ w, e (aux_sym_79 w ≫ θ) = e₀ w) ∧ ∀ x, e.symm x = aux_sym_79 (e₀.symm x) ≫ θ :=
    ⟨e₀.lift_openEmbedding (alg_hom_complex_of_scheme_lem_2 θ), ⟨o, a1, ho.symm⟩,
      fun _ => e₀.lift_openEmbedding_apply (alg_hom_complex_of_scheme_lem_2 θ), fun _ => rfl⟩
  have aux_sym_5420 : ∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CommRing T] [Algebra F T]
      (h : aux_sym_2887 F T ⟶ A.X) (Z : V → T →ₐ[F] ℂ), (∀ s, AnalyticAt ℂ (fun x => Z x s) 0) →
      aux_sym_79 (Z 0) ≫ h = 1 → AnalyticAt ℂ (fun x => e (aux_sym_79 (Z x) ≫ h)) 0 := by
    intro V T _ _ _ _ h Z aux_sym_5944 h1
    obtain ⟨f, g, k, h0, -, h2⟩ := aux_decl_367 θ h (congrArg aux_sym_4565 (h1.trans ho))
    refine analyticAt_pi_iff.2 fun l => ((((aux_sym_5944 (g (t l))).div ((aux_sym_5944 f).pow (k (t l)))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (t l)))).congr ?_
    filter_upwards [(aux_sym_5944 f).continuousAt.eventually_ne h0] with x hx
    obtain ⟨w, h3, h4⟩ := h2 _ hx
    rw [h3, e2, a2, h4]; rfl
  have hc : AuxStruct170 e := ⟨e1, by rw [ho, e2, aux_sym_3389], by
    simp only [aux_sym_7858, of_alg_hom_complex_lem_2]
    refine aux_sym_5420 _ (fun x : (Fin n → ℂ) × (Fin n → ℂ) => productMap (e₀.symm x.1) (e₀.symm x.2))
      (fun s => ?_) (by rw [← of_alg_hom_complex_lem_2, Prod.fst_zero, Prod.snd_zero, aux_sym_8407, ← ho, _root_.mul_one])
    induction s using TensorProduct.induction_on with
    | zero => simpa using analyticAt_const
    | tmul a b =>
      exact ((a3 a).comp_of_eq analyticAt_fst rfl).mul ((a3 b).comp_of_eq analyticAt_snd rfl)
    | add a b h k => exact (h.add k).congr (.of_forall fun x => (map_add _ _ _).symm)⟩
  refine ⟨n, e, hc, fun N hN P => ?_, fun φ _ => ?_, fun c hc => ?_⟩
  · obtain ⟨φ, hφ⟩ : ∃ φ : A.X ⟶ A.X, ∀ Q : aux_sym_2887 F ℂ ⟶ A.X, Q ≫ φ = Q ^ N :=
      ⟨𝟙 A.X ^ N, fun Q => by rw [comp_pow, Category.comp_id]⟩
    have : IsProper (φ.left ≫ A.X.hom) := by rw [Over.w φ]; infer_instance
    have := IsProper.of_comp φ.left A.X.hom
    have := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
    have : Nonempty (Spec (.of S)) := ⟨aux_sym_251 o.toRingHom (IsLocalRing.closedPoint ℂ)⟩
    have hS : IsDomain S :=
      (affine_isIntegral_iff (.of S)).1 (isIntegral_of_isOpenImmersion (aux_sym_4565 θ))
    have : Surjective φ.left := ⟨by
      by_contra h1
      have h2 := φ.left.isClosedMap.isClosed_range.isOpen_compl
      obtain ⟨_, h3, q, rfl⟩ := nonempty_preirreducible_inter h2 (aux_sym_4565 θ).isOpenEmbedding.isOpen_range
        (Set.nonempty_compl.2 (mt Set.range_eq_univ.1 h1)) (Set.range_nonempty _)
      obtain ⟨f, h4, h5⟩ := aux_mem_lem_2649 (h2.preimage (aux_sym_4565 θ).continuous) h3
      refine h4 (aux_sym_6438 hS f ?_ ▸ Ideal.zero_mem _)
      filter_upwards [(alg_hom_complex_lem_22 θ).continuousAt.preimage_mem_nhds (ho ▸ nhds_mem_of_complex_lem_2 hc hN)] with w hw
      obtain ⟨Q, hQ⟩ := hw
      by_contra aux_sym_10106
      exact h5 (PrimeSpectrum.comap w.toRingHom (IsLocalRing.closedPoint ℂ))
        (fun h => (IsLocalRing.mem_maximalIdeal _).1 h (Ne.isUnit aux_sym_10106))
        ⟨aux_sym_4565 Q (IsLocalRing.closedPoint ℂ),
          congrArg (fun P => aux_sym_4565 P (IsLocalRing.closedPoint ℂ)) ((hφ Q).trans hQ)⟩⟩
    obtain ⟨Q, hQ⟩ := aux_eq_lem_3671 φ.left (aux_sym_4565 P)
    refine ⟨Over.homMk Q ?_, (hφ _).symm.trans (Over.OverMorphism.ext hQ)⟩
    rw [← Over.w φ, ← Over.w P]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ A.X.hom) hQ)
  · simp only [aux_sym_7858, Category.assoc]
    exact (aux_sym_5420 _ _ a3 (by rw [aux_sym_8407, ← Category.assoc, ← ho, one_comp])).differentiableAt
  · have h0 : ∀ P : aux_sym_2887 F ℂ ⟶ A.X, aux_sym_4565 P ≫ A.X.hom = aux_sym_251 (algebraMap F ℂ) := fun P => Over.w P
    have h1 : aux_sym_251 ((starRingEnd ℂ).comp (algebraMap F ℂ)) = aux_sym_251 (algebraMap F ℂ) := by
      rw [eq_of_ring_hom_lem_362, ← h0 1, ← Category.assoc, hc, h0, h0]
    let s : ℂ →ₐ[F] ℂ := ⟨starRingEnd ℂ, RingHom.congr_fun (eq_of_ring_hom_lem_151 h1)⟩
    have h2 : ∀ P, c P = aux_sym_79 s ≫ P := fun P => Over.OverMorphism.ext (hc P).symm
    have h3 : s.comp o = o := (alg_hom_complex_of_scheme_lem_2 θ).injective (by
      simp only [aux_lem_11040, Category.assoc, ← ho, comp_one])
    constructor
    · refine aux_lem_19996 fun R _ _ h => ?_
      simp only [h2, ← Category.assoc, ← aux_lem_11040]
      exact (alg_hom_complex_lem_22 h).comp (aux_sym_240.continuous_iff.2 (continuous_pi fun a => (alg_hom_complex_lem_15 a).star))
    · refine differentiableAt_id.congr_of_eventuallyEq ?_
      filter_upwards [aux_sym_3389 ▸ e₀.eventually_right_inverse' a1] with x hx
      funext l
      rw [aux_sym_7858, h2, ← Category.assoc, ← aux_lem_11040, e2, Pi.star_apply, a2, id, ← congrFun hx l, a2,
        star_sub]
      exact congrArg₂ (· - ·) (star_star _) (DFunLike.congr_fun h3 _)

end AuxNs1944.AuxNs774
