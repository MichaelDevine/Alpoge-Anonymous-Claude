import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct322
import Proofs.CoreArithmetic.CoreArithmeticNs50WittSubspaceMem

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50
open TensorProduct CategoryTheory AlgebraicGeometry SmoothCurve CommRingCat

namespace SchemesCurvesNs334
variable {F : Type} [Field F]

def IsCoreArithmeticEqPred10 (M : SchemesCurvesPointsNs F) : M.X.presheaf.stalk (genericPoint M.X) ⟶ .of F := ofHom M.ι

def core_arithmetic_nonempty_lem (M : SchemesCurvesPointsNs F) : Spec (.of F) ⟶ M.X :=
  Spec.map (IsCoreArithmeticEqPred10 M) ≫ M.X.fromSpecStalk (genericPoint M.X)

theorem ext {E : Type} [Field E] (M : SchemesCurvesPointsNs F) (A : Subring E) {f g : Spec (.of A) ⟶ M.X}
    (h : Spec.map (ofHom A.subtype) ≫ f = Spec.map (ofHom A.subtype) ≫ g) : f = g := by
  have : IsDominant (Spec.map (ofHom A.subtype)) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical
    A.subtype).2 (by rw [(RingHom.injective_iff_ker_eq_bot _).1 A.subtype_injective]; exact bot_le)⟩
  have : M.X.IsSeparated := ⟨by rw [← Limits.terminal.comp_from M.b]; infer_instance⟩
  exact ext_of_isDominant _ h

theorem artin_galois_eq_lem_7100 (M : SchemesCurvesPointsNs F) {U : M.X.Opens} {A : Subring F} (h : M.IsChart U A) : ∃ μ : Spec (.of A) ⟶ M.X,
    IsOpenImmersion μ ∧ Set.range μ = U ∧ Spec.map (ofHom A.subtype) ≫ μ = core_arithmetic_nonempty_lem M := by
  obtain ⟨hU, hη, hA, -⟩ := h
  let γ : Γ(M.X, U) →+* F := M.ι.comp (M.X.presheaf.germ U _ hη).hom
  have hγ : ∀ a, γ a ∈ A := fun a => by
    have : γ a ∈ M.ι '' submoduleDef_2 U := ⟨_, ⟨hη, a, rfl⟩, rfl⟩
    rwa [hA] at this
  have bij : Function.Bijective (γ.codRestrict A hγ) := by
    refine ⟨fun a b e => germ_injective_of_isIntegral M.X _ hη (M.ι.injective (congrArg Subtype.val e)), fun x => ?_⟩
    have : x.1 ∈ M.ι '' submoduleDef_2 U := by rw [hA]; exact x.2
    obtain ⟨_, ⟨_, a, rfl⟩, e⟩ := this
    exact ⟨a, Subtype.ext e⟩
  let e : Γ(M.X, U) ⟶ .of A := ofHom (γ.codRestrict A hγ)
  have : IsIso e := (ConcreteCategory.isIso_iff_bijective e).2 bij
  refine ⟨Spec.map e ≫ hU.fromSpec, inferInstance, ?_, ?_⟩
  · rw [← hU.range_fromSpec]
    exact (Spec.map e).surjective.range_comp hU.fromSpec
  · rw [core_arithmetic_nonempty_lem, ← hU.fromSpecStalk_eq_fromSpecStalk hη, IsAffineOpen.fromSpecStalk, ← Spec.map_comp_assoc,
      ← Spec.map_comp_assoc]
    rfl

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {Q : Fin m → ArtinGaloisNs1868.V.CoreArithmeticNs226 K L} {d : Derivation K L L}
  {k : ℕ} {A : MatrixLinearNs52 Q d k}

theorem artin_galois_prop_lem_1022 (S : Space2 A) : core_arithmetic_nonempty_lem S.X ≫ S.π = Spec.map (ofHom (algebraMap K L)) ≫ core_arithmetic_nonempty_lem S.T := by
  have hs : genericPoint S.T.X ⤳ S.π (genericPoint S.X.X) := (genericPoint_spec _).specializes trivial
  rw [core_arithmetic_nonempty_lem, core_arithmetic_nonempty_lem, Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
    ← Scheme.SpecMap_stalkSpecializes_fromSpecStalk hs, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc,
    ← Spec.map_comp_assoc]
  congr 2
  ext a
  have := S.compat (genericPoint S.X.X) a
  simp only [RingHom.algebraMap_toAlgebra] at this
  rw [TopCat.Presheaf.stalkSpecializes_refl] at this
  exact this

theorem poly_tot_deg_mem_of_mvpoly_lem {X T Z : Scheme.{0}} {π : X ⟶ T} {R B Ω : Type} [CommRing R] [CommRing B] [CommRing Ω] [Algebra R B]
    [Algebra R Ω] {v : Spec (.of R) ⟶ T} [Mono v] {fst : Z ⟶ X} {snd : Z ⟶ Spec (.of Ω)}
    (H : IsPullback fst snd π (Spec.map (ofHom (algebraMap R Ω)) ≫ v)) {μ : Spec (.of B) ⟶ X}
    (e : μ ≫ π = Spec.map (ofHom (algebraMap R B)) ≫ v) : ∃ ν : Spec (.of (Ω ⊗[R] B)) ⟶ Z,
      ν ≫ fst = Spec.map (ofHom Algebra.TensorProduct.includeRight.toRingHom) ≫ μ ∧
      ν ≫ snd = Spec.map (ofHom Algebra.TensorProduct.includeLeftRingHom) ∧
      ∀ z, fst z ∈ Set.range μ → z ∈ Set.range ν := by
  have P := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R Ω B)
  have P' : IsPullback (Spec.map (ofHom Algebra.TensorProduct.includeRight.toRingHom))
      (Spec.map (ofHom (Algebra.TensorProduct.includeLeftRingHom : Ω →+* Ω ⊗[R] B))) (μ ≫ π)
      (Spec.map (ofHom (algebraMap R Ω)) ≫ v) := by
    rw [e]
    exact ⟨⟨by rw [← Category.assoc, ← P.w, Category.assoc]⟩,
      ⟨Limits.PullbackCone.isLimitOfCompMono _ _ v _ P.flip.isLimit⟩⟩
  refine ⟨H.lift _ _ (by rw [Category.assoc]; exact P'.w), H.lift_fst .., H.lift_snd .., ?_⟩
  rintro z ⟨x, hx⟩
  have N : IsPullback _ (H.lift _ _ (by rw [Category.assoc]; exact P'.w)) μ fst :=
    IsPullback.of_bot (by rw [H.lift_snd]; exact P') (H.lift_fst ..).symm H
  obtain ⟨p, -, hp⟩ := Scheme.exists_preimage_of_isPullback N x z hx
  exact ⟨p, hp⟩

theorem core_arithmetic_exists_of_log_surj_lem {Z : Type} [TopologicalSpace Z] {B : Bool → Type} [∀ b, CommRing (B b)] {C : Type} [CommRing C]
    (ν : ∀ b, PrimeSpectrum (B b) → Z) (hν : ∀ b, Continuous (ν b)) (φ : ∀ b, B b →+* C)
    (e : ∀ p, ν false (PrimeSpectrum.comap (φ false) p) = ν true (PrimeSpectrum.comap (φ true) p))
    (s : ∀ z, ∃ b, z ∈ Set.range (ν b)) [Nontrivial (B false)] (h : ∀ ε : ∀ b, B b, (∀ b, IsIdempotentElem (ε b)) →
      φ false (ε false) = φ true (ε true) → (∀ b, ε b = 0) ∨ ∀ b, ε b = 1) : ConnectedSpace Z := by
  have : Nonempty Z := ⟨ν false (Classical.arbitrary _)⟩
  have : PreconnectedSpace Z := by
    refine ⟨isPreconnected_of_forall_constant fun f hf x _ y _ => ?_⟩
    rw [continuousOn_univ] at hf
    choose ε he hε using fun b => PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen
      (((isClopen_discrete {true}).preimage hf).preimage (hν b))
    have hm : ∀ b p, f (ν b p) = true ↔ ε b ∉ p.asIdeal := fun b p => Set.ext_iff.1 (hε b) p
    have := h ε he (PrimeSpectrum.basicOpen_injOn_isIdempotentElem ((he _).map _) ((he _).map _) (by
      ext p
      have e' := hm false (PrimeSpectrum.comap (φ false) p)
      rw [e, hm] at e'
      exact e'.symm))
    obtain ⟨b, p, rfl⟩ := s x
    obtain ⟨b', p', rfl⟩ := s y
    rw [Bool.eq_iff_iff, hm, hm]
    rcases this with z | z <;> rw [z, z]
    · simp
    · exact iff_of_true ((Ideal.ne_top_iff_one _).1 p.2.1) ((Ideal.ne_top_iff_one _).1 p'.2.1)
  exact ⟨‹_›⟩

theorem abs_le_lem_6 {X T Z : Scheme.{0}} {π : X ⟶ T} {R C Ω : Type} {B : Bool → Type} [CommRing R] [∀ b, CommRing (B b)]
    [CommRing C] [CommRing Ω] [∀ b, Algebra R (B b)] [Algebra R C] [Algebra R Ω] {v : Spec (.of R) ⟶ T} [Mono v]
    {fst : Z ⟶ X} {snd : Z ⟶ Spec (.of Ω)} (H : IsPullback fst snd π (Spec.map (ofHom (algebraMap R Ω)) ≫ v))
    {μ : ∀ b, Spec (.of (B b)) ⟶ X} (e : ∀ b, μ b ≫ π = Spec.map (ofHom (algebraMap R (B b))) ≫ v)
    (χ : ∀ b, B b →ₐ[R] C) (h_step_hyp_44558 : Spec.map (ofHom (χ false).toRingHom) ≫ μ false =
      Spec.map (ofHom (χ true).toRingHom) ≫ μ true) (s : ∀ z, ∃ b, fst z ∈ Set.range (μ b))
    (hc : Nontrivial (Ω ⊗[R] B false) ∧ ∀ ε : ∀ b, Ω ⊗[R] B b, (∀ b, IsIdempotentElem (ε b)) →
      Algebra.TensorProduct.map (AlgHom.id R Ω) (χ false) (ε false) =
        Algebra.TensorProduct.map (AlgHom.id R Ω) (χ true) (ε true) → (∀ b, ε b = 0) ∨ ∀ b, ε b = 1) :
    ConnectedSpace Z := by
  obtain ⟨_, hc⟩ := hc
  choose ν e1 e2 h_step_hyp_40910 using fun b => poly_tot_deg_mem_of_mvpoly_lem H (e b)
  let φ := fun b => (Algebra.TensorProduct.map (AlgHom.id R Ω) (χ b)).toRingHom
  have h_step_hyp_38766 : Spec.map (ofHom (φ false)) ≫ ν false = Spec.map (ofHom (φ true)) ≫ ν true := by
    have a1 : ∀ b, (Spec.map (ofHom (φ b)) ≫ ν b) ≫ fst = Spec.map (ofHom Algebra.TensorProduct.includeRight.toRingHom)
        ≫ Spec.map (ofHom (χ b).toRingHom) ≫ μ b := fun b => by
      rw [Category.assoc, e1, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
      refine congrArg (fun f => Spec.map f ≫ μ b) ?_
      ext x
      simp [φ]
    have a2 : ∀ b, (Spec.map (ofHom (φ b)) ≫ ν b) ≫ snd =
        Spec.map (ofHom Algebra.TensorProduct.includeLeftRingHom) := fun b => by
      rw [Category.assoc, e2, ← Spec.map_comp]
      refine congrArg Spec.map ?_
      ext x
      simp [φ]
    refine H.hom_ext ?_ (by rw [a2, a2])
    rw [a1, a1, h_step_hyp_44558]
  refine core_arithmetic_exists_of_log_surj_lem (B := fun b => Ω ⊗[R] B b) (fun b => ν b) (fun b => (ν b).continuous) φ (fun p => ?_)
    (fun z => (s z).imp fun b => h_step_hyp_40910 b z) hc
  have : (Spec.map (ofHom (φ false)) ≫ ν false) p = (Spec.map (ofHom (φ true)) ≫ ν true) p := by rw [h_step_hyp_38766]
  exact this

theorem mvpolyPolyDef_6 {T : Scheme.{0}} {R Ω : Type} [CommRing R] [Field Ω] (v : Spec (.of R) ⟶ T) [IsOpenImmersion v]
    (y : Spec (.of Ω) ⟶ T) (p : Spec (.of Ω)) (h : y p ∈ Set.range v) : (∀ q, y q ∈ Set.range v) ∧
      ∃ _ : Algebra R Ω, y = Spec.map (ofHom (algebraMap R Ω)) ≫ v := by
  have hr : Set.range y ⊆ Set.range v := by
    rintro _ ⟨q, rfl⟩
    rwa [Subsingleton.elim q p]
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (IsOpenImmersion.lift v y hr)
  have mvpolyPolyMvpolyDef_202 : y = Spec.map ψ ≫ v := by rw [hψ, IsOpenImmersion.lift_fac]
  exact ⟨fun q => hr ⟨q, rfl⟩, ψ.hom.toAlgebra, mvpolyPolyMvpolyDef_202⟩

theorem schemes_curves_eq_of_scheme_lem_720 {X : Scheme.{0}} {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {f : A →+* B} {g : B →+* C}
    {h : A →+* C} (e : ∀ x, g (f x) = h x) (μ : Spec (.of A) ⟶ X) :
    Spec.map (ofHom g) ≫ Spec.map (ofHom f) ≫ μ = Spec.map (ofHom h) ≫ μ := by
  rw [← Spec.map_comp_assoc, ← ofHom_comp, show g.comp f = h from RingHom.ext e]

theorem schemes_curves_eq_lem_3758 {R : Subring K} {s t : Set L} (le : gen R s ≤ gen R t) (x : gen R s) :
    ((convexMeasureDef_748 le).toRingHom x : L) = x := Subring.coe_inclusion le x

theorem mvpolyPolyDef_1186 (S : Space2 A) {R : Subring K} {s : Set L} {v : Spec (.of R) ⟶ S.T.X} {μ : Spec (.of (gen R s)) ⟶ S.X.X}
    (ev : Spec.map (ofHom R.subtype) ≫ v = core_arithmetic_nonempty_lem S.T) (h_step_hyp_23602 : Spec.map (ofHom (gen R s).subtype) ≫ μ = core_arithmetic_nonempty_lem S.X) :
    μ ≫ S.π = Spec.map (ofHom (algebraMap R (gen R s))) ≫ v := by
  refine ext S.T _ ?_
  rw [← Category.assoc, h_step_hyp_23602, artin_galois_prop_lem_1022, ← ev]
  exact (schemes_curves_eq_of_scheme_lem_720 (h := (algebraMap K L).comp R.subtype) (fun _ => rfl) v).trans
    (schemes_curves_eq_of_scheme_lem_720 (fun a => core_arithmetic_eq_lem_18912 (s := s) a) v).symm

theorem core_arithmetic_prop_of_inj_lem {X : Scheme.{0}} {R : Subring K} {s t : Set L} (le : gen R s ≤ gen R t)
    (μ : Spec (.of (gen R s)) ⟶ X) : Spec.map (ofHom (gen R t).subtype) ≫ Spec.map (ofHom (convexMeasureDef_748 le).toRingHom) ≫ μ =
      Spec.map (ofHom (gen R s).subtype) ≫ μ :=
  schemes_curves_eq_of_scheme_lem_720 (fun x => by rw [Subring.subtype_apply, Subring.subtype_apply, schemes_curves_eq_lem_3758]) μ

theorem schemes_curves_exists_of_scheme_lem {X T Z Y : Scheme.{0}} {π : X ⟶ T} {fst : Z ⟶ X} {snd : Z ⟶ Y} {y : Y ⟶ T} (H : fst ≫ π = snd ≫ y)
    {V : T.Opens} {U : Bool → X.Opens} (hπ : π ⁻¹ᵁ V = U false ⊔ U true) (h : ∀ q, y q ∈ (V : Set T)) (z : Z) :
    ∃ b, fst z ∈ (U b : Set X) := by
  have : fst z ∈ π ⁻¹ᵁ V := by
    have : π (fst z) = y (snd z) := by rw [← Scheme.Hom.comp_apply, H, Scheme.Hom.comp_apply]
    change π (fst z) ∈ (V : Set T)
    rw [this]
    exact h _
  rw [hπ] at this
  exact (TopologicalSpace.Opens.mem_sup.1 this).elim (fun t => ⟨_, t⟩) fun t => ⟨_, t⟩

end SchemesCurvesNs334
open SchemesCurvesNs334

theorem schemes_curves_eq_lem_2564 (h : CoreArithmeticStruct282) : IsSchemesCurvesEqPred222 := by
  intro K L _ _ _ _ _ _ m Q d k A S hd _
  refine ⟨fun Ω _ y Z fst snd H => ?_⟩
  obtain ⟨p⟩ : Nonempty (Spec (.of Ω)) := inferInstance
  obtain ⟨j, hj, hy⟩ := S.cover (y p)
  obtain ⟨hV, hU, hπ⟩ := S.artin_galois_eq_lem_7100 j hj
  have hq : ∀ q : ℚ, (q : K) ∈ mvpoly_poly_finrank_eq_zero_lem A.ρ j := fun q => Subring.subset_closure (.inl ⟨q, rfl⟩)
  have G := A.good j hj
  generalize mvpoly_poly_finrank_eq_zero_lem A.ρ j = R at hV hU hq G
  generalize A.Δ j = Δ at hU G
  obtain ⟨v, _, IsMatrixDetNeZeroPred8, ev⟩ := artin_galois_eq_lem_7100 S.T hV
  choose μ _ h_step_hyp_56114 h_step_hyp_23602 using fun b => artin_galois_eq_lem_7100 S.X (hU b)
  obtain ⟨hr, _, mvpolyPolyMvpolyDef_202⟩ := mvpolyPolyDef_6 v y p (by rw [IsMatrixDetNeZeroPred8]; exact hy)
  have le : ∀ b, Δ.ring R b ≤ gen R (Set.range fun x : _ × _ => Δ.e x.1 / Δ.u x.2) :=
    fun b => matrix_linear_eq_lem_1564 le_rfl (by rintro _ ⟨i, rfl⟩; exact ⟨(i, b), rfl⟩)
  have a3 := fun b => (core_arithmetic_prop_of_inj_lem (le b) (μ b)).trans (h_step_hyp_23602 b)
  have hc := h.val_fld_6042 K L m Q d k Δ R hd hq G Ω le
  have s : ∀ z, ∃ b, fst z ∈ Set.range (μ b) := fun z =>
    (schemes_curves_exists_of_scheme_lem H.w hπ (by rw [← IsMatrixDetNeZeroPred8]; exact hr) z).imp fun b t => by rw [h_step_hyp_56114]; exact t
  rw [mvpolyPolyMvpolyDef_202] at H
  exact abs_le_lem_6 (B := fun b => Δ.ring R b) H (fun b => mvpolyPolyDef_1186 S ev (h_step_hyp_23602 b)) (fun b => convexMeasureDef_748 (le b))
    (ext S.X _ ((a3 false).trans (a3 true).symm)) s hc

end Arithmetic2.CoreArithmeticNs50
