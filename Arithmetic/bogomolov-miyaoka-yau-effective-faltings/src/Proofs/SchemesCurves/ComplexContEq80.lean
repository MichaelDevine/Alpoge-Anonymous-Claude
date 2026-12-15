import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Order.Filter.FilterProduct
import Proofs.SchemesCurves.AffineGaloisSchemesCurves170
import Proofs.SchemesCurves.AbelianVarietyPointsSchemesCurvesPoints

namespace ExplicitBounds.AbelianVariety.Complex

variable {F R : Type} [Field F] [CommRing R] [Algebra F R] [Algebra F ℂ]

noncomputable scoped instance : TopologicalSpace (R →ₐ[F] ℂ) :=
  .induced (fun (w : R →ₐ[F] ℂ) (a : R) => w a) inferInstance

theorem cont_eq_lem_80 : Topology.IsEmbedding fun (w : R →ₐ[F] ℂ) (a : R) => w a :=
  ⟨⟨rfl⟩, DFunLike.coe_injective⟩

theorem tendsto_iff_of_cont_lem (a : R) : Continuous fun w : R →ₐ[F] ℂ => w a :=
  (continuous_apply a).comp cont_eq_lem_80.continuous

theorem tendsto_iff_lem_16 {α : Type} {l : Filter α} {w : α → R →ₐ[F] ℂ} {o : R →ₐ[F] ℂ} :
    Filter.Tendsto w l (nhds o) ↔ ∀ a, Filter.Tendsto (fun t => w t a) l (nhds (o a)) :=
  cont_eq_lem_80.tendsto_nhds_iff.trans tendsto_pi_nhds

end ExplicitBounds.AbelianVariety.Complex

namespace ExplicitBounds.AbelianVariety.Complex

open CategoryTheory AlgebraicGeometry MonObj Filter Topology TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)
variable {F R S T : Type} [Field F] [CommRing R] [Algebra F R] [CommRing S] [Algebra F S]
    [CommRing T]
  [Algebra F T] {X Y : Over (Spec (.of F))}

variable (F R) in
noncomputable abbrev specOver : Over (Spec (.of F)) := Over.mk (Affine.schemesCurvesDef_170 (algebraMap F R))

noncomputable def schemesCurvesDef_564 (φ : R →ₐ[F] S) : specOver F S ⟶ specOver F R :=
  Over.homMk (Affine.schemesCurvesDef_170 φ.toRingHom) ((Affine.schemes_curves_eq_lem_3210 _ _).symm.trans
    (congrArg Affine.schemesCurvesDef_170 φ.comp_algebraMap))

theorem schemes_curves_eq_lem_96 (φ : R →ₐ[F] S) (ψ : S →ₐ[F] T) :
    schemesCurvesDef_564 (ψ.comp φ) = schemesCurvesDef_564 ψ ≫ schemesCurvesDef_564 φ :=
  Over.OverMorphism.ext (Affine.schemes_curves_eq_lem_3210 φ.toRingHom ψ.toRingHom)

noncomputable abbrev IsSchemesCurvesExistsPred136 (h : specOver F R ⟶ X) : Spec (.of R) ⟶ X.left := h.left

theorem schemes_curves_eq_lem_1650 (θ : specOver F R ⟶ X) {P : specOver F S ⟶ X} {z : R →+* S}
    (h : IsSchemesCurvesExistsPred136 P = Affine.schemesCurvesDef_170 z ≫ IsSchemesCurvesExistsPred136 θ) :
    ∃ w : R →ₐ[F] S, P = schemesCurvesDef_564 w ≫ θ ∧ ∀ a, w a = z a := by
  have h0 : IsSchemesCurvesExistsPred136 θ ≫ X.hom = Affine.schemesCurvesDef_170 (algebraMap F R) := Over.w θ
  have h1 : Affine.schemesCurvesDef_170 (z.comp (algebraMap F R)) = Affine.schemesCurvesDef_170 (algebraMap F S) := by
    rw [Affine.schemes_curves_eq_lem_3210, ← h0, ← Category.assoc, ← h]
    exact Over.w P
  exact ⟨⟨z, RingHom.congr_fun (Affine.schemes_curves_exists_lem_180 h1)⟩, Over.OverMorphism.ext h, fun _ =>
    rfl⟩

theorem SchemesCurvesStruct254 {Ω : Type} [Field Ω] [Algebra F Ω] (P : specOver F Ω ⟶ X) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra F R) (θ : specOver F R ⟶ X) (_ : IsOpenImmersion
      (IsSchemesCurvesExistsPred136 θ))
      (w : R →ₐ[F] Ω), P = schemesCurvesDef_564 w ≫ θ := by
  obtain ⟨R, θ, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := IsSchemesCurvesExistsPred136 P (IsLocalRing.closedPoint Ω)) trivial
  obtain ⟨a, ha⟩ := Affine.schemes_curves_eq_lem_3038 (R := F) (S := R) (θ ≫ X.hom)
  let _ := a.toAlgebra
  obtain ⟨z, hz⟩ := Affine.schemes_curves_eq_lem_2188 (R := R) θ _ hy
  obtain ⟨w, hw, -⟩ := schemes_curves_eq_lem_1650 (R := R) (Over.homMk θ ha) hz
  exact ⟨R, _, _, _, ‹_›, w, hw⟩

variable [Algebra F ℂ]

theorem schemes_curves_exists_lem_126 (θ : specOver F R ⟶ X) [IsOpenImmersion (IsSchemesCurvesExistsPred136 θ)]
    (h : specOver F S ⟶ X) {Ω : Type} [Field Ω]
    {z₀ : S →+* Ω} {w₀ : R →+* Ω} (e : Affine.schemesCurvesDef_170 z₀ ≫ IsSchemesCurvesExistsPred136 h = Affine.schemesCurvesDef_170 w₀ ≫
      IsSchemesCurvesExistsPred136 θ) :
    ∃ (f : S) (g : R → S) (k : R → ℕ), z₀ f ≠ 0 ∧ (∀ a, w₀ a * z₀ f ^ k a = z₀ (g a)) ∧
      ∀ z : S →ₐ[F] ℂ, z f ≠ 0 → ∃ w, schemesCurvesDef_564 z ≫ h = schemesCurvesDef_564 w ≫ θ ∧ ∀ a,
        w a = z (g a) / z f ^ k a := by
  obtain ⟨f, h1, h2⟩ :=
    Affine.ideal_prime_mem_lem_14 ((IsSchemesCurvesExistsPred136 θ).isOpenEmbedding.isOpen_range.preimage
    (IsSchemesCurvesExistsPred136 h).continuous)
    (q := PrimeSpectrum.comap z₀ (IsLocalRing.closedPoint Ω))
    ⟨_, (congrArg (· (IsLocalRing.closedPoint Ω)) e).symm⟩
  obtain ⟨g, k, h3⟩ := Affine.schemes_curves_eq_of_ideal_prime_lem_8 (IsSchemesCurvesExistsPred136 θ) (IsSchemesCurvesExistsPred136 h) f h2
  have h0 : z₀ f ≠ 0 := fun e => h1 (Ideal.mem_comap.2 (e ▸ Ideal.zero_mem _))
  refine ⟨f, g, k, h0, ?_, fun z hz => ?_⟩
  · obtain ⟨w, h4, h5⟩ := h3 Ω z₀ h0
    rwa [Affine.schemes_curves_eq_lem_3716 _ (e.symm.trans h4)]
  · obtain ⟨w, h4, h5⟩ := h3 ℂ z.toRingHom hz
    obtain ⟨u, core_arithmetic_eq_lem_23628, h7⟩ := schemes_curves_eq_lem_1650 θ (P := schemesCurvesDef_564 z ≫ h) h4
    exact ⟨u, core_arithmetic_eq_lem_23628, fun a => by rw [h7, eq_div_iff (pow_ne_zero _ hz)]; exact h5 a⟩

scoped instance : TopologicalSpace (specOver F ℂ ⟶ X) where
  IsOpen U := ∀ (R : Type) [CommRing R] [Algebra F R] (h : specOver F R ⟶ X),
    IsOpen ((fun w : R →ₐ[F] ℂ => schemesCurvesDef_564 w ≫ h) ⁻¹' U)
  isOpen_univ _ _ _ _ := isOpen_univ
  isOpen_inter _ _ h1 h2 R _ _ h := (h1 R h).inter (h2 R h)
  isOpen_sUnion s hs R _ _ h := by
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion fun t ht => hs t ht R h

theorem schemes_curves_eq_of_cont_lem_2 (h : specOver F R ⟶ X) :
    Continuous fun w : R →ₐ[F] ℂ => schemesCurvesDef_564 w ≫ h :=
  ⟨fun _ hU => hU R h⟩

theorem cont_prop_lem_8 {Z : Type} [TopologicalSpace Z] {c : (specOver F ℂ ⟶ X) → Z}
    (hc : ∀ (R : Type) [CommRing R] [Algebra F R] (h : specOver F R ⟶ X),
      Continuous fun w : R →ₐ[F] ℂ => c (schemesCurvesDef_564 w ≫ h)) : Continuous c :=
  ⟨fun _ hU R _ _ h => hU.preimage (hc R h)⟩

theorem schemes_curves_eq_of_cont_lem_6 (φ : X ⟶ Y) : Continuous fun P : specOver F ℂ ⟶ X => P ≫ φ :=
  cont_prop_lem_8 fun _ _ _ h => by
    simpa only [Category.assoc] using schemes_curves_eq_of_cont_lem_2 (h ≫ φ)

theorem schemes_curves_eq_lem_2394 (θ : specOver F R ⟶ X) [IsOpenImmersion (IsSchemesCurvesExistsPred136 θ)] :
    IsOpenEmbedding fun w : R →ₐ[F] ℂ => schemesCurvesDef_564 w ≫ θ := by
  have inj : Function.Injective fun w : R →ₐ[F] ℂ => schemesCurvesDef_564 w ≫ θ := fun w w' e =>
    AlgHom.coe_ringHom_injective (Affine.schemes_curves_eq_lem_3716 (IsSchemesCurvesExistsPred136 θ)
      (congrArg IsSchemesCurvesExistsPred136 e))
  refine .of_continuous_injective_isOpenMap (schemes_curves_eq_of_cont_lem_2 θ) inj fun V hV S _ _ h =>
    ?_
  rw [isOpen_iff_mem_nhds]
  rintro z₀ ⟨w₀, hw, e⟩
  obtain ⟨f, g, k, h0, -, h1⟩ := schemes_curves_exists_lem_126 θ h (congrArg IsSchemesCurvesExistsPred136 e.symm)
  have := Nonempty.intro w₀
  choose! W h2 h3 using h1
  have h4 : ∀ᶠ z in 𝓝 z₀, z f ≠ 0 := (tendsto_iff_of_cont_lem f).continuousAt.eventually_ne h0
  have h5 : Tendsto W (𝓝 z₀) (𝓝 w₀) := tendsto_iff_lem_16.2 fun a => by
    rw [inj (e.trans (h2 z₀ h0)), h3 z₀ h0]
    exact (((tendsto_iff_of_cont_lem (g a)).tendsto z₀).div
      (((tendsto_iff_of_cont_lem f).tendsto z₀).pow _)
      (pow_ne_zero _ h0)).congr' (h4.mono fun z hz => (h3 z hz a).symm)
  filter_upwards [h4, h5.eventually (hV.mem_nhds hw)] with z core_arithmetic_eq_lem_23628 h7
  exact ⟨W z, h7, (h2 z core_arithmetic_eq_lem_23628).symm⟩

theorem schemes_curves_eq_lem_2756 [MonObj X] (θ : specOver F R ⟶ X) (κ : specOver F S ⟶ X)
    (u : R →ₐ[F] ℂ) (w : S →ₐ[F] ℂ) :
    (schemesCurvesDef_564 u ≫ θ) * (schemesCurvesDef_564 w ≫ κ) =
      schemesCurvesDef_564 (productMap u w) ≫ ((schemesCurvesDef_564 includeLeft ≫ θ) *
        (schemesCurvesDef_564 includeRight ≫ κ)) := by
  rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc, ← schemes_curves_eq_lem_96, ← schemes_curves_eq_lem_96,
    Algebra.TensorProduct.productMap_left, Algebra.TensorProduct.productMap_right]

theorem schemes_curves_eq_of_cont_lem :
    Continuous fun x : (R →ₐ[F] ℂ) × (S →ₐ[F] ℂ) => productMap x.1 x.2 :=
  cont_eq_lem_80.continuous_iff.2 (continuous_pi fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simpa using continuous_const
    | tmul a b =>
      exact ((tendsto_iff_of_cont_lem a).comp continuous_fst).mul
        ((tendsto_iff_of_cont_lem b).comp continuous_snd)
    | add a b h k => exact (h.add k).congr fun x => (map_add _ _ _).symm)

instance [GrpObj X] : IsTopologicalGroup (specOver F ℂ ⟶ X) where
  continuous_inv := schemes_curves_eq_of_cont_lem_6 _
  continuous_mul := continuous_iff_continuousAt.2 fun ⟨P, Q⟩ => by
    obtain ⟨R, _, _, θ, _, u, rfl⟩ := SchemesCurvesStruct254 P
    obtain ⟨S, _, _, κ, _, w, rfl⟩ := SchemesCurvesStruct254 Q
    refine (((schemes_curves_eq_lem_2394 θ).prodMap
      (schemes_curves_eq_lem_2394 κ)).continuousAt_iff (x := (u, w))).1
      (Continuous.continuousAt ?_)
    exact ((schemes_curves_eq_of_cont_lem_2 _).comp schemes_curves_eq_of_cont_lem).congr fun x =>
      (schemes_curves_eq_lem_2756 θ κ x.1 x.2).symm

section
variable {α : Type} (𝒰 : Ultrafilter α)

noncomputable def polynomialRingsDef_16 : (α → ℂ) →+* (Germ (𝒰 : Filter α) ℂ) := Germ.coeRingHom _

noncomputable def schemesCurvesDef_296 : ValuationSubring (Germ (𝒰 : Filter α) ℂ) where
  carrier := {x | ∃ a C, x = polynomialRingsDef_16 𝒰 a ∧ ∀ᶠ j in 𝒰, ‖a j‖ ≤ C}
  mul_mem' := by
    rintro _ _ ⟨a, C, rfl, h⟩ ⟨b, D, rfl, k⟩
    exact ⟨a * b, C * D, by simp, (h.and k).mono fun j h => norm_mul_le_of_le h.1 h.2⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, C, rfl, h⟩ ⟨b, D, rfl, k⟩
    exact ⟨a + b, C + D, by simp, (h.and k).mono fun j h => norm_add_le_of_le h.1 h.2⟩
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, C, rfl, h⟩
    exact ⟨-a, C, by simp, by simpa using h⟩
  mem_or_inv_mem' x := by
    obtain ⟨a, rfl⟩ : ∃ a, polynomialRingsDef_16 𝒰 a = x := Quotient.mk''_surjective x
    exact (Ultrafilter.eventually_or.1 (Eventually.of_forall fun j => le_total ‖a j‖ 1)).imp
      (fun h => ⟨a, 1, rfl, h⟩) fun h => ⟨a⁻¹, 1, rfl, h.mono fun j h => by
        simpa using inv_le_one_of_one_le₀ h⟩

theorem tendsto_exists_of_norm_lem_2 (W : α → R →ₐ[F] ℂ) (h : ∀ a, ∃ C, ∀ᶠ t in 𝒰,
    ‖W t a‖ ≤ C) :
    ∃ o, Tendsto W 𝒰 (𝓝 o) := by
  have : ∀ a, ∃ c, Tendsto (fun t => W t a) 𝒰 (𝓝 c) := fun a => by
    obtain ⟨C, hC⟩ := h a
    obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds
      (𝒰.map fun t => W t a) (le_principal_iff.2 (hC.mono fun _ => mem_closedBall_zero_iff.2))
    exact ⟨c, hc⟩
  choose o ho using this
  exact ⟨{ toFun := o
           map_one' := tendsto_nhds_unique (ho 1) (by simp)
           map_mul' := fun a b => tendsto_nhds_unique (ho _) (by simpa using (ho a).mul (ho b))
           map_zero' := tendsto_nhds_unique (ho 0) (by simp)
           map_add' := fun a b => tendsto_nhds_unique (ho _) (by simpa using (ho a).add (ho b))
           commutes' := fun c => tendsto_nhds_unique (ho _) (by simp) }, tendsto_iff_lem_16.2 ho⟩

end

theorem schemes_curves_eq_lem_1758 [IsProper X.hom] : CompactSpace (specOver F ℂ ⟶ X) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ => ?_⟩
  obtain ⟨J, _, C, hC⟩ := Affine.SchemesCurvesStruct286 X.hom
  let θ : ∀ j, specOver F (C j).R ⟶ X := fun j => Over.homMk (C j).«ι» (C j).comp
  have im : ∀ j, IsOpenImmersion (IsSchemesCurvesExistsPred136 (θ j)) := fun j => (C j).core_arithmetic_eq_lem_19028
  obtain ⟨j, hj⟩ := (Ultrafilter.eventually_exists_iff (f := 𝒰)
    (P := fun j P => ∃ w, P = schemesCurvesDef_564 w ≫ θ j)).1 (.of_forall fun P => by
      obtain ⟨j, hj⟩ := hC (IsSchemesCurvesExistsPred136 P (IsLocalRing.closedPoint ℂ))
      obtain ⟨z, hz⟩ := Affine.schemes_curves_eq_lem_2188 _ _ hj
      exact ⟨j, (schemes_curves_eq_lem_1650 (θ j) hz).imp fun _ h => h.1⟩)
  obtain ⟨-, w₀, -⟩ := hj.exists
  have := Nonempty.intro w₀
  choose! W hW using fun (P : specOver F ℂ ⟶ X) (h : ∃ w, P = schemesCurvesDef_564 w ≫ θ j) => h
  let z := (polynomialRingsDef_16 𝒰).comp (RingHom.pi fun P => (W P).toRingHom)
  have hz : ∀ a, z a = polynomialRingsDef_16 𝒰 fun P => W P a := fun _ => rfl
  obtain ⟨Q, hQ⟩ :=
    Affine.schemes_curves_eq_lem_3236 X.hom (schemesCurvesDef_296 𝒰)
    ((z.comp (algebraMap F _)).codRestrict _ fun c =>
    ⟨_, ‖algebraMap F ℂ c‖, hz _, by simp⟩) (Affine.schemesCurvesDef_170 z ≫ (C j).«ι») (by
      rw [Category.assoc, (C j).comp, ← Affine.schemes_curves_eq_lem_3210]; rfl)
  obtain ⟨k, hk⟩ := hC (Q (IsLocalRing.closedPoint (schemesCurvesDef_296 𝒰)))
  obtain ⟨u, rfl⟩ := Affine.schemes_curves_eq_lem_2188 _ _ hk
  rw [← Category.assoc, ← Affine.schemes_curves_eq_lem_3210] at hQ
  obtain ⟨f, g, n, h0, h1, h2⟩ := schemes_curves_exists_lem_126 (θ k) (θ j) hQ
  have h3 : ∀ᶠ P in 𝒰, W P f ≠ 0 := Ultrafilter.eventually_not.2 fun h => h0 (Germ.coe_eq.2 h)
  obtain ⟨P₀, p0⟩ := h3.exists
  have := (h2 _ p0).nonempty
  choose! V v1 v2 using h2
  obtain ⟨o, ho⟩ := tendsto_exists_of_norm_lem_2 𝒰 (fun P => V (W P)) fun a => by
    obtain ⟨b, D, e, hb⟩ := (u a).2
    have h4 : polynomialRingsDef_16 𝒰 b * z f ^ n a = z (g a) := e ▸ h1 a
    rw [hz, hz, ← map_pow, ← map_mul] at h4
    refine ⟨D, ?_⟩
    filter_upwards [h3, hb, Germ.coe_eq.1 h4] with P p1 p2 core_arithmetic_ne_zero_lem_70
    rwa [v2 _ p1, ← core_arithmetic_ne_zero_lem_70, Pi.mul_apply, Pi.pow_apply, mul_div_cancel_right₀ _ (pow_ne_zero _ p1)]
  refine ⟨_, trivial, (((schemes_curves_eq_of_cont_lem_2 (θ k)).tendsto o).comp ho).congr'
    (f₂ := id) ?_⟩
  filter_upwards [hj, h3] with P p1 p2
  exact ((hW P p1).trans (v1 _ p2)).symm

end ExplicitBounds.AbelianVariety.Complex

namespace ExplicitBounds.AbelianVariety.Complex

open Polynomial Filter Topology
variable {F S : Type} [Field F] [CommRing S] [Algebra F S] [Algebra F ℂ] {n : ℕ}

noncomputable def mvpolyPolyMvpolyDef_266 (q : (MvPolynomial (Fin n) F)[X]) (z : (Fin n → ℂ) × ℂ) : ℂ :=
  q.eval₂ (MvPolynomial.aeval z.1 : _ →ₐ[F] ℂ) z.2

theorem schemes_curves_prop_of_mvpoly_poly_lem_46 (q : (MvPolynomial (Fin n) F)[X]) (z : (Fin n → ℂ) × ℂ) :
    AnalyticAt ℂ (mvpolyPolyMvpolyDef_266 q) z := by
  unfold mvpolyPolyMvpolyDef_266
  simp only [eval₂_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun i _ => (AnalyticAt.aeval_mvPolynomial (fun l =>
    ((ContinuousLinearMap.proj l).comp (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ)).analyticAt z)
    _).mul (analyticAt_snd.pow i)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_852 (q : (MvPolynomial (Fin n) F)[X]) : Continuous (mvpolyPolyMvpolyDef_266 q) :=
  continuous_iff_continuousAt.2 fun z => (schemes_curves_prop_of_mvpoly_poly_lem_46 q z).continuousAt

theorem schemes_curves_mem_of_mvpoly_poly_lem_12 (q : (MvPolynomial (Fin n) F)[X]) {z : (Fin n → ℂ) × ℂ}
    (h : mvpolyPolyMvpolyDef_266 (derivative q) z ≠ 0) :
      ∃ φ : OpenPartialHomeomorph ((Fin n → ℂ) × ℂ) ((Fin n → ℂ) × ℂ),
      z ∈ φ.source ∧ (∀ y, φ y = (y.1, mvpolyPolyMvpolyDef_266 q y)) ∧ AnalyticAt ℂ φ.symm (φ z) := by
  have h1 := (schemes_curves_prop_of_mvpoly_poly_lem_46 q z).differentiableAt.hasFDerivAt
  have h2 : fderiv ℂ (mvpolyPolyMvpolyDef_266 q) z (0, 1) = mvpolyPolyMvpolyDef_266 (derivative q) z := by
    refine (h1.comp_hasDerivAt z.2 ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))).unique
      ?_
    simpa only [mvpolyPolyMvpolyDef_266, eval_map, derivative_map, Function.comp_def, id] using
      (q.map (MvPolynomial.aeval z.1 : _ →ₐ[F] ℂ)).hasDerivAt z.2
  let L := (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ).prod (fderiv ℂ (mvpolyPolyMvpolyDef_266 q) z)
  have hL : Function.Injective L := (injective_iff_map_eq_zero L).2 fun ⟨a, b⟩ e => by
    obtain ⟨rfl, e2⟩ : a = 0 ∧ fderiv ℂ (mvpolyPolyMvpolyDef_266 q) z (a, b) = 0 := Prod.mk.inj e
    rw [show ((0 : Fin n → ℂ), b) = b • (0, 1) by simp, map_smul, h2] at e2
    simpa [h] using e2
  have h3 : ContDiffAt ℂ ⊤ (fun y => (y.1, mvpolyPolyMvpolyDef_266 q y)) z :=
    (analyticAt_fst.prod (schemes_curves_prop_of_mvpoly_poly_lem_46 q z)).contDiffAt
  have h4 : HasFDerivAt (fun y => (y.1, mvpolyPolyMvpolyDef_266 q y))
      ((LinearEquiv.ofInjectiveEndo L.toLinearMap hL).toContinuousLinearEquiv : _ →L[ℂ] _) z :=
    hasFDerivAt_fst.prodMk h1
  exact ⟨h3.toOpenPartialHomeomorph _ h4 (by simp), h3.mem_toOpenPartialHomeomorph_source h4 _,
    fun _ => rfl, (h3.to_localInverse h4 (by simp)).analyticAt⟩

variable [Algebra (MvPolynomial (Fin n) F) S] [IsScalarTower F (MvPolynomial (Fin n) F) S]

theorem schemes_curves_eventually_of_mvpoly_poly_lem_2 [Algebra.IsStandardEtale (MvPolynomial (Fin n) F) S]
    (o : S →ₐ[F] ℂ) :
    ∃ (t : Fin n → S) (e : OpenPartialHomeomorph (S →ₐ[F] ℂ) (Fin n → ℂ)), o ∈ e.source ∧
      (∀ w l, e w l = w (t l) - o (t l)) ∧ (∀ a, AnalyticAt ℂ (fun x => e.symm x a) 0) ∧
      (IsDomain S → ∀ a, (∀ᶠ w in 𝓝 o, w a = 0) → a = 0) := by
  obtain ⟨P⟩ : Nonempty (StandardEtalePresentation (MvPolynomial (Fin n) F) S) := inferInstance
  let t : Fin n → S := fun l => algebraMap (MvPolynomial (Fin n) F) S (.X l)
  let c : (S →ₐ[F] ℂ) → (Fin n → ℂ) × ℂ := fun w => (fun l => w (t l), w P.x)
  have cc : Continuous c :=
    (continuous_pi fun l => tendsto_iff_of_cont_lem _).prodMk (tendsto_iff_of_cont_lem _)
  have h0 : ∀ w : S →ₐ[F] ℂ, w.comp (IsScalarTower.toAlgHom F _ S) = MvPolynomial.aeval (c w).1 :=
    fun w => MvPolynomial.algHom_ext fun l => by simp [c, t]
  have h1 : ∀ (w : S →ₐ[F] ℂ) (q : (MvPolynomial (Fin n) F)[X]),
      w (aeval P.x q) = mvpolyPolyMvpolyDef_266 q (c w) := fun w q => by
    rw [mvpolyPolyMvpolyDef_266, ← h0]
    exact hom_eval₂ q _ (w : S →+* ℂ) P.x
  have hf : ∀ w, mvpolyPolyMvpolyDef_266 P.f (c w) = 0 := fun w => by rw [← h1, P.hasMap.1, map_zero]
  have hg : ∀ w, mvpolyPolyMvpolyDef_266 P.g (c w) ≠ 0 := fun w => h1 w _ ▸ (P.hasMap.2.map w).ne_zero
  choose p k hp using P.exists_mul_aeval_x_g_pow_eq_aeval_x
  have h2 : ∀ (w : S →ₐ[F] ℂ) a, w a = mvpolyPolyMvpolyDef_266 (p a) (c w) / mvpolyPolyMvpolyDef_266 P.g (c w) ^ k a :=
    fun w a => by
    rw [eq_div_iff (pow_ne_zero _ (hg w)), ← h1, ← h1, ← hp, map_mul, map_pow]
  have h3 : ∀ z, mvpolyPolyMvpolyDef_266 P.f z = 0 → mvpolyPolyMvpolyDef_266 P.g z ≠ 0 → ∃ w, c w = z := fun z a b => by
    let _ := (MvPolynomial.aeval z.1 : _ →ₐ[F] ℂ).toAlgebra
    have : IsScalarTower F (MvPolynomial (Fin n) F) ℂ :=
      .of_algebraMap_eq fun a => ((MvPolynomial.aeval z.1).commutes a).symm
    let u := (P.lift z.2 ⟨a, b.isUnit⟩).comp P.equivRing.toAlgHom
    exact ⟨u.restrictScalars F, Prod.ext (funext fun l => (u.commutes _).trans
      (MvPolynomial.aeval_X _ _)) 
        ((congrArg (P.lift z.2 ⟨a, b.isUnit⟩) P.equivRing_x).trans (P.lift_X _ _))⟩
  have := Nonempty.intro o
  choose! m hm using h3
  obtain ⟨φ₀, f1, f2, linear_recurrence_eq_lem_228⟩ := schemes_curves_mem_of_mvpoly_poly_lem_12 P.f (z := c o)
    (h1 o _ ▸ (P.hasMap.isUnit_derivative_f.map o).ne_zero)
  obtain ⟨φ, f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836⟩ : ∃ φ : OpenPartialHomeomorph ((Fin n → ℂ) × ℂ) ((Fin n → ℂ) × ℂ),
      c o ∈ φ.source ∧ (∀ y, φ y = (y.1, mvpolyPolyMvpolyDef_266 P.f y)) ∧ AnalyticAt ℂ φ.symm (φ (c o)) ∧
      ∀ y ∈ φ.source, mvpolyPolyMvpolyDef_266 P.g y ≠ 0 :=
    ⟨φ₀.restrOpen _ (isOpen_ne_fun (polynomial_rings_eq_of_mvpoly_poly_lem_852 P.g) continuous_const), ⟨f1, hg o⟩, f2, linear_recurrence_eq_lem_228,
      fun _ h => h.2⟩
  let j : (Fin n → ℂ) → (Fin n → ℂ) × ℂ := fun x => (x + (c o).1, 0)
  have derivMvpolyPolyDef_2 : ∀ x, AnalyticAt ℂ j x :=
    fun x => (analyticAt_id.add analyticAt_const).prod analyticAt_const
  have val_lt_lem_128 : Continuous j := by fun_prop
  have h4 : ∀ w, j ((c w).1 - (c o).1) = φ (c w) := fun w => by simp [j, f2, hf]
  have h5 : ∀ x, j x ∈ φ.target → c (m (φ.symm (j x))) = φ.symm (j x) := fun x hx =>
    hm _ (congrArg Prod.snd ((f2 _).symm.trans (φ.right_inv hx))) (linear_recurrence_eq_lem_836 _ (φ.map_target hx))
  let e : OpenPartialHomeomorph (S →ₐ[F] ℂ) (Fin n → ℂ) :=
    { toFun w := (c w).1 - (c o).1
      invFun x := m (φ.symm (j x))
      source := c ⁻¹' φ.source
      target := j ⁻¹' φ.target
      map_source' w hw := by rw [Set.mem_preimage, h4]; exact φ.map_source hw
      map_target' x hx := by rw [Set.mem_preimage, h5 x hx]; exact φ.map_target hx
      left_inv' w hw := AlgHom.ext fun a => by rw [h4, φ.left_inv hw, h2, hm _ (hf w) (hg w), ← h2]
      right_inv' x hx := by
        rw [h5 x hx, sub_eq_iff_eq_add]
        exact congrArg Prod.fst ((f2 _).symm.trans (φ.right_inv hx))
      open_source := φ.open_source.preimage cc
      open_target := φ.open_target.preimage val_lt_lem_128
      continuousOn_toFun := (cc.fst.sub continuous_const).continuousOn
      continuousOn_invFun :=
        cont_eq_lem_80.continuousOn_iff.2 (continuousOn_pi.2 fun a => by
        have core_arithmetic_eq_lem_23628 := φ.continuousOn_symm.comp val_lt_lem_128.continuousOn (Set.mapsTo_preimage _ _)
        exact (((polynomial_rings_eq_of_mvpoly_poly_lem_852 (p a)).comp_continuousOn core_arithmetic_eq_lem_23628).div
          (((polynomial_rings_eq_of_mvpoly_poly_lem_852 P.g).comp_continuousOn core_arithmetic_eq_lem_23628).pow (k a))
          fun x hx => pow_ne_zero _ (linear_recurrence_eq_lem_836 _ (φ.map_target hx))).congr fun x hx =>
            (h2 _ a).trans (by rw [h5 x hx]; rfl)) }
  have e0 : e o = 0 := sub_self _
  have e1 : ∀ᶠ x in 𝓝 0, x ∈ e.target := e.open_target.mem_nhds (e0 ▸ e.map_source f1)
  refine ⟨t, e, f1, fun _ _ => rfl, fun a => ?_, fun _ a ha => ?_⟩
  · have core_arithmetic_eq_lem_23628 := linear_recurrence_eq_lem_228.comp_of_eq (derivMvpolyPolyDef_2 0) (by rw [← h4, sub_self])
    exact (((schemes_curves_prop_of_mvpoly_poly_lem_46 (p a) _).comp core_arithmetic_eq_lem_23628).div (((schemes_curves_prop_of_mvpoly_poly_lem_46 P.g _).comp core_arithmetic_eq_lem_23628).pow
      (k a))
      (pow_ne_zero _ (linear_recurrence_eq_lem_836 _ (φ.map_target e1.self_of_nhds)))).congr (e1.mono fun x hx =>
        ((h2 _ a).trans (by rw [show c (e.symm x) = _ from h5 x hx]; rfl)).symm)
  · by_contra a0
    have hi : IsIntegral (MvPolynomial (Fin n) F) (aeval P.x (p a)) :=
      adjoin_le_integralClosure ⟨P.f, P.monic_f, P.hasMap.1⟩ (aeval_mem_adjoin_singleton _ _)
    obtain ⟨r, abelianHeightsDef_526, b, hb⟩ := hi.isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero
      (hp a ▸ mul_ne_zero a0 (P.hasMap.2.pow _).ne_zero))
    have core_arithmetic_eq_lem_23628 : mvpolyPolyMvpolyDef_266 (C r) ∘ j = 0 := AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 0)
      (fun x _ => (schemes_curves_prop_of_mvpoly_poly_lem_46 _ _).comp (derivMvpolyPolyDef_2 x)) analyticOnNhd_const (by
        filter_upwards [e1, (e0 ▸ e.tendsto_symm f1).eventually ha] with x x1 core_arithmetic_le_lem_5742
        have := h1 (e.symm x) (C r)
        rw [aeval_C, hb, ← hp, map_mul, map_mul, core_arithmetic_le_lem_5742, zero_mul, zero_mul, mvpolyPolyMvpolyDef_266, eval₂_C,
          sub_eq_iff_eq_add.1 (e.right_inv x1)] at this
        simpa [mvpolyPolyMvpolyDef_266] using this.symm)
    refine abelianHeightsDef_526 (MvPolynomial.map_injective _ (algebraMap F ℂ).injective
      (MvPolynomial.funext fun x => ?_))
    simpa [mvpolyPolyMvpolyDef_266, j, MvPolynomial.aeval_def] using congrFun core_arithmetic_eq_lem_23628 (x - (c o).1)

end ExplicitBounds.AbelianVariety.Complex

namespace ExplicitBounds.AbelianVariety

open CategoryTheory AlgebraicGeometry MonObj

structure SchemesCurvesStruct62 {G : Type} [CommGroup G] [TopologicalSpace G] {g : ℕ}
    (e : OpenPartialHomeomorph G (Fin g → ℂ)) : Prop where
  mem : 1 ∈ e.source
  zero : e 1 = 0
  law : AnalyticAt ℂ (fun x : (Fin g → ℂ) × (Fin g → ℂ) => e (e.symm x.1 * e.symm x.2)) 0

end ExplicitBounds.AbelianVariety

namespace ExplicitBounds.AbelianVariety.Complex

open CategoryTheory AlgebraicGeometry Filter Topology Limits

theorem schemes_curves_mem_lem_94 {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    {g : ℕ}
    {e : OpenPartialHomeomorph G (Fin g → ℂ)} (h : SchemesCurvesStruct62 e) {N : ℕ} (hN : N ≠ 0) :
    Set.range (fun x : G => x ^ N) ∈ 𝓝 1 := by
  have s0 : e.symm 0 = 1 := by rw [← h.zero, e.left_inv h.mem]
  have e1 : ∀ᶠ x in 𝓝 0, e (e.symm x) = x := h.zero ▸ e.eventually_right_inverse' h.mem
  have e2 : ∀ n : ℕ, ∀ᶠ x in 𝓝 0, e.symm (e (e.symm x ^ n)) = e.symm x ^ n := fun n => by
    have := ((h.zero ▸ e.tendsto_symm h.mem).pow n)
    rw [one_pow] at this
    exact this.eventually (e.eventually_left_inverse h.mem)
  obtain ⟨L, h1⟩ : ∃ L : _ →L[ℂ] _, HasStrictFDerivAt _ L _ := ⟨_, h.law.hasStrictFDerivAt⟩
  have l1 := (HasFDerivAt.comp (f := fun x => (x, 0)) (0 : Fin g → ℂ) h1.hasFDerivAt
    (hasFDerivAt_prodMk_left 0 0)).unique
    ((hasFDerivAt_id 0).congr_of_eventuallyEq (e1.mono fun x hx => by simpa [s0] using hx))
  have sqrtNormIntegralDef := (h1.hasFDerivAt.comp (0 : Fin g → ℂ) (hasFDerivAt_prodMk_right 0 0)).unique
    ((hasFDerivAt_id 0).congr_of_eventuallyEq (e1.mono fun x hx => by simpa [s0] using hx))
  have core_arithmetic_le_lem_1308 : ∀ a b, L (a, b) = a + b := fun a b => by
    rw [show (a, b) = (a, 0) + (0, b) by simp, map_add]
    exact congrArg₂ (· + ·) (DFunLike.congr_fun l1 a) (DFunLike.congr_fun sqrtNormIntegralDef b)
  have h2 : ∀ n : ℕ, HasStrictFDerivAt (fun x => e (e.symm x ^ n))
      ((n : ℂ) • ContinuousLinearMap.id ℂ (Fin g → ℂ)) 0 := fun n => by
    induction n with
    | zero => 
      simp only [pow_zero, Nat.cast_zero, zero_smul]
      exact hasStrictFDerivAt_const _ _
    | succ n ih =>
      have h3 : (0 : (Fin g → ℂ) × (Fin g → ℂ)) = (e (e.symm 0 ^ n), id 0) := by
        rw [s0, one_pow, h.zero]; rfl
      rw [h3] at h1
      refine ((HasStrictFDerivAt.comp (f := fun x => (e (e.symm x ^ n), id x)) 0 h1
        (ih.prodMk (hasStrictFDerivAt_id 0))).congr_of_eventuallyEq
        ((e2 n).mono fun x hx => by simp only [hx, id, pow_succ])).congr_fderiv ?_
      ext1 a
      simp [core_arithmetic_le_lem_1308, add_smul]
  have h4 := (h2 N).map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun a =>
    ⟨(N : ℂ)⁻¹ • a, by simp [smul_smul, hN]⟩)
  simp only [s0, one_pow] at h4
  rw [← e.symm_map_nhds_eq h.mem, ← h4, map_map]
  exact (e2 N).mono fun x hx => ⟨_, hx.symm⟩

theorem schemes_curves_eq_of_surj_scheme_lem_2 {X Y : Scheme.{0}} (φ : X ⟶ Y) [LocallyOfFiniteType φ]
    [Surjective φ]
    (P : Spec (.of ℂ) ⟶ Y) : ∃ Q : Spec (.of ℂ) ⟶ X, Q ≫ φ = P := by
  have := LocallyOfFiniteType.jacobsonSpace (pullback.snd φ P)
  obtain ⟨y, -⟩ := (pullback.snd φ P).surjective (IsLocalRing.closedPoint ℂ)
  obtain ⟨x, -, hx : IsClosed {x}⟩ :=
    nonempty_inter_closedPoints ⟨y, Set.mem_univ y⟩ isOpen_univ.isLocallyClosed
  exact ⟨pointOfClosedPoint (pullback.snd φ P) x hx ≫ pullback.fst φ P, by
    rw [Category.assoc, pullback.condition, ← Category.assoc, pointOfClosedPoint_comp,
      Category.id_comp]⟩

end ExplicitBounds.AbelianVariety.Complex
