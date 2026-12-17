import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Order.Filter.FilterProduct
import Proofs.Scheme.SchemeGaloisIntermediateField4
import Proofs.Scheme.SchemeNumberFieldPolyDefs2

namespace aux_sym_4781.AuxNs6036.Complex

variable {F R : Type} [Field F] [CommRing R] [Algebra F R] [Algebra F ℂ]

noncomputable scoped instance : TopologicalSpace (R →ₐ[F] ℂ) :=
  .induced (fun (w : R →ₐ[F] ℂ) (a : R) => w a) inferInstance

theorem alg_hom_complex_lem_4 : Topology.IsEmbedding fun (w : R →ₐ[F] ℂ) (a : R) => w a :=
  ⟨⟨rfl⟩, DFunLike.coe_injective⟩

theorem alg_hom_complex_lem_14 (a : R) : Continuous fun w : R →ₐ[F] ℂ => w a :=
  (continuous_apply a).comp alg_hom_complex_lem_4.continuous

theorem tendsto_nhds_iff_of_alg_hom_lem {α : Type} {l : Filter α} {w : α → R →ₐ[F] ℂ} {o : R →ₐ[F] ℂ} :
    Filter.Tendsto w l (nhds o) ↔ ∀ a, Filter.Tendsto (fun t => w t a) l (nhds (o a)) :=
  alg_hom_complex_lem_4.tendsto_nhds_iff.trans tendsto_pi_nhds

end aux_sym_4781.AuxNs6036.Complex

namespace aux_sym_4781.AuxNs6036.Complex

open CategoryTheory AlgebraicGeometry MonObj Filter Topology TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)
variable {F R S T : Type} [Field F] [CommRing R] [Algebra F R] [CommRing S] [Algebra F S]
    [CommRing T]
  [Algebra F T] {X Y : Over (Spec (.of F))}

variable (F R) in
noncomputable abbrev schemeDef_53 : Over (Spec (.of F)) := Over.mk (Affine.schemeRingHomDef_7 (algebraMap F R))

noncomputable def algHomDef_170 (φ : R →ₐ[F] S) : schemeDef_53 F S ⟶ schemeDef_53 F R :=
  Over.homMk (Affine.schemeRingHomDef_7 φ.toRingHom) ((Affine.eq_of_ring_hom_lem_353 _ _).symm.trans
    (congrArg Affine.schemeRingHomDef_7 φ.comp_algebraMap))

theorem eq_of_alg_hom_lem_6 (φ : R →ₐ[F] S) (ψ : S →ₐ[F] T) :
    algHomDef_170 (ψ.comp φ) = algHomDef_170 ψ ≫ algHomDef_170 φ :=
  Over.OverMorphism.ext (Affine.eq_of_ring_hom_lem_353 φ.toRingHom ψ.toRingHom)

noncomputable abbrev schemeDef_245 (h : schemeDef_53 F R ⟶ X) : Spec (.of R) ⟶ X.left := h.left

theorem alg_hom_eq_of_ring_hom_lem_5 (θ : schemeDef_53 F R ⟶ X) {P : schemeDef_53 F S ⟶ X} {z : R →+* S}
    (h : schemeDef_245 P = Affine.schemeRingHomDef_7 z ≫ schemeDef_245 θ) :
    ∃ w : R →ₐ[F] S, P = algHomDef_170 w ≫ θ ∧ ∀ a, w a = z a := by
  have h0 : schemeDef_245 θ ≫ X.hom = Affine.schemeRingHomDef_7 (algebraMap F R) := Over.w θ
  have h1 : Affine.schemeRingHomDef_7 (z.comp (algebraMap F R)) = Affine.schemeRingHomDef_7 (algebraMap F S) := by
    rw [Affine.eq_of_ring_hom_lem_353, ← h0, ← Category.assoc, ← h]
    exact Over.w P
  exact ⟨⟨z, RingHom.congr_fun (Affine.eq_of_ring_hom_lem_250 h1)⟩, Over.OverMorphism.ext h, fun _ =>
    rfl⟩

theorem scheme_alg_hom_eq_lem_4 {Ω : Type} [Field Ω] [Algebra F Ω] (P : schemeDef_53 F Ω ⟶ X) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra F R) (θ : schemeDef_53 F R ⟶ X) (_ : IsOpenImmersion
      (schemeDef_245 θ))
      (w : R →ₐ[F] Ω), P = algHomDef_170 w ≫ θ := by
  obtain ⟨R, θ, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := schemeDef_245 P (IsLocalRing.closedPoint Ω)) trivial
  obtain ⟨a, ha⟩ := Affine.ring_hom_eq_of_scheme_lem_8 (R := F) (S := R) (θ ≫ X.hom)
  let _ := a.toAlgebra
  obtain ⟨z, hz⟩ := Affine.ring_hom_eq_of_scheme_local_ring_lem (R := R) θ _ hy
  obtain ⟨w, hw, -⟩ := alg_hom_eq_of_ring_hom_lem_5 (R := R) (Over.homMk θ ha) hz
  exact ⟨R, _, _, _, ‹_›, w, hw⟩

variable [Algebra F ℂ]

theorem alg_hom_complex_ne_zero_of_scheme_lem (θ : schemeDef_53 F R ⟶ X) [IsOpenImmersion (schemeDef_245 θ)]
    (h : schemeDef_53 F S ⟶ X) {Ω : Type} [Field Ω]
    {z₀ : S →+* Ω} {w₀ : R →+* Ω} (e : Affine.schemeRingHomDef_7 z₀ ≫ schemeDef_245 h = Affine.schemeRingHomDef_7 w₀ ≫
      schemeDef_245 θ) :
    ∃ (f : S) (g : R → S) (k : R → ℕ), z₀ f ≠ 0 ∧ (∀ a, w₀ a * z₀ f ^ k a = z₀ (g a)) ∧
      ∀ z : S →ₐ[F] ℂ, z f ≠ 0 → ∃ w, algHomDef_170 z ≫ h = algHomDef_170 w ≫ θ ∧ ∀ a,
        w a = z (g a) / z f ^ k a := by
  obtain ⟨f, h1, h2⟩ :=
    Affine.aux_mem_lem_1336 ((schemeDef_245 θ).isOpenEmbedding.isOpen_range.preimage
    (schemeDef_245 h).continuous)
    (q := PrimeSpectrum.comap z₀ (IsLocalRing.closedPoint Ω))
    ⟨_, (congrArg (· (IsLocalRing.closedPoint Ω)) e).symm⟩
  obtain ⟨g, k, h3⟩ := Affine.ring_hom_ne_zero_of_scheme_lem (schemeDef_245 θ) (schemeDef_245 h) f h2
  have h0 : z₀ f ≠ 0 := fun e => h1 (Ideal.mem_comap.2 (e ▸ Ideal.zero_mem _))
  refine ⟨f, g, k, h0, ?_, fun z hz => ?_⟩
  · obtain ⟨w, h4, h5⟩ := h3 Ω z₀ h0
    rwa [Affine.eq_of_ring_hom_lem_413 _ (e.symm.trans h4)]
  · obtain ⟨w, h4, h5⟩ := h3 ℂ z.toRingHom hz
    obtain ⟨u, aux_sym_10106, h7⟩ := alg_hom_eq_of_ring_hom_lem_5 θ (P := algHomDef_170 z ≫ h) h4
    exact ⟨u, aux_sym_10106, fun a => by rw [h7, eq_div_iff (pow_ne_zero _ hz)]; exact h5 a⟩

scoped instance : TopologicalSpace (schemeDef_53 F ℂ ⟶ X) where
  IsOpen U := ∀ (R : Type) [CommRing R] [Algebra F R] (h : schemeDef_53 F R ⟶ X),
    IsOpen ((fun w : R →ₐ[F] ℂ => algHomDef_170 w ≫ h) ⁻¹' U)
  isOpen_univ _ _ _ _ := isOpen_univ
  isOpen_inter _ _ h1 h2 R _ _ h := (h1 R h).inter (h2 R h)
  isOpen_sUnion s hs R _ _ h := by
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion fun t ht => hs t ht R h

theorem alg_hom_complex_lem_10 (h : schemeDef_53 F R ⟶ X) :
    Continuous fun w : R →ₐ[F] ℂ => algHomDef_170 w ≫ h :=
  ⟨fun _ hU => hU R h⟩

theorem continuous_of_alg_hom_complex_lem {Z : Type} [TopologicalSpace Z] {c : (schemeDef_53 F ℂ ⟶ X) → Z}
    (hc : ∀ (R : Type) [CommRing R] [Algebra F R] (h : schemeDef_53 F R ⟶ X),
      Continuous fun w : R →ₐ[F] ℂ => c (algHomDef_170 w ≫ h)) : Continuous c :=
  ⟨fun _ hU R _ _ h => hU.preimage (hc R h)⟩

theorem complex_continuous_lem_20 (φ : X ⟶ Y) : Continuous fun P : schemeDef_53 F ℂ ⟶ X => P ≫ φ :=
  continuous_of_alg_hom_complex_lem fun _ _ _ h => by
    simpa only [Category.assoc] using alg_hom_complex_lem_10 (h ≫ φ)

theorem alg_hom_complex_of_scheme_lem (θ : schemeDef_53 F R ⟶ X) [IsOpenImmersion (schemeDef_245 θ)] :
    IsOpenEmbedding fun w : R →ₐ[F] ℂ => algHomDef_170 w ≫ θ := by
  have inj : Function.Injective fun w : R →ₐ[F] ℂ => algHomDef_170 w ≫ θ := fun w w' e =>
    AlgHom.coe_ringHom_injective (Affine.eq_of_ring_hom_lem_413 (schemeDef_245 θ)
      (congrArg schemeDef_245 e))
  refine .of_continuous_injective_isOpenMap (alg_hom_complex_lem_10 θ) inj fun V hV S _ _ h =>
    ?_
  rw [isOpen_iff_mem_nhds]
  rintro z₀ ⟨w₀, hw, e⟩
  obtain ⟨f, g, k, h0, -, h1⟩ := alg_hom_complex_ne_zero_of_scheme_lem θ h (congrArg schemeDef_245 e.symm)
  have := Nonempty.intro w₀
  choose! W h2 h3 using h1
  have h4 : ∀ᶠ z in 𝓝 z₀, z f ≠ 0 := (alg_hom_complex_lem_14 f).continuousAt.eventually_ne h0
  have h5 : Tendsto W (𝓝 z₀) (𝓝 w₀) := tendsto_nhds_iff_of_alg_hom_lem.2 fun a => by
    rw [inj (e.trans (h2 z₀ h0)), h3 z₀ h0]
    exact (((alg_hom_complex_lem_14 (g a)).tendsto z₀).div
      (((alg_hom_complex_lem_14 f).tendsto z₀).pow _)
      (pow_ne_zero _ h0)).congr' (h4.mono fun z hz => (h3 z hz a).symm)
  filter_upwards [h4, h5.eventually (hV.mem_nhds hw)] with z aux_sym_10106 h7
  exact ⟨W z, h7, (h2 z aux_sym_10106).symm⟩

theorem of_alg_hom_complex_lem_16 [MonObj X] (θ : schemeDef_53 F R ⟶ X) (κ : schemeDef_53 F S ⟶ X)
    (u : R →ₐ[F] ℂ) (w : S →ₐ[F] ℂ) :
    (algHomDef_170 u ≫ θ) * (algHomDef_170 w ≫ κ) =
      algHomDef_170 (productMap u w) ≫ ((algHomDef_170 includeLeft ≫ θ) *
        (algHomDef_170 includeRight ≫ κ)) := by
  rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc, ← eq_of_alg_hom_lem_6, ← eq_of_alg_hom_lem_6,
    Algebra.TensorProduct.productMap_left, Algebra.TensorProduct.productMap_right]

theorem alg_hom_complex_lem_3 :
    Continuous fun x : (R →ₐ[F] ℂ) × (S →ₐ[F] ℂ) => productMap x.1 x.2 :=
  alg_hom_complex_lem_4.continuous_iff.2 (continuous_pi fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simpa using continuous_const
    | tmul a b =>
      exact ((alg_hom_complex_lem_14 a).comp continuous_fst).mul
        ((alg_hom_complex_lem_14 b).comp continuous_snd)
    | add a b h k => exact (h.add k).congr fun x => (map_add _ _ _).symm)

instance [GrpObj X] : IsTopologicalGroup (schemeDef_53 F ℂ ⟶ X) where
  continuous_inv := complex_continuous_lem_20 _
  continuous_mul := continuous_iff_continuousAt.2 fun ⟨P, Q⟩ => by
    obtain ⟨R, _, _, θ, _, u, rfl⟩ := scheme_alg_hom_eq_lem_4 P
    obtain ⟨S, _, _, κ, _, w, rfl⟩ := scheme_alg_hom_eq_lem_4 Q
    refine (((alg_hom_complex_of_scheme_lem θ).prodMap
      (alg_hom_complex_of_scheme_lem κ)).continuousAt_iff (x := (u, w))).1
      (Continuous.continuousAt ?_)
    exact ((alg_hom_complex_lem_10 _).comp alg_hom_complex_lem_3).congr fun x =>
      (of_alg_hom_complex_lem_16 θ κ x.1 x.2).symm

section
variable {α : Type} (𝒰 : Ultrafilter α)

noncomputable def auxDef_93 : (α → ℂ) →+* (Germ (𝒰 : Filter α) ℂ) := Germ.coeRingHom _

noncomputable def complexEventuallyFilterDef_6 : ValuationSubring (Germ (𝒰 : Filter α) ℂ) where
  carrier := {x | ∃ a C, x = auxDef_93 𝒰 a ∧ ∀ᶠ j in 𝒰, ‖a j‖ ≤ C}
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
    obtain ⟨a, rfl⟩ : ∃ a, auxDef_93 𝒰 a = x := Quotient.mk''_surjective x
    exact (Ultrafilter.eventually_or.1 (Eventually.of_forall fun j => le_total ‖a j‖ 1)).imp
      (fun h => ⟨a, 1, rfl, h⟩) fun h => ⟨a⁻¹, 1, rfl, h.mono fun j h => by
        simpa using inv_le_one_of_one_le₀ h⟩

theorem tendsto_nhds_exists_of_alg_hom_lem (W : α → R →ₐ[F] ℂ) (h : ∀ a, ∃ C, ∀ᶠ t in 𝒰,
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
           commutes' := fun c => tendsto_nhds_unique (ho _) (by simp) }, tendsto_nhds_iff_of_alg_hom_lem.2 ho⟩

end

theorem complex_compact_lem_2 [IsProper X.hom] : CompactSpace (schemeDef_53 F ℂ ⟶ X) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ => ?_⟩
  obtain ⟨J, _, C, hC⟩ := Affine.mem_of_scheme_lem_35 X.hom
  let θ : ∀ j, schemeDef_53 F (C j).R ⟶ X := fun j => Over.homMk (C j).«ι» (C j).comp
  have im : ∀ j, IsOpenImmersion (schemeDef_245 (θ j)) := fun j => (C j).aux_sym_8220
  obtain ⟨j, hj⟩ := (Ultrafilter.eventually_exists_iff (f := 𝒰)
    (P := fun j P => ∃ w, P = algHomDef_170 w ≫ θ j)).1 (.of_forall fun P => by
      obtain ⟨j, hj⟩ := hC (schemeDef_245 P (IsLocalRing.closedPoint ℂ))
      obtain ⟨z, hz⟩ := Affine.ring_hom_eq_of_scheme_local_ring_lem _ _ hj
      exact ⟨j, (alg_hom_eq_of_ring_hom_lem_5 (θ j) hz).imp fun _ h => h.1⟩)
  obtain ⟨-, w₀, -⟩ := hj.exists
  have := Nonempty.intro w₀
  choose! W hW using fun (P : schemeDef_53 F ℂ ⟶ X) (h : ∃ w, P = algHomDef_170 w ≫ θ j) => h
  let z := (auxDef_93 𝒰).comp (RingHom.pi fun P => (W P).toRingHom)
  have hz : ∀ a, z a = auxDef_93 𝒰 fun P => W P a := fun _ => rfl
  obtain ⟨Q, hQ⟩ :=
    Affine.scheme_eq_of_ring_hom_lem_11 X.hom (complexEventuallyFilterDef_6 𝒰)
    ((z.comp (algebraMap F _)).codRestrict _ fun c =>
    ⟨_, ‖algebraMap F ℂ c‖, hz _, by simp⟩) (Affine.schemeRingHomDef_7 z ≫ (C j).«ι») (by
      rw [Category.assoc, (C j).comp, ← Affine.eq_of_ring_hom_lem_353]; rfl)
  obtain ⟨k, hk⟩ := hC (Q (IsLocalRing.closedPoint (complexEventuallyFilterDef_6 𝒰)))
  obtain ⟨u, rfl⟩ := Affine.ring_hom_eq_of_scheme_local_ring_lem _ _ hk
  rw [← Category.assoc, ← Affine.eq_of_ring_hom_lem_353] at hQ
  obtain ⟨f, g, n, h0, h1, h2⟩ := alg_hom_complex_ne_zero_of_scheme_lem (θ k) (θ j) hQ
  have h3 : ∀ᶠ P in 𝒰, W P f ≠ 0 := Ultrafilter.eventually_not.2 fun h => h0 (Germ.coe_eq.2 h)
  obtain ⟨P₀, p0⟩ := h3.exists
  have := (h2 _ p0).nonempty
  choose! V v1 v2 using h2
  obtain ⟨o, ho⟩ := tendsto_nhds_exists_of_alg_hom_lem 𝒰 (fun P => V (W P)) fun a => by
    obtain ⟨b, D, e, hb⟩ := (u a).2
    have h4 : auxDef_93 𝒰 b * z f ^ n a = z (g a) := e ▸ h1 a
    rw [hz, hz, ← map_pow, ← map_mul] at h4
    refine ⟨D, ?_⟩
    filter_upwards [h3, hb, Germ.coe_eq.1 h4] with P p1 p2 aux_sym_838
    rwa [v2 _ p1, ← aux_sym_838, Pi.mul_apply, Pi.pow_apply, mul_div_cancel_right₀ _ (pow_ne_zero _ p1)]
  refine ⟨_, trivial, (((alg_hom_complex_lem_10 (θ k)).tendsto o).comp ho).congr'
    (f₂ := id) ?_⟩
  filter_upwards [hj, h3] with P p1 p2
  exact ((hW P p1).trans (v1 _ p2)).symm

end aux_sym_4781.AuxNs6036.Complex

namespace aux_sym_4781.AuxNs6036.Complex

open Polynomial Filter Topology
variable {F S : Type} [Field F] [CommRing S] [Algebra F S] [Algebra F ℂ] {n : ℕ}

noncomputable def auxDef_8561 (q : (MvPolynomial (Fin n) F)[X]) (z : (Fin n → ℂ) × ℂ) : ℂ :=
  q.eval₂ (MvPolynomial.aeval z.1 : _ →ₐ[F] ℂ) z.2

theorem complex_analytic_of_mvpoly_lem_12 (q : (MvPolynomial (Fin n) F)[X]) (z : (Fin n → ℂ) × ℂ) :
    AnalyticAt ℂ (auxDef_8561 q) z := by
  unfold auxDef_8561
  simp only [eval₂_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun i _ => (AnalyticAt.aeval_mvPolynomial (fun l =>
    ((ContinuousLinearMap.proj l).comp (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ)).analyticAt z)
    _).mul (analyticAt_snd.pow i)

theorem continuous_of_mvpoly_lem_2 (q : (MvPolynomial (Fin n) F)[X]) : Continuous (auxDef_8561 q) :=
  continuous_iff_continuousAt.2 fun z => (complex_analytic_of_mvpoly_lem_12 q z).continuousAt

theorem complex_analytic_eq_of_mvpoly_lem_3 (q : (MvPolynomial (Fin n) F)[X]) {z : (Fin n → ℂ) × ℂ}
    (h : auxDef_8561 (derivative q) z ≠ 0) :
      ∃ φ : OpenPartialHomeomorph ((Fin n → ℂ) × ℂ) ((Fin n → ℂ) × ℂ),
      z ∈ φ.source ∧ (∀ y, φ y = (y.1, auxDef_8561 q y)) ∧ AnalyticAt ℂ φ.symm (φ z) := by
  have h1 := (complex_analytic_of_mvpoly_lem_12 q z).differentiableAt.hasFDerivAt
  have h2 : fderiv ℂ (auxDef_8561 q) z (0, 1) = auxDef_8561 (derivative q) z := by
    refine (h1.comp_hasDerivAt z.2 ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))).unique
      ?_
    simpa only [auxDef_8561, eval_map, derivative_map, Function.comp_def, id] using
      (q.map (MvPolynomial.aeval z.1 : _ →ₐ[F] ℂ)).hasDerivAt z.2
  let L := (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ).prod (fderiv ℂ (auxDef_8561 q) z)
  have hL : Function.Injective L := (injective_iff_map_eq_zero L).2 fun ⟨a, b⟩ e => by
    obtain ⟨rfl, e2⟩ : a = 0 ∧ fderiv ℂ (auxDef_8561 q) z (a, b) = 0 := Prod.mk.inj e
    rw [show ((0 : Fin n → ℂ), b) = b • (0, 1) by simp, map_smul, h2] at e2
    simpa [h] using e2
  have h3 : ContDiffAt ℂ ⊤ (fun y => (y.1, auxDef_8561 q y)) z :=
    (analyticAt_fst.prod (complex_analytic_of_mvpoly_lem_12 q z)).contDiffAt
  have h4 : HasFDerivAt (fun y => (y.1, auxDef_8561 q y))
      ((LinearEquiv.ofInjectiveEndo L.toLinearMap hL).toContinuousLinearEquiv : _ →L[ℂ] _) z :=
    hasFDerivAt_fst.prodMk h1
  exact ⟨h3.toOpenPartialHomeomorph _ h4 (by simp), h3.mem_toOpenPartialHomeomorph_source h4 _,
    fun _ => rfl, (h3.to_localInverse h4 (by simp)).analyticAt⟩

variable [Algebra (MvPolynomial (Fin n) F) S] [IsScalarTower F (MvPolynomial (Fin n) F) S]

theorem alg_hom_complex_eq_zero_of_mvpoly_lem_3 [Algebra.IsStandardEtale (MvPolynomial (Fin n) F) S]
    (o : S →ₐ[F] ℂ) :
    ∃ (t : Fin n → S) (e : OpenPartialHomeomorph (S →ₐ[F] ℂ) (Fin n → ℂ)), o ∈ e.source ∧
      (∀ w l, e w l = w (t l) - o (t l)) ∧ (∀ a, AnalyticAt ℂ (fun x => e.symm x a) 0) ∧
      (IsDomain S → ∀ a, (∀ᶠ w in 𝓝 o, w a = 0) → a = 0) := by
  obtain ⟨P⟩ : Nonempty (StandardEtalePresentation (MvPolynomial (Fin n) F) S) := inferInstance
  let t : Fin n → S := fun l => algebraMap (MvPolynomial (Fin n) F) S (.X l)
  let c : (S →ₐ[F] ℂ) → (Fin n → ℂ) × ℂ := fun w => (fun l => w (t l), w P.x)
  have cc : Continuous c :=
    (continuous_pi fun l => alg_hom_complex_lem_14 _).prodMk (alg_hom_complex_lem_14 _)
  have h0 : ∀ w : S →ₐ[F] ℂ, w.comp (IsScalarTower.toAlgHom F _ S) = MvPolynomial.aeval (c w).1 :=
    fun w => MvPolynomial.algHom_ext fun l => by simp [c, t]
  have h1 : ∀ (w : S →ₐ[F] ℂ) (q : (MvPolynomial (Fin n) F)[X]),
      w (aeval P.x q) = auxDef_8561 q (c w) := fun w q => by
    rw [auxDef_8561, ← h0]
    exact hom_eval₂ q _ (w : S →+* ℂ) P.x
  have hf : ∀ w, auxDef_8561 P.f (c w) = 0 := fun w => by rw [← h1, P.hasMap.1, map_zero]
  have hg : ∀ w, auxDef_8561 P.g (c w) ≠ 0 := fun w => h1 w _ ▸ (P.hasMap.2.map w).ne_zero
  choose p k hp using P.exists_mul_aeval_x_g_pow_eq_aeval_x
  have h2 : ∀ (w : S →ₐ[F] ℂ) a, w a = auxDef_8561 (p a) (c w) / auxDef_8561 P.g (c w) ^ k a :=
    fun w a => by
    rw [eq_div_iff (pow_ne_zero _ (hg w)), ← h1, ← h1, ← hp, map_mul, map_pow]
  have h3 : ∀ z, auxDef_8561 P.f z = 0 → auxDef_8561 P.g z ≠ 0 → ∃ w, c w = z := fun z a b => by
    let _ := (MvPolynomial.aeval z.1 : _ →ₐ[F] ℂ).toAlgebra
    have : IsScalarTower F (MvPolynomial (Fin n) F) ℂ :=
      .of_algebraMap_eq fun a => ((MvPolynomial.aeval z.1).commutes a).symm
    let u := (P.lift z.2 ⟨a, b.isUnit⟩).comp P.equivRing.toAlgHom
    exact ⟨u.restrictScalars F, Prod.ext (funext fun l => (u.commutes _).trans
      (MvPolynomial.aeval_X _ _)) 
        ((congrArg (P.lift z.2 ⟨a, b.isUnit⟩) P.equivRing_x).trans (P.lift_X _ _))⟩
  have := Nonempty.intro o
  choose! m hm using h3
  obtain ⟨φ₀, f1, f2, aux_sym_2616⟩ := complex_analytic_eq_of_mvpoly_lem_3 P.f (z := c o)
    (h1 o _ ▸ (P.hasMap.isUnit_derivative_f.map o).ne_zero)
  obtain ⟨φ, f1, f2, aux_sym_2616, aux_sym_9157⟩ : ∃ φ : OpenPartialHomeomorph ((Fin n → ℂ) × ℂ) ((Fin n → ℂ) × ℂ),
      c o ∈ φ.source ∧ (∀ y, φ y = (y.1, auxDef_8561 P.f y)) ∧ AnalyticAt ℂ φ.symm (φ (c o)) ∧
      ∀ y ∈ φ.source, auxDef_8561 P.g y ≠ 0 :=
    ⟨φ₀.restrOpen _ (isOpen_ne_fun (continuous_of_mvpoly_lem_2 P.g) continuous_const), ⟨f1, hg o⟩, f2, aux_sym_2616,
      fun _ h => h.2⟩
  let j : (Fin n → ℂ) → (Fin n → ℂ) × ℂ := fun x => (x + (c o).1, 0)
  have aux_sym_10368 : ∀ x, AnalyticAt ℂ j x :=
    fun x => (analyticAt_id.add analyticAt_const).prod analyticAt_const
  have aux_sym_4629 : Continuous j := by fun_prop
  have h4 : ∀ w, j ((c w).1 - (c o).1) = φ (c w) := fun w => by simp [j, f2, hf]
  have h5 : ∀ x, j x ∈ φ.target → c (m (φ.symm (j x))) = φ.symm (j x) := fun x hx =>
    hm _ (congrArg Prod.snd ((f2 _).symm.trans (φ.right_inv hx))) (aux_sym_9157 _ (φ.map_target hx))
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
      open_target := φ.open_target.preimage aux_sym_4629
      continuousOn_toFun := (cc.fst.sub continuous_const).continuousOn
      continuousOn_invFun :=
        alg_hom_complex_lem_4.continuousOn_iff.2 (continuousOn_pi.2 fun a => by
        have aux_sym_10106 := φ.continuousOn_symm.comp aux_sym_4629.continuousOn (Set.mapsTo_preimage _ _)
        exact (((continuous_of_mvpoly_lem_2 (p a)).comp_continuousOn aux_sym_10106).div
          (((continuous_of_mvpoly_lem_2 P.g).comp_continuousOn aux_sym_10106).pow (k a))
          fun x hx => pow_ne_zero _ (aux_sym_9157 _ (φ.map_target hx))).congr fun x hx =>
            (h2 _ a).trans (by rw [h5 x hx]; rfl)) }
  have e0 : e o = 0 := sub_self _
  have e1 : ∀ᶠ x in 𝓝 0, x ∈ e.target := e.open_target.mem_nhds (e0 ▸ e.map_source f1)
  refine ⟨t, e, f1, fun _ _ => rfl, fun a => ?_, fun _ a ha => ?_⟩
  · have aux_sym_10106 := aux_sym_2616.comp_of_eq (aux_sym_10368 0) (by rw [← h4, sub_self])
    exact (((complex_analytic_of_mvpoly_lem_12 (p a) _).comp aux_sym_10106).div (((complex_analytic_of_mvpoly_lem_12 P.g _).comp aux_sym_10106).pow
      (k a))
      (pow_ne_zero _ (aux_sym_9157 _ (φ.map_target e1.self_of_nhds)))).congr (e1.mono fun x hx =>
        ((h2 _ a).trans (by rw [show c (e.symm x) = _ from h5 x hx]; rfl)).symm)
  · by_contra a0
    have hi : IsIntegral (MvPolynomial (Fin n) F) (aeval P.x (p a)) :=
      adjoin_le_integralClosure ⟨P.f, P.monic_f, P.hasMap.1⟩ (aeval_mem_adjoin_singleton _ _)
    obtain ⟨r, aux_sym_6612, b, hb⟩ := hi.isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero
      (hp a ▸ mul_ne_zero a0 (P.hasMap.2.pow _).ne_zero))
    have aux_sym_10106 : auxDef_8561 (C r) ∘ j = 0 := AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 0)
      (fun x _ => (complex_analytic_of_mvpoly_lem_12 _ _).comp (aux_sym_10368 x)) analyticOnNhd_const (by
        filter_upwards [e1, (e0 ▸ e.tendsto_symm f1).eventually ha] with x x1 aux_sym_9368
        have := h1 (e.symm x) (C r)
        rw [aeval_C, hb, ← hp, map_mul, map_mul, aux_sym_9368, zero_mul, zero_mul, auxDef_8561, eval₂_C,
          sub_eq_iff_eq_add.1 (e.right_inv x1)] at this
        simpa [auxDef_8561] using this.symm)
    refine aux_sym_6612 (MvPolynomial.map_injective _ (algebraMap F ℂ).injective
      (MvPolynomial.funext fun x => ?_))
    simpa [auxDef_8561, j, MvPolynomial.aeval_def] using congrFun aux_sym_10106 (x - (c o).1)

end aux_sym_4781.AuxNs6036.Complex

namespace aux_sym_4781.AuxNs6036

open CategoryTheory AlgebraicGeometry MonObj

structure ComplexAnalyticStruct {G : Type} [CommGroup G] [TopologicalSpace G] {g : ℕ}
    (e : OpenPartialHomeomorph G (Fin g → ℂ)) : Prop where
  mem : 1 ∈ e.source
  zero : e 1 = 0
  law : AnalyticAt ℂ (fun x : (Fin g → ℂ) × (Fin g → ℂ) => e (e.symm x.1 * e.symm x.2)) 0

end aux_sym_4781.AuxNs6036

namespace aux_sym_4781.AuxNs6036.Complex

open CategoryTheory AlgebraicGeometry Filter Topology Limits

theorem nhds_mem_of_complex_lem {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    {g : ℕ}
    {e : OpenPartialHomeomorph G (Fin g → ℂ)} (h : ComplexAnalyticStruct e) {N : ℕ} (hN : N ≠ 0) :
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
  have aux_sym_1247 := (h1.hasFDerivAt.comp (0 : Fin g → ℂ) (hasFDerivAt_prodMk_right 0 0)).unique
    ((hasFDerivAt_id 0).congr_of_eventuallyEq (e1.mono fun x hx => by simpa [s0] using hx))
  have aux_sym_2187 : ∀ a b, L (a, b) = a + b := fun a b => by
    rw [show (a, b) = (a, 0) + (0, b) by simp, map_add]
    exact congrArg₂ (· + ·) (DFunLike.congr_fun l1 a) (DFunLike.congr_fun aux_sym_1247 b)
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
      simp [aux_sym_2187, add_smul]
  have h4 := (h2 N).map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun a =>
    ⟨(N : ℂ)⁻¹ • a, by simp [smul_smul, hN]⟩)
  simp only [s0, one_pow] at h4
  rw [← e.symm_map_nhds_eq h.mem, ← h4, map_map]
  exact (e2 N).mono fun x hx => ⟨_, hx.symm⟩

theorem scheme_complex_eq_lem {X Y : Scheme.{0}} (φ : X ⟶ Y) [LocallyOfFiniteType φ]
    [Surjective φ]
    (P : Spec (.of ℂ) ⟶ Y) : ∃ Q : Spec (.of ℂ) ⟶ X, Q ≫ φ = P := by
  have := LocallyOfFiniteType.jacobsonSpace (pullback.snd φ P)
  obtain ⟨y, -⟩ := (pullback.snd φ P).surjective (IsLocalRing.closedPoint ℂ)
  obtain ⟨x, -, hx : IsClosed {x}⟩ :=
    nonempty_inter_closedPoints ⟨y, Set.mem_univ y⟩ isOpen_univ.isLocallyClosed
  exact ⟨pointOfClosedPoint (pullback.snd φ P) x hx ≫ pullback.fst φ P, by
    rw [Category.assoc, pullback.condition, ← Category.assoc, pointOfClosedPoint_comp,
      Category.id_comp]⟩

end aux_sym_4781.AuxNs6036.Complex
