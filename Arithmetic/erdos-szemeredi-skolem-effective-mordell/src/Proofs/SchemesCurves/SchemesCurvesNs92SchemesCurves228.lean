import Proofs.SchemesCurves.SchemesCurvesNs456CoreArithmetic62
import Proofs.CoreArithmetic.SchemesCurvesNs92CoreArithmeticEq

namespace ArtinGaloisNs790.SchemesCurvesNs92

open CategoryTheory AlgebraicGeometry MonObj SchemesCurvesNs456 Filter Topology TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)
variable {F R S T : Type} [Field F] [CommRing R] [Algebra F R] [CommRing S] [Algebra F S] [CommRing T]
  [Algebra F T] {X Y : Over (Spec (.of F))}

variable (F R) in
noncomputable abbrev schemesCurvesDef_228 : Over (Spec (.of F)) := Over.mk (coreArithmeticDef_62 (algebraMap F R))

noncomputable def mvpoly_poly_eq_lem_4 (φ : R →ₐ[F] S) : schemesCurvesDef_228 F S ⟶ schemesCurvesDef_228 F R :=
  Over.homMk (coreArithmeticDef_62 φ.toRingHom) ((schemes_curves_eq_lem_3266 _ _).symm.trans (congrArg coreArithmeticDef_62 φ.comp_algebraMap))

theorem computable_eq_lem_446 (φ : R →ₐ[F] S) (ψ : S →ₐ[F] T) : mvpoly_poly_eq_lem_4 (ψ.comp φ) = mvpoly_poly_eq_lem_4 ψ ≫ mvpoly_poly_eq_lem_4 φ :=
  Over.OverMorphism.ext (schemes_curves_eq_lem_3266 φ.toRingHom ψ.toRingHom)

noncomputable abbrev mvpoly_poly_le_of_submodule_lem (h : schemesCurvesDef_228 F R ⟶ X) : Spec (.of R) ⟶ X.left := h.left

theorem schemes_curves_eq_lem_3796 (θ : schemesCurvesDef_228 F R ⟶ X) {P : schemesCurvesDef_228 F S ⟶ X} {z : R →+* S} (h : mvpoly_poly_le_of_submodule_lem P = coreArithmeticDef_62 z ≫ mvpoly_poly_le_of_submodule_lem θ) :
    ∃ w : R →ₐ[F] S, P = mvpoly_poly_eq_lem_4 w ≫ θ ∧ ∀ a, w a = z a := by
  have h0 : mvpoly_poly_le_of_submodule_lem θ ≫ X.hom = coreArithmeticDef_62 (algebraMap F R) := Over.w θ
  have h1 : coreArithmeticDef_62 (z.comp (algebraMap F R)) = coreArithmeticDef_62 (algebraMap F S) := by
    rw [schemes_curves_eq_lem_3266, ← h0, ← Category.assoc, ← h]
    exact Over.w P
  exact ⟨⟨z, RingHom.congr_fun (schemes_curves_exists_lem_100 h1)⟩, Over.OverMorphism.ext h, fun _ => rfl⟩

theorem polynomial_rings_exists_lem_144 {Ω : Type} [Field Ω] [Algebra F Ω] (P : schemesCurvesDef_228 F Ω ⟶ X) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra F R) (θ : schemesCurvesDef_228 F R ⟶ X) (_ : IsOpenImmersion (mvpoly_poly_le_of_submodule_lem θ))
      (w : R →ₐ[F] Ω), P = mvpoly_poly_eq_lem_4 w ≫ θ := by
  obtain ⟨R, θ, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := mvpoly_poly_le_of_submodule_lem P (IsLocalRing.closedPoint Ω)) trivial
  obtain ⟨a, ha⟩ := core_arithmetic_eq_lem_21352 (R := F) (S := R) (θ ≫ X.hom)
  let _ := a.toAlgebra
  obtain ⟨z, hz⟩ := schemes_curves_eq_lem_3196 (R := R) θ _ hy
  obtain ⟨w, hw, -⟩ := schemes_curves_eq_lem_3796 (R := R) (Over.homMk θ ha) hz
  exact ⟨R, _, _, _, ‹_›, w, hw⟩

variable [Algebra F ℂ]

theorem core_arithmetic_eq_lem_236 (θ : schemesCurvesDef_228 F R ⟶ X) [IsOpenImmersion (mvpoly_poly_le_of_submodule_lem θ)] (h : schemesCurvesDef_228 F S ⟶ X) {Ω : Type} [Field Ω]
    {z₀ : S →+* Ω} {w₀ : R →+* Ω} (e : coreArithmeticDef_62 z₀ ≫ mvpoly_poly_le_of_submodule_lem h = coreArithmeticDef_62 w₀ ≫ mvpoly_poly_le_of_submodule_lem θ) :
    ∃ (f : S) (g : R → S) (k : R → ℕ), z₀ f ≠ 0 ∧ (∀ a, w₀ a * z₀ f ^ k a = z₀ (g a)) ∧
      ∀ z : S →ₐ[F] ℂ, z f ≠ 0 → ∃ w, mvpoly_poly_eq_lem_4 z ≫ h = mvpoly_poly_eq_lem_4 w ≫ θ ∧ ∀ a, w a = z (g a) / z f ^ k a := by
  obtain ⟨f, h1, h2⟩ := ideal_prime_mem_lem_22 ((mvpoly_poly_le_of_submodule_lem θ).isOpenEmbedding.isOpen_range.preimage (mvpoly_poly_le_of_submodule_lem h).continuous)
    (q := PrimeSpectrum.comap z₀ (IsLocalRing.closedPoint Ω))
    ⟨_, (congrArg (· (IsLocalRing.closedPoint Ω)) e).symm⟩
  obtain ⟨g, k, h3⟩ := matrixLinearDef_4 (mvpoly_poly_le_of_submodule_lem θ) (mvpoly_poly_le_of_submodule_lem h) f h2
  have h0 : z₀ f ≠ 0 := fun e => h1 (Ideal.mem_comap.2 (e ▸ Ideal.zero_mem _))
  refine ⟨f, g, k, h0, ?_, fun z hz => ?_⟩
  · obtain ⟨w, h4, h5⟩ := h3 Ω z₀ h0
    rwa [schemes_curves_exists_lem_272 _ (e.symm.trans h4)]
  · obtain ⟨w, h4, h5⟩ := h3 ℂ z.toRingHom hz
    obtain ⟨u, core_arithmetic_eq_lem_23628, h7⟩ := schemes_curves_eq_lem_3796 θ (P := mvpoly_poly_eq_lem_4 z ≫ h) h4
    exact ⟨u, core_arithmetic_eq_lem_23628, fun a => by rw [h7, eq_div_iff (pow_ne_zero _ hz)]; exact h5 a⟩

scoped instance : TopologicalSpace (schemesCurvesDef_228 F ℂ ⟶ X) where
  IsOpen U := ∀ (R : Type) [CommRing R] [Algebra F R] (h : schemesCurvesDef_228 F R ⟶ X),
    IsOpen ((fun w : R →ₐ[F] ℂ => mvpoly_poly_eq_lem_4 w ≫ h) ⁻¹' U)
  isOpen_univ _ _ _ _ := isOpen_univ
  isOpen_inter _ _ h1 h2 R _ _ h := (h1 R h).inter (h2 R h)
  isOpen_sUnion s hs R _ _ h := by
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion fun t ht => hs t ht R h

theorem cont_eq_lem_330 (h : schemesCurvesDef_228 F R ⟶ X) : Continuous fun w : R →ₐ[F] ℂ => mvpoly_poly_eq_lem_4 w ≫ h :=
  ⟨fun _ hU => hU R h⟩

theorem cont_prop_lem_58 {Z : Type} [TopologicalSpace Z] {c : (schemesCurvesDef_228 F ℂ ⟶ X) → Z}
    (hc : ∀ (R : Type) [CommRing R] [Algebra F R] (h : schemesCurvesDef_228 F R ⟶ X),
      Continuous fun w : R →ₐ[F] ℂ => c (mvpoly_poly_eq_lem_4 w ≫ h)) : Continuous c :=
  ⟨fun _ hU R _ _ h => hU.preimage (hc R h)⟩

theorem schemes_curves_eq_of_cont_lem_8 (φ : X ⟶ Y) : Continuous fun P : schemesCurvesDef_228 F ℂ ⟶ X => P ≫ φ :=
  cont_prop_lem_58 fun _ _ _ h => by simpa only [Category.assoc] using cont_eq_lem_330 (h ≫ φ)

theorem schemes_curves_eq_lem_2496 (θ : schemesCurvesDef_228 F R ⟶ X) [IsOpenImmersion (mvpoly_poly_le_of_submodule_lem θ)] :
    IsOpenEmbedding fun w : R →ₐ[F] ℂ => mvpoly_poly_eq_lem_4 w ≫ θ := by
  have inj : Function.Injective fun w : R →ₐ[F] ℂ => mvpoly_poly_eq_lem_4 w ≫ θ := fun w w' e =>
    AlgHom.coe_ringHom_injective (schemes_curves_exists_lem_272 (mvpoly_poly_le_of_submodule_lem θ) (congrArg mvpoly_poly_le_of_submodule_lem e))
  refine .of_continuous_injective_isOpenMap (cont_eq_lem_330 θ) inj fun V hV S _ _ h => ?_
  rw [isOpen_iff_mem_nhds]
  rintro z₀ ⟨w₀, hw, e⟩
  obtain ⟨f, g, k, h0, -, h1⟩ := core_arithmetic_eq_lem_236 θ h (congrArg mvpoly_poly_le_of_submodule_lem e.symm)
  have := Nonempty.intro w₀
  choose! W h2 h3 using h1
  have h4 : ∀ᶠ z in 𝓝 z₀, z f ≠ 0 := (tendsto_iff_of_cont_lem_2 f).continuousAt.eventually_ne h0
  have h5 : Tendsto W (𝓝 z₀) (𝓝 w₀) := tendsto_iff_lem_6.2 fun a => by
    rw [inj (e.trans (h2 z₀ h0)), h3 z₀ h0]
    exact (((tendsto_iff_of_cont_lem_2 (g a)).tendsto z₀).div (((tendsto_iff_of_cont_lem_2 f).tendsto z₀).pow _)
      (pow_ne_zero _ h0)).congr' (h4.mono fun z hz => (h3 z hz a).symm)
  filter_upwards [h4, h5.eventually (hV.mem_nhds hw)] with z core_arithmetic_eq_lem_23628 h7
  exact ⟨W z, h7, (h2 z core_arithmetic_eq_lem_23628).symm⟩

theorem schemes_curves_eq_lem_152 [MonObj X] (θ : schemesCurvesDef_228 F R ⟶ X) (κ : schemesCurvesDef_228 F S ⟶ X) (u : R →ₐ[F] ℂ) (w : S →ₐ[F] ℂ) :
    (mvpoly_poly_eq_lem_4 u ≫ θ) * (mvpoly_poly_eq_lem_4 w ≫ κ) =
      mvpoly_poly_eq_lem_4 (productMap u w) ≫ ((mvpoly_poly_eq_lem_4 includeLeft ≫ θ) * (mvpoly_poly_eq_lem_4 includeRight ≫ κ)) := by
  rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc, ← computable_eq_lem_446, ← computable_eq_lem_446,
    Algebra.TensorProduct.productMap_left, Algebra.TensorProduct.productMap_right]

theorem abs_eq_of_cont_lem_2 : Continuous fun x : (R →ₐ[F] ℂ) × (S →ₐ[F] ℂ) => productMap x.1 x.2 :=
  IsCoreArithmeticEqPred10.continuous_iff.2 (continuous_pi fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simpa using continuous_const
    | tmul a b => exact ((tendsto_iff_of_cont_lem_2 a).comp continuous_fst).mul ((tendsto_iff_of_cont_lem_2 b).comp continuous_snd)
    | add a b h k => exact (h.add k).congr fun x => (map_add _ _ _).symm)

instance [GrpObj X] : IsTopologicalGroup (schemesCurvesDef_228 F ℂ ⟶ X) where
  continuous_inv := schemes_curves_eq_of_cont_lem_8 _
  continuous_mul := continuous_iff_continuousAt.2 fun ⟨P, Q⟩ => by
    obtain ⟨R, _, _, θ, _, u, rfl⟩ := polynomial_rings_exists_lem_144 P
    obtain ⟨S, _, _, κ, _, w, rfl⟩ := polynomial_rings_exists_lem_144 Q
    refine (((schemes_curves_eq_lem_2496 θ).prodMap (schemes_curves_eq_lem_2496 κ)).continuousAt_iff (x := (u, w))).1
      (Continuous.continuousAt ?_)
    exact ((cont_eq_lem_330 _).comp abs_eq_of_cont_lem_2).congr fun x => (schemes_curves_eq_lem_152 θ κ x.1 x.2).symm

section
variable {α : Type} (𝒰 : Ultrafilter α)

local notation "E" => Germ (𝒰 : Filter α) ℂ

noncomputable def artinGaloisDef_1108 : (α → ℂ) →+* E := Germ.coeRingHom _

noncomputable def IsMvpolyPolyCardExistsPred10 : ValuationSubring E where
  carrier := {x | ∃ a C, x = artinGaloisDef_1108 𝒰 a ∧ ∀ᶠ j in 𝒰, ‖a j‖ ≤ C}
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
    obtain ⟨a, rfl⟩ : ∃ a, artinGaloisDef_1108 𝒰 a = x := Quotient.mk''_surjective x
    exact (Ultrafilter.eventually_or.1 (Eventually.of_forall fun j => le_total ‖a j‖ 1)).imp
      (fun h => ⟨a, 1, rfl, h⟩) fun h => ⟨a⁻¹, 1, rfl, h.mono fun j h => by
        simpa using inv_le_one_of_one_le₀ h⟩

theorem core_arithmetic_eventually_lem_4 (W : α → R →ₐ[F] ℂ) (h : ∀ a, ∃ C, ∀ᶠ t in 𝒰, ‖W t a‖ ≤ C) :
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
           commutes' := fun c => tendsto_nhds_unique (ho _) (by simp) }, tendsto_iff_lem_6.2 ho⟩

end

theorem linear_recurrence_exists_lem [IsProper X.hom] : CompactSpace (schemesCurvesDef_228 F ℂ ⟶ X) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ => ?_⟩
  obtain ⟨J, _, C, hC⟩ := schemes_curves_eq_lem_1968 X.hom
  let θ : ∀ j, schemesCurvesDef_228 F (C j).R ⟶ X := fun j => Over.homMk (C j).«ι» (C j).comp
  have im : ∀ j, IsOpenImmersion (mvpoly_poly_le_of_submodule_lem (θ j)) := fun j => (C j).core_arithmetic_eq_lem_19028
  obtain ⟨j, hj⟩ := (Ultrafilter.eventually_exists_iff (f := 𝒰)
    (P := fun j P => ∃ w, P = mvpoly_poly_eq_lem_4 w ≫ θ j)).1 (.of_forall fun P => by
      obtain ⟨j, hj⟩ := hC (mvpoly_poly_le_of_submodule_lem P (IsLocalRing.closedPoint ℂ))
      obtain ⟨z, hz⟩ := schemes_curves_eq_lem_3196 _ _ hj
      exact ⟨j, (schemes_curves_eq_lem_3796 (θ j) hz).imp fun _ h => h.1⟩)
  obtain ⟨-, w₀, -⟩ := hj.exists
  have := Nonempty.intro w₀
  choose! W hW using fun (P : schemesCurvesDef_228 F ℂ ⟶ X) (h : ∃ w, P = mvpoly_poly_eq_lem_4 w ≫ θ j) => h
  let z := (artinGaloisDef_1108 𝒰).comp (RingHom.pi fun P => (W P).toRingHom)
  have hz : ∀ a, z a = artinGaloisDef_1108 𝒰 fun P => W P a := fun _ => rfl
  obtain ⟨Q, hQ⟩ := convex_measure_prop_lem_20 X.hom (IsMvpolyPolyCardExistsPred10 𝒰) ((z.comp (algebraMap F _)).codRestrict _ fun c =>
    ⟨_, ‖algebraMap F ℂ c‖, hz _, by simp⟩) (coreArithmeticDef_62 z ≫ (C j).«ι») (by
      rw [Category.assoc, (C j).comp, ← schemes_curves_eq_lem_3266]; rfl)
  obtain ⟨k, hk⟩ := hC (Q (IsLocalRing.closedPoint (IsMvpolyPolyCardExistsPred10 𝒰)))
  obtain ⟨u, rfl⟩ := schemes_curves_eq_lem_3196 _ _ hk
  rw [← Category.assoc, ← schemes_curves_eq_lem_3266] at hQ
  obtain ⟨f, g, n, h0, h1, h2⟩ := core_arithmetic_eq_lem_236 (θ k) (θ j) hQ
  have h3 : ∀ᶠ P in 𝒰, W P f ≠ 0 := Ultrafilter.eventually_not.2 fun h => h0 (Germ.coe_eq.2 h)
  obtain ⟨P₀, p0⟩ := h3.exists
  have := (h2 _ p0).nonempty
  choose! V v1 v2 using h2
  obtain ⟨o, ho⟩ := core_arithmetic_eventually_lem_4 𝒰 (fun P => V (W P)) fun a => by
    obtain ⟨b, D, e, hb⟩ := (u a).2
    have h4 : artinGaloisDef_1108 𝒰 b * z f ^ n a = z (g a) := e ▸ h1 a
    rw [hz, hz, ← map_pow, ← map_mul] at h4
    refine ⟨D, ?_⟩
    filter_upwards [h3, hb, Germ.coe_eq.1 h4] with P p1 p2 core_arithmetic_ne_zero_lem_70
    rwa [v2 _ p1, ← core_arithmetic_ne_zero_lem_70, Pi.mul_apply, Pi.pow_apply, mul_div_cancel_right₀ _ (pow_ne_zero _ p1)]
  refine ⟨_, trivial, (((cont_eq_lem_330 (θ k)).tendsto o).comp ho).congr' (f₂ := id) ?_⟩
  filter_upwards [hj, h3] with P p1 p2
  exact ((hW P p1).trans (v1 _ p2)).symm

end ArtinGaloisNs790.SchemesCurvesNs92
