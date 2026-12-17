import Proofs.Scheme.SchemeIdealLocalRing2
import Proofs.Topology.AlgHomComplexTendsto

namespace AuxNs1944.AuxNs774

open CategoryTheory AlgebraicGeometry MonObj AuxNs3187 Filter Topology TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)
variable {F R S T : Type} [Field F] [CommRing R] [Algebra F R] [CommRing S] [Algebra F S] [CommRing T]
  [Algebra F T] {X Y : Over (Spec (.of F))}

variable (F R) in
noncomputable abbrev aux_sym_2887 : Over (Spec (.of F)) := Over.mk (aux_sym_251 (algebraMap F R))

noncomputable def aux_sym_79 (φ : R →ₐ[F] S) : aux_sym_2887 F S ⟶ aux_sym_2887 F R :=
  Over.homMk (aux_sym_251 φ.toRingHom) ((eq_of_ring_hom_lem_362 _ _).symm.trans (congrArg aux_sym_251 φ.comp_algebraMap))

theorem aux_lem_11040 (φ : R →ₐ[F] S) (ψ : S →ₐ[F] T) : aux_sym_79 (ψ.comp φ) = aux_sym_79 ψ ≫ aux_sym_79 φ :=
  Over.OverMorphism.ext (eq_of_ring_hom_lem_362 φ.toRingHom ψ.toRingHom)

noncomputable abbrev aux_sym_4565 (h : aux_sym_2887 F R ⟶ X) : Spec (.of R) ⟶ X.left := h.left

theorem eq_of_ring_hom_lem_427 (θ : aux_sym_2887 F R ⟶ X) {P : aux_sym_2887 F S ⟶ X} {z : R →+* S} (h : aux_sym_4565 P = aux_sym_251 z ≫ aux_sym_4565 θ) :
    ∃ w : R →ₐ[F] S, P = aux_sym_79 w ≫ θ ∧ ∀ a, w a = z a := by
  have h0 : aux_sym_4565 θ ≫ X.hom = aux_sym_251 (algebraMap F R) := Over.w θ
  have h1 : aux_sym_251 (z.comp (algebraMap F R)) = aux_sym_251 (algebraMap F S) := by
    rw [eq_of_ring_hom_lem_362, ← h0, ← Category.assoc, ← h]
    exact Over.w P
  exact ⟨⟨z, RingHom.congr_fun (eq_of_ring_hom_lem_151 h1)⟩, Over.OverMorphism.ext h, fun _ => rfl⟩

theorem aux_lem_5001 {Ω : Type} [Field Ω] [Algebra F Ω] (P : aux_sym_2887 F Ω ⟶ X) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra F R) (θ : aux_sym_2887 F R ⟶ X) (_ : IsOpenImmersion (aux_sym_4565 θ))
      (w : R →ₐ[F] Ω), P = aux_sym_79 w ≫ θ := by
  obtain ⟨R, θ, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := aux_sym_4565 P (IsLocalRing.closedPoint Ω)) trivial
  obtain ⟨a, ha⟩ := aux_lem_27574 (R := F) (S := R) (θ ≫ X.hom)
  let _ := a.toAlgebra
  obtain ⟨z, hz⟩ := aux_eq_lem_12997 (R := R) θ _ hy
  obtain ⟨w, hw, -⟩ := eq_of_ring_hom_lem_427 (R := R) (Over.homMk θ ha) hz
  exact ⟨R, _, _, _, ‹_›, w, hw⟩

variable [Algebra F ℂ]

theorem aux_decl_367 (θ : aux_sym_2887 F R ⟶ X) [IsOpenImmersion (aux_sym_4565 θ)] (h : aux_sym_2887 F S ⟶ X) {Ω : Type} [Field Ω]
    {z₀ : S →+* Ω} {w₀ : R →+* Ω} (e : aux_sym_251 z₀ ≫ aux_sym_4565 h = aux_sym_251 w₀ ≫ aux_sym_4565 θ) :
    ∃ (f : S) (g : R → S) (k : R → ℕ), z₀ f ≠ 0 ∧ (∀ a, w₀ a * z₀ f ^ k a = z₀ (g a)) ∧
      ∀ z : S →ₐ[F] ℂ, z f ≠ 0 → ∃ w, aux_sym_79 z ≫ h = aux_sym_79 w ≫ θ ∧ ∀ a, w a = z (g a) / z f ^ k a := by
  obtain ⟨f, h1, h2⟩ := aux_mem_lem_2649 ((aux_sym_4565 θ).isOpenEmbedding.isOpen_range.preimage (aux_sym_4565 h).continuous)
    (q := PrimeSpectrum.comap z₀ (IsLocalRing.closedPoint Ω))
    ⟨_, (congrArg (· (IsLocalRing.closedPoint Ω)) e).symm⟩
  obtain ⟨g, k, h3⟩ := aux_decl_45 (aux_sym_4565 θ) (aux_sym_4565 h) f h2
  have h0 : z₀ f ≠ 0 := fun e => h1 (Ideal.mem_comap.2 (e ▸ Ideal.zero_mem _))
  refine ⟨f, g, k, h0, ?_, fun z hz => ?_⟩
  · obtain ⟨w, h4, h5⟩ := h3 Ω z₀ h0
    rwa [eq_of_ring_hom_lem_376 _ (e.symm.trans h4)]
  · obtain ⟨w, h4, h5⟩ := h3 ℂ z.toRingHom hz
    obtain ⟨u, aux_sym_10106, h7⟩ := eq_of_ring_hom_lem_427 θ (P := aux_sym_79 z ≫ h) h4
    exact ⟨u, aux_sym_10106, fun a => by rw [h7, eq_div_iff (pow_ne_zero _ hz)]; exact h5 a⟩

scoped instance : TopologicalSpace (aux_sym_2887 F ℂ ⟶ X) where
  IsOpen U := ∀ (R : Type) [CommRing R] [Algebra F R] (h : aux_sym_2887 F R ⟶ X),
    IsOpen ((fun w : R →ₐ[F] ℂ => aux_sym_79 w ≫ h) ⁻¹' U)
  isOpen_univ _ _ _ _ := isOpen_univ
  isOpen_inter _ _ h1 h2 R _ _ h := (h1 R h).inter (h2 R h)
  isOpen_sUnion s hs R _ _ h := by
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion fun t ht => hs t ht R h

theorem alg_hom_complex_lem_22 (h : aux_sym_2887 F R ⟶ X) : Continuous fun w : R →ₐ[F] ℂ => aux_sym_79 w ≫ h :=
  ⟨fun _ hU => hU R h⟩

theorem aux_lem_19996 {Z : Type} [TopologicalSpace Z] {c : (aux_sym_2887 F ℂ ⟶ X) → Z}
    (hc : ∀ (R : Type) [CommRing R] [Algebra F R] (h : aux_sym_2887 F R ⟶ X),
      Continuous fun w : R →ₐ[F] ℂ => c (aux_sym_79 w ≫ h)) : Continuous c :=
  ⟨fun _ hU R _ _ h => hU.preimage (hc R h)⟩

theorem complex_continuous_lem_24 (φ : X ⟶ Y) : Continuous fun P : aux_sym_2887 F ℂ ⟶ X => P ≫ φ :=
  aux_lem_19996 fun _ _ _ h => by simpa only [Category.assoc] using alg_hom_complex_lem_22 (h ≫ φ)

theorem alg_hom_complex_of_scheme_lem_2 (θ : aux_sym_2887 F R ⟶ X) [IsOpenImmersion (aux_sym_4565 θ)] :
    IsOpenEmbedding fun w : R →ₐ[F] ℂ => aux_sym_79 w ≫ θ := by
  have inj : Function.Injective fun w : R →ₐ[F] ℂ => aux_sym_79 w ≫ θ := fun w w' e =>
    AlgHom.coe_ringHom_injective (eq_of_ring_hom_lem_376 (aux_sym_4565 θ) (congrArg aux_sym_4565 e))
  refine .of_continuous_injective_isOpenMap (alg_hom_complex_lem_22 θ) inj fun V hV S _ _ h => ?_
  rw [isOpen_iff_mem_nhds]
  rintro z₀ ⟨w₀, hw, e⟩
  obtain ⟨f, g, k, h0, -, h1⟩ := aux_decl_367 θ h (congrArg aux_sym_4565 e.symm)
  have := Nonempty.intro w₀
  choose! W h2 h3 using h1
  have h4 : ∀ᶠ z in 𝓝 z₀, z f ≠ 0 := (alg_hom_complex_lem_15 f).continuousAt.eventually_ne h0
  have h5 : Tendsto W (𝓝 z₀) (𝓝 w₀) := tendsto_nhds_iff_of_filter_lem.2 fun a => by
    rw [inj (e.trans (h2 z₀ h0)), h3 z₀ h0]
    exact (((alg_hom_complex_lem_15 (g a)).tendsto z₀).div (((alg_hom_complex_lem_15 f).tendsto z₀).pow _)
      (pow_ne_zero _ h0)).congr' (h4.mono fun z hz => (h3 z hz a).symm)
  filter_upwards [h4, h5.eventually (hV.mem_nhds hw)] with z aux_sym_10106 h7
  exact ⟨W z, h7, (h2 z aux_sym_10106).symm⟩

theorem of_alg_hom_complex_lem_2 [MonObj X] (θ : aux_sym_2887 F R ⟶ X) (κ : aux_sym_2887 F S ⟶ X) (u : R →ₐ[F] ℂ) (w : S →ₐ[F] ℂ) :
    (aux_sym_79 u ≫ θ) * (aux_sym_79 w ≫ κ) =
      aux_sym_79 (productMap u w) ≫ ((aux_sym_79 includeLeft ≫ θ) * (aux_sym_79 includeRight ≫ κ)) := by
  rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc, ← aux_lem_11040, ← aux_lem_11040,
    Algebra.TensorProduct.productMap_left, Algebra.TensorProduct.productMap_right]

theorem alg_hom_complex_lem_6 : Continuous fun x : (R →ₐ[F] ℂ) × (S →ₐ[F] ℂ) => productMap x.1 x.2 :=
  aux_sym_240.continuous_iff.2 (continuous_pi fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simpa using continuous_const
    | tmul a b => exact ((alg_hom_complex_lem_15 a).comp continuous_fst).mul ((alg_hom_complex_lem_15 b).comp continuous_snd)
    | add a b h k => exact (h.add k).congr fun x => (map_add _ _ _).symm)

instance [GrpObj X] : IsTopologicalGroup (aux_sym_2887 F ℂ ⟶ X) where
  continuous_inv := complex_continuous_lem_24 _
  continuous_mul := continuous_iff_continuousAt.2 fun ⟨P, Q⟩ => by
    obtain ⟨R, _, _, θ, _, u, rfl⟩ := aux_lem_5001 P
    obtain ⟨S, _, _, κ, _, w, rfl⟩ := aux_lem_5001 Q
    refine (((alg_hom_complex_of_scheme_lem_2 θ).prodMap (alg_hom_complex_of_scheme_lem_2 κ)).continuousAt_iff (x := (u, w))).1
      (Continuous.continuousAt ?_)
    exact ((alg_hom_complex_lem_22 _).comp alg_hom_complex_lem_6).congr fun x => (of_alg_hom_complex_lem_2 θ κ x.1 x.2).symm

section
variable {α : Type} (𝒰 : Ultrafilter α)

local notation "E" => Germ (𝒰 : Filter α) ℂ

noncomputable def aux_sym_7426 : (α → ℂ) →+* E := Germ.coeRingHom _

noncomputable def aux_sym_2926 : ValuationSubring E where
  carrier := {x | ∃ a C, x = aux_sym_7426 𝒰 a ∧ ∀ᶠ j in 𝒰, ‖a j‖ ≤ C}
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
    obtain ⟨a, rfl⟩ : ∃ a, aux_sym_7426 𝒰 a = x := Quotient.mk''_surjective x
    exact (Ultrafilter.eventually_or.1 (Eventually.of_forall fun j => le_total ‖a j‖ 1)).imp
      (fun h => ⟨a, 1, rfl, h⟩) fun h => ⟨a⁻¹, 1, rfl, h.mono fun j h => by
        simpa using inv_le_one_of_one_le₀ h⟩

theorem aux_lem_376 (W : α → R →ₐ[F] ℂ) (h : ∀ a, ∃ C, ∀ᶠ t in 𝒰, ‖W t a‖ ≤ C) :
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
           commutes' := fun c => tendsto_nhds_unique (ho _) (by simp) }, tendsto_nhds_iff_of_filter_lem.2 ho⟩

end

theorem aux_lem_371 [IsProper X.hom] : CompactSpace (aux_sym_2887 F ℂ ⟶ X) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ => ?_⟩
  obtain ⟨J, _, C, hC⟩ := aux_lem_15981 X.hom
  let θ : ∀ j, aux_sym_2887 F (C j).R ⟶ X := fun j => Over.homMk (C j).«ι» (C j).comp
  have im : ∀ j, IsOpenImmersion (aux_sym_4565 (θ j)) := fun j => (C j).aux_sym_8220
  obtain ⟨j, hj⟩ := (Ultrafilter.eventually_exists_iff (f := 𝒰)
    (P := fun j P => ∃ w, P = aux_sym_79 w ≫ θ j)).1 (.of_forall fun P => by
      obtain ⟨j, hj⟩ := hC (aux_sym_4565 P (IsLocalRing.closedPoint ℂ))
      obtain ⟨z, hz⟩ := aux_eq_lem_12997 _ _ hj
      exact ⟨j, (eq_of_ring_hom_lem_427 (θ j) hz).imp fun _ h => h.1⟩)
  obtain ⟨-, w₀, -⟩ := hj.exists
  have := Nonempty.intro w₀
  choose! W hW using fun (P : aux_sym_2887 F ℂ ⟶ X) (h : ∃ w, P = aux_sym_79 w ≫ θ j) => h
  let z := (aux_sym_7426 𝒰).comp (RingHom.pi fun P => (W P).toRingHom)
  have hz : ∀ a, z a = aux_sym_7426 𝒰 fun P => W P a := fun _ => rfl
  obtain ⟨Q, hQ⟩ := aux_lem_477 X.hom (aux_sym_2926 𝒰) ((z.comp (algebraMap F _)).codRestrict _ fun c =>
    ⟨_, ‖algebraMap F ℂ c‖, hz _, by simp⟩) (aux_sym_251 z ≫ (C j).«ι») (by
      rw [Category.assoc, (C j).comp, ← eq_of_ring_hom_lem_362]; rfl)
  obtain ⟨k, hk⟩ := hC (Q (IsLocalRing.closedPoint (aux_sym_2926 𝒰)))
  obtain ⟨u, rfl⟩ := aux_eq_lem_12997 _ _ hk
  rw [← Category.assoc, ← eq_of_ring_hom_lem_362] at hQ
  obtain ⟨f, g, n, h0, h1, h2⟩ := aux_decl_367 (θ k) (θ j) hQ
  have h3 : ∀ᶠ P in 𝒰, W P f ≠ 0 := Ultrafilter.eventually_not.2 fun h => h0 (Germ.coe_eq.2 h)
  obtain ⟨P₀, p0⟩ := h3.exists
  have := (h2 _ p0).nonempty
  choose! V v1 v2 using h2
  obtain ⟨o, ho⟩ := aux_lem_376 𝒰 (fun P => V (W P)) fun a => by
    obtain ⟨b, D, e, hb⟩ := (u a).2
    have h4 : aux_sym_7426 𝒰 b * z f ^ n a = z (g a) := e ▸ h1 a
    rw [hz, hz, ← map_pow, ← map_mul] at h4
    refine ⟨D, ?_⟩
    filter_upwards [h3, hb, Germ.coe_eq.1 h4] with P p1 p2 aux_sym_838
    rwa [v2 _ p1, ← aux_sym_838, Pi.mul_apply, Pi.pow_apply, mul_div_cancel_right₀ _ (pow_ne_zero _ p1)]
  refine ⟨_, trivial, (((alg_hom_complex_lem_22 (θ k)).tendsto o).comp ho).congr' (f₂ := id) ?_⟩
  filter_upwards [hj, h3] with P p1 p2
  exact ((hW P p1).trans (v1 _ p2)).symm

end AuxNs1944.AuxNs774
