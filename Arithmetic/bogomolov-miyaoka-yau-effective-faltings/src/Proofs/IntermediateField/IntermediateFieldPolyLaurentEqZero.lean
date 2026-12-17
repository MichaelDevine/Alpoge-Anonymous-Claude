import Proofs.General.AuxDefs38

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962


namespace AuxNs616
open aux_sym_7962.Field Polynomial IntermediateField Module
open scoped LaurentSeries

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem alg_hom_lem_58 (j : K →ₐ[F] F⸨X⸩) (c : F) : (j (algebraMap F K c)).order = 0 := by
  rw [AlgHom.commutes]
  rw [LaurentSeries.algebraMap_apply]
  exact HahnSeries.order_C

theorem aux_eq_lem_12212 {g₁ g₂ : ℕ} (h₁ : auxDef_11259 F K g₁) (h₂ : auxDef_11259 F K g₂) : g₁ = g₂ := by
  obtain ⟨φ, hφ⟩ := h₁.1
  obtain ⟨m, hm₁, hm₂⟩ := ((h₁.2 φ hφ).2.2.and (h₂.2 φ hφ).2.2).exists
  omega

theorem aux_lem_15770 {g : ℕ} (hK : auxDef_11259 F K g) (j : K →ₐ[F] F⸨X⸩) {u : K}
    (hu : (j u).order < 0) : Transcendental F u := by
  refine (hK.2 u ?_).1
  rintro ⟨c, rfl⟩
  rw [alg_hom_lem_58] at hu
  exact lt_irrefl _ hu

theorem mem_of_laurent_alg_hom_lem_5 [PerfectField F] (hO : subringDef_28) (hS : finrankLinearMapDef_2)
    (hK : auxDef_145 F K) (j : K →ₐ[F] F⸨X⸩) {u : K} (hut : Transcendental F u)
    (hu : (j u).order < 0) {f : K} (hf : laurentAlgHomDef_5 j f) : f ∈ aux_sym_354 F u := by
  obtain ⟨hcov, hW, -⟩ := hS F K hK u hut
  refine (hO K (aux_sym_354 F u).toSubring hcov.1.fld_1644 hcov.1.fraction).1 _ le_rfl f ?_
  intro W hW'
  have aux_sym_3171 : Over F W := fun c => hW' (Subalgebra.algebraMap_mem _ c)
  exact hf W aux_sym_3171 ⟨u, (hW W aux_sym_3171).1 hW', hu⟩

theorem aux_sym_4392 [PerfectField F] (b : AuxStruct230) (h_step_22934 : laurentAlgHomDef_10) (h_step_36822 : auxDef_3164 F K)
    {g : ℕ} (hg : auxDef_11259 F K g) (j : K →ₐ[F] F⸨X⸩) (hj : ∃ t, (j t).order = 1) {u : K}
    (hu : F⟮u⟯ = ⊤) (ho : (j u).order < 0) : auxDef_11259 F K 0 ∧
      ∃ e : F[X] ≃ₐ[F] regularOff_2 j, ∀ p, (e p : F⸨X⸩) = j (aeval u p) := by
  have ht := aux_lem_15770 hg j ho
  obtain ⟨h0, aux_sym_446⟩ := (h_step_22934 F K).1 u ht hu
  have hoff : laurentAlgHomDef_5 j u := (((h_step_22934 F K).2 j h0 hj).2 u hu ho).1
  refine ⟨h0, ?_⟩
  let a : regularOff_2 j := ⟨j u, Algebra.subset_adjoin ⟨u, hoff, rfl⟩⟩
  have aux_sym_1515 : ∀ p, ((aeval a p : regularOff_2 j) : F⸨X⸩) = j (aeval u p) := fun p => by
    rw [aeval_subalgebra_coe, aeval_algHom_apply]
  have hinj : Function.Injective (aeval a : F[X] →ₐ[F] regularOff_2 j) := by
    intro p q hpq
    have h1 := congrArg Subtype.val hpq
    rw [aux_sym_1515, aux_sym_1515] at h1
    exact (transcendental_iff_injective.mp ht) (j.toRingHom.injective h1)
  have hsurj : Function.Surjective (aeval a : F[X] →ₐ[F] regularOff_2 j) := by
    have hle : regularOff_2 j ≤ (aeval (j u)).range := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨f, hf, rfl⟩
      have hf' : f ∈ Algebra.adjoin F {u} :=
        aux_sym_446 ▸ mem_of_laurent_alg_hom_lem_5 b.aux_sym_4512 b.aux_sym_2939 h_step_36822.1 j ht ho hf
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hf'
      obtain ⟨p, rfl⟩ := hf'
      exact ⟨p, aeval_algHom_apply j u p⟩
    intro c
    obtain ⟨p, hp⟩ := hle c.2
    exact ⟨p, Subtype.ext ((aux_sym_1515 p).trans ((aeval_algHom_apply j u p).symm.trans hp))⟩
  exact ⟨AlgEquiv.ofBijective _ ⟨hinj, hsurj⟩, fun p => aux_sym_1515 p⟩

end

theorem poly_eq_of_laurent_alg_hom_lem {F : Type} [Field F] [PerfectField F] (h_step_42658 : finrankDef_36) (P : Pair F)
    (j : P.C.field →ₐ[F] F⸨X⸩) (hj : laurentAlgHomDef_15 P.x j) (u : P.C.field)
    (e : F[X] ≃ₐ[F] regularOff_2 j) (he : ∀ p, (e p : F⸨X⸩) = j (aeval u p)) (f : F[X])
    (hf : ∀ p : F[X], f ∣ p ↔ ∀ y ∈ P.Δ, AuxNs4283 y (aeval u p)) :
    f.Separable ∧ f.natDegree = P.aux_sym_327 := by
  obtain ⟨-, I, hI, hI0, h_step_3470, aux_sym_8921⟩ := h_step_42658 F P j hj
  have h_step_26873 : Ideal.span {f} = I.comap e := by
    ext p
    rw [Ideal.mem_span_singleton, hf, Ideal.mem_comap, hI (aeval u p) (e p) (he p).symm]
  have aux_sym_5060 : I = (Ideal.span {f}).map e := by
    rw [h_step_26873, Ideal.map_comap_of_surjective _ e.surjective]
  have aux_sym_706 : f ≠ 0 := by
    rintro rfl
    apply hI0
    rw [aux_sym_5060, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.map_bot]
  have aux_sym_5952 : (Ideal.span {f}).IsRadical := h_step_26873 ▸ h_step_3470.comap e
  have h_step_52084 : IsRadical f := fun n y hy => Ideal.mem_span_singleton.mp
    (aux_sym_5952 (Ideal.mem_radical_iff.mpr ⟨n, Ideal.mem_span_singleton.mpr hy⟩))
  refine ⟨PerfectField.separable_iff_squarefree.mpr
    ((isRadical_iff_squarefree_of_ne_zero aux_sym_706).mp h_step_52084), ?_⟩
  rw [← finrank_quotient_span_eq_natDegree, ← aux_sym_8921]
  exact (Ideal.quotientEquivAlg _ I e aux_sym_5060).toLinearEquiv.finrank_eq

section
open scoped RatFunc

def laurentAlgHomDef_2 (F : Type) [Field F] : RatFunc F →ₐ[F] F⸨X⸩ where
  toRingHom := algebraMap (RatFunc F) F⸨X⸩
  commutes' c := by
    change algebraMap (RatFunc F) F⸨X⸩ (algebraMap F (RatFunc F) c) = algebraMap F F⸨X⸩ c
    rw [IsScalarTower.algebraMap_apply F F[X] (RatFunc F),
      ← IsScalarTower.algebraMap_apply F[X] (RatFunc F) F⸨X⸩, LaurentSeries.algebraMap_apply,
      HahnSeries.C_apply]
    simp

theorem laurent_eq_lem (F : Type) [Field F] : laurentAlgHomDef_2 F RatFunc.X = HahnSeries.single 1 1 := by
  change algebraMap (RatFunc F) F⸨X⸩ RatFunc.X = _
  exact RatFunc.coe_X

end

theorem aux_eq_lem_6652 (F : Type) [Field F] : F⟮(RatFunc.X : RatFunc F)⁻¹⟯ = ⊤ := by
  rw [eq_top_iff, ← RatFunc.adjoin_X, adjoin_simple_le_iff]
  simpa using inv_mem (mem_adjoin_simple_self F (RatFunc.X : RatFunc F)⁻¹)

theorem eq_of_alg_hom_lem_14 {F L : Type} [Field F] [Field L] [Algebra F L] (e : L ≃ₐ[F] RatFunc F) :
    F⟮e.symm (RatFunc.X : RatFunc F)⁻¹⟯ = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have hz : e z ∈ F⟮(RatFunc.X : RatFunc F)⁻¹⟯ := (aux_eq_lem_6652 F) ▸ trivial
  have hm := (IntermediateField.mem_map (f := (e.symm : RatFunc F →ₐ[F] L)) _).mpr
    ⟨e z, hz, rfl⟩
  rw [IntermediateField.adjoin_map, Set.image_singleton] at hm
  simpa using hm

end AuxNs616

theorem AuxNs616 : auxDef_13559 := by
  intro b h_step_22934 _ h_step_42658 h_step_55255 F _ _
  refine ⟨fun P => ?_, fun f hfm aux_sym_6822 => ?_⟩
  · obtain ⟨h_step_36822, -, hgen, -⟩ := b.words' F P.C
    obtain ⟨j, hj⟩ := (b.aux_sym_6148 F P.C).1 P.x
    have key : ∀ u f, P.polyAevalDef_25 u f →
        auxDef_11259 F P.C.field 0 ∧ f.Separable ∧ f.natDegree = P.aux_sym_327 := by
      rintro u f ⟨hu, h_step_54074, -, hf⟩
      have ho : (j u).order < 0 := lt_of_not_ge fun h => h_step_54074 ((hj.2 u).1 h)
      obtain ⟨h0, e, he⟩ := AuxNs616.aux_sym_4392 b h_step_22934 h_step_36822 hgen j hj.1 hu ho
      exact ⟨h0, AuxNs616.poly_eq_of_laurent_alg_hom_lem h_step_42658 P j hj u e he f hf⟩
    refine ⟨⟨fun hg => ?_, fun ⟨u, f, h⟩ => AuxNs616.aux_eq_lem_12212 hgen (key u f h).1⟩,
      fun u f h => (key u f h).2⟩
    rw [hg] at hgen
    obtain ⟨⟨u, hu, ho⟩, -⟩ := (h_step_22934 F P.C.field).2 j hgen hj.1
    obtain ⟨-, e, he⟩ := AuxNs616.aux_sym_4392 b h_step_22934 h_step_36822 hgen j hj.1 hu ho
    obtain ⟨-, I, hI, hI0, -, -⟩ := h_step_42658 F P j hj
    let J : Ideal (Polynomial F) := I.comap e
    have h_step_35628 : J ≠ ⊥ := by
      obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
      intro h
      have hm : e.symm a ∈ J := by simpa [J, Ideal.mem_comap] using haI
      rw [h, Ideal.mem_bot] at hm
      exact ha0 (by simpa using congrArg e hm)
    classical
    let g := Submodule.IsPrincipal.generator J
    have h_step_31856 : Ideal.span {g} = J := Submodule.IsPrincipal.span_singleton_generator J
    have hg0 : g ≠ 0 := fun h => h_step_35628 (by rw [← h_step_31856, h, Ideal.span_singleton_eq_bot.mpr rfl])
    refine ⟨u, normalize g, hu, fun h => not_le.mpr ho ((hj.2 u).2 h),
      Polynomial.monic_normalize hg0, fun p => ?_⟩
    rw [normalize_dvd_iff, ← Ideal.mem_span_singleton, h_step_31856, Ideal.mem_comap]
    exact hI (Polynomial.aeval u p) (e p) (he p).symm
  · have h_step_10031 : Transcendental F (RatFunc.X : RatFunc F) := RatFunc.transcendental_X
    obtain ⟨h0K, -⟩ := (h_step_22934 F (RatFunc F)).1 RatFunc.X h_step_10031 RatFunc.adjoin_X
    have h_step_32493 : auxDef_3164 F (RatFunc F) := (((b.aux_sym_3531 F (RatFunc F)).1 0).mp h0K).1
    obtain ⟨C, ⟨e⟩⟩ := b.aux_sym_2824 F (RatFunc F) h_step_32493
    obtain ⟨h_step_36822, -, hgen, -⟩ := b.words' F C
    let j : C.field →ₐ[F] LaurentSeries F := (AuxNs616.laurentAlgHomDef_2 F).comp e.toAlgHom
    have h_step_34167 : j (e.symm RatFunc.X) = HahnSeries.single 1 1 := by
      simp [j, AuxNs616.laurent_eq_lem]
    have hj1 : ∃ t, (j t).order = 1 :=
      ⟨e.symm RatFunc.X, by rw [h_step_34167]; exact HahnSeries.order_single one_ne_zero⟩
    obtain ⟨x, hx⟩ := (b.aux_sym_6148 F C).2.1 j hj1
    set u : C.field := e.symm (RatFunc.X⁻¹) with h_step_24134
    have hmul : j u * j (e.symm RatFunc.X) = 1 := by
      rw [← map_mul, ← map_mul, inv_mul_cancel₀ RatFunc.X_ne_zero, map_one, map_one]
    have h_step_48874 : j u ≠ 0 := fun h => by rw [h, zero_mul] at hmul; exact zero_ne_one hmul
    have ho : (j u).order < 0 := by
      have h1 := congrArg HahnSeries.order hmul
      rw [HahnSeries.order_mul h_step_48874 (by rw [h_step_34167]; exact HahnSeries.single_ne_zero one_ne_zero),
        HahnSeries.order_one, h_step_34167, HahnSeries.order_single one_ne_zero] at h1
      omega
    have hu : IntermediateField.adjoin F {u} = ⊤ := AuxNs616.eq_of_alg_hom_lem_14 e
    obtain ⟨-, ψ, hψ⟩ := AuxNs616.aux_sym_4392 b h_step_22934 h_step_36822 hgen j hj1 hu ho
    let I : Ideal (regularOff_2 j) := (Ideal.span {f}).comap ψ.symm
    have hrf : (Ideal.span {f}).IsRadical := fun y hy => by
      obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hy
      exact Ideal.mem_span_singleton.mpr
        (aux_sym_6822.squarefree.isRadical n y (Ideal.mem_span_singleton.mp hn))
    have hI0 : I ≠ ⊥ := by
      intro h
      have hm : ψ f ∈ I := by simp [I]
      rw [h, Ideal.mem_bot, map_eq_zero_iff _ ψ.injective] at hm
      exact hfm.ne_zero hm
    obtain ⟨Δ, h, h', hΔ⟩ := h_step_55255 F C x j I hx hI0 (hrf.comap ψ.symm)
    refine ⟨⟨C, x, Δ, h, h'⟩, u, hu, fun hx' => not_le.mpr ho ((hx.2 u).2 hx'), hfm, fun p => ?_⟩
    rw [← Ideal.mem_span_singleton, ← hΔ (Polynomial.aeval u p) (ψ p) (hψ p).symm]
    simp [I]

end aux_sym_5167.AuxNs2369
