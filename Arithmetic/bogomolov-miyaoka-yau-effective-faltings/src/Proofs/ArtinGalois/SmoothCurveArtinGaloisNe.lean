import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticStruct160

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood


namespace ArtinGaloisNs160
open MilnorWood.Field Polynomial IntermediateField Module
open scoped LaurentSeries

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem artin_galois_ne_zero_lem_178 (j : K →ₐ[F] F⸨X⸩) (c : F) : (j (algebraMap F K c)).order = 0 := by
  rw [AlgHom.commutes]
  rw [LaurentSeries.algebraMap_apply]
  exact HahnSeries.order_C

theorem artin_galois_eq_lem_7680 {g₁ g₂ : ℕ} (h₁ : IsFinrankEventuallyPred F K g₁) (h₂ : IsFinrankEventuallyPred F K g₂) : g₁ = g₂ := by
  obtain ⟨φ, hφ⟩ := h₁.1
  obtain ⟨m, hm₁, hm₂⟩ := ((h₁.2 φ hφ).2.2.and (h₂.2 φ hφ).2.2).exists
  omega

theorem artin_galois_prop_lem_1536 {g : ℕ} (hK : IsFinrankEventuallyPred F K g) (j : K →ₐ[F] F⸨X⸩) {u : K}
    (hu : (j u).order < 0) : Transcendental F u := by
  refine (hK.2 u ?_).1
  rintro ⟨c, rfl⟩
  rw [artin_galois_ne_zero_lem_178] at hu
  exact lt_irrefl _ hu

theorem artin_galois_mem_lem_1162 [PerfectField F] (hO : ValAbsStruct8) (hS : IsFinrankSubmoduleValIffPred)
    (hK : IsArtinGaloisExistsPred16 F K) (j : K →ₐ[F] F⸨X⸩) {u : K} (hut : Transcendental F u)
    (hu : (j u).order < 0) {f : K} (hf : IsArtinGaloisExistsPred56 j f) : f ∈ convex_measure_eq_lem_122 F u := by
  obtain ⟨hcov, hW, -⟩ := hS F K hK u hut
  refine (hO K (convex_measure_eq_lem_122 F u).toSubring hcov.1.val_fld_3698 hcov.1.fraction).1 _ le_rfl f ?_
  intro W hW'
  have val_fld_1804 : Over F W := fun c => hW' (Subalgebra.algebraMap_mem _ c)
  exact hf W val_fld_1804 ⟨u, (hW W val_fld_1804).1 hW', hu⟩

theorem prime_val_lt_lem_2 [PerfectField F] (b : CoreArithmeticStruct334) (h_eq_hyp_4060 : SchemesCurvesStruct136) (h_mem_hyp_2840 : IsFunctionField F K)
    {g : ℕ} (hg : IsFinrankEventuallyPred F K g) (j : K →ₐ[F] F⸨X⸩) (hj : ∃ t, (j t).order = 1) {u : K}
    (hu : F⟮u⟯ = ⊤) (ho : (j u).order < 0) : IsFinrankEventuallyPred F K 0 ∧
      ∃ e : F[X] ≃ₐ[F] regularOff j, ∀ p, (e p : F⸨X⸩) = j (aeval u p) := by
  have ht := artin_galois_prop_lem_1536 hg j ho
  obtain ⟨h0, polynomial_rings_eq_lem_148⟩ := (h_eq_hyp_4060 F K).1 u ht hu
  have hoff : IsArtinGaloisExistsPred56 j u := (((h_eq_hyp_4060 F K).2 j h0 hj).2 u hu ho).1
  refine ⟨h0, ?_⟩
  let a : regularOff j := ⟨j u, Algebra.subset_adjoin ⟨u, hoff, rfl⟩⟩
  have zmodDef_48 : ∀ p, ((aeval a p : regularOff j) : F⸨X⸩) = j (aeval u p) := fun p => by
    rw [aeval_subalgebra_coe, aeval_algHom_apply]
  have hinj : Function.Injective (aeval a : F[X] →ₐ[F] regularOff j) := by
    intro p q hpq
    have h1 := congrArg Subtype.val hpq
    rw [zmodDef_48, zmodDef_48] at h1
    exact (transcendental_iff_injective.mp ht) (j.toRingHom.injective h1)
  have hsurj : Function.Surjective (aeval a : F[X] →ₐ[F] regularOff j) := by
    have hle : regularOff j ≤ (aeval (j u)).range := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨f, hf, rfl⟩
      have hf' : f ∈ Algebra.adjoin F {u} :=
        polynomial_rings_eq_lem_148 ▸ artin_galois_mem_lem_1162 b.val_fld_2674 b.val_fld_1666 h_mem_hyp_2840.1 j ht ho hf
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hf'
      obtain ⟨p, rfl⟩ := hf'
      exact ⟨p, aeval_algHom_apply j u p⟩
    intro c
    obtain ⟨p, hp⟩ := hle c.2
    exact ⟨p, Subtype.ext ((zmodDef_48 p).trans ((aeval_algHom_apply j u p).symm.trans hp))⟩
  exact ⟨AlgEquiv.ofBijective _ ⟨hinj, hsurj⟩, fun p => zmodDef_48 p⟩

end

theorem separable_nat_deg_eq_lem {F : Type} [Field F] [PerfectField F] (h_step_hyp_48220 : FinrankStruct58) (P : Pair F)
    (j : P.C.field →ₐ[F] F⸨X⸩) (hj : IsArtinGaloisIffPred116 P.x j) (u : P.C.field)
    (e : F[X] ≃ₐ[F] regularOff j) (he : ∀ p, (e p : F⸨X⸩) = j (aeval u p)) (f : F[X])
    (hf : ∀ p : F[X], f ∣ p ↔ ∀ y ∈ P.Δ, VanishesAt y (aeval u p)) :
    f.Separable ∧ f.natDegree = P.degree_2 := by
  obtain ⟨-, I, hI, hI0, h_integral_hyp_2, IsPolyCoeffNatDegLePred6⟩ := h_step_hyp_48220 F P j hj
  have h_mem_hyp_2074 : Ideal.span {f} = I.comap e := by
    ext p
    rw [Ideal.mem_span_singleton, hf, Ideal.mem_comap, hI (aeval u p) (e p) (he p).symm]
  have mvpoly_poly_coeff_eq_lem_106 : I = (Ideal.span {f}).map e := by
    rw [h_mem_hyp_2074, Ideal.map_comap_of_surjective _ e.surjective]
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    rintro rfl
    apply hI0
    rw [mvpoly_poly_coeff_eq_lem_106, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.map_bot]
  have matrix_eq_zero_lem_168 : (Ideal.span {f}).IsRadical := h_mem_hyp_2074 ▸ h_integral_hyp_2.comap e
  have h_step_hyp_58840 : IsRadical f := fun n y hy => Ideal.mem_span_singleton.mp
    (matrix_eq_zero_lem_168 (Ideal.mem_radical_iff.mpr ⟨n, Ideal.mem_span_singleton.mpr hy⟩))
  refine ⟨PerfectField.separable_iff_squarefree.mpr
    ((isRadical_iff_squarefree_of_ne_zero core_arithmetic_eq_zero_lem_46).mp h_step_hyp_58840), ?_⟩
  rw [← finrank_quotient_span_eq_natDegree, ← IsPolyCoeffNatDegLePred6]
  exact (Ideal.quotientEquivAlg _ I e mvpoly_poly_coeff_eq_lem_106).toLinearEquiv.finrank_eq

section
open scoped RatFunc

def polyDef (F : Type) [Field F] : RatFunc F →ₐ[F] F⸨X⸩ where
  toRingHom := algebraMap (RatFunc F) F⸨X⸩
  commutes' c := by
    change algebraMap (RatFunc F) F⸨X⸩ (algebraMap F (RatFunc F) c) = algebraMap F F⸨X⸩ c
    rw [IsScalarTower.algebraMap_apply F F[X] (RatFunc F),
      ← IsScalarTower.algebraMap_apply F[X] (RatFunc F) F⸨X⸩, LaurentSeries.algebraMap_apply,
      HahnSeries.C_apply]
    simp

theorem artin_galois_eq_lem_74 (F : Type) [Field F] : polyDef F RatFunc.X = HahnSeries.single 1 1 := by
  change algebraMap (RatFunc F) F⸨X⸩ RatFunc.X = _
  exact RatFunc.coe_X

end

theorem artin_galois_eq_lem_4126 (F : Type) [Field F] : F⟮(RatFunc.X : RatFunc F)⁻¹⟯ = ⊤ := by
  rw [eq_top_iff, ← RatFunc.adjoin_X, adjoin_simple_le_iff]
  simpa using inv_mem (mem_adjoin_simple_self F (RatFunc.X : RatFunc F)⁻¹)

theorem artin_galois_eq_lem_584 {F L : Type} [Field F] [Field L] [Algebra F L] (e : L ≃ₐ[F] RatFunc F) :
    F⟮e.symm (RatFunc.X : RatFunc F)⁻¹⟯ = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have hz : e z ∈ F⟮(RatFunc.X : RatFunc F)⁻¹⟯ := (artin_galois_eq_lem_4126 F) ▸ trivial
  have hm := (IntermediateField.mem_map (f := (e.symm : RatFunc F →ₐ[F] L)) _).mpr
    ⟨e z, hz, rfl⟩
  rw [IntermediateField.adjoin_map, Set.image_singleton] at hm
  simpa using hm

end ArtinGaloisNs160

theorem ArtinGaloisNs160 : IsCoreArithmeticEqPred2916 := by
  intro b h_eq_hyp_4060 _ h_step_hyp_48220 h_le_hyp_15198 F _ _
  refine ⟨fun P => ?_, fun f hfm matrix_eq_lem_1888 => ?_⟩
  · obtain ⟨h_mem_hyp_2840, -, hgen, -⟩ := b.words' F P.C
    obtain ⟨j, hj⟩ := (b.val_fld_3682 F P.C).1 P.x
    have key : ∀ u f, P.IsSchemesCurvesIffPred52 u f →
        IsFinrankEventuallyPred F P.C.field 0 ∧ f.Separable ∧ f.natDegree = P.degree_2 := by
      rintro u f ⟨hu, h_step_hyp_61118, -, hf⟩
      have ho : (j u).order < 0 := lt_of_not_ge fun h => h_step_hyp_61118 ((hj.2 u).1 h)
      obtain ⟨h0, e, he⟩ := ArtinGaloisNs160.prime_val_lt_lem_2 b h_eq_hyp_4060 h_mem_hyp_2840 hgen j hj.1 hu ho
      exact ⟨h0, ArtinGaloisNs160.separable_nat_deg_eq_lem h_step_hyp_48220 P j hj u e he f hf⟩
    refine ⟨⟨fun hg => ?_, fun ⟨u, f, h⟩ => ArtinGaloisNs160.artin_galois_eq_lem_7680 hgen (key u f h).1⟩,
      fun u f h => (key u f h).2⟩
    rw [hg] at hgen
    obtain ⟨⟨u, hu, ho⟩, -⟩ := (h_eq_hyp_4060 F P.C.field).2 j hgen hj.1
    obtain ⟨-, e, he⟩ := ArtinGaloisNs160.prime_val_lt_lem_2 b h_eq_hyp_4060 h_mem_hyp_2840 hgen j hj.1 hu ho
    obtain ⟨-, I, hI, hI0, -, -⟩ := h_step_hyp_48220 F P j hj
    let J : Ideal (Polynomial F) := I.comap e
    have h_lt_hyp_1466 : J ≠ ⊥ := by
      obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
      intro h
      have hm : e.symm a ∈ J := by simpa [J, Ideal.mem_comap] using haI
      rw [h, Ideal.mem_bot] at hm
      exact ha0 (by simpa using congrArg e hm)
    classical
    let g := Submodule.IsPrincipal.generator J
    have h_step_hyp_36114 : Ideal.span {g} = J := Submodule.IsPrincipal.span_singleton_generator J
    have hg0 : g ≠ 0 := fun h => h_lt_hyp_1466 (by rw [← h_step_hyp_36114, h, Ideal.span_singleton_eq_bot.mpr rfl])
    refine ⟨u, normalize g, hu, fun h => not_le.mpr ho ((hj.2 u).2 h),
      Polynomial.monic_normalize hg0, fun p => ?_⟩
    rw [normalize_dvd_iff, ← Ideal.mem_span_singleton, h_step_hyp_36114, Ideal.mem_comap]
    exact hI (Polynomial.aeval u p) (e p) (he p).symm
  · have h_step_hyp_11428 : Transcendental F (RatFunc.X : RatFunc F) := RatFunc.transcendental_X
    obtain ⟨h0K, -⟩ := (h_eq_hyp_4060 F (RatFunc F)).1 RatFunc.X h_step_hyp_11428 RatFunc.adjoin_X
    have h_step_hyp_36810 : IsFunctionField F (RatFunc F) := (((b.val_fld_2050 F (RatFunc F)).1 0).mp h0K).1
    obtain ⟨C, ⟨e⟩⟩ := b.val_fld_1574 F (RatFunc F) h_step_hyp_36810
    obtain ⟨h_mem_hyp_2840, -, hgen, -⟩ := b.words' F C
    let j : C.field →ₐ[F] LaurentSeries F := (ArtinGaloisNs160.polyDef F).comp e.toAlgHom
    have h_step_hyp_38690 : j (e.symm RatFunc.X) = HahnSeries.single 1 1 := by
      simp [j, ArtinGaloisNs160.artin_galois_eq_lem_74]
    have hj1 : ∃ t, (j t).order = 1 :=
      ⟨e.symm RatFunc.X, by rw [h_step_hyp_38690]; exact HahnSeries.order_single one_ne_zero⟩
    obtain ⟨x, hx⟩ := (b.val_fld_3682 F C).2.1 j hj1
    set u : C.field := e.symm (RatFunc.X⁻¹) with h_step_hyp_27284
    have hmul : j u * j (e.symm RatFunc.X) = 1 := by
      rw [← map_mul, ← map_mul, inv_mul_cancel₀ RatFunc.X_ne_zero, map_one, map_one]
    have h_ne_zero_hyp_1838 : j u ≠ 0 := fun h => by rw [h, zero_mul] at hmul; exact zero_ne_one hmul
    have ho : (j u).order < 0 := by
      have h1 := congrArg HahnSeries.order hmul
      rw [HahnSeries.order_mul h_ne_zero_hyp_1838 (by rw [h_step_hyp_38690]; exact HahnSeries.single_ne_zero one_ne_zero),
        HahnSeries.order_one, h_step_hyp_38690, HahnSeries.order_single one_ne_zero] at h1
      omega
    have hu : IntermediateField.adjoin F {u} = ⊤ := ArtinGaloisNs160.artin_galois_eq_lem_584 e
    obtain ⟨-, ψ, hψ⟩ := ArtinGaloisNs160.prime_val_lt_lem_2 b h_eq_hyp_4060 h_mem_hyp_2840 hgen j hj1 hu ho
    let I : Ideal (regularOff j) := (Ideal.span {f}).comap ψ.symm
    have hrf : (Ideal.span {f}).IsRadical := fun y hy => by
      obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hy
      exact Ideal.mem_span_singleton.mpr
        (matrix_eq_lem_1888.squarefree.isRadical n y (Ideal.mem_span_singleton.mp hn))
    have hI0 : I ≠ ⊥ := by
      intro h
      have hm : ψ f ∈ I := by simp [I]
      rw [h, Ideal.mem_bot, map_eq_zero_iff _ ψ.injective] at hm
      exact hfm.ne_zero hm
    obtain ⟨Δ, h, h', hΔ⟩ := h_le_hyp_15198 F C x j I hx hI0 (hrf.comap ψ.symm)
    refine ⟨⟨C, x, Δ, h, h'⟩, u, hu, fun hx' => not_le.mpr ho ((hx.2 u).2 hx'), hfm, fun p => ?_⟩
    rw [← Ideal.mem_span_singleton, ← hΔ (Polynomial.aeval u p) (ψ p) (hψ p).symm]
    simp [I]

end Arithmetic2.SmoothCurve
