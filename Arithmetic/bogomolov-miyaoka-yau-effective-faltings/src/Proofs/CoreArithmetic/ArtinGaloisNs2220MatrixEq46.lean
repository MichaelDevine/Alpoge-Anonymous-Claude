import Proofs.CoreArithmetic.GenusMatrixLinearLe
import Proofs.CoreArithmetic.ArtinGaloisNs2220CoreArithmeticEq

noncomputable section

namespace Arithmetic2.MilnorWood.Genus.ArtinGaloisNs2220

open PolynomialRingsNs50 (ConvexMeasureNs20)
open LinearRecurrenceNs140 (IsAnalyticNatDegNormEventuallyPred IsSeparableProdEventuallyPred)
open PolynomialRingsNs50 (ConvexMeasureNs20)
open LinearRecurrenceNs140 (IsAnalyticNatDegNormEventuallyPred IsSeparableProdEventuallyPred)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace MatrixLinearNs660

theorem matrix_eq_lem_46 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}
    (C : CoreArithmeticNs2430 R g) (ρ : R →+* R') (σ : R' →+* R'') : (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [CoreArithmeticNs2430.map, CoreArithmeticNs2430.mk.injEq, true_and]
  funext j
  ext n
  simp

theorem core_arithmetic_eq_lem_19632 {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (C : CoreArithmeticNs2430 R g) (ρ : R →+* R')
    (j : ℕ) (w : ℤ) : (C.map ρ).c j w = ρ (C.c j w) := rfl

theorem core_arithmetic_prop_lem_2212 {K : Type} [Field K] [CharZero K] (S : Subalgebra ℚ K) (n : ℕ)
    (hn : n ≠ 0) : IsUnit (n : S.toSubring) := by
  have hK : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hmem : (n : K)⁻¹ ∈ S.toSubring := by
    rw [Subalgebra.mem_toSubring]
    have h : (n : K)⁻¹ = algebraMap ℚ K ((n : ℚ)⁻¹) := by simp
    rw [h]
    exact S.algebraMap_mem _
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  simp [hK]

theorem witt_subspace_eq_of_prime_lem_34 {K : Type} [Field K] [CharZero K] (S : Subalgebra ℚ K) (n : ℕ) (hn : n ≠ 0) :
    IsUnit (n : S) := by
  have h := (Ne.isUnit (Nat.cast_ne_zero.2 hn : (n : ℚ) ≠ 0)).map (algebraMap ℚ S)
  simpa using h

theorem core_arithmetic_eventually_lem_92 {f h : ℂ → ℂ}
    (H : (f : Germ (𝓝[≠] (0 : ℂ)) ℂ) = (h : Germ (𝓝[≠] (0 : ℂ)) ℂ)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), f t = h t :=
  Filter.Germ.coe_eq.1 H

theorem core_arithmetic_exists_lem_386 {p : ℂ → Prop} (H : ∀ᶠ t in 𝓝[≠] (0 : ℂ), p t) :
    ∃ r > (0 : ℝ), ∀ t ∈ ball (0 : ℂ) r \ {0}, p t := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 H)
  exact ⟨r, hr, fun t ht => h t ht.1 ht.2⟩

theorem core_arithmetic_eq_lem_20248 {R B : Type} [CommRing R] [Algebra ℚ R] [CommRing B] [Algebra ℚ B]
    {t : Set R} (ht : Algebra.adjoin ℚ t = ⊤) (φ₁ φ₂ : R →+* B) (h : ∀ a ∈ t, φ₁ a = φ₂ a) :
    φ₁ = φ₂ := by
  have H := AlgHom.ext_of_adjoin_eq_top ht (φ₁ := φ₁.toRatAlgHom) (φ₂ := φ₂.toRatAlgHom) h
  ext x
  exact DFunLike.congr_fun H x

end MatrixLinearNs660

theorem MatrixLinearNs660 : IsCoreArithmeticEqPred1896 := by
  intro cells val_fld_3282 reps descend G g N e R _ _ _ C ρ ρ' D Φ hg hN hC h_coeff_nat_deg_eq_hyp hD h_exists_hyp_264 hiso
  classical
  have MatrixLinearStruct158 := cells.core_arithmetic_eq_lem_24118.val_fld_5560
  have PolynomialRingsNs1888 := cells.core_arithmetic_eq_lem_24118.generate
  have CoreArithmeticNs2082 := cells.core_arithmetic_eq_lem_24118.val_fld_4804
  have h_step_hyp_47216 : small g ≠ 0 := Nat.factorial_ne_zero _
  have h_ne_zero_hyp_1494 := (MatrixLinearStruct158 G.O g D hD).2.2.2.2.2.1 G.K G.O.subtype
  have h_witt_eq_hyp : (D.map G.O.subtype).CoreArithmeticModelNs := h_ne_zero_hyp_1494.1
  have h_eq_hyp_1918 : (D.map G.O.subtype).PolynomialRingsNs74 := h_ne_zero_hyp_1494.2.2.1 h_exists_hyp_264
  obtain ⟨T, hT⟩ := descend G.K g (C.map ρ') (D.map G.O.subtype) (G.s ^ e) Φ hg hiso h_eq_hyp_1918.1
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℚ R).FG)
  let extra : Finset G.K := T ∪ {(G.s : G.K), ((G.s⁻¹ : G.Kˣ) : G.K)} ∪
    (matrixLinearDef_1230 g).image (fun p => ((D.c p.1 p.2 : G.O) : G.K))
  let S : Subalgebra ℚ G.K := (⊤ : Subalgebra ℚ R).map ρ'.toRatAlgHom ⊔
    Algebra.adjoin ℚ (extra : Set G.K)
  have h_step_hyp_13092 : S.FG := (Subalgebra.FG.map _ ⟨t, ht⟩).sup (Subalgebra.fg_adjoin_finset _)
  have h_mem_hyp_3278 : ∀ a, ρ' a ∈ S := fun a =>
    (le_sup_left : _ ≤ S) (Subalgebra.mem_map.2 ⟨a, Algebra.mem_top, rfl⟩)
  have hex : ∀ x ∈ extra, x ∈ S := fun x hx =>
    (le_sup_right : _ ≤ S) (Algebra.subset_adjoin (Finset.mem_coe.2 hx))
  have hsS : (G.s : G.K) ∈ S := hex _ (by simp [extra])
  have h_step_hyp_52318 : ((G.s⁻¹ : G.Kˣ) : G.K) ∈ S := hex _ (by simp [extra])
  let ιS : S →+* G.K := (S.val : S →+* G.K)
  have h_inj_hyp_178 : Function.Injective ιS := Subtype.val_injective
  let h_witt_hyp_12 : R →+* S := ρ'.codRestrict S h_mem_hyp_3278
  have h_step_hyp_6338 : ιS.comp h_witt_hyp_12 = ρ' := by ext x; rfl
  let coreArithmeticDef_2286 : Sˣ := ⟨⟨G.s, hsS⟩, ⟨_, h_step_hyp_52318⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩
  let μ₀ : Sˣ := coreArithmeticDef_2286 ^ e
  have h_step_hyp_34256 : Units.map (ιS : S →* G.K) coreArithmeticDef_2286 = G.s := Units.ext rfl
  have hμ₀ : ιS (μ₀ : S) = ((G.s ^ e : G.Kˣ) : G.K) := by
    rw [← h_step_hyp_34256, ← map_zpow]
    rfl
  let C₀ : CoreArithmeticNs2430 S g := C.map h_witt_hyp_12
  have h_step_hyp_53678 : C₀.CoreArithmeticModelNs := ((MatrixLinearStruct158 R g C hC).2.2.2.2.2.1 S h_witt_hyp_12).1
  have h_step_hyp_404 : C₀.map ιS = C.map ρ' := by
    simp only [C₀, MatrixLinearNs660.matrix_eq_lem_46, h_step_hyp_6338]
  have h_step_hyp_25786 : ∀ j w, (D.map G.O.subtype).c j w ∈ S.toSubring := by
    refine (PolynomialRingsNs1888 G.K S.toSubring g (D.map G.O.subtype) hg
      (MatrixLinearNs660.core_arithmetic_prop_lem_2212 S _ h_step_hyp_47216) h_witt_eq_hyp).2 h_eq_hyp_1918 ?_
    intro p hp
    rw [Subalgebra.mem_toSubring]
    exact hex _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨p, hp, rfl⟩))
  obtain ⟨D₀, h_step_hyp_49940, h_step_hyp_53034, -, -⟩ := (MatrixLinearStruct158 G.K g (D.map G.O.subtype) h_witt_eq_hyp).2.2.2.2.2.2 S ιS h_inj_hyp_178
    (fun j w => ⟨⟨_, h_step_hyp_25786 j w⟩, rfl⟩)
  obtain ⟨Φ₀, h_step_hyp_60184⟩ := hT S ιS C₀ D₀ μ₀ h_inj_hyp_178
    (fun x hx => ⟨⟨x, hex x (Finset.mem_union_left _ (Finset.mem_union_left _ hx))⟩, rfl⟩)
    (MatrixLinearNs660.witt_subspace_eq_of_prime_lem_34 S _ h_step_hyp_47216) h_step_hyp_53678 h_step_hyp_49940 h_step_hyp_404 h_step_hyp_53034 hμ₀
  obtain ⟨r₀, hr₀, E, hE⟩ := reps G S h_step_hyp_13092
  have h_step_hyp_46676 : ∀ᶠ u in 𝓝[≠] (0 : ℂ), (∀ a ∈ t, E u (h_witt_hyp_12 a) = ρ (u ^ N) a) ∧ E u (coreArithmeticDef_2286 : S) = u := by
    refine Filter.Eventually.and ((Filter.eventually_all_finset t).2 fun a _ => ?_) ?_
    · refine MatrixLinearNs660.core_arithmetic_eventually_lem_92 ?_
      rw [← (hE (h_witt_hyp_12 a)).2.1]
      exact h_coeff_nat_deg_eq_hyp a
    · refine MatrixLinearNs660.core_arithmetic_eventually_lem_92 ?_
      rw [← (hE (coreArithmeticDef_2286 : S)).2.1]
      exact G.coord
  obtain ⟨r₁, hr₁, hr₁'⟩ := MatrixLinearNs660.core_arithmetic_exists_lem_386 h_step_hyp_46676
  have h_eq_hyp_322 : ∀ u ∈ ball (0 : ℂ) (min r₀ r₁) \ {0}, C₀.map (E u) = C.map (ρ (u ^ N)) := by
    intro u hu
    have hu' : u ∈ ball (0 : ℂ) r₁ \ {0} :=
      ⟨Metric.ball_subset_ball (min_le_right _ _) hu.1, hu.2⟩
    have hh : (E u).comp h_witt_hyp_12 = ρ (u ^ N) :=
      MatrixLinearNs660.core_arithmetic_eq_lem_20248 ht _ _ fun a ha => (hr₁' u hu').1 a ha
    simp only [C₀, MatrixLinearNs660.matrix_eq_lem_46, hh]
  have artin_galois_eq_lem_9628 : ∀ u ∈ ball (0 : ℂ) (min r₀ r₁) \ {0}, E u (coreArithmeticDef_2286 : S) = u := fun u hu =>
    (hr₁' u ⟨Metric.ball_subset_ball (min_le_right _ _) hu.1, hu.2⟩).2
  set r := min r₀ r₁
  have h_finrank_lt_hyp_28 : 0 < r := lt_min hr₀ hr₁
  have hball : ball (0 : ℂ) r ⊆ ball 0 r₀ := Metric.ball_subset_ball (min_le_left _ _)
  let h_abs_eq_hyp := fun u : ℂ => ((CoreArithmeticNs2082 S).2 μ₀).2 Φ₀ h_step_hyp_60184.1 |>.2.2.1 ℂ (E u)
  let C' : ℂ → CoreArithmeticNs2430 ℂ g := fun u => if u = 0 then D.map G.ev else D₀.map (E u)
  let Ψ : ℂ → ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩ := fun u => if u = 0 then AlgEquiv.refl else (h_abs_eq_hyp u).choose
  have h_step_hyp_30238 : D₀.card_le_of_prime_lem_16 = D.card_le_of_prime_lem_16 := congrArg CoreArithmeticNs2430.card_le_of_prime_lem_16 h_step_hyp_53034
  have h_step_hyp_41072 : ∀ j w, ((D₀.c j w : S) : G.K) = ((D.c j w : G.O) : G.K) := fun j w =>
    congrArg (fun K => CoreArithmeticNs2430.c K j w) h_step_hyp_53034
  refine ⟨C', ⟨hN, r, h_finrank_lt_hyp_28, ?_, ?_, Ψ, ?_, ?_⟩, by simp [C']⟩
  · intro j w
    have hmem : (D₀.c j w : S).1 ∈ G.O := by rw [h_step_hyp_41072]; exact (D.c j w).2
    refine (((hE (D₀.c j w)).2.2 hmem).mono hball).congr fun u _ => ?_
    by_cases hu : u = 0
    · subst hu
      simp only [C', ↓reduceIte, MatrixLinearNs660.core_arithmetic_eq_lem_19632, Function.update_self]
      exact congrArg G.ev (Subtype.ext (h_step_hyp_41072 j w).symm)
    · simp only [C', hu, ↓reduceIte, MatrixLinearNs660.core_arithmetic_eq_lem_19632, Function.update_of_ne hu]
  · intro u _
    by_cases hu : u = 0
    · subst hu
      simp only [C', ↓reduceIte]
      exact ⟨trivial, ((MatrixLinearStruct158 G.O g D hD).2.2.2.2.2.1 ℂ G.ev).1⟩
    · simp only [C', hu, ↓reduceIte]
      exact ⟨h_step_hyp_30238, ((MatrixLinearStruct158 S g D₀ h_step_hyp_49940).2.2.2.2.2.1 ℂ (E u)).1⟩
  · intro j l
    refine ((hE ((Φ₀ (C₀.f j)).coeff l)).1.continuousOn.mono
      (Set.sdiff_subset_sdiff_left hball)).congr fun u hu => ?_
    have hu0 : u ≠ 0 := hu.2
    simp only [Ψ, hu0, ↓reduceIte]
    rw [← h_eq_hyp_322 u hu]
    show ((h_abs_eq_hyp u).choose ((C₀.f j).map (E u))).coeff l = _
    rw [(h_abs_eq_hyp u).choose_spec.2]
    rfl
  · intro u hu
    have hu' : (u : ℂ) ∈ ball (0 : ℂ) r \ {0} := ⟨mem_ball_zero_iff.2 hu, u.ne_zero⟩
    have hspec := (h_abs_eq_hyp u).choose_spec
    have H := ((MatrixLinearStruct158 S g C₀ h_step_hyp_53678).2.2.2.2.2.1 ℂ (E u)).2.2.2.2 D₀ μ₀ Φ₀ (h_abs_eq_hyp u).choose h_step_hyp_49940 h_step_hyp_60184
      hspec.1 hspec.2
    have h_step_hyp_16730 : Units.map ((E u) : S →* ℂ) μ₀ = u ^ e := by
      have h1 : Units.map ((E u) : S →* ℂ) coreArithmeticDef_2286 = u := Units.ext (artin_galois_eq_lem_9628 u hu')
      simp only [μ₀, map_zpow, h1]
    simp only [Ψ, C', u.ne_zero, ↓reduceIte]
    generalize (h_abs_eq_hyp u).choose = h_step_hyp_61106 at H ⊢
    rw [h_step_hyp_16730, h_eq_hyp_322 u hu'] at H
    exact H

end Arithmetic2.MilnorWood.Genus.ArtinGaloisNs2220
