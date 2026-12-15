import Proofs.CoreArithmetic.GenusMatrixLinearLe
import Proofs.CoreArithmetic.CoreArithmeticNs1042ConvexMeasureStruct48

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs1042

open Genus.ArtinGaloisNs2220
open Genus.ArtinGaloisNs2220 Set Cone Genus
open scoped LaurentSeries

namespace CoreArithmeticNs520

open Filter Topology Metric

theorem matrix_eq_lem_46 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}
    (C : Genus.CoreArithmeticNs2430 R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [Genus.CoreArithmeticNs2430.map, Genus.CoreArithmeticNs2430.mk.injEq, true_and]
  funext j
  ext n
  simp

theorem artin_galois_eq_lem_9782 {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} (M : SchemesCurvesNs12 R g n)
    (ρ : R →+* R') (p : WittSubspaceNs16 n) : (M.map ρ).wittSubspaceDef_20 p = ρ (M.wittSubspaceDef_20 p) := by
  rcases p with p | q <;> rfl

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

theorem witt_subspace_eq_of_prime_lem_34 {K : Type} [Field K] [CharZero K] (S : Subalgebra ℚ K) (n : ℕ)
    (hn : n ≠ 0) : IsUnit (n : S) := by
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

theorem core_arithmetic_exists_lem_250 (G : CoreArithmeticNs3974) {R S : Type} [CommRing R] [CommRing S]
    (t : Finset R) (h_witt_hyp_12 : R →+* S) (ιS : S →+* G.K) (E : ℂ → S →+* ℂ) (ρ : ℂ → R →+* ℂ) (N : ℕ)
    (coreArithmeticDef_2286 : S) (hE : ∀ a, G.ι (ιS a) = (fun s => E s a : ℂ → ℂ))
    (h_coeff_nat_deg_eq_hyp : ∀ a, G.ι (ιS (h_witt_hyp_12 a)) = (fun s => ρ (s ^ N) a : ℂ → ℂ))
    (hs : G.ι (ιS coreArithmeticDef_2286) = (id : ℂ → ℂ)) :
    ∃ r > (0 : ℝ), ∀ u ∈ ball (0 : ℂ) r \ {0},
      (∀ a ∈ t, E u (h_witt_hyp_12 a) = ρ (u ^ N) a) ∧ E u coreArithmeticDef_2286 = u := by
  refine core_arithmetic_exists_lem_386 (Filter.Eventually.and
    ((Filter.eventually_all_finset t).2 fun a _ => ?_) ?_)
  · refine core_arithmetic_eventually_lem_92 ?_
    rw [← hE (h_witt_hyp_12 a)]
    exact h_coeff_nat_deg_eq_hyp a
  · refine core_arithmetic_eventually_lem_92 ?_
    rw [← hE coreArithmeticDef_2286]
    exact hs

end CoreArithmeticNs520

theorem CoreArithmeticNs520 : IsCoreArithmeticEqPred1364 := by
  intro mvpoly_poly_eventually_lem_40 G g n N e R _ _ _ M ρ ρ' D Φ hg hN hM h_coeff_nat_deg_eq_hyp hD h_exists_hyp_264 hiso
  classical
  have cells := mvpoly_poly_eventually_lem_40.cells
  have PolynomialRingsStruct220 := mvpoly_poly_eventually_lem_40.core_arithmetic_eq_lem_4442
  have MatrixLinearStruct158 := cells.core_arithmetic_eq_lem_24118.val_fld_5560
  have PolynomialRingsNs1888 := cells.core_arithmetic_eq_lem_24118.generate
  have CoreArithmeticNs2082 := cells.core_arithmetic_eq_lem_24118.val_fld_4804
  have h_step_hyp_47216 : small g ≠ 0 := Nat.factorial_ne_zero _
  have h_ne_zero_hyp_1494 := (MatrixLinearStruct158 G.O g D.toCoreArithmeticNs2430 hD.1).2.2.2.2.2.1 G.K G.O.subtype
  have h_witt_eq_hyp : (D.toCoreArithmeticNs2430.map G.O.subtype).CoreArithmeticModelNs := h_ne_zero_hyp_1494.1
  have h_eq_hyp_1918 : (D.toCoreArithmeticNs2430.map G.O.subtype).PolynomialRingsNs74 := h_ne_zero_hyp_1494.2.2.1 h_exists_hyp_264
  have h_step_hyp_19976 : (M.toCoreArithmeticNs2430.map ρ').CoreArithmeticModelNs := ((MatrixLinearStruct158 R g M.toCoreArithmeticNs2430 hM.1).2.2.2.2.2.1 G.K ρ').1
  obtain ⟨T, hT⟩ := mvpoly_poly_eventually_lem_40.val_fld_2966 G.K g (M.toCoreArithmeticNs2430.map ρ') (D.toCoreArithmeticNs2430.map G.O.subtype)
    (G.s ^ e) Φ hg hiso.1 h_eq_hyp_1918.1
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℚ R).FG)
  let extra : Finset G.K := T ∪ {(G.s : G.K), ((G.s⁻¹ : G.Kˣ) : G.K)} ∪
    (Genus.matrixLinearDef_1230 g).image (fun p => ((D.c p.1 p.2 : G.O) : G.K))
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
  let C₀ : Genus.CoreArithmeticNs2430 S g := M.toCoreArithmeticNs2430.map h_witt_hyp_12
  have h_step_hyp_53678 : C₀.CoreArithmeticModelNs := ((MatrixLinearStruct158 R g M.toCoreArithmeticNs2430 hM.1).2.2.2.2.2.1 S h_witt_hyp_12).1
  have h_step_hyp_404 : C₀.map ιS = M.toCoreArithmeticNs2430.map ρ' := by
    simp only [C₀, CoreArithmeticNs520.matrix_eq_lem_46, h_step_hyp_6338]
  have h_step_hyp_25786 : ∀ j w, (D.toCoreArithmeticNs2430.map G.O.subtype).c j w ∈ S.toSubring := by
    refine (PolynomialRingsNs1888 G.K S.toSubring g (D.toCoreArithmeticNs2430.map G.O.subtype) hg
      (CoreArithmeticNs520.core_arithmetic_prop_lem_2212 S _ h_step_hyp_47216) h_witt_eq_hyp).2 h_eq_hyp_1918 ?_
    intro p hp
    rw [Subalgebra.mem_toSubring]
    exact hex _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨p, hp, rfl⟩))
  obtain ⟨h_step_hyp_58918, h_step_hyp_49940, h_step_hyp_53034, -, -⟩ :=
    (MatrixLinearStruct158 G.K g (D.toCoreArithmeticNs2430.map G.O.subtype) h_witt_eq_hyp).2.2.2.2.2.2 S ιS h_inj_hyp_178
      (fun j w => ⟨⟨_, h_step_hyp_25786 j w⟩, rfl⟩)
  obtain ⟨Φ₀, h_step_hyp_60184⟩ := hT S ιS C₀ h_step_hyp_58918 μ₀ h_inj_hyp_178
    (fun x hx => ⟨⟨x, hex x (Finset.mem_union_left _ (Finset.mem_union_left _ hx))⟩, rfl⟩)
    (CoreArithmeticNs520.witt_subspace_eq_of_prime_lem_34 S _ h_step_hyp_47216) h_step_hyp_53678 h_step_hyp_49940 h_step_hyp_404 h_step_hyp_53034 hμ₀
  obtain ⟨Φ', h_step_hyp_19742, h_step_hyp_44736⟩ := (((CoreArithmeticNs2082 S).2 μ₀).2 Φ₀ h_step_hyp_60184.1).2.2.1 G.K ιS
  have h_eq_hyp_5566 : Units.map (ιS : S →* G.K) μ₀ = G.s ^ e := Units.ext hμ₀
  have h_eq_hyp_8434 : (M.toCoreArithmeticNs2430.map ρ').MatrixLinearNs62 (D.toCoreArithmeticNs2430.map G.O.subtype) (G.s ^ e) Φ' := by
    have H := ((MatrixLinearStruct158 S g C₀ h_step_hyp_53678).2.2.2.2.2.1 G.K ιS).2.2.2.2 h_step_hyp_58918 μ₀ Φ₀ Φ' h_step_hyp_49940 h_step_hyp_60184 h_step_hyp_19742 h_step_hyp_44736
    rw [h_step_hyp_404, h_step_hyp_53034, h_eq_hyp_5566] at H
    exact H
  have h_step_hyp_4870 : Φ' = Φ := (cells.val_fld_5428 G.K g (M.toCoreArithmeticNs2430.map ρ') (G.s ^ e) h_step_hyp_19976).1 _ Φ' Φ hg
    (Nat.cast_ne_zero.2 h_step_hyp_47216) h_eq_hyp_8434 hiso.1
  have matrix_linear_exists_lem_288 : ∀ i, ∃! p' : ℕ → S, CoreArithmeticNs2162.IsWittSubspacePropPred52 h_step_hyp_58918 p' ∧
      ∀ j, (h_witt_hyp_12 ∘ M.val i) j = CoreArithmeticNs2162.value_2 p' (Φ₀ (C₀.f j)) := by
    intro i
    have hp := (((PolynomialRingsStruct220 R g M.toCoreArithmeticNs2430 hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.1 S h_witt_hyp_12).1
    exact (((PolynomialRingsStruct220 S g C₀ h_step_hyp_53678).2 (h_witt_hyp_12 ∘ M.val i) hp).2.2.2.2.2 h_step_hyp_58918 μ₀ Φ₀ h_step_hyp_49940 h_step_hyp_60184).1
  choose coreArithmeticDef_584 h_step_hyp_45388 _ using matrix_linear_exists_lem_288
  let D₀ : SchemesCurvesNs12 S g n := ⟨h_step_hyp_58918, coreArithmeticDef_584⟩
  have h_step_hyp_30842 : ∀ i, ιS ∘ coreArithmeticDef_584 i = G.O.subtype ∘ D.val i := by
    intro i
    have h_nat_deg_eq_hyp_32 := (((PolynomialRingsStruct220 R g M.toCoreArithmeticNs2430 hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.1 G.K ρ').1
    have hU := (((PolynomialRingsStruct220 G.K g (M.toCoreArithmeticNs2430.map ρ') h_step_hyp_19976).2 (ρ' ∘ M.val i) h_nat_deg_eq_hyp_32).2.2.2.2.2
      (D.toCoreArithmeticNs2430.map G.O.subtype) (G.s ^ e) Φ h_witt_eq_hyp hiso.1).1
    refine hU.unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · have h := (((PolynomialRingsStruct220 S g h_step_hyp_58918 h_step_hyp_49940).2 (coreArithmeticDef_584 i) (h_step_hyp_45388 i).1).2.2.2.2.1 G.K ιS).1
      rwa [h_step_hyp_53034] at h
    · intro j
      have h1 := (h_step_hyp_45388 i).2 j
      have h2 := (((PolynomialRingsStruct220 S g h_step_hyp_58918 h_step_hyp_49940).2 (coreArithmeticDef_584 i) (h_step_hyp_45388 i).1).2.2.2.2.1 G.K ιS).2 (Φ₀ (C₀.f j))
      rw [← h_step_hyp_4870, ← h_step_hyp_404]
      show ρ' (M.val i j) = CoreArithmeticNs2162.value_2 (ιS ∘ coreArithmeticDef_584 i) (Φ' ((C₀.f j).map ιS))
      rw [h_step_hyp_44736, h2, ← h1]
      rfl
    · exact (((PolynomialRingsStruct220 G.O g D.toCoreArithmeticNs2430 hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.1 G.K G.O.subtype).1
    · exact hiso.2 i
  have h_step_hyp_1538 : ∀ p, ((D₀.wittSubspaceDef_20 p : S) : G.K) = ((D.wittSubspaceDef_20 p : G.O) : G.K) := by
    intro p
    rcases p with ⟨j, w⟩ | ⟨i, j⟩
    · exact congrArg (fun K => Genus.CoreArithmeticNs2430.c K j w) h_step_hyp_53034
    · exact congrFun (h_step_hyp_30842 i) j
  obtain ⟨r₀, hr₀, E, hE⟩ := mvpoly_poly_eventually_lem_40.val_fld_4072 G S h_step_hyp_13092
  obtain ⟨r₁, hr₁, hr₁'⟩ := CoreArithmeticNs520.core_arithmetic_exists_lem_250 G t h_witt_hyp_12 ιS E ρ N (coreArithmeticDef_2286 : S)
    (fun a => (hE a).2.1) (fun a => h_coeff_nat_deg_eq_hyp a) G.coord
  set r := min r₀ r₁
  have h_finrank_lt_hyp_28 : 0 < r := lt_min hr₀ hr₁
  have hball : Metric.ball (0 : ℂ) r ⊆ Metric.ball 0 r₀ :=
    Metric.ball_subset_ball (min_le_left _ _)
  have h_log_height_hyp_38 : ∀ u ∈ Metric.ball (0 : ℂ) r \ {0}, (E u).comp h_witt_hyp_12 = ρ (u ^ N) := by
    intro u hu
    have hu' : u ∈ Metric.ball (0 : ℂ) r₁ \ {0} :=
      ⟨Metric.ball_subset_ball (min_le_right _ _) hu.1, hu.2⟩
    exact CoreArithmeticNs520.core_arithmetic_eq_lem_20248 ht _ _ fun a ha => (hr₁' u hu').1 a ha
  have h_eq_hyp_322 : ∀ u ∈ Metric.ball (0 : ℂ) r \ {0}, C₀.map (E u) = M.toCoreArithmeticNs2430.map (ρ (u ^ N)) := by
    intro u hu
    simp only [C₀, CoreArithmeticNs520.matrix_eq_lem_46, h_log_height_hyp_38 u hu]
  have artin_galois_eq_lem_9628 : ∀ u ∈ Metric.ball (0 : ℂ) r \ {0}, E u (coreArithmeticDef_2286 : S) = u := fun u hu =>
    (hr₁' u ⟨Metric.ball_subset_ball (min_le_right _ _) hu.1, hu.2⟩).2
  let h_abs_eq_hyp := fun u : ℂ => ((CoreArithmeticNs2082 S).2 μ₀).2 Φ₀ h_step_hyp_60184.1 |>.2.2.1 ℂ (E u)
  let M' : ℂ → SchemesCurvesNs12 ℂ g n := fun u => if u = 0 then D.map G.ev else D₀.map (E u)
  let Ψ : ℂ → ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩ := fun u => if u = 0 then AlgEquiv.refl else (h_abs_eq_hyp u).choose
  have h_step_hyp_30238 : h_step_hyp_58918.card_le_of_prime_lem_16 = D.card_le_of_prime_lem_16 := congrArg Genus.CoreArithmeticNs2430.card_le_of_prime_lem_16 h_step_hyp_53034
  refine ⟨M', ⟨hN, r, h_finrank_lt_hyp_28, ?_, ?_, Ψ, ?_, ?_⟩, by simp [M']⟩
  · intro p
    have hmem : (D₀.wittSubspaceDef_20 p : S).1 ∈ G.O := by rw [h_step_hyp_1538]; exact (D.wittSubspaceDef_20 p).2
    refine (((hE (D₀.wittSubspaceDef_20 p)).2.2 hmem).mono hball).congr fun u _ => ?_
    by_cases hu : u = 0
    · subst hu
      simp only [M', ↓reduceIte, CoreArithmeticNs520.artin_galois_eq_lem_9782, Function.update_self]
      exact congrArg G.ev (Subtype.ext (h_step_hyp_1538 p).symm)
    · simp only [M', hu, ↓reduceIte, CoreArithmeticNs520.artin_galois_eq_lem_9782, Function.update_of_ne hu]
  · intro u _
    by_cases hu : u = 0
    · subst hu
      simp only [M', ↓reduceIte]
      refine ⟨trivial, ((MatrixLinearStruct158 G.O g D.toCoreArithmeticNs2430 hD.1).2.2.2.2.2.1 ℂ G.ev).1, fun i => ?_⟩
      exact (((PolynomialRingsStruct220 G.O g D.toCoreArithmeticNs2430 hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.1 ℂ G.ev).1
    · simp only [M', hu, ↓reduceIte]
      refine ⟨h_step_hyp_30238, ((MatrixLinearStruct158 S g h_step_hyp_58918 h_step_hyp_49940).2.2.2.2.2.1 ℂ (E u)).1, fun i => ?_⟩
      exact (((PolynomialRingsStruct220 S g h_step_hyp_58918 h_step_hyp_49940).2 (coreArithmeticDef_584 i) (h_step_hyp_45388 i).1).2.2.2.2.1 ℂ (E u)).1
  · intro j l
    refine ((hE ((Φ₀ (C₀.f j)).coeff l)).1.continuousOn.mono
      (Set.sdiff_subset_sdiff_left hball)).congr fun u hu => ?_
    have hu0 : u ≠ 0 := hu.2
    simp only [Ψ, hu0, ↓reduceIte]
    show ((h_abs_eq_hyp u).choose ((M.toCoreArithmeticNs2430.map (ρ (u ^ N))).f j)).coeff l = _
    rw [← h_eq_hyp_322 u hu]
    show ((h_abs_eq_hyp u).choose ((C₀.f j).map (E u))).coeff l = _
    rw [(h_abs_eq_hyp u).choose_spec.2]
    rfl
  · intro u hu
    have hu' : (u : ℂ) ∈ Metric.ball (0 : ℂ) r \ {0} := ⟨mem_ball_zero_iff.2 hu, u.ne_zero⟩
    have hspec := (h_abs_eq_hyp u).choose_spec
    have H := ((MatrixLinearStruct158 S g C₀ h_step_hyp_53678).2.2.2.2.2.1 ℂ (E u)).2.2.2.2 h_step_hyp_58918 μ₀ Φ₀ (h_abs_eq_hyp u).choose h_step_hyp_49940 h_step_hyp_60184
      hspec.1 hspec.2
    have zmodDef_48 : ∀ i j, ρ ((u : ℂ) ^ N) (M.val i j) =
        CoreArithmeticNs2162.value_2 (E u ∘ coreArithmeticDef_584 i) ((h_abs_eq_hyp u).choose ((C₀.f j).map (E u))) := by
      intro i j
      have h1 := (h_step_hyp_45388 i).2 j
      have h2 := (((PolynomialRingsStruct220 S g h_step_hyp_58918 h_step_hyp_49940).2 (coreArithmeticDef_584 i) (h_step_hyp_45388 i).1).2.2.2.2.1 ℂ (E u)).2 (Φ₀ (C₀.f j))
      rw [hspec.2, h2, ← h1, ← h_log_height_hyp_38 u hu']
      rfl
    have h_step_hyp_16730 : Units.map ((E u) : S →* ℂ) μ₀ = u ^ e := by
      have h1 : Units.map ((E u) : S →* ℂ) coreArithmeticDef_2286 = u := Units.ext (artin_galois_eq_lem_9628 u hu')
      simp only [μ₀, map_zpow, h1]
    simp only [Ψ, M', u.ne_zero, ↓reduceIte]
    generalize (h_abs_eq_hyp u).choose = h_step_hyp_61106 at H zmodDef_48 ⊢
    rw [h_step_hyp_16730, h_eq_hyp_322 u hu'] at H
    refine ⟨H, fun i j => ?_⟩
    show ρ ((u : ℂ) ^ N) (M.val i j) =
      CoreArithmeticNs2162.value_2 (E u ∘ coreArithmeticDef_584 i) (h_step_hyp_61106 ((M.toCoreArithmeticNs2430.map (ρ ((u : ℂ) ^ N))).f j))
    rw [← h_eq_hyp_322 u hu']
    exact zmodDef_48 i j

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs1042
