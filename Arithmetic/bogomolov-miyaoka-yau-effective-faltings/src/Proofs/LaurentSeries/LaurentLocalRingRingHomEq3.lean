import Proofs.LaurentSeries.LaurentAlgHomSubalgebraEq
import Proofs.General.AuxLemmas773

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs4853

open AuxNs204 (AuxNs66)
open AuxNs5779 (polyComplexEventuallyDef_2 complexAnalyticEventuallyDef_20)
open AuxNs204 (AuxNs66)
open AuxNs5779 (polyComplexEventuallyDef_2 complexAnalyticEventuallyDef_20)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace AuxNs1713

theorem aux_eq_lem_195 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}
    (C : AuxStruct209 R g) (ρ : R →+* R') (σ : R' →+* R'') : (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [AuxStruct209.map, AuxStruct209.mk.injEq, true_and]
  funext j
  ext n
  simp

theorem eq_of_ring_hom_lem_345 {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (C : AuxStruct209 R g) (ρ : R →+* R')
    (j : ℕ) (w : ℤ) : (C.map ρ).c j w = ρ (C.c j w) := rfl

theorem of_subalgebra_lem_39 {K : Type} [Field K] [CharZero K] (S : Subalgebra ℚ K) (n : ℕ)
    (hn : n ≠ 0) : IsUnit (n : S.toSubring) := by
  have hK : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hmem : (n : K)⁻¹ ∈ S.toSubring := by
    rw [Subalgebra.mem_toSubring]
    have h : (n : K)⁻¹ = algebraMap ℚ K ((n : ℚ)⁻¹) := by simp
    rw [h]
    exact S.algebraMap_mem _
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  simp [hK]

theorem aux_lem_8673 {K : Type} [Field K] [CharZero K] (S : Subalgebra ℚ K) (n : ℕ) (hn : n ≠ 0) :
    IsUnit (n : S) := by
  have h := (Ne.isUnit (Nat.cast_ne_zero.2 hn : (n : ℚ) ≠ 0)).map (algebraMap ℚ S)
  simpa using h

theorem complex_eventually_ne_lem_7 {f h : ℂ → ℂ}
    (H : (f : Germ (𝓝[≠] (0 : ℂ)) ℂ) = (h : Germ (𝓝[≠] (0 : ℂ)) ℂ)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), f t = h t :=
  Filter.Germ.coe_eq.1 H

theorem complex_dist_mem_of_eventually_lem_2 {p : ℂ → Prop} (H : ∀ᶠ t in 𝓝[≠] (0 : ℂ), p t) :
    ∃ r > (0 : ℝ), ∀ t ∈ ball (0 : ℂ) r \ {0}, p t := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 H)
  exact ⟨r, hr, fun t ht => h t ht.1 ht.2⟩

theorem eq_of_ring_hom_lem_354 {R B : Type} [CommRing R] [Algebra ℚ R] [CommRing B] [Algebra ℚ B]
    {t : Set R} (ht : Algebra.adjoin ℚ t = ⊤) (φ₁ φ₂ : R →+* B) (h : ∀ a ∈ t, φ₁ a = φ₂ a) :
    φ₁ = φ₂ := by
  have H := AlgHom.ext_of_adjoin_eq_top ht (φ₁ := φ₁.toRatAlgHom) (φ₂ := φ₂.toRatAlgHom) h
  ext x
  exact DFunLike.congr_fun H x

end AuxNs1713

theorem AuxNs1713 : auxDef_8938 := by
  intro cells aux_sym_5543 reps descend G g N e R _ _ _ C ρ ρ' D Φ hg hN hC h_step_7740 hD h_step_30864 hiso
  classical
  have aux_sym_4553 := cells.aux_sym_10313.aux_sym_9134
  have aux_sym_8992 := cells.aux_sym_10313.generate
  have aux_sym_5538 := cells.aux_sym_10313.aux_sym_7914
  have h_step_41736 : small g ≠ 0 := Nat.factorial_ne_zero _
  have h_step_41128 := (aux_sym_4553 G.O g D hD).2.2.2.2.2.1 G.K G.O.subtype
  have h_step_16664 : (D.map G.O.subtype).AuxNs91 := h_step_41128.1
  have h_step_10897 : (D.map G.O.subtype).AuxNs285 := h_step_41128.2.2.1 h_step_30864
  obtain ⟨T, hT⟩ := descend G.K g (C.map ρ') (D.map G.O.subtype) (G.s ^ e) Φ hg hiso h_step_10897.1
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℚ R).FG)
  let extra : Finset G.K := T ∪ {(G.s : G.K), ((G.s⁻¹ : G.Kˣ) : G.K)} ∪
    (aux_sym_8337 g).image (fun p => ((D.c p.1 p.2 : G.O) : G.K))
  let S : Subalgebra ℚ G.K := (⊤ : Subalgebra ℚ R).map ρ'.toRatAlgHom ⊔
    Algebra.adjoin ℚ (extra : Set G.K)
  have h_step_11539 : S.FG := (Subalgebra.FG.map _ ⟨t, ht⟩).sup (Subalgebra.fg_adjoin_finset _)
  have h_step_42511 : ∀ a, ρ' a ∈ S := fun a =>
    (le_sup_left : _ ≤ S) (Subalgebra.mem_map.2 ⟨a, Algebra.mem_top, rfl⟩)
  have hex : ∀ x ∈ extra, x ∈ S := fun x hx =>
    (le_sup_right : _ ≤ S) (Algebra.subset_adjoin (Finset.mem_coe.2 hx))
  have hsS : (G.s : G.K) ∈ S := hex _ (by simp [extra])
  have h_step_46303 : ((G.s⁻¹ : G.Kˣ) : G.K) ∈ S := hex _ (by simp [extra])
  let ιS : S →+* G.K := (S.val : S →+* G.K)
  have h_step_30372 : Function.Injective ιS := Subtype.val_injective
  let h_step_36315 : R →+* S := ρ'.codRestrict S h_step_42511
  have h_step_5537 : ιS.comp h_step_36315 = ρ' := by ext x; rfl
  let aux_sym_8567 : Sˣ := ⟨⟨G.s, hsS⟩, ⟨_, h_step_46303⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩
  let μ₀ : Sˣ := aux_sym_8567 ^ e
  have h_step_30196 : Units.map (ιS : S →* G.K) aux_sym_8567 = G.s := Units.ext rfl
  have hμ₀ : ιS (μ₀ : S) = ((G.s ^ e : G.Kˣ) : G.K) := by
    rw [← h_step_30196, ← map_zpow]
    rfl
  let C₀ : AuxStruct209 S g := C.map h_step_36315
  have h_step_47506 : C₀.AuxNs91 := ((aux_sym_4553 R g C hC).2.2.2.2.2.1 S h_step_36315).1
  have h_step_315 : C₀.map ιS = C.map ρ' := by
    simp only [C₀, AuxNs1713.aux_eq_lem_195, h_step_5537]
  have h_step_22795 : ∀ j w, (D.map G.O.subtype).c j w ∈ S.toSubring := by
    refine (aux_sym_8992 G.K S.toSubring g (D.map G.O.subtype) hg
      (AuxNs1713.of_subalgebra_lem_39 S _ h_step_41736) h_step_16664).2 h_step_10897 ?_
    intro p hp
    rw [Subalgebra.mem_toSubring]
    exact hex _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨p, hp, rfl⟩))
  obtain ⟨D₀, h_step_44193, h_step_46945, -, -⟩ := (aux_sym_4553 G.K g (D.map G.O.subtype) h_step_16664).2.2.2.2.2.2 S ιS h_step_30372
    (fun j w => ⟨⟨_, h_step_22795 j w⟩, rfl⟩)
  obtain ⟨Φ₀, h_step_53276⟩ := hT S ιS C₀ D₀ μ₀ h_step_30372
    (fun x hx => ⟨⟨x, hex x (Finset.mem_union_left _ (Finset.mem_union_left _ hx))⟩, rfl⟩)
    (AuxNs1713.aux_lem_8673 S _ h_step_41736) h_step_47506 h_step_44193 h_step_315 h_step_46945 hμ₀
  obtain ⟨r₀, hr₀, E, hE⟩ := reps G S h_step_11539
  have h_step_41252 : ∀ᶠ u in 𝓝[≠] (0 : ℂ), (∀ a ∈ t, E u (h_step_36315 a) = ρ (u ^ N) a) ∧ E u (aux_sym_8567 : S) = u := by
    refine Filter.Eventually.and ((Filter.eventually_all_finset t).2 fun a _ => ?_) ?_
    · refine AuxNs1713.complex_eventually_ne_lem_7 ?_
      rw [← (hE (h_step_36315 a)).2.1]
      exact h_step_7740 a
    · refine AuxNs1713.complex_eventually_ne_lem_7 ?_
      rw [← (hE (aux_sym_8567 : S)).2.1]
      exact G.coord
  obtain ⟨r₁, hr₁, hr₁'⟩ := AuxNs1713.complex_dist_mem_of_eventually_lem_2 h_step_41252
  have h_step_2030 : ∀ u ∈ ball (0 : ℂ) (min r₀ r₁) \ {0}, C₀.map (E u) = C.map (ρ (u ^ N)) := by
    intro u hu
    have hu' : u ∈ ball (0 : ℂ) r₁ \ {0} :=
      ⟨Metric.ball_subset_ball (min_le_right _ _) hu.1, hu.2⟩
    have hh : (E u).comp h_step_36315 = ρ (u ^ N) :=
      AuxNs1713.eq_of_ring_hom_lem_354 ht _ _ fun a ha => (hr₁' u hu').1 a ha
    simp only [C₀, AuxNs1713.aux_eq_lem_195, hh]
  have aux_sym_10045 : ∀ u ∈ ball (0 : ℂ) (min r₀ r₁) \ {0}, E u (aux_sym_8567 : S) = u := fun u hu =>
    (hr₁' u ⟨Metric.ball_subset_ball (min_le_right _ _) hu.1, hu.2⟩).2
  set r := min r₀ r₁
  have h_step_54435 : 0 < r := lt_min hr₀ hr₁
  have hball : ball (0 : ℂ) r ⊆ ball 0 r₀ := Metric.ball_subset_ball (min_le_left _ _)
  let h_step_2012 := fun u : ℂ => ((aux_sym_5538 S).2 μ₀).2 Φ₀ h_step_53276.1 |>.2.2.1 ℂ (E u)
  let C' : ℂ → AuxStruct209 ℂ g := fun u => if u = 0 then D.map G.ev else D₀.map (E u)
  let Ψ : ℂ → ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩ := fun u => if u = 0 then AlgEquiv.refl else (h_step_2012 u).choose
  have h_step_26686 : D₀.aux_sym_7455 = D.aux_sym_7455 := congrArg AuxStruct209.aux_sym_7455 h_step_46945
  have h_step_36264 : ∀ j w, ((D₀.c j w : S) : G.K) = ((D.c j w : G.O) : G.K) := fun j w =>
    congrArg (fun K => AuxStruct209.c K j w) h_step_46945
  refine ⟨C', ⟨hN, r, h_step_54435, ?_, ?_, Ψ, ?_, ?_⟩, by simp [C']⟩
  · intro j w
    have hmem : (D₀.c j w : S).1 ∈ G.O := by rw [h_step_36264]; exact (D.c j w).2
    refine (((hE (D₀.c j w)).2.2 hmem).mono hball).congr fun u _ => ?_
    by_cases hu : u = 0
    · subst hu
      simp only [C', ↓reduceIte, AuxNs1713.eq_of_ring_hom_lem_345, Function.update_self]
      exact congrArg G.ev (Subtype.ext (h_step_36264 j w).symm)
    · simp only [C', hu, ↓reduceIte, AuxNs1713.eq_of_ring_hom_lem_345, Function.update_of_ne hu]
  · intro u _
    by_cases hu : u = 0
    · subst hu
      simp only [C', ↓reduceIte]
      exact ⟨trivial, ((aux_sym_4553 G.O g D hD).2.2.2.2.2.1 ℂ G.ev).1⟩
    · simp only [C', hu, ↓reduceIte]
      exact ⟨h_step_26686, ((aux_sym_4553 S g D₀ h_step_44193).2.2.2.2.2.1 ℂ (E u)).1⟩
  · intro j l
    refine ((hE ((Φ₀ (C₀.f j)).coeff l)).1.continuousOn.mono
      (Set.sdiff_subset_sdiff_left hball)).congr fun u hu => ?_
    have hu0 : u ≠ 0 := hu.2
    simp only [Ψ, hu0, ↓reduceIte]
    rw [← h_step_2030 u hu]
    show ((h_step_2012 u).choose ((C₀.f j).map (E u))).coeff l = _
    rw [(h_step_2012 u).choose_spec.2]
    rfl
  · intro u hu
    have hu' : (u : ℂ) ∈ ball (0 : ℂ) r \ {0} := ⟨mem_ball_zero_iff.2 hu, u.ne_zero⟩
    have hspec := (h_step_2012 u).choose_spec
    have H := ((aux_sym_4553 S g C₀ h_step_47506).2.2.2.2.2.1 ℂ (E u)).2.2.2.2 D₀ μ₀ Φ₀ (h_step_2012 u).choose h_step_44193 h_step_53276
      hspec.1 hspec.2
    have h_step_14736 : Units.map ((E u) : S →* ℂ) μ₀ = u ^ e := by
      have h1 : Units.map ((E u) : S →* ℂ) aux_sym_8567 = u := Units.ext (aux_sym_10045 u hu')
      simp only [μ₀, map_zpow, h1]
    simp only [Ψ, C', u.ne_zero, ↓reduceIte]
    generalize (h_step_2012 u).choose = h_step_54065 at H ⊢
    rw [h_step_14736, h_step_2030 u hu'] at H
    exact H

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs4853
