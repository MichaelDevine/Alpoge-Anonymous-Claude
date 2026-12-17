import Proofs.LaurentSeries.LaurentAlgHomSubalgebraEq
import Proofs.General.AuxDefs45

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs1907

open AuxNs3968.AuxNs4853
open AuxNs3968.AuxNs4853 Set Cone AuxNs3968
open scoped LaurentSeries

namespace AuxNs999

open Filter Topology Metric

theorem aux_eq_lem_195 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}
    (C : AuxNs3968.AuxStruct209 R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [AuxNs3968.AuxStruct209.map, AuxNs3968.AuxStruct209.mk.injEq, true_and]
  funext j
  ext n
  simp

theorem eq_of_ring_hom_lem_424 {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} (M : aux_sym_126 R g n)
    (ρ : R →+* R') (p : AuxNs73 n) : (M.map ρ).aux_sym_201 p = ρ (M.aux_sym_201 p) := by
  rcases p with p | q <;> rfl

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

theorem aux_lem_8673 {K : Type} [Field K] [CharZero K] (S : Subalgebra ℚ K) (n : ℕ)
    (hn : n ≠ 0) : IsUnit (n : S) := by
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

theorem complex_dist_eq_of_ring_hom_lem (G : AuxNs6829) {R S : Type} [CommRing R] [CommRing S]
    (t : Finset R) (h_step_36315 : R →+* S) (ιS : S →+* G.K) (E : ℂ → S →+* ℂ) (ρ : ℂ → R →+* ℂ) (N : ℕ)
    (aux_sym_8567 : S) (hE : ∀ a, G.ι (ιS a) = (fun s => E s a : ℂ → ℂ))
    (h_step_7740 : ∀ a, G.ι (ιS (h_step_36315 a)) = (fun s => ρ (s ^ N) a : ℂ → ℂ))
    (hs : G.ι (ιS aux_sym_8567) = (id : ℂ → ℂ)) :
    ∃ r > (0 : ℝ), ∀ u ∈ ball (0 : ℂ) r \ {0},
      (∀ a ∈ t, E u (h_step_36315 a) = ρ (u ^ N) a) ∧ E u aux_sym_8567 = u := by
  refine complex_dist_mem_of_eventually_lem_2 (Filter.Eventually.and
    ((Filter.eventually_all_finset t).2 fun a _ => ?_) ?_)
  · refine complex_eventually_ne_lem_7 ?_
    rw [← hE (h_step_36315 a)]
    exact h_step_7740 a
  · refine complex_eventually_ne_lem_7 ?_
    rw [← hE aux_sym_8567]
    exact hs

end AuxNs999

theorem AuxNs999 : auxDef_6396 := by
  intro aux_sym_7778 G g n N e R _ _ _ M ρ ρ' D Φ hg hN hM h_step_7740 hD h_step_30864 hiso
  classical
  have cells := aux_sym_7778.cells
  have aux_sym_5374 := aux_sym_7778.aux_sym_2087
  have aux_sym_4553 := cells.aux_sym_10313.aux_sym_9134
  have aux_sym_8992 := cells.aux_sym_10313.generate
  have aux_sym_5538 := cells.aux_sym_10313.aux_sym_7914
  have h_step_41736 : small g ≠ 0 := Nat.factorial_ne_zero _
  have h_step_41128 := (aux_sym_4553 G.O g D.toAuxStruct209 hD.1).2.2.2.2.2.1 G.K G.O.subtype
  have h_step_16664 : (D.toAuxStruct209.map G.O.subtype).AuxNs91 := h_step_41128.1
  have h_step_10897 : (D.toAuxStruct209.map G.O.subtype).AuxNs285 := h_step_41128.2.2.1 h_step_30864
  have h_step_17673 : (M.toAuxStruct209.map ρ').AuxNs91 := ((aux_sym_4553 R g M.toAuxStruct209 hM.1).2.2.2.2.2.1 G.K ρ').1
  obtain ⟨T, hT⟩ := aux_sym_7778.aux_sym_5007 G.K g (M.toAuxStruct209.map ρ') (D.toAuxStruct209.map G.O.subtype)
    (G.s ^ e) Φ hg hiso.1 h_step_10897.1
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℚ R).FG)
  let extra : Finset G.K := T ∪ {(G.s : G.K), ((G.s⁻¹ : G.Kˣ) : G.K)} ∪
    (AuxNs3968.aux_sym_8337 g).image (fun p => ((D.c p.1 p.2 : G.O) : G.K))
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
  let C₀ : AuxNs3968.AuxStruct209 S g := M.toAuxStruct209.map h_step_36315
  have h_step_47506 : C₀.AuxNs91 := ((aux_sym_4553 R g M.toAuxStruct209 hM.1).2.2.2.2.2.1 S h_step_36315).1
  have h_step_315 : C₀.map ιS = M.toAuxStruct209.map ρ' := by
    simp only [C₀, AuxNs999.aux_eq_lem_195, h_step_5537]
  have h_step_22795 : ∀ j w, (D.toAuxStruct209.map G.O.subtype).c j w ∈ S.toSubring := by
    refine (aux_sym_8992 G.K S.toSubring g (D.toAuxStruct209.map G.O.subtype) hg
      (AuxNs999.of_subalgebra_lem_39 S _ h_step_41736) h_step_16664).2 h_step_10897 ?_
    intro p hp
    rw [Subalgebra.mem_toSubring]
    exact hex _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨p, hp, rfl⟩))
  obtain ⟨h_step_52153, h_step_44193, h_step_46945, -, -⟩ :=
    (aux_sym_4553 G.K g (D.toAuxStruct209.map G.O.subtype) h_step_16664).2.2.2.2.2.2 S ιS h_step_30372
      (fun j w => ⟨⟨_, h_step_22795 j w⟩, rfl⟩)
  obtain ⟨Φ₀, h_step_53276⟩ := hT S ιS C₀ h_step_52153 μ₀ h_step_30372
    (fun x hx => ⟨⟨x, hex x (Finset.mem_union_left _ (Finset.mem_union_left _ hx))⟩, rfl⟩)
    (AuxNs999.aux_lem_8673 S _ h_step_41736) h_step_47506 h_step_44193 h_step_315 h_step_46945 hμ₀
  obtain ⟨Φ', h_step_17480, h_step_39496⟩ := (((aux_sym_5538 S).2 μ₀).2 Φ₀ h_step_53276.1).2.2.1 G.K ιS
  have h_step_32040 : Units.map (ιS : S →* G.K) μ₀ = G.s ^ e := Units.ext hμ₀
  have h_step_48245 : (M.toAuxStruct209.map ρ').AuxNs199 (D.toAuxStruct209.map G.O.subtype) (G.s ^ e) Φ' := by
    have H := ((aux_sym_4553 S g C₀ h_step_47506).2.2.2.2.2.1 G.K ιS).2.2.2.2 h_step_52153 μ₀ Φ₀ Φ' h_step_44193 h_step_53276 h_step_17480 h_step_39496
    rw [h_step_315, h_step_46945, h_step_32040] at H
    exact H
  have h_step_4284 : Φ' = Φ := (cells.aux_sym_8896 G.K g (M.toAuxStruct209.map ρ') (G.s ^ e) h_step_17673).1 _ Φ' Φ hg
    (Nat.cast_ne_zero.2 h_step_41736) h_step_48245 hiso.1
  have aux_sym_2202 : ∀ i, ∃! p' : ℕ → S, AuxNs3697.aux_decl_954 h_step_52153 p' ∧
      ∀ j, (h_step_36315 ∘ M.val i) j = AuxNs3697.aux_sym_42 p' (Φ₀ (C₀.f j)) := by
    intro i
    have hp := (((aux_sym_5374 R g M.toAuxStruct209 hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.1 S h_step_36315).1
    exact (((aux_sym_5374 S g C₀ h_step_47506).2 (h_step_36315 ∘ M.val i) hp).2.2.2.2.2 h_step_52153 μ₀ Φ₀ h_step_44193 h_step_53276).1
  choose aux_sym_2167 h_step_40064 _ using aux_sym_2202
  let D₀ : aux_sym_126 S g n := ⟨h_step_52153, aux_sym_2167⟩
  have h_step_27226 : ∀ i, ιS ∘ aux_sym_2167 i = G.O.subtype ∘ D.val i := by
    intro i
    have h_step_48447 := (((aux_sym_5374 R g M.toAuxStruct209 hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.1 G.K ρ').1
    have hU := (((aux_sym_5374 G.K g (M.toAuxStruct209.map ρ') h_step_17673).2 (ρ' ∘ M.val i) h_step_48447).2.2.2.2.2
      (D.toAuxStruct209.map G.O.subtype) (G.s ^ e) Φ h_step_16664 hiso.1).1
    refine hU.unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · have h := (((aux_sym_5374 S g h_step_52153 h_step_44193).2 (aux_sym_2167 i) (h_step_40064 i).1).2.2.2.2.1 G.K ιS).1
      rwa [h_step_46945] at h
    · intro j
      have h1 := (h_step_40064 i).2 j
      have h2 := (((aux_sym_5374 S g h_step_52153 h_step_44193).2 (aux_sym_2167 i) (h_step_40064 i).1).2.2.2.2.1 G.K ιS).2 (Φ₀ (C₀.f j))
      rw [← h_step_4284, ← h_step_315]
      show ρ' (M.val i j) = AuxNs3697.aux_sym_42 (ιS ∘ aux_sym_2167 i) (Φ' ((C₀.f j).map ιS))
      rw [h_step_39496, h2, ← h1]
      rfl
    · exact (((aux_sym_5374 G.O g D.toAuxStruct209 hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.1 G.K G.O.subtype).1
    · exact hiso.2 i
  have h_step_1308 : ∀ p, ((D₀.aux_sym_201 p : S) : G.K) = ((D.aux_sym_201 p : G.O) : G.K) := by
    intro p
    rcases p with ⟨j, w⟩ | ⟨i, j⟩
    · exact congrArg (fun K => AuxNs3968.AuxStruct209.c K j w) h_step_46945
    · exact congrFun (h_step_27226 i) j
  obtain ⟨r₀, hr₀, E, hE⟩ := aux_sym_7778.aux_sym_6805 G S h_step_11539
  obtain ⟨r₁, hr₁, hr₁'⟩ := AuxNs999.complex_dist_eq_of_ring_hom_lem G t h_step_36315 ιS E ρ N (aux_sym_8567 : S)
    (fun a => (hE a).2.1) (fun a => h_step_7740 a) G.coord
  set r := min r₀ r₁
  have h_step_54435 : 0 < r := lt_min hr₀ hr₁
  have hball : Metric.ball (0 : ℂ) r ⊆ Metric.ball 0 r₀ :=
    Metric.ball_subset_ball (min_le_left _ _)
  have h_step_21538 : ∀ u ∈ Metric.ball (0 : ℂ) r \ {0}, (E u).comp h_step_36315 = ρ (u ^ N) := by
    intro u hu
    have hu' : u ∈ Metric.ball (0 : ℂ) r₁ \ {0} :=
      ⟨Metric.ball_subset_ball (min_le_right _ _) hu.1, hu.2⟩
    exact AuxNs999.eq_of_ring_hom_lem_354 ht _ _ fun a ha => (hr₁' u hu').1 a ha
  have h_step_2030 : ∀ u ∈ Metric.ball (0 : ℂ) r \ {0}, C₀.map (E u) = M.toAuxStruct209.map (ρ (u ^ N)) := by
    intro u hu
    simp only [C₀, AuxNs999.aux_eq_lem_195, h_step_21538 u hu]
  have aux_sym_10045 : ∀ u ∈ Metric.ball (0 : ℂ) r \ {0}, E u (aux_sym_8567 : S) = u := fun u hu =>
    (hr₁' u ⟨Metric.ball_subset_ball (min_le_right _ _) hu.1, hu.2⟩).2
  let h_step_2012 := fun u : ℂ => ((aux_sym_5538 S).2 μ₀).2 Φ₀ h_step_53276.1 |>.2.2.1 ℂ (E u)
  let M' : ℂ → aux_sym_126 ℂ g n := fun u => if u = 0 then D.map G.ev else D₀.map (E u)
  let Ψ : ℂ → ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩ := fun u => if u = 0 then AlgEquiv.refl else (h_step_2012 u).choose
  have h_step_26686 : h_step_52153.aux_sym_7455 = D.aux_sym_7455 := congrArg AuxNs3968.AuxStruct209.aux_sym_7455 h_step_46945
  refine ⟨M', ⟨hN, r, h_step_54435, ?_, ?_, Ψ, ?_, ?_⟩, by simp [M']⟩
  · intro p
    have hmem : (D₀.aux_sym_201 p : S).1 ∈ G.O := by rw [h_step_1308]; exact (D.aux_sym_201 p).2
    refine (((hE (D₀.aux_sym_201 p)).2.2 hmem).mono hball).congr fun u _ => ?_
    by_cases hu : u = 0
    · subst hu
      simp only [M', ↓reduceIte, AuxNs999.eq_of_ring_hom_lem_424, Function.update_self]
      exact congrArg G.ev (Subtype.ext (h_step_1308 p).symm)
    · simp only [M', hu, ↓reduceIte, AuxNs999.eq_of_ring_hom_lem_424, Function.update_of_ne hu]
  · intro u _
    by_cases hu : u = 0
    · subst hu
      simp only [M', ↓reduceIte]
      refine ⟨trivial, ((aux_sym_4553 G.O g D.toAuxStruct209 hD.1).2.2.2.2.2.1 ℂ G.ev).1, fun i => ?_⟩
      exact (((aux_sym_5374 G.O g D.toAuxStruct209 hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.1 ℂ G.ev).1
    · simp only [M', hu, ↓reduceIte]
      refine ⟨h_step_26686, ((aux_sym_4553 S g h_step_52153 h_step_44193).2.2.2.2.2.1 ℂ (E u)).1, fun i => ?_⟩
      exact (((aux_sym_5374 S g h_step_52153 h_step_44193).2 (aux_sym_2167 i) (h_step_40064 i).1).2.2.2.2.1 ℂ (E u)).1
  · intro j l
    refine ((hE ((Φ₀ (C₀.f j)).coeff l)).1.continuousOn.mono
      (Set.sdiff_subset_sdiff_left hball)).congr fun u hu => ?_
    have hu0 : u ≠ 0 := hu.2
    simp only [Ψ, hu0, ↓reduceIte]
    show ((h_step_2012 u).choose ((M.toAuxStruct209.map (ρ (u ^ N))).f j)).coeff l = _
    rw [← h_step_2030 u hu]
    show ((h_step_2012 u).choose ((C₀.f j).map (E u))).coeff l = _
    rw [(h_step_2012 u).choose_spec.2]
    rfl
  · intro u hu
    have hu' : (u : ℂ) ∈ Metric.ball (0 : ℂ) r \ {0} := ⟨mem_ball_zero_iff.2 hu, u.ne_zero⟩
    have hspec := (h_step_2012 u).choose_spec
    have H := ((aux_sym_4553 S g C₀ h_step_47506).2.2.2.2.2.1 ℂ (E u)).2.2.2.2 h_step_52153 μ₀ Φ₀ (h_step_2012 u).choose h_step_44193 h_step_53276
      hspec.1 hspec.2
    have aux_sym_1515 : ∀ i j, ρ ((u : ℂ) ^ N) (M.val i j) =
        AuxNs3697.aux_sym_42 (E u ∘ aux_sym_2167 i) ((h_step_2012 u).choose ((C₀.f j).map (E u))) := by
      intro i j
      have h1 := (h_step_40064 i).2 j
      have h2 := (((aux_sym_5374 S g h_step_52153 h_step_44193).2 (aux_sym_2167 i) (h_step_40064 i).1).2.2.2.2.1 ℂ (E u)).2 (Φ₀ (C₀.f j))
      rw [hspec.2, h2, ← h1, ← h_step_21538 u hu']
      rfl
    have h_step_14736 : Units.map ((E u) : S →* ℂ) μ₀ = u ^ e := by
      have h1 : Units.map ((E u) : S →* ℂ) aux_sym_8567 = u := Units.ext (aux_sym_10045 u hu')
      simp only [μ₀, map_zpow, h1]
    simp only [Ψ, M', u.ne_zero, ↓reduceIte]
    generalize (h_step_2012 u).choose = h_step_54065 at H aux_sym_1515 ⊢
    rw [h_step_14736, h_step_2030 u hu'] at H
    refine ⟨H, fun i j => ?_⟩
    show ρ ((u : ℂ) ^ N) (M.val i j) =
      AuxNs3697.aux_sym_42 (E u ∘ aux_sym_2167 i) (h_step_54065 ((M.toAuxStruct209.map (ρ ((u : ℂ) ^ N))).f j))
    rw [← h_step_2030 u hu']
    exact aux_sym_1515 i j

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs1907
