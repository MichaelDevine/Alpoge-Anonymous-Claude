import Proofs.SchemesCurves.SchemesCurvesNs12SchemesCurvesEqPart6
import Proofs.SchemesCurves.SchemesCurvesNs12SchemesCurvesEqPart10
import Proofs.WittSubspace.ArtinGaloisNs2378SchemesCurves8

namespace Arithmetic2.SmoothCurve.ArtinGaloisNs2378
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential Height AbelianHeightsStateNs SchemesCurvesNs914
open SmoothCurve.SchemesCurvesNs12

def IsCardExistsPred138 (Φ : SchemesCurvesNs914) (U : Φ.X.Opens) (S : Φ.K → Set Φ.K) (m : ℕ) : Prop := ∀ N : ℕ+, ∃ (M : ℕ) (N' : ℕ+),
  ∀ (E : Type) [Field E] [NumberField E] (φ : Φ.CoreArithmeticNs1128 E) (τ κ : φ.C.field), φ.IsForm (κ • D E _ τ) →
    ∃ Z : Finset (φ.C.field × φ.C.field), Z.card ≤ M ∧ (∀ z ∈ Z, IsFinrankNeZeroPred12 E τ M z) ∧ ∀ β (η : Φ.K) η', IsAbelianHeightsPropPred28 β →
      MatrixLinearNs102 φ.q (β N) U (S η) → Value2 φ.q (η / Φ.c (sum_eq_lem_44 φ.q) ^ m) η' →
        ∃ z ∈ Z, η' * κ ^ m * (z.1 / z.2) ^ m ∈ β (N * N')

theorem schemes_curves_prop_lem_1448 {Φ : SchemesCurvesNs914} {U : Φ.X.Opens} {S : Φ.K → Set Φ.K} {V : Φ.T.Opens} {g : Set Γ(Φ.T, V)}
    {m : ℕ} (fin : g.Finite) (h : IsSchemesCurvesPropPred60 Φ U S g m) : IsCardExistsPred138 Φ U S m := by
  classical
  intro N
  obtain ⟨M, N', hM⟩ := h N
  refine ⟨M, N', fun E _ _ φ τ κ hκ => ?_⟩
  have hfin : (⋃ a ∈ g, {γ | IsSchemeExistsPred16 φ.t a γ}).Finite := fin.biUnion fun a _ =>
    Set.Subsingleton.finite fun γ ⟨_, h₁⟩ γ' ⟨_, h₂⟩ => h₁.symm.trans h₂
  obtain ⟨H, hH⟩ := (hfin.image logHeight₁).bddAbove
  obtain ⟨Z, h1, h2, h3⟩ := hM E φ τ κ (max 0 H) (le_max_left _ _) hκ fun a ha γ hγ =>
    (hH ⟨γ, Set.mem_biUnion ha hγ, rfl⟩).trans (le_max_right _ _)
  refine ⟨Z.image fun z => (z.1, z.2.1), Finset.card_image_le.trans h1, fun z hz => ?_, fun β η η' hβ hb hη => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨(h2 w hw).1, (h2 w hw).2.1, (h2 w hw).2.2.1⟩
  · obtain ⟨z, hz, hf⟩ := h3 β η η' hβ hb hη
    exact ⟨_, Finset.mem_image_of_mem _ hz, hf.elim (·.2.1) (·.2.1)⟩

open SchemesCurvesNs244 in
theorem schemes_curves_eq_lem_3902 (hK : CoreArithmeticStruct526) (Φ : SchemesCurvesNs914) (P : Φ.ConvexMeasureNs1584) (U : Φ.X.Opens) (a : P.B) (m : ℕ) (h_le_hyp_9500 : U ≤ P.U)
    (hu : ∀ z ∈ U, IsUnitAt z (P.ι (P.δ a))) :
    IsCardExistsPred138 Φ U (fun η => {η * P.ι a ^ m / (P.e * P.ι (P.δ a)) ^ m}) m := by
  intro N
  obtain ⟨d, hd⟩ := hK.val_fld_4376 _ _ P.δ P.val_fld_5656 a
  refine ⟨d + 1, N, fun E _ _ φ τ κ sumDef_264 => ?_⟩
  by_cases hU : sum_eq_lem_44 φ.q ∈ U
  swap
  · exact ⟨∅, by simp, by simp, fun β η η' _ hb _ => absurd hb.1 hU⟩
  obtain ⟨t, ρ, hres⟩ := (hK.val_fld_3222 Φ E φ P.toArtinGaloisNs1844).1 (h_le_hyp_9500 hU)
  obtain ⟨hgen, -⟩ := (hK.val_fld_3222 Φ E φ P.toArtinGaloisNs1844).2 t ρ hres
  have hV := hK.val_fld_1774
  have h_step_hyp_13926 := P.unit _ (h_le_hyp_9500 hU)
  obtain ⟨he, hc⟩ := div_ne_zero_iff.1 h_step_hyp_13926.1
  obtain ⟨ε, hε⟩ := schemes_curves_exists_lem_34 h_step_hyp_13926.2.1
  have hε0 := (schemes_curves_iff_lem_148 hV hε).2 h_step_hyp_13926
  have hδ := (schemes_curves_iff_lem_148 hV (hres.2.2 (P.δ a))).2 (hu _ hU)
  have hκ : κ ≠ 0 := fun h => sumDef_264.1 (by rw [h, zero_smul])
  have zmodDef_48 := core_arithmetic_ne_zero_lem_250 (hres.2.2 (P.δ a)) hε
  refine ⟨{(ρ a, ρ (P.δ a) * ε * κ)}, by simp, fun z hz => ?_,
    fun β η η' hβ hb hη => ⟨_, Finset.mem_singleton_self _, ?_⟩⟩
  · obtain rfl := Finset.mem_singleton.1 hz
    refine ⟨?_, mul_ne_zero (mul_ne_zero hδ hε0) hκ, (hd E _ t ρ hgen hδ).2.trans d.le_succ⟩
    refine (sumDef_264.2 _ _ _ _ ?_ (hres.2.2 a) zmodDef_48).trans (smul_smul _ _ _)
    rw [WittSubspaceWeightsNs, mul_assoc, div_mul_cancel₀ _ hc]
    exact P.slope a
  · obtain ⟨w, hw1, core_arithmetic_exists_lem_718⟩ := hb.2 _ rfl
    have h1 : w * (ρ (P.δ a) * ε) ^ m = η' * ρ a ^ m := by
      refine schemes_curves_eq_of_scheme_lem_404 hV (core_arithmetic_ne_zero_lem_250 core_arithmetic_exists_lem_718 (core_arithmetic_eq_lem_20810 zmodDef_48 _)) ?_
      convert core_arithmetic_ne_zero_lem_250 hη (core_arithmetic_eq_lem_20810 (hres.2.2 a) m) using 1
      have := (hu _ hU).1
      rw [mul_pow, mul_pow, div_pow]
      field_simp
    have h2 : η' * κ ^ m * (ρ a / (ρ (P.δ a) * ε * κ)) ^ m = w := by
      rw [div_pow, mul_pow _ κ, ← mul_div_assoc,
        div_eq_iff (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hδ hε0)) (pow_ne_zero _ hκ))]
      linear_combination (-κ ^ m) * h1
    dsimp only
    rw [h2]
    exact hβ.mono _ _ hw1

theorem schemes_curves_exists_lem_44 (b : CoreArithmeticStruct526) (R : CoreArithmeticNs154) (p : IsSchemesCurvesLePred8) (Φ : AbelianHeightsNs544) :
    ∃ (ν : ℕ) (U : Fin ν → Φ.X.Opens), ⨆ j, U j = ⊤ ∧ ∀ j, IsAffineOpen (U j) ∧ ∀ m, ∃ S,
      IsCardExistsPred138 Φ.toSchemesCurvesNs914 (U j) S m ∧
        ∀ η, (S η).Finite ∧ ∀ z ∈ U j, η / Φ.log_eq_lem_2 z ^ m ∈ localRing z → S η ⊆ localRing z := by
  obtain ⟨ν, U, P, a, hU, h⟩ := R Φ
  refine ⟨ν, U, hU, fun j => ⟨(h j).1, fun m => ?_⟩⟩
  obtain ⟨-, le, u, c⟩ := h j
  have r : ∀ z ∈ U j, ∀ s, (P j).ι s ∈ localRing z := fun z hz s => ((b.val_fld_3774 Φ.X).2.2 _ (P j).mem s z (le hz)).1
  have key : ∀ η, ∀ z ∈ U j, η / Φ.log_eq_lem_2 z ^ m ∈ localRing z →
      η * (P j).ι (a j) ^ m / (P j).e ^ m ∈ localRing z := fun η z hz H => by
    have v := (P j).unit z (le hz)
    obtain ⟨e0, c0⟩ := div_ne_zero_iff.1 v.1
    have linear_recurrence_eq_lem_96 := (div_ne_zero_iff.1 (u z hz).1).2
    convert mul_mem (mul_mem H (pow_mem v.2.2 m)) (pow_mem (u z hz).2.1 m) using 1
    rw [AbelianHeightsNs544.log_eq_lem_2, inv_div, div_pow, div_pow, div_pow]
    field_simp
  rcases c with c | c
  · refine ⟨_, schemes_curves_prop_lem_1448 (P j).finite (p _ (P j) (U j) _ le), fun η =>
      ⟨((((Set.finite_range _).union (Set.finite_range _)).union
        ((P j).finite.image2 _ Set.finite_univ)).image _).insert _, fun z hz H => ?_⟩⟩
    rintro _ (rfl | ⟨s, -, rfl⟩)
    · have := mul_mem (key η z hz H) (pow_mem (c z hz).2.2 m)
      rwa [inv_pow, ← div_eq_mul_inv, div_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ (c z hz).1)] at this
    · exact r z hz s
  · refine ⟨_, schemes_curves_eq_lem_3902 b _ (P j) (U j) (a j) _ le c, fun η => ⟨Set.toFinite _, fun z hz H => ?_⟩⟩
    rintro _ rfl
    have := mul_mem (key η z hz H) (pow_mem (c z hz).2.2 m)
    rwa [inv_pow, ← div_eq_mul_inv, div_div, ← mul_pow] at this

open ConvexMeasureNs20 in
theorem schemes_curves_eq_lem_816 : CoreArithmeticStruct526 → IsSchemesCurvesIffPred2 → CoreArithmeticNs154 → IsSchemesCurvesLePred8 → IsWittSubspaceExistsPred78 := by
  classical
  intro hK hE hR hP Φ ν ν' s r k ha hs
  obtain ⟨cf, cl, hf⟩ := hE Φ
  choose O j hO hj hreg using hK.val_fld_702 Φ.X ν ν' Φ.log_eq_lem_2 s r k cl hs
  have : CompactSpace Φ.X := QuasiCompact.compactSpace_of_compactSpace (Φ.π ≫ Φ.b)
  obtain ⟨m, hm, μ, W, V, η, hW, hη⟩ := hK.val_fld_5930 Φ.X Φ.T Φ.π Φ.log_eq_lem_2 O cl (fun y => by
    obtain ⟨m, hm, V, s, h1, h2, h3⟩ := ha ⊤ y trivial
    exact ⟨m, hm, V, s, h1, fun z hz => (h3 z hz).1, h2⟩) hO
  choose y hy using fun i => (hη i).1
  obtain ⟨μ', U, hU, hcell⟩ := schemes_curves_exists_lem_44 hK hR hP Φ
  choose S hS hS' using fun j => (hcell j).2 m
  have hunit : ∀ i, ∀ z ∈ W i, IsUnitAt z (η i / Φ.log_eq_lem_2 z ^ m) := fun i => (hη i).2.2.2.2
  have h_mem_hyp_1406 : ∀ i z, Φ.π z ∈ V i → η i / Φ.log_eq_lem_2 z ^ m ∈ localRing z := fun i => (hη i).2.2.2.1
  obtain ⟨N₁, hN⟩ := hK.val_fld_1690 Φ.toSchemesCurvesNs914 _ _ W V U
    (fun i => Set.range fun i' => s i' ^ m / (r (j (y i)) ^ m * η i ^ k))
    (fun i j => S j (η i)) hW hU
    (fun i => ⟨(hη i).2.1, (hη i).2.2.1, Set.finite_range _, by
      rintro _ ⟨i', rfl⟩ z hz
      exact hreg _ z (hy i hz) m _ i' (hunit i z hz)⟩)
    fun i j => ⟨(hcell j).1, (hS' j _).1, fun f hf z hz => (hS' j _).2 z hz.1 (h_mem_hyp_1406 i z hz.2) hf⟩
  choose M N' hM using fun j => hS j N₁
  refine ⟨m, hm, ∑ j, M j, N₁ * ∏ j, N' j, fun E _ _ φ x a b h2 ha hb => ?_⟩
  have ht : (x.1 ≫ φ.i) ≫ Φ.π = φ.t := by
    rw [Category.assoc, φ.isPullback.w, ← Category.assoc, x.2, Category.id_comp]
  have hq : φ.q ≫ Φ.π = spec (algebraMap E φ.C.field) ≫ (x.1 ≫ φ.i) ≫ Φ.π := by
    rw [ht, Category.assoc, φ.isPullback.w, ← Category.assoc, (hK.val_fld_1456 E φ.C).1]
  have hw : sum_eq_lem_44 (x.1 ≫ φ.i) = φ.i x.polynomial_rings_prop_lem_22 := Scheme.Hom.comp_apply _ _ _
  have hπ : ∀ z, Φ.π (φ.i z) = sum_eq_lem_44 φ.t := fun z => by
    rw [← Scheme.Hom.comp_apply, φ.isPullback.w, Scheme.Hom.comp_apply]
    exact congrArg _ ((inferInstance : Subsingleton (PrimeSpectrum E)).elim _ _)
  have hgen : φ.i (genericPoint φ.C.X) ∉ Set.range Φ.z := fun h => h2
    (((genericPoint_specializes x.polynomial_rings_prop_lem_22).map φ.i.continuous).mem_closed Φ.z.isClosedEmbedding.isClosed_range h)
  obtain ⟨τ, κ, l, hτ, hl, hκ, h_step_hyp_7254⟩ := hK.val_fld_4568 _ E φ x
  obtain ⟨l₀, hl₀, coreArithmeticDef_2274⟩ := hK.val_fld_3098 Φ.X ν ν' Φ.log_eq_lem_2 s r k cl hs E _ a b m ha hb
  choose Z IsConvexMeasureExistsPred82 hZ' h_sum_zmod_eq_hyp using fun j => hM j E φ τ κ hκ
  have hfw : IsUnitAt (sum_eq_lem_44 (x.1 ≫ φ.i)) (Φ.f (sum_eq_lem_44 (x.1 ≫ φ.i))) := (hf _).2.2 (by rwa [hw])
  obtain ⟨ε, hε, hε'⟩ := schemes_curves_exists_lem_48 (f := (Φ.f (sum_eq_lem_44 (x.1 ≫ φ.i)))⁻¹) hK.val_fld_1774
    ⟨inv_ne_zero hfw.1, hfw.2.2, by rw [inv_inv]; exact hfw.2.1⟩
  have key : ∀ i : {i // sum_eq_lem_44 (x.1 ≫ φ.i) ∈ W i}, ∃ η' A,
      Value2 φ.q (η i / Φ.c (sum_eq_lem_44 φ.q) ^ m) η' ∧
      Value2 (x.1 ≫ φ.i) (η i / Φ.log_eq_lem_2 (sum_eq_lem_44 (x.1 ≫ φ.i)) ^ m) A ∧
      AbelianHeightsNs520 x (φ.i ⁻¹' Set.range Φ.z) m τ (η' * κ ^ m) (A * ε ^ m * l ^ m) := fun ⟨i, hi⟩ => by
    have hr : ∀ z ∉ φ.i ⁻¹' Set.range Φ.z, η i / Φ.c (φ.i z) ^ m ∈ localRing (φ.i z) := fun z hz => by
      have hu := (hf (φ.i z)).2.2 hz
      have core_arithmetic_eq_lem_15176 : Φ.π (φ.i z) ∈ V i := by
        rw [hπ, ← hπ x.polynomial_rings_prop_lem_22, ← hw]
        exact (hη i).2.1 hi
      convert mul_mem (h_mem_hyp_1406 i _ core_arithmetic_eq_lem_15176) (pow_mem hu.2.2 m) using 1
      have := hu.1
      have := (hK.val_fld_5828 Φ.toSchemesCurvesNs914 (φ.i z)).1
      rw [AbelianHeightsNs544.log_eq_lem_2, div_pow, inv_pow]
      field_simp
    obtain ⟨η', val_fld_128⟩ := schemes_curves_exists_lem_34 (p := φ.q) (f := η i / Φ.c (sum_eq_lem_44 φ.q) ^ m) (by
      rw [show sum_eq_lem_44 φ.q = _ from (hK.val_fld_3546 _ _ φ.i).1]
      exact hr _ hgen)
    obtain ⟨A, h_ne_zero_hyp_1368, hA⟩ := schemes_curves_exists_lem_48 hK.val_fld_1774 (hunit i _ hi)
    refine ⟨η', A, val_fld_128, hA, h_step_hyp_7254 _ m _ _ _ hr val_fld_128 ?_ (mul_ne_zero h_ne_zero_hyp_1368 (pow_ne_zero _ hε))⟩
    convert core_arithmetic_ne_zero_lem_250 hA (core_arithmetic_eq_lem_20810 hε' m) using 1
    have := hfw.1
    have := (hK.val_fld_5828 Φ.toSchemesCurvesNs914 (sum_eq_lem_44 (x.1 ≫ φ.i))).1
    rw [AbelianHeightsNs544.log_eq_lem_2, div_pow, inv_pow]
    field_simp
  choose η' A val_fld_128 hA hY using key
  refine ⟨τ, l₀ * (ε ^ m * l ^ m) ^ k, Set.range fun i => (η' i * κ ^ m, A i * ε ^ m * l ^ m),
    Finset.univ.biUnion Z, hτ,
    mul_ne_zero hl₀ (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hε) (pow_ne_zero _ hl))), Set.finite_range _, ?_,
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => IsConvexMeasureExistsPred82 j), fun z hz => ?_, fun β hβ => ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hY i
  · obtain ⟨j, -, hz⟩ := Finset.mem_biUnion.1 hz
    obtain ⟨t1, t2, matrix_linear_le_lem_2088⟩ := hZ' j z hz
    exact ⟨t1, t2, matrix_linear_le_lem_2088.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))⟩
  · obtain ⟨i, ⟨hi, hb⟩, hb'⟩ := hN E (x.1 ≫ φ.i) β hβ
    refine ⟨_, ⟨⟨i, hi⟩, rfl⟩, ⟨j (y i), fun i' => ?_⟩, fun β' hβ' mvpoly_poly_coeff_eq_lem_106 => ?_⟩
    · obtain ⟨G, hG, hG'⟩ := hb _ ⟨i', rfl⟩
      have := coreArithmeticDef_2274 _ _ _ _ i' (j (y i)) (by
        rw [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ (hj _))
          (pow_ne_zero _ (div_ne_zero_iff.1 (hunit i _ hi).1).1))]) hG' (hA ⟨i, hi⟩)
      refine ⟨G, hβ.mono _ _ hG, ?_⟩
      dsimp only
      rw [mul_assoc (A _), mul_pow (A _), mul_right_comm, this, mul_assoc]
    · obtain ⟨j', hj'⟩ := hb' _ _ φ.q β' hβ' mvpoly_poly_coeff_eq_lem_106 hq
      obtain ⟨z, hz, hz'⟩ := h_sum_zmod_eq_hyp j' β' _ _ hβ' hj' (val_fld_128 ⟨i, hi⟩)
      refine ⟨z, Finset.mem_biUnion.2 ⟨j', Finset.mem_univ _, hz⟩, ?_⟩
      rw [← Finset.mul_prod_erase _ N' (Finset.mem_univ j'), ← mul_assoc]
      exact hβ'.mono _ _ hz'

end Arithmetic2.SmoothCurve.ArtinGaloisNs2378
