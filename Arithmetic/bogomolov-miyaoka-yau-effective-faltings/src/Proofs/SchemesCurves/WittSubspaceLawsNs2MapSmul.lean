import Proofs.WittSubspace.WittSubspaceLawsNs2ArtinGaloisNs1088

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceLawsNs2

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting WittSubspaceNs2 Polynomial
open SmoothCurve (IsNormSumIntegralEqPred IsSchemesCurvesEqPred MatrixLinearNs1476 logHeightSuppCoeffDef)
open scoped Classical

namespace SchemesCurvesNs60

theorem map_smul' {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀] [Algebra F ArtinGaloisStruct462]
    [Algebra K₀ K] [Algebra ArtinGaloisStruct462 K] [Algebra F K] [IsScalarTower F K₀ K] [IsScalarTower F ArtinGaloisStruct462 K]
    (c : F) (x : K₀) : algebraMap K₀ K (c • x) = algebraMap F ArtinGaloisStruct462 c • algebraMap K₀ K x := by
  rw [Algebra.smul_def, map_mul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply F K₀ K,
    ← IsScalarTower.algebraMap_apply F ArtinGaloisStruct462 K]

theorem finrank_submodule_eq_of_lin_indep_lem {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀]
    [Algebra F ArtinGaloisStruct462] [Algebra K₀ K] [Algebra ArtinGaloisStruct462 K] [Algebra F K] [IsScalarTower F K₀ K]
    [IsScalarTower F ArtinGaloisStruct462 K]
    (hind : ∀ (N : ℕ) (e : Fin N → K₀), LinearIndependent F e →
      LinearIndependent ArtinGaloisStruct462 (algebraMap K₀ K ∘ e))
    (S : Submodule F K₀) :
    finrank ArtinGaloisStruct462 (Submodule.span ArtinGaloisStruct462 (algebraMap K₀ K '' (S : Set K₀))) = finrank F S := by
  by_cases hfin : FiniteDimensional F S
  · let b := Module.finBasis F S
    have hli : LinearIndependent F (S.subtype ∘ b) :=
      b.linearIndependent.map' S.subtype (Submodule.ker_subtype S)
    have hQ := hind _ _ hli
    have heq : Submodule.span ArtinGaloisStruct462 (algebraMap K₀ K '' (S : Set K₀)) =
        Submodule.span ArtinGaloisStruct462 (Set.range (algebraMap K₀ K ∘ S.subtype ∘ b)) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨x, hx, rfl⟩
        have hsum := b.sum_repr ⟨x, hx⟩
        have hx' : x = ∑ i, b.repr ⟨x, hx⟩ i • (b i : K₀) := by
          conv_lhs => rw [show x = ((⟨x, hx⟩ : S) : K₀) from rfl, ← hsum]
          simp only [Submodule.coe_sum, Submodule.coe_smul]
        rw [hx', map_sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [map_smul']
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · apply Submodule.span_mono
        rintro _ ⟨i, rfl⟩
        exact ⟨(b i : K₀), (b i).2, rfl⟩
    rw [heq, finrank_span_eq_card hQ, Fintype.card_fin]
  · rw [Module.finrank_of_not_finite hfin]
    by_contra coeff_ne_zero_of_val_lem
    set T := Submodule.span ArtinGaloisStruct462 (algebraMap K₀ K '' (S : Set K₀))
    have : FiniteDimensional ArtinGaloisStruct462 T := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero coeff_ne_zero_of_val_lem)
    let B := Basis.ofVectorSpace F S
    have : Infinite (Basis.ofVectorSpaceIndex F S) := by
      by_contra hI
      rw [not_infinite_iff_finite] at hI
      exact hfin (Module.Finite.of_basis B)
    let m := finrank ArtinGaloisStruct462 T
    let emb : Fin (m + 1) → Basis.ofVectorSpaceIndex F S :=
      fun i => Infinite.natEmbedding _ i
    have h_eq_hyp_2418 : Function.Injective emb := fun i j h =>
      Fin.ext ((Infinite.natEmbedding _).injective h)
    have hli : LinearIndependent F (S.subtype ∘ B ∘ emb) :=
      (B.linearIndependent.comp emb h_eq_hyp_2418).map' S.subtype (Submodule.ker_subtype S)
    have hQ := hind _ _ hli
    have hmem : ∀ i, (algebraMap K₀ K ∘ S.subtype ∘ B ∘ emb) i ∈ T := fun i =>
      Submodule.subset_span ⟨_, (B (emb i)).2, rfl⟩
    let g : Fin (m + 1) → T := fun i => ⟨_, hmem i⟩
    have hg : LinearIndependent ArtinGaloisStruct462 g := by
      apply LinearIndependent.of_comp T.subtype
      exact hQ
    have := hg.fintype_card_le_finrank
    simp [m] at this

end SchemesCurvesNs60

theorem SchemesCurvesNs60 : CoreArithmeticNs2410 := by
  intro matrix_linear_eq_lem_7804 val_fld_6100 galois_finrank_exists_lem_2 val_fld_4454 val_fld_5400 tower F _ _ C n z G hG
  obtain ⟨hff, h_step_hyp_44314, -, -⟩ := matrix_linear_eq_lem_7804.IsCombinatoricsGraphIffPred16 F C
  obtain ⟨-, ⟨t, ht⟩, hbij⟩ := matrix_linear_eq_lem_7804.IsMvpolyPolyExistsPred114 F C.field hff.1
  obtain ⟨d, hdt, -, -, h_step_hyp_15146, -⟩ := val_fld_6100 F C t ht.1
  obtain ⟨K, iK, h_step_hyp_61706, h_step_hyp_7260, h_step_hyp_57294, h_step_hyp_57870, h_step_hyp_51066, h_step_hyp_53710, h_step_hyp_28066, t0, t1, t2, matrix_linear_le_lem_2088, h_mem_hyp_2010, X, mvpoly_poly_ideal_exists_lem_42, hi, hadj, hx,
    hD0, hD1⟩ := tower F F C.field C.field (RingHom.id _) t d d hff hff (fun a => rfl)
      (by rw [RingHom.coe_id, Set.range_id, IntermediateField.adjoin_univ]) hdt hdt
  clear hD1 hi mvpoly_poly_ideal_exists_lem_42 t2 matrix_linear_le_lem_2088
  clear h_step_hyp_28066 h_step_hyp_51066 h_step_hyp_7260
  have hxr : X.x ∈ Set.range (algebraMap C.field K) := ⟨t, hx.symm⟩
  obtain ⟨P, hH, h_ne_zero_hyp_280, log_height_finrank_le_lem_62, -⟩ := val_fld_5400 F C.field hff K X d hadj hxr hD0 n z G hG
  obtain ⟨-, -, hind⟩ := galois_finrank_exists_lem_2 F C.field hff K X d hadj hxr hD0
  obtain ⟨hR, hgen, -⟩ := val_fld_4454 F C.field hff K X d hadj hxr hD0 1
  refine ⟨K, iK, h_step_hyp_61706, h_step_hyp_57294, h_mem_hyp_2010, algebraMap C.field K, P, ⟨fun a => ?_, hadj⟩, ?_, hH, h_ne_zero_hyp_280, log_height_finrank_le_lem_62⟩
  · rw [← IsScalarTower.algebraMap_apply F C.field K, IsScalarTower.algebraMap_apply F ArtinGaloisStruct462 K]
  · let L : C.field →ₗ[F] Ω[C.field⁄F] :=
      (LinearMap.toSpanSingleton C.field _ (KaehlerDifferential.D F C.field t)).restrictScalars F
    have hL : Function.Bijective L := hbij t ht
    have hS : {φ | Scheme.MatrixLinearNs2330 d 1 φ} = ((C.forms.comap L : Submodule F C.field) : Set C.field) := by
      ext φ
      simp [L, h_step_hyp_15146]
    rw [← hgen]
    simp only [Nat.cast_one] at hR
    rw [hR, hS, SchemesCurvesNs60.finrank_submodule_eq_of_lin_indep_lem hind,
      LinearEquiv.finrank_eq (Submodule.equivMapOfInjective L hL.1 _),
      Submodule.map_comap_eq_of_surjective hL.2]
    rfl

end Arithmetic2.Parshin.WittSubspaceLawsNs2
