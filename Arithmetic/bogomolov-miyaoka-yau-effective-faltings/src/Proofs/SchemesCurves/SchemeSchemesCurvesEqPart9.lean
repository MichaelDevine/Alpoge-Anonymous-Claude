import Proofs.SchemesCurves.SchemeSchemesCurvesStruct36

noncomputable section

namespace Arithmetic2.Parshin.Scheme

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace SchemesCurvesNs382

theorem schemes_curves_eq_lem_1694 {k L M : Type} [Field k] [Field L] [Algebra k L] [AddCommGroup M]
    [Module L M] [Module k M] [IsScalarTower k L M] (t : L)
    (h : ∀ a : L, ∃ s : L, KaehlerDifferential.D k L a = s • KaehlerDifferential.D k L t)
    (δ δ' : Derivation k L M) (e : δ t = δ' t) : δ = δ' := by
  ext a
  obtain ⟨s, hs⟩ := h a
  rw [← Derivation.liftKaehlerDifferential_comp_D δ a,
    ← Derivation.liftKaehlerDifferential_comp_D δ' a, hs, map_smul, map_smul,
    Derivation.liftKaehlerDifferential_comp_D, Derivation.liftKaehlerDifferential_comp_D, e]

theorem artin_galois_prop_of_inj_lem_6 {k L : Type} [Field k] [Field L] [Algebra k L] (hL : IsFunctionField k L)
    (d : Derivation k L L) (t : L) (ht : d t = 1) : Transcendental k t := by
  intro halg
  obtain ⟨c, hc⟩ := hL.2 t halg
  have h0 := d.map_algebraMap c
  rw [hc, ht] at h0
  exact one_ne_zero h0

theorem schemes_curves_eq_lem_1692 {k L M : Type} [Field k] [CharZero k] [Field L] [Algebra k L] [AddCommGroup M]
    [Module L M] [Module k M] [IsScalarTower k L M] (hS : SchemesCurvesNs322) (hL : IsFunctionField k L)
    (d : Derivation k L L) (t : L) (ht : d t = 1) (δ δ' : Derivation k L M)
    (e : δ t = δ' t) : δ = δ' := by
  have matrix_linear_mem_lem_1702 := artin_galois_prop_of_inj_lem_6 hL d t ht
  obtain ⟨hfin, -, hbij⟩ := hS k L hL.1
  have := hfin t matrix_linear_mem_lem_1702
  have hsep : IsDerivCoeffExistsPred2 k t := ⟨matrix_linear_mem_lem_1702, inferInstance⟩
  refine schemes_curves_eq_lem_1694 t (fun a => ?_) δ δ' e
  obtain ⟨s, hs⟩ := (hbij t hsep).2 (KaehlerDifferential.D k L a)
  exact ⟨s, hs.symm⟩

end SchemesCurvesNs382

theorem SchemesCurvesNs382 : IsArtinGaloisEqPred550 := by
  intro hL hS F E K₀ K₁ _ _ _ _ _ _ _ _ _ i t d₀ d₁ hF₀ hF₁ hi hadj ht₀ ht₁
  let _ : Algebra E ArtinGaloisStruct462 := (IsAlgClosed.lift (R := ℚ) (S := E) (M := ArtinGaloisStruct462)).toRingHom.toAlgebra
  let _ : Algebra F ArtinGaloisStruct462 := ((algebraMap E ArtinGaloisStruct462).comp (algebraMap F E)).toAlgebra
  have : IsScalarTower ℚ E ArtinGaloisStruct462 := IsScalarTower.of_algebraMap_eq fun q => by
    rw [← RingHom.comp_apply, Subsingleton.elim ((algebraMap E ArtinGaloisStruct462).comp (algebraMap ℚ E))]
  have : Algebra.IsAlgebraic E ArtinGaloisStruct462 := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  obtain ⟨K, _, _, _, _, _, _, hK⟩ := hS.artinGaloisDef_1588 E K₁ ArtinGaloisStruct462
  obtain ⟨-, h_step_hyp_24142, h_not_hyp_46⟩ := hS.val_fld_90 E K₁ ArtinGaloisStruct462 K hF₁ inferInstance hK
  have : MatrixLinearNs232 ArtinGaloisStruct462 K := ⟨inferInstance, inferInstance, h_step_hyp_24142.1⟩
  have hx : Transcendental ArtinGaloisStruct462 (algebraMap K₁ K (i t)) :=
    (h_not_hyp_46 (i t) (SchemesCurvesNs382.artin_galois_prop_of_inj_lem_6 hF₁ d₁ (i t) ht₁)).1
  obtain ⟨D, hD⟩ := hL.val_fld_2444 ArtinGaloisStruct462 K (algebraMap K₁ K (i t))
    (fun c hc => hx (hc ▸ isAlgebraic_algebraMap c))
  let _ : Algebra K₀ K := ((algebraMap K₁ K).comp i).toAlgebra
  let _ : Algebra F K := ((algebraMap E K).comp (algebraMap F E)).toAlgebra
  have h1 : IsScalarTower F K₀ K := IsScalarTower.of_algebraMap_eq fun a => by
    show algebraMap E K (algebraMap F E a) = algebraMap K₁ K (i (algebraMap F K₀ a))
    rw [hi]
    exact IsScalarTower.algebraMap_apply E K₁ K _
  have h2 : IsScalarTower F ArtinGaloisStruct462 K := IsScalarTower.of_algebraMap_eq fun a => by
    show algebraMap E K (algebraMap F E a) =
      algebraMap ArtinGaloisStruct462 K (algebraMap E ArtinGaloisStruct462 (algebraMap F E a))
    exact IsScalarTower.algebraMap_apply E ArtinGaloisStruct462 K _
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, h1, h2, inferInstance, inferInstance,
    inferInstance, ⟨algebraMap K₁ K (i t), D, hD⟩, fun a => rfl, fun a => rfl, ?_, rfl, ?_,
    ?_⟩
  · rw [eq_top_iff, ← hK, adjoin_le_iff]
    rintro _ ⟨y, rfl⟩
    have hy : y ∈ adjoin E (Set.range i) := hadj ▸ mem_top
    have hle : adjoin E (Set.range i) ≤
        ((adjoin ArtinGaloisStruct462 (Set.range (algebraMap K₀ K))).restrictScalars E).comap
          (IsScalarTower.toAlgHom E K₁ K) := by
      rw [adjoin_le_iff]
      rintro _ ⟨a, rfl⟩
      exact subset_adjoin ArtinGaloisStruct462 (Set.range (algebraMap K₀ K)) ⟨a, rfl⟩
    exact hle hy
  · intro a
    have h := SchemesCurvesNs382.schemes_curves_eq_lem_1692 hS.IsMvpolyPolyExistsPred114 hF₀ d₀ t ht₀
      ((D.restrictScalars F).compAlgebraMap K₀)
      ((Algebra.linearMap K₀ K).compDer d₀) (by
        show D (algebraMap K₁ K (i t)) = algebraMap K₀ K (d₀ t)
        rw [hD, ht₀, map_one])
    exact DFunLike.congr_fun h a
  · intro a
    have h := SchemesCurvesNs382.schemes_curves_eq_lem_1692 hS.IsMvpolyPolyExistsPred114 hF₁ d₁ (i t) ht₁
      ((D.restrictScalars E).compAlgebraMap K₁)
      ((Algebra.linearMap K₁ K).compDer d₁) (by
        show D (algebraMap K₁ K (i t)) = algebraMap K₁ K (d₁ (i t))
        rw [hD, ht₁, map_one])
    exact DFunLike.congr_fun h a

end Arithmetic2.Parshin.Scheme
