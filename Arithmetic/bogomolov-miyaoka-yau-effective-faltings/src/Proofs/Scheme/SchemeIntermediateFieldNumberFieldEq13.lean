import Proofs.Scheme.IntegralSchemeIntermediateFieldDefs

noncomputable section

namespace aux_sym_5167.AuxNs6225.Scheme

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs2369 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace AuxNs2681

theorem eq_of_derivation_kaehler_lem {k L M : Type} [Field k] [Field L] [Algebra k L] [AddCommGroup M]
    [Module L M] [Module k M] [IsScalarTower k L M] (t : L)
    (h : ∀ a : L, ∃ s : L, KaehlerDifferential.D k L a = s • KaehlerDifferential.D k L t)
    (δ δ' : Derivation k L M) (e : δ t = δ' t) : δ = δ' := by
  ext a
  obtain ⟨s, hs⟩ := h a
  rw [← Derivation.liftKaehlerDifferential_comp_D δ a,
    ← Derivation.liftKaehlerDifferential_comp_D δ' a, hs, map_smul, map_smul,
    Derivation.liftKaehlerDifferential_comp_D, Derivation.liftKaehlerDifferential_comp_D, e]

theorem aux_lem_4755 {k L : Type} [Field k] [Field L] [Algebra k L] (hL : auxDef_3164 k L)
    (d : Derivation k L L) (t : L) (ht : d t = 1) : Transcendental k t := by
  intro halg
  obtain ⟨c, hc⟩ := hL.2 t halg
  have h0 := d.map_algebraMap c
  rw [hc, ht] at h0
  exact one_ne_zero h0

theorem eq_of_derivation_lem_305 {k L M : Type} [Field k] [CharZero k] [Field L] [Algebra k L] [AddCommGroup M]
    [Module L M] [Module k M] [IsScalarTower k L M] (hS : AuxNs2341) (hL : auxDef_3164 k L)
    (d : Derivation k L L) (t : L) (ht : d t = 1) (δ δ' : Derivation k L M)
    (e : δ t = δ' t) : δ = δ' := by
  have aux_sym_6778 := aux_lem_4755 hL d t ht
  obtain ⟨hfin, -, hbij⟩ := hS k L hL.1
  have := hfin t aux_sym_6778
  have hsep : auxDef_12956 k t := ⟨aux_sym_6778, inferInstance⟩
  refine eq_of_derivation_kaehler_lem t (fun a => ?_) δ δ' e
  obtain ⟨s, hs⟩ := (hbij t hsep).2 (KaehlerDifferential.D k L a)
  exact ⟨s, hs.symm⟩

end AuxNs2681

theorem AuxNs2681 : auxDef_3401 := by
  intro hL hS F E K₀ K₁ _ _ _ _ _ _ _ _ _ i t d₀ d₁ hF₀ hF₁ hi hadj ht₀ ht₁
  let _ : Algebra E aux_sym_7787 := (IsAlgClosed.lift (R := ℚ) (S := E) (M := aux_sym_7787)).toRingHom.toAlgebra
  let _ : Algebra F aux_sym_7787 := ((algebraMap E aux_sym_7787).comp (algebraMap F E)).toAlgebra
  have : IsScalarTower ℚ E aux_sym_7787 := IsScalarTower.of_algebraMap_eq fun q => by
    rw [← RingHom.comp_apply, Subsingleton.elim ((algebraMap E aux_sym_7787).comp (algebraMap ℚ E))]
  have : Algebra.IsAlgebraic E aux_sym_7787 := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  obtain ⟨K, _, _, _, _, _, _, hK⟩ := hS.aux_sym_10763 E K₁ aux_sym_7787
  obtain ⟨-, h_step_21389, h_step_11660⟩ := hS.fld_39 E K₁ aux_sym_7787 K hF₁ inferInstance hK
  have : AuxNs699 aux_sym_7787 K := ⟨inferInstance, inferInstance, h_step_21389.1⟩
  have hx : Transcendental aux_sym_7787 (algebraMap K₁ K (i t)) :=
    (h_step_11660 (i t) (AuxNs2681.aux_lem_4755 hF₁ d₁ (i t) ht₁)).1
  obtain ⟨D, hD⟩ := hL.aux_sym_4124 aux_sym_7787 K (algebraMap K₁ K (i t))
    (fun c hc => hx (hc ▸ isAlgebraic_algebraMap c))
  let _ : Algebra K₀ K := ((algebraMap K₁ K).comp i).toAlgebra
  let _ : Algebra F K := ((algebraMap E K).comp (algebraMap F E)).toAlgebra
  have h1 : IsScalarTower F K₀ K := IsScalarTower.of_algebraMap_eq fun a => by
    show algebraMap E K (algebraMap F E a) = algebraMap K₁ K (i (algebraMap F K₀ a))
    rw [hi]
    exact IsScalarTower.algebraMap_apply E K₁ K _
  have h2 : IsScalarTower F aux_sym_7787 K := IsScalarTower.of_algebraMap_eq fun a => by
    show algebraMap E K (algebraMap F E a) =
      algebraMap aux_sym_7787 K (algebraMap E aux_sym_7787 (algebraMap F E a))
    exact IsScalarTower.algebraMap_apply E aux_sym_7787 K _
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, h1, h2, inferInstance, inferInstance,
    inferInstance, ⟨algebraMap K₁ K (i t), D, hD⟩, fun a => rfl, fun a => rfl, ?_, rfl, ?_,
    ?_⟩
  · rw [eq_top_iff, ← hK, adjoin_le_iff]
    rintro _ ⟨y, rfl⟩
    have hy : y ∈ adjoin E (Set.range i) := hadj ▸ mem_top
    have hle : adjoin E (Set.range i) ≤
        ((adjoin aux_sym_7787 (Set.range (algebraMap K₀ K))).restrictScalars E).comap
          (IsScalarTower.toAlgHom E K₁ K) := by
      rw [adjoin_le_iff]
      rintro _ ⟨a, rfl⟩
      exact subset_adjoin aux_sym_7787 (Set.range (algebraMap K₀ K)) ⟨a, rfl⟩
    exact hle hy
  · intro a
    have h := AuxNs2681.eq_of_derivation_lem_305 hS.aux_sym_4098 hF₀ d₀ t ht₀
      ((D.restrictScalars F).compAlgebraMap K₀)
      ((Algebra.linearMap K₀ K).compDer d₀) (by
        show D (algebraMap K₁ K (i t)) = algebraMap K₀ K (d₀ t)
        rw [hD, ht₀, map_one])
    exact DFunLike.congr_fun h a
  · intro a
    have h := AuxNs2681.eq_of_derivation_lem_305 hS.aux_sym_4098 hF₁ d₁ (i t) ht₁
      ((D.restrictScalars E).compAlgebraMap K₁)
      ((Algebra.linearMap K₁ K).compDer d₁) (by
        show D (algebraMap K₁ K (i t)) = algebraMap K₁ K (d₁ (i t))
        rw [hD, ht₁, map_one])
    exact DFunLike.congr_fun h a

end aux_sym_5167.AuxNs6225.Scheme
