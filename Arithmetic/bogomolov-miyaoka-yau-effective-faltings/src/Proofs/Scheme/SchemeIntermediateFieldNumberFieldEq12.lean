import Proofs.Scheme.IntegralSchemeIntermediateField

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_3661

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs9 Polynomial
open AuxNs2369 (integralRingHomComplexDef schemeAlgHomDef AuxNs3650 numberFieldMvpolyCoeffDef)
open scoped Classical

namespace AuxNs624

theorem map_smul' {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀] [Algebra F aux_sym_7787]
    [Algebra K₀ K] [Algebra aux_sym_7787 K] [Algebra F K] [IsScalarTower F K₀ K] [IsScalarTower F aux_sym_7787 K]
    (c : F) (x : K₀) : algebraMap K₀ K (c • x) = algebraMap F aux_sym_7787 c • algebraMap K₀ K x := by
  rw [Algebra.smul_def, map_mul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply F K₀ K,
    ← IsScalarTower.algebraMap_apply F aux_sym_7787 K]

theorem finrank_submodule_eq_of_lin_indep_lem {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀]
    [Algebra F aux_sym_7787] [Algebra K₀ K] [Algebra aux_sym_7787 K] [Algebra F K] [IsScalarTower F K₀ K]
    [IsScalarTower F aux_sym_7787 K]
    (hind : ∀ (N : ℕ) (e : Fin N → K₀), LinearIndependent F e →
      LinearIndependent aux_sym_7787 (algebraMap K₀ K ∘ e))
    (S : Submodule F K₀) :
    finrank aux_sym_7787 (Submodule.span aux_sym_7787 (algebraMap K₀ K '' (S : Set K₀))) = finrank F S := by
  by_cases hfin : FiniteDimensional F S
  · let b := Module.finBasis F S
    have hli : LinearIndependent F (S.subtype ∘ b) :=
      b.linearIndependent.map' S.subtype (Submodule.ker_subtype S)
    have hQ := hind _ _ hli
    have heq : Submodule.span aux_sym_7787 (algebraMap K₀ K '' (S : Set K₀)) =
        Submodule.span aux_sym_7787 (Set.range (algebraMap K₀ K ∘ S.subtype ∘ b)) := by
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
    by_contra aux_sym_8036
    set T := Submodule.span aux_sym_7787 (algebraMap K₀ K '' (S : Set K₀))
    have : FiniteDimensional aux_sym_7787 T := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero aux_sym_8036)
    let B := Basis.ofVectorSpace F S
    have : Infinite (Basis.ofVectorSpaceIndex F S) := by
      by_contra hI
      rw [not_infinite_iff_finite] at hI
      exact hfin (Module.Finite.of_basis B)
    let m := finrank aux_sym_7787 T
    let emb : Fin (m + 1) → Basis.ofVectorSpaceIndex F S :=
      fun i => Infinite.natEmbedding _ i
    have h_step_13798 : Function.Injective emb := fun i j h =>
      Fin.ext ((Infinite.natEmbedding _).injective h)
    have hli : LinearIndependent F (S.subtype ∘ B ∘ emb) :=
      (B.linearIndependent.comp emb h_step_13798).map' S.subtype (Submodule.ker_subtype S)
    have hQ := hind _ _ hli
    have hmem : ∀ i, (algebraMap K₀ K ∘ S.subtype ∘ B ∘ emb) i ∈ T := fun i =>
      Submodule.subset_span ⟨_, (B (emb i)).2, rfl⟩
    let g : Fin (m + 1) → T := fun i => ⟨_, hmem i⟩
    have hg : LinearIndependent aux_sym_7787 g := by
      apply LinearIndependent.of_comp T.subtype
      exact hQ
    have := hg.fintype_card_le_finrank
    simp [m] at this

end AuxNs624

theorem AuxNs624 : AuxNs4113 := by
  intro aux_sym_6199 aux_sym_9971 aux_sym_2496 aux_sym_7349 aux_sym_8856 aux_sym_8097 F _ _ C n z G hG
  obtain ⟨hff, h_step_39156, -, -⟩ := aux_sym_6199.aux_sym_4681 F C
  obtain ⟨-, ⟨t, ht⟩, hbij⟩ := aux_sym_6199.aux_sym_4098 F C.field hff.1
  obtain ⟨d, hdt, -, -, h_step_13377, -⟩ := aux_sym_9971 F C t ht.1
  obtain ⟨K, iK, h_step_54606, h_step_6371, h_step_50704, h_step_51214, h_step_45220, h_step_47532, h_step_24812, t0, t1, t2, aux_sym_9222, h_step_25907, X, aux_sym_10764, hi, hadj, hx,
    hD0, hD1⟩ := aux_sym_8097 F F C.field C.field (RingHom.id _) t d d hff hff (fun a => rfl)
      (by rw [RingHom.coe_id, Set.range_id, IntermediateField.adjoin_univ]) hdt hdt
  clear hD1 hi aux_sym_10764 t2 aux_sym_9222
  clear h_step_24812 h_step_45220 h_step_6371
  have hxr : X.x ∈ Set.range (algebraMap C.field K) := ⟨t, hx.symm⟩
  obtain ⟨P, hH, h_step_8519, aux_sym_8683, -⟩ := aux_sym_8856 F C.field hff K X d hadj hxr hD0 n z G hG
  obtain ⟨-, -, hind⟩ := aux_sym_2496 F C.field hff K X d hadj hxr hD0
  obtain ⟨hR, hgen, -⟩ := aux_sym_7349 F C.field hff K X d hadj hxr hD0 1
  refine ⟨K, iK, h_step_54606, h_step_50704, h_step_25907, algebraMap C.field K, P, ⟨fun a => ?_, hadj⟩, ?_, hH, h_step_8519, aux_sym_8683⟩
  · rw [← IsScalarTower.algebraMap_apply F C.field K, IsScalarTower.algebraMap_apply F aux_sym_7787 K]
  · let L : C.field →ₗ[F] Ω[C.field⁄F] :=
      (LinearMap.toSpanSingleton C.field _ (KaehlerDifferential.D F C.field t)).restrictScalars F
    have hL : Function.Bijective L := hbij t ht
    have hS : {φ | Scheme.aux_sym_8954 d 1 φ} = ((C.aux_sym_4531.comap L : Submodule F C.field) : Set C.field) := by
      ext φ
      simp [L, h_step_13377]
    rw [← hgen]
    simp only [Nat.cast_one] at hR
    rw [hR, hS, AuxNs624.finrank_submodule_eq_of_lin_indep_lem hind,
      LinearEquiv.finrank_eq (Submodule.equivMapOfInjective L hL.1 _),
      Submodule.map_comap_eq_of_surjective hL.2]
    rfl

end aux_sym_5167.AuxNs6225.aux_sym_3661
