module
public import Proofs.General.AuxLemmas925
public import Proofs.IntermediateField.IntermediateFieldPolyFinrank12
public import Proofs.NumberField.NumberFieldMvpolyFinrankLe29
public import Proofs.MvPolynomial.MvpolyPolyIdeal30
public import Proofs.IntermediateField.IntermediateFieldMvpolyIdealNonempty2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open NumberField IsDedekindDomain IntermediateField Module

def numberFieldMvpolyIdealDef_15 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (S : Finset (HeightOneSpectrum (𝓞 F))), 2 ≤ g →
    ∃ T : Finset (MvPolynomial (Fin 2) F),
      ∀ (K L : Type) [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L] [Algebra (AlgebraicClosure F) L]
        [IsScalarTower F K L] [IsScalarTower F (AlgebraicClosure F) L],
        Algebra.IsPushout F K (AlgebraicClosure F) L → aux_sym_6463.V.aux_sym_6047 (AlgebraicClosure F) L →
        aux_sym_6463.V.aux_sym_2928 (AlgebraicClosure F) L = g → (∀ l ∉ S, auxDef_2097 K (AlgebraicClosure F) L l) →
          ∃ G ∈ T, Irreducible G ∧ Nonempty (K ≃ₐ[F] FractionRing (MvPolynomial (Fin 2) F ⧸ Ideal.span {G}))

theorem aux_exists_lem_88 {F K k L σ : Type} [Field F] [Field K] [Field k] [Field L]
    [Algebra F K] [Algebra F k] [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L]
    [IsScalarTower F k L] [Algebra.IsPushout F K k L] [aux_sym_6463.V.aux_sym_6047 k L] {z : σ → K}
    (hz : adjoin F (Set.range z) = ⊤) : ∃ i, Transcendental F (z i) := by
  by_contra! h
  have htop := alg_hom_eq_lem_252 k L hz
  have hle : adjoin k (algebraMap K L '' Set.range z) ≤ algebraicClosure k L := by
    rw [adjoin_le_iff]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact mem_algebraicClosure_iff.mpr
      (((not_not.mp (h i)).algebraMap (A := L)).tower_top k)
  obtain ⟨t, ht, -⟩ := aux_sym_6463.V.aux_sym_6047.ex (k := k) (F := L)
  have hmem : t ∈ algebraicClosure k L := hle (htop ▸ mem_top)
  exact ht (mem_algebraicClosure_iff.mp hmem)

theorem aux_lem_18993 (h : auxDef_10040) : numberFieldMvpolyIdealDef_15 := by
  intro F _ _ g S hg
  obtain ⟨A, hA⟩ := h g (finrank ℚ F) hg
  refine ⟨(mvpoly_coeff_le_of_number_field_lem_2 F (8 * g - 8) (A * conductorSize_2 F S)).toFinset, ?_⟩
  intro K L _ _ _ _ _ _ _ _ hp hf hgen hS
  obtain ⟨z, G, hz, hG, h0, hd, hh⟩ := hA F rfl K L hp hf hgen S hS
  refine ⟨G, (Set.Finite.mem_toFinset _).2 ⟨hd, hh⟩, hG, mvpoly_localization_nonempty_of_intermediate_field_lem hz ?_⟩
  exact mvpoly_ideal_eq_lem_8
    (aux_exists_lem_88 (k := AlgebraicClosure F) (L := L) hz) hG h0

theorem aux_lem_11442 (h : numberFieldPlaceMvpolyDef_12) : numberFieldMvpolyIdealDef_15 :=
  aux_lem_18993 (aux_lem_26424 h)

end aux_sym_5167.aux_sym_3096
