module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly33

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.AuxNs47
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field

namespace AuxNs1299

abbrev aux_sym_363 : IntermediateField ℚ ℚ := IntermediateField.adjoin ℚ (Set.range fun e : Empty => e.elim)

theorem aux_mem_lem_110 (s : Set ℚ) (x : ℚ) : x ∈ IntermediateField.adjoin ℚ s := by
  simpa using (IntermediateField.adjoin ℚ s).algebraMap_mem x

theorem aux_lem_25775 : IsTranscendenceBasis aux_sym_363 (Fin.elim0 : Fin 0 → ℚ) := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  refine ⟨algebraicIndependent_empty_type, ⟨fun x => ?_⟩⟩
  have h := Subalgebra.algebraMap_mem (Algebra.adjoin aux_sym_363 (Set.range (Fin.elim0 : Fin 0 → ℚ)))
    (⟨x, aux_mem_lem_110 _ x⟩ : aux_sym_363)
  exact isAlgebraic_algebraMap (⟨x, h⟩ : Algebra.adjoin aux_sym_363 (Set.range (Fin.elim0 : Fin 0 → ℚ)))

theorem intermediate_field_lem_59 : (⊤ : IntermediateField aux_sym_363 ℚ).FG := by
  refine ⟨∅, ?_⟩
  rw [Finset.coe_empty, IntermediateField.adjoin_empty, eq_comm, eq_bot_iff]
  intro x _
  exact (⊥ : IntermediateField aux_sym_363 ℚ).algebraMap_mem ⟨x, aux_mem_lem_110 _ x⟩

abbrev aux_sym_4530 : AuxStruct16 where
  K := ℚ
  κ := aux_sym_363
  fld_2344 := ⟨∅, by
    show _ = IntermediateField.adjoin ℚ _
    rw [Finset.coe_empty, Set.range_eq_empty, IntermediateField.adjoin_empty]⟩
  fg := intermediate_field_lem_59
  s := 0
  T := Fin.elim0
  basis := aux_lem_25775
  D := Fin.elim0
  vertical := fun i => i.elim0
  dual := fun i => i.elim0

abbrev aux_sym_7565 : AuxStruct121 where
  toAuxStruct16 := aux_sym_4530
  γ := Empty
  ι := Empty
  c := fun e => e.elim
  w := fun e => e.elim
  m := 0
  j := Fin.elim0
  z := ⟨⊤, (⊤ : Subring ℚ).subtype⟩
  isLocal := fun f _ _ => Subring.mem_top f⁻¹
  mem := ⟨fun e => e.elim, fun e => e.elim, fun i => i.elim0⟩

theorem eq_zero_of_aeval_lem_5 {σ R : Type} [CommRing R] [Algebra R ℚ] [IsEmpty σ] (H : MvPolynomial σ R)
    (t : σ → ℚ) (hR : Function.Injective (algebraMap R ℚ)) (h : aeval t H = 0) : H = 0 := by
  rw [MvPolynomial.eq_C_of_isEmpty H] at h ⊢
  rw [aeval_C] at h
  rw [hR (h.trans (map_zero _).symm), map_zero]

theorem size (g : ℕ) : aux_sym_7565.AuxNs32 g where
  indep := algebraicIndependent_empty_type
  base := rfl
  top := by
    rw [eq_top_iff]
    intro x _
    exact aux_mem_lem_110 _ x
  card_le := by simp
  size := ⟨fun e => e.elim, fun e => e.elim, fun i => i.elim0⟩

theorem aux_lem_9600 (e : ℕ) (r : ℝ) : ¬ aux_sym_7565.AuxNs995 e r := by
  rintro (⟨H, hH, -, h⟩ | ⟨H, hH, -, -, h⟩)
  · exact hH (eq_zero_of_aeval_lem_5 (σ := Fin 0 ⊕ Fin 0) H _ (algebraMap ℤ ℚ).injective_int h)
  · exact hH (eq_zero_of_aeval_lem_5 (σ := Fin 0) H _ (algebraMap ℚ ℚ).injective h)

end AuxNs1299

open AuxNs1299 in
theorem aux_decl_918 : AuxNs1299 :=
  ⟨aux_sym_7565, fun _ g _ aux_sym_5952 => ⟨size g, ⟨fun e => e.elim, fun i => i.elim0⟩, g, le_rfl, ⟨aux_sym_5952, fun e => e.elim⟩,
    aux_lem_9600 _ _⟩⟩

end aux_sym_5167.V.AuxNs1934.AuxNs47
