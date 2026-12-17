import Proofs.MvPolynomial.MvpolyMatrixDet128
import Proofs.MvPolynomial.MvpolySubmoduleLinearMap5
set_option autoImplicit false

theorem aux_sym_7646.aux_lem_24028 : aux_sym_7646.linearMapIdealAlgHomDef := by
  intro N K L _ _ _ I
  refine ⟨le_antisymm (fun _ h => aux_sym_7646.aux_sym_8971.aux_decl_44 h) Ideal.le_comap_map, le_antisymm (fun g h => aux_sym_7646.aux_sym_8971.aux_decl_16 fun p l => ?_) (Ideal.map_le_iff_le_comap.2 fun f h l => ?_),
    fun ι κ _ M g p h => ⟨fun i => aux_sym_7646.aux_sym_8971.aux_decl_188 p (g i), fun i => aux_sym_7646.aux_sym_8971.co p (g i), fun j => ?_⟩⟩
  · obtain ⟨e, m⟩ := h l
    refine ⟨e, ?_⟩
    rw [← aux_sym_7646.aux_sym_8971.aux_sym_255, aux_sym_7646.aux_sym_8971.aux_sym_9569]
    exact aux_sym_7646.aux_sym_8971.aux_sym_208 p m
  · obtain ⟨e, m⟩ := h l
    refine ⟨e, ?_⟩
    rw [← aux_sym_7646.aux_sym_8971.aux_sym_9569 (K := K), ← map_mul]
    exact Ideal.mem_map_of_mem _ m
  · simpa only [aux_sym_7646.aux_sym_8971.aux_sym_6786, aux_sym_7646.aux_sym_8971.aux_sym_255] using aux_sym_7646.aux_sym_8971.aux_sym_208 p (h j)
