import Proofs.NumberField.NumberFieldMatrixFinrank29
import Proofs.Matrix.MatrixLinearMapSubgroupIff

namespace AuxNs4304.AuxNs98

namespace AuxNs1969

open NumberField Height

variable {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']

noncomputable abbrev aux_decl_226 (i : L →+* ℂ) : IntermediateField ℚ ℂ := i.toRatAlgHom.fieldRange

theorem aux_lem_384 (i : L →+* ℂ) (x : L) : i x ∈ aux_decl_226 i := AlgHom.mem_fieldRange.2 ⟨x, rfl⟩

instance (i : L →+* ℂ) : FiniteDimensional ℚ (aux_decl_226 i) :=
  Module.Finite.of_surjective
    ({ toFun := fun x => ⟨i x, aux_lem_384 i x⟩
       map_add' := fun x y => Subtype.ext (map_add i x y)
       map_smul' := fun c x => Subtype.ext (map_rat_smul i c x) } : L →ₗ[ℚ] aux_decl_226 i)
    fun z => by
      obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.1 z.2
      exact ⟨x, Subtype.ext hx⟩

noncomputable abbrev aux_sym_10763 (i : L →+* ℂ) (i' : L' →+* ℂ) : IntermediateField ℚ ℂ := aux_decl_226 i ⊔ aux_decl_226 i'

instance (i : L →+* ℂ) (i' : L' →+* ℂ) : NumberField (aux_sym_10763 i i') := {}

noncomputable def left (i : L →+* ℂ) (i' : L' →+* ℂ) : L →+* aux_sym_10763 i i' :=
  i.codRestrict (aux_sym_10763 i i') fun x => le_sup_left (a := aux_decl_226 i) (b := aux_decl_226 i') (aux_lem_384 i x)

noncomputable def right (i : L →+* ℂ) (i' : L' →+* ℂ) : L' →+* aux_sym_10763 i i' :=
  i'.codRestrict (aux_sym_10763 i i') fun x => le_sup_right (a := aux_decl_226 i) (b := aux_decl_226 i') (aux_lem_384 i' x)

theorem aux_lem_11091 {ι : Type} (i : L →+* ℂ) (i' : L' →+* ℂ) {v : ι → ℂ} {y : ι → L} {y' : ι → L'}
    (h : AuxNs352 i y v) (h' : AuxNs352 i' y' v) :
    ∃ μ : aux_sym_10763 i i', μ ≠ 0 ∧ (fun j => right i i' (y' j)) = μ • fun j => left i i' (y j) := by
  obtain ⟨κ, hκ, rfl⟩ := h
  obtain ⟨κ', hκ', e⟩ := h'
  have key : ∀ j, κ * i (y j) = κ' * i' (y' j) := fun j => congrFun e j
  by_cases hy : ∀ j, y j = 0
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]
    funext j
    have d : i' (y' j) = 0 := by
      have := key j
      rw [hy j, map_zero, mul_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hκ'
    rw [(map_eq_zero i').1 d, hy j, map_zero, map_zero]
  · simp only [not_forall] at hy
    obtain ⟨j₀, aux_sym_1391⟩ := hy
    have h₀ : i (y j₀) ≠ 0 := (map_ne_zero i).2 aux_sym_1391
    have h₀' : y' j₀ ≠ 0 := by
      intro d
      have := key j₀
      rw [d, map_zero, mul_zero] at this
      exact mul_ne_zero hκ h₀ this
    refine ⟨right i i' (y' j₀) / left i i' (y j₀), div_ne_zero ((map_ne_zero _).2 h₀') ((map_ne_zero _).2 aux_sym_1391),
      funext fun j => Subtype.ext ?_⟩
    show i' (y' j) = i' (y' j₀) / i (y j₀) * i (y j)
    rw [div_mul_eq_mul_div, eq_div_iff h₀]
    refine mul_left_cancel₀ hκ' ?_
    linear_combination (-(i (y j₀))) * key j + i (y j) * key j₀

end AuxNs1969

theorem aux_sym_4916 : AuxNs1969 := by
  intro ι L L' _ _ _ _ _ i i' v y y' h h'
  obtain ⟨μ, hμ, e⟩ := AuxNs1969.aux_lem_11091 i i' h h'
  rw [← aux_sym_9224.aux_sym_4554.finrank_of_ring_hom_lem (AuxNs1969.left i i') y, ← aux_sym_9224.aux_sym_4554.finrank_of_ring_hom_lem (AuxNs1969.right i i') y', e,
    Height.logHeight_smul_eq_logHeight _ hμ]

end AuxNs4304.AuxNs98
