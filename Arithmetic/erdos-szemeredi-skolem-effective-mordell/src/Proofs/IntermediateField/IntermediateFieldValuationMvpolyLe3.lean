module
public import Proofs.General.AuxLemmas259

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
open scoped NNReal ENNReal
open IntermediateField

variable {F : Type} [Field F] [Algebra aux_sym_7787 F] {g : ℕ} {s : aux_sym_3292} {v : Valuation F ℝ≥0}

private theorem det_le_of_matrix_lem_17 {a : Matrix (Fin g) (Fin g) F} (h : ∀ i j, v (a i j) ≤ 1) : v a.det ≤ 1 := by
  rw [Matrix.det_apply']
  refine v.map_sum_le fun σ _ => ?_
  rw [map_mul, map_prod]
  refine mul_le_one' ?_ (Finset.prod_le_one' fun i _ => h _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]

private theorem aux_le_lem_4331 (hB : AuxNs1400) {T f : Fin g → F} {ψ φ : F} (hT : AuxNs564 v T) (hf : ∀ i, v (f i) ≤ 1)
    (e : aux_sym_198 aux_sym_7787 ψ T = aux_sym_198 aux_sym_7787 φ f) : v ψ ≤ v φ := by
  choose a ha hd using fun i => hT.span (f i) (hf i)
  obtain ⟨h₁, -, h₃⟩ := hB aux_sym_7787 F g T
  rw [h₁ φ f (Matrix.of a) hd] at e
  rw [((h₃ hT.basis).1 _).unique rfl e, map_mul]
  exact mul_le_of_le_one_right' (det_le_of_matrix_lem_17 ha)

public theorem aux_lem_26377 : auxDef_13138 := by
  intro hB hC hG hE hF hS hX F _ _ s v g
  have aux_sym_7565 (T : Fin g → F) (aux_sym_6589 : AuxNs3083 s v) (hT : AuxNs146 aux_sym_7787 T) (hg : AuxNs4021 s.v v T) :
      ∃ T' : Fin g → F, ValuationNnrealStruct s v T' := by
    obtain ⟨T', b, g', sep⟩ := hS F s v g T hT hg
    obtain ⟨y, hy⟩ := hX F s v g T' aux_sym_6589 b sep
    let E := adjoin aux_sym_7787 (Set.range T')
    let t : Fin g → E := fun i => ⟨T' i, subset_adjoin _ _ ⟨i, rfl⟩⟩
    have top : adjoin aux_sym_7787 (Set.range t) = ⊤ := by
      apply lift_injective
      rw [lift_adjoin, lift_top, ← Set.range_comp]
      rfl
    have aux_sym_3533 : AuxNs4021 s.v (v.comap (algebraMap E F)) t := fun P => by
      rw [← g' P, Valuation.comap_apply]
      exact congrArg v (MvPolynomial.aeval_algebraMap_apply F t P).symm
    exact ⟨T', aux_sym_6589, hE.1 E F s v y g t (hG aux_sym_7787 E g t s s.v _ (hC s).1 top aux_sym_3533).1 hy (hE.2 E s _ g t top aux_sym_3533), g',
      sep, y, hy⟩
  refine ⟨aux_sym_7565, ?_⟩
  rintro _ _ ⟨aux_sym_6589, T, ψ, hT, rfl, rfl⟩
  refine ⟨?_, fun f φ hf e => aux_le_lem_4331 hB hT hf e⟩
  obtain ⟨T', h⟩ := aux_sym_7565 T aux_sym_6589 hT.basis (hF F s v g T aux_sym_6589 hT)
  obtain ⟨ψ', e, -⟩ := ((hB aux_sym_7787 F g T').2.2 h.frame.basis).1 (aux_sym_198 aux_sym_7787 ψ T)
  exact ⟨T', ψ', h, e, le_antisymm (aux_le_lem_4331 hB h.frame hT.mem e.symm) (aux_le_lem_4331 hB hT h.frame.mem e)⟩

end aux_sym_5167.aux_sym_6953.Dual
