module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation22

@[expose] public section

namespace aux_sym_4157.Pair

open MvPolynomial

variable (P : Pair)

def aux_decl_45 (g : MvPolynomial (Fin (P.M + 1)) ℚ) : Subalgebra ℚ P.K :=
  Algebra.adjoin ℚ (insert (aeval P.x g)⁻¹ (Set.range P.x))

theorem mem_of_mvpoly_lem_30 (g : MvPolynomial (Fin (P.M + 1)) ℚ) (i : Fin (P.M + 1)) : P.x i ∈ P.aux_decl_45 g :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

theorem aux_mem_lem_1120 (g : MvPolynomial (Fin (P.M + 1)) ℚ) : (aeval P.x g)⁻¹ ∈ P.aux_decl_45 g :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

theorem of_mvpoly_lem_31 (g : MvPolynomial (Fin (P.M + 1)) ℚ) : (P.aux_decl_45 g).FG := by
  classical
  refine ⟨insert (aeval P.x g)⁻¹ (Finset.univ.image P.x), ?_⟩
  simp [aux_decl_45]

def AuxNs5284.mvpolyDef_247 {N : ℕ} {f : Fin N → P.K} (g : MvPolynomial (Fin (P.M + 1)) ℚ)
    (hf : ∀ i, f i ∈ P.aux_decl_45 g) : P.AuxNs5284 f where
  A := P.aux_decl_45 g
  fg := P.of_mvpoly_lem_31 g
  aux_sym_6316 := P.mem_of_mvpoly_lem_30 g
  aux_sym_4011 := hf

end aux_sym_4157.Pair
