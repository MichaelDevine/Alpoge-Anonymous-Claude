module
public import Proofs.NumberField.NumberFieldMatrixFinrank49

@[expose] public section

noncomputable section
open scoped BigOperators
namespace aux_sym_9833.Field.AuxNs1786
open aux_sym_4249

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]

def auxDef_7657 (b : Module.Basis D ℚ L) : Module.Basis D ℚ L :=
  (Algebra.traceForm ℚ L).dualBasis (traceForm_nondegenerate ℚ L) b

def aux_sym_153 (b : Module.Basis D ℚ L) :
    Matrix ((Unit × D) × (L ≃ₐ[ℚ] L)) ((Unit × D) × (Unit × D)) ℚ :=
  fun p q => b.repr (p.2 (b q.2.2) * b q.1.2) p.1.2

def matrixAlgHomDef (b : Module.Basis D ℚ L) :
    Matrix ((Unit × D) × (Unit × D)) ((Unit × D) × (L ≃ₐ[ℚ] L)) ℚ :=
  fun q p => b.repr (p.2 (auxDef_7657 b q.2.2) * b p.1.2) q.1.2

theorem sum_eq_lem_322 (b : Module.Basis D ℚ L) (a z : L) (i : D) :
    ∑ p, b.repr z p * b.repr (a * b p) i = b.repr (a * z) i := by
  conv_rhs => rw [← b.sum_repr z]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, Finsupp.coe_finset_sum,
    Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]

theorem trace_eq_lem_65 (b : Module.Basis D ℚ L) (c c' : D) :
    Algebra.trace ℚ L (auxDef_7657 b c * b c') = if c' = c then 1 else 0 := by
  rw [← Algebra.traceForm_apply]
  exact LinearMap.BilinForm.apply_dualBasis_left _ _ _ _

theorem alg_hom_sum_eq_lem_6 (b : Module.Basis D ℚ L) (c c' i j : D) :
    ∑ σ : L ≃ₐ[ℚ] L, b.repr (σ (auxDef_7657 b c) * (σ (b c') * b j)) i =
      (if c' = c then 1 else 0) * (if j = i then 1 else 0) := by
  have h : ∑ σ : L ≃ₐ[ℚ] L, σ (auxDef_7657 b c) * (σ (b c') * b j) =
      algebraMap ℚ L (Algebra.trace ℚ L (auxDef_7657 b c * b c')) * b j := by
    rw [trace_eq_sum_automorphisms, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, mul_assoc]
  rw [← Finsupp.finset_sum_apply, ← map_sum, h, trace_eq_lem_65, ← Algebra.smul_def, map_smul,
    Finsupp.smul_apply, b.repr_self, Finsupp.single_apply, smul_eq_mul]

theorem aux_eq_lem_8327 (b : Module.Basis D ℚ L) : matrixAlgHomDef b * aux_sym_153 b = 1 := by
  ext ⟨⟨u, i⟩, ⟨u', c⟩⟩ ⟨⟨v, j⟩, ⟨v', c'⟩⟩
  simp only [Matrix.mul_apply, aux_sym_153, matrixAlgHomDef, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  rw [Finset.sum_comm]
  simp_rw [mul_comm (b.repr (_ * b _) i), sum_eq_lem_322, alg_hom_sum_eq_lem_6]
  cases u; cases u'; cases v; cases v'
  by_cases hij : j = i <;> by_cases hc : c' = c <;> simp [hij, hc] <;> aesop

open Classical in
theorem aux_eq_lem_14864 (b : Module.Basis D ℚ L) : aux_sym_153 b * matrixAlgHomDef b = 1 := by
  have hcard : Fintype.card ((Unit × D) × (L ≃ₐ[ℚ] L)) = Fintype.card ((Unit × D) × (Unit × D)) := by
    simp only [Fintype.card_prod, Fintype.card_unit, one_mul]
    rw [Fintype.card_eq_nat_card (α := L ≃ₐ[ℚ] L), IsGalois.card_aut_eq_finrank,
      Module.finrank_eq_card_basis b]
  exact (Matrix.mul_eq_one_comm_of_card_eq _ _ ℚ hcard).mpr (aux_eq_lem_8327 b)

end aux_sym_9833.Field.AuxNs1786
