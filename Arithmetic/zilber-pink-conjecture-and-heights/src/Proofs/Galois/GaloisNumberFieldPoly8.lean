module
public import Proofs.Galois.GaloisNumberFieldPoly9
public import Proofs.Polynomial.PolyMatrixFinset10

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field.AuxNs4158.AuxNs5904
open aux_sym_4249 Polynomial
open aux_sym_9833.AuxNs4795 (auxDef_6335 sumDef_10 finset_sum_eq_lem_126 poly_sum_le_lem_3 sum_eq_lem_852 coeff_eq_of_poly_lem_51 coeff_eq_of_poly_lem_58 poly_le_lem_114 poly_sum_le_of_finset_lem_3 aux_eq_lem_16603 aux_eq_lem_916 sum_prod_eq_of_finset_lem_36 aux_lem_8624 aux_lem_2990 eq_zero_of_poly_finset_lem)

section complexDef_540
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {k : ℕ} (E : h.AuxNs4061 k) (s : Fin k → ℕ)
  (e : ℕ)

def auxDef_5831 (v : Fin k) (a : Fin 2) : L × L := (E.g v a 0, E.g v a 1)

def matrixCoeffSumDef : Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) L := fun r c =>
  Sum.elim (fun j : Fin e => (polyProdDef_13 E s * X ^ (j : ℕ)).coeff r)
    (fun p => (auxDef_6335 s e (auxDef_5831 E) p).coeff r) c

theorem prod_eq_lem_131 : polyProdDef_13 E s = ∏ v, polyDef_48 (auxDef_5831 E v 0) ^ s v := rfl

theorem sum_eq_lem_291 (r : Fin (e + ∑ v, s v)) (j : Fin e) :
    matrixCoeffSumDef E s e r (Sum.inl j) = aux_sym_10033.polyMatrixCoeffDef_3 (polyProdDef_13 E s) e (e + ∑ v, s v) r j := rfl

theorem coeff_eq_of_sum_lem (r : Fin (e + ∑ v, s v)) (p : Σ v, Fin (s v)) :
    matrixCoeffSumDef E s e r (Sum.inr p) = (auxDef_6335 s e (auxDef_5831 E) p).coeff r := rfl

theorem sum_lem_245 (x : Fin e ⊕ (Σ v, Fin (s v)) → h.W.M.W) :
    aux_sym_47 h.W.M.W (matrixCoeffSumDef E s e) x =
      aux_sym_47 h.W.M.W (aux_sym_10033.polyMatrixCoeffDef_3 (polyProdDef_13 E s) e (e + ∑ v, s v)) (fun j => x (Sum.inl j)) +
        ∑ p, polyCoeffDef_4 (e + ∑ v, s v) (auxDef_6335 s e (auxDef_5831 E) p) (x (Sum.inr p)) := by
  funext r
  simp only [aux_sym_9294, Fintype.sum_sum_type, Pi.add_apply, Finset.sum_apply, polyCoeffDef_4, sum_eq_lem_291, coeff_eq_of_sum_lem]

end complexDef_540

end aux_sym_9833.Field.AuxNs4158.AuxNs5904
