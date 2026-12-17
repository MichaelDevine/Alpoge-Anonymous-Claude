module
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Galois.GaloisNumberFieldEnnrealEq2
public import Proofs.Galois.GaloisNumberFieldMatrix42

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256
namespace AuxNs4158
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {k : ℕ}

def auxDef_3330 (E : h.AuxNs4061 k) (v : Fin k) (a : ℤ) (e : ℕ) : h.W.M.Sub (Fin e) :=
  AuxStruct26.Sub.map (aux_sym_10033.matrixDef_277 (E.g v) e) (aux_sym_10033.aux_sym_3244 fun i : Fin e => (E.z v).step ((a : ℝ) - (i : ℝ)))

def iInfDef_7 (E : h.AuxNs4061 k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) : h.W.M.Sub (Fin e) :=
  ⨅ v, auxDef_3330 E v (n * s v) e

open Polynomial in
def auxDef_1284 (h : AuxStruct6 L) (q : ℕ) {r : ℕ} (G : h.W.M.Sub (Fin r)) : h.W.M.Sub (Fin (r - q)) :=
  AuxStruct26.Sub.aux_sym_254 (toF (aux_sym_10033.polyMatrixCoeffDef_3 (X ^ q : (𝓞 L)[X]) (r - q) r)) G

def aux_decl_958 (h : AuxStruct6 L) (i : ℕ) {r : ℕ} (G : h.W.M.Sub (Fin r)) : h.W.M.Sub Unit :=
  AuxStruct26.Sub.map (toF (aux_sym_10033.aux_sym_271 (𝓞 L) (r - i) 0)) (auxDef_1284 h i G)

theorem matrix_eq_lem_211 (e : ℕ) :
    (toF (aux_sym_10033.aux_sym_271 (𝓞 L) e 0) : Matrix Unit (Fin e) L) = aux_sym_10033.aux_sym_8762 ((0 : L), (1 : L)) e := by
  ext u j
  by_cases hj : (j : ℕ) = 0
  · simp [toF, aux_sym_10033.aux_sym_271, aux_sym_10033.aux_sym_8762, hj]
  · simp [toF, aux_sym_10033.aux_sym_271, aux_sym_10033.aux_sym_8762, hj, zero_pow hj]

end AuxNs4158
end aux_sym_9833.Field
