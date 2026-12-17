import Proofs.Scheme.SchemeNumberFieldRingHom5
import Proofs.IntermediateField.IntermediateFieldNumberFieldList
import Proofs.Matrix.MatrixDetFinset14

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs25 aux_sym_4781.AuxNs5210
namespace AuxNs4304.AuxNs2639

open Finset Matrix AuxNs237

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def aux_decl_239 (δ : Fin n → ℚ) (b k H : ℕ) : Part (Finset (AuxNs2861 n)) :=
  (Nat.rfind fun B => Part.some (decide (auxDef_7293 T H B fun _ => True))).map (aux_sym_7596 T δ b k H)

def finsetDef_223 (E : ℕ) (δ : Fin n → ℚ) (b : ℕ) : Part (Finset (AuxNs2861 n)) :=
  let S := auxDef_5756 (b + n) (detSumDef_2 T δ b) E
  let k := (auxDef_9525 (b + n) S).factorial
  aux_decl_239 T δ b k (auxDef_13821 (b + n) (detSumDef_2 T δ b) S + 2 * aux_sym_608 b k ^ 2)

def finsetDef_204 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (δ : Fin n → ℚ) (b : ℕ) : Part (Finset (AuxNs2861 n)) :=
  finsetDef_223 T (auxDef_1357 e C (b + n)) δ b

noncomputable def auxDef_281 {K : intermediateFieldDef_13} (β : Module.Basis (Fin n) ℚ K) (v : Fin n → ℚ) : aux_sym_7787 :=
  (∑ i, v i • β i : K)

noncomputable def AuxNs2861.aux_decl_158 {K : intermediateFieldDef_13} (β : Module.Basis (Fin n) ℚ K) (x : AuxNs2861 n) :
    listDef_93 :=
  (x.1.map (auxDef_281 β), x.2.map (·.map (Prod.map (auxDef_281 β) id)))

end AuxNs4304.AuxNs2639
