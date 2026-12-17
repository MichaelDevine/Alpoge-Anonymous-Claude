import Proofs.MvPolynomial.MvpolyZmodPrime2
import Proofs.General.AuxLemmas178
import Proofs.WittVector.WittNumberFieldMvpoly12
import Proofs.MvPolynomial.MvpolyComputableCard
import Proofs.NumberField.NumberFieldPlaceFinrank22

namespace aux_sym_5167.AuxStruct14
open E aux_sym_349

def auxDef_11267 (a k : ℕ) : ℕ := (2 * k + 2) ^ 3 ^ (a ^ 2 + a + 8)

def aux_sym_3224 (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ := (F (5 * a ^ 2) (auxDef_11267 a k) + 1) * auxDef_11267 a k

def auxDef_13421 (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (6 * a ^ 2) (1000 * k ^ 8) + 1)) ^ 2

def auxDef_10945 : ℕ → ℕ → ℕ := auxDef_13421 (aux_sym_3224 AuxStruct286.auxDef_4038)

def aux_sym_16 (d t : ℕ) : ℕ := max ((17 + 3 * aux_sym_9056 d t ^ 2) * d) (AuxNs306.auxDef_1065 (aux_sym_9989 AuxNs306.aux_decl_149 d t) + 1)

def size (d t : ℕ) : ℕ := aux_sym_10515 (auxDef_12660 AuxNs306.aux_decl_149 AuxNs306.auxDef_1065 AuxNs306.auxDef_11609 d t)

def auxDef_4400 (B : ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  aux_sym_5446 F.auxDef_4394 d t (B (aux_sym_16 d t) (size d t)) ((B (aux_sym_16 d t) (size d t) + 1) * size d t)

def auxDef_9218 (d t : ℕ) : ℕ := auxDef_4400 auxDef_10945 d t

end aux_sym_5167.AuxStruct14
