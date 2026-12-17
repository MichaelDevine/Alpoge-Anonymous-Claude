import Proofs.General.AuxLeLemmas95
import Proofs.NumberField.NumberFieldMvpolyPolyLe39
import Proofs.General.AuxLemmas1162
import Proofs.General.AuxLemmas255

namespace aux_sym_5167.aux_sym_10678.AuxNs239
open aux_sym_5167.E.AuxNs306

def auxDef_10318 (aux_sym_7170 : ℕ → ℕ → ℕ) (size : ℕ → ℕ) : ℕ → ℕ := ((auxDef_6524 auxDef_827 ∘ auxDef_2424) ∘ size) ∘ auxDef_3999 aux_sym_7170

def auxDef_13872 (B : ℕ → ℕ) (aux_sym_7170 : ℕ → ℕ → ℕ) (size : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  auxDef_7485 (auxDef_3999 aux_sym_7170) (auxDef_7485 size (auxDef_7485 auxDef_2424
    fun g m => (B (auxDef_13984 auxDef_827 g m) + 1) * auxDef_13984 auxDef_827 g m))

def auxDef_6993 (B : ℕ → ℕ) (aux_sym_7170 : ℕ → ℕ → ℕ) (size : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  auxDef_13638 (auxDef_10318 aux_sym_7170 size) (auxDef_13872 B aux_sym_7170 size)

variable {B : ℕ → ℕ} {aux_sym_7170 : ℕ → ℕ → ℕ} {size : ℕ → ℕ}

theorem aux_lem_16700 (hB : cardDef_25 B) (hA : auxDef_3226 aux_sym_7170 size) :
    AuxNs3934 (auxDef_10318 aux_sym_7170 size) (auxDef_13872 B aux_sym_7170 size) :=
  aux_lem_20198 hB aux_lem_3748 aux_lem_19028 hA (of_prime_lem_108 aux_sym_5167.aux_sym_10678.aux_sym_1567 aux_sym_7170)

theorem aux_lem_15932 (hB : cardDef_25 B) (hA : auxDef_3226 aux_sym_7170 size) (d n : ℕ) :
    aux_sym_4157.SharpInequalityAtInternal d (1 / (n + 1)) (auxDef_6993 B aux_sym_7170 size d n) :=
  aux_lem_30902 (aux_lem_16700 hB hA) d n

theorem aux_lem_14995 (hA : auxDef_3226 aux_sym_7170 size) (d n : ℕ) :
    aux_sym_4157.SharpInequalityAtInternal d (1 / (n + 1)) (auxDef_6993 aux_sym_5167.E.aux_sym_9577 aux_sym_7170 size d n) :=
  aux_lem_15932 aux_sym_5167.aux_lem_1948 hA d n

end aux_sym_5167.aux_sym_10678.AuxNs239
