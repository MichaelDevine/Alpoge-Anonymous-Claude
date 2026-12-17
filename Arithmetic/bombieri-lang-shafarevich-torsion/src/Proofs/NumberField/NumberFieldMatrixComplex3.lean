import Proofs.General.AuxModule57
import Proofs.MvPolynomial.MvpolyMatrix
import Proofs.Matrix.MatrixRingHomPrimeDefs
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly6
import Proofs.NumberField.NumberFieldMvpolyMatrix41

namespace aux_sym_4191.H

open NumberField AuxNs1944 AuxNs372 Matrix Complex

def aux_sym_1951 (Φ : ℕ → ℕ) : Prop := Computable Φ ∧ Monotone Φ

variable {f g : ℕ → ℕ}

theorem AuxNs307.aux_decl_411 (h : AuxNs307 f) : aux_sym_1951 f := ⟨h.1, h.2.1⟩

theorem aux_lem_6600 (k : ℕ) : aux_sym_1951 fun _ => k := ⟨.const _, monotone_const⟩

theorem aux_lem_26101 : aux_sym_1951 fun n => n := ⟨.id, monotone_id⟩

theorem aux_sym_1951.add (h : aux_sym_1951 f) (k : aux_sym_1951 g) : aux_sym_1951 fun n => f n + g n := ⟨AuxNs3433.aux_sym_10502 h.1 k.1, h.2.add k.2⟩

theorem aux_sym_1951.mul (h : aux_sym_1951 f) (k : aux_sym_1951 g) : aux_sym_1951 fun n => f n * g n :=
  ⟨AuxNs3433.aux_sym_828 h.1 k.1, fun _ _ e => Nat.mul_le_mul (h.2 e) (k.2 e)⟩

theorem aux_sym_1951.pow (h : aux_sym_1951 f) (k : aux_sym_1951 g) : aux_sym_1951 fun n => (f n + 1) ^ g n :=
  ⟨AuxNs3433.aux_lem_67 (AuxNs3433.aux_sym_10502 h.1 (.const 1)) k.1, fun _ _ e =>
    (Nat.pow_le_pow_left (Nat.succ_le_succ (h.2 e)) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (k.2 e))⟩

theorem aux_sym_1951.comp (h : aux_sym_1951 f) (k : aux_sym_1951 g) : aux_sym_1951 fun n => f (g n) := ⟨h.1.comp k.1, h.2.comp k.2⟩

theorem AuxNs307.at (h : AuxNs307 f) (k : aux_sym_1951 g) : aux_sym_1951 fun n => f (g n) := h.aux_decl_411.comp k

theorem aux_sym_1951.aux_sym_3044 (h : aux_sym_1951 f) (k : ∀ n, n < f n) : AuxNs307 f := ⟨h.1, h.2, k⟩

theorem aux_sym_1951.aux_sym_2063 (h : aux_sym_1951 f) : AuxNs307 fun n => f n + n + 1 :=
  ((h.add aux_lem_26101).add (aux_lem_6600 1)).aux_sym_3044 fun n => by omega

variable {L : AuxStruct297} [NumberField L] {m n : ℕ}
end aux_sym_4191.H
