import Proofs.MvPolynomial.MvpolyZmodPrime3
import Proofs.General.AuxLemmas1307
import Proofs.General.AuxLemmas1396
import Proofs.Measure.MeasureZmodPrimeLe30
import Proofs.Topology.ZmodPrimeFilter16
import Proofs.MvPolynomial.MvpolyPrimeFinset14
import Proofs.MvPolynomial.MvpolyNnrealCardLe3

namespace aux_sym_5167.AuxNs258
open E aux_sym_349 E.AuxNs6786 aux_sym_9444
open AuxStruct14 (aux_lem_6451)

theorem aux_lem_22129 {y c y' a : ℕ} (h : AuxNs1162 0 y c a) (le : y + c ≤ y') : AuxNs1162 0 y' 0 a :=
  le_trans h (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos le))

theorem aux_lem_26680 {y i a : ℕ} (h : a ≤ 2 ^ i) (le : i ≤ y) : AuxNs1162 0 y 0 a :=
  aux_lem_13695 (h.trans (Nat.pow_le_pow_right two_pos le))

theorem aux_lem_29463 {y i a K : ℕ} (hy : 20 ≤ y) (ha : a ^ 2 ≤ 2 ^ i) (hi : i ≤ y)
    (hb : AuxNs1162 0 y 0 ((2 * a ^ 2) ^ a ^ 2)) (hK : AuxNs1162 0 y 0 K) :
        AuxNs1162 0 (y + 3 * i + 100) 0 (aux_sym_5792.aux_decl_712 (a ^ 2) a K) := by
  have n := @aux_lem_2205 0 y hy
  have one : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have b : AuxNs1162 0 y 0 (a ^ 2) := aux_lem_26680 ha hi
  have A : AuxNs1162 0 y 0 a := b.aux_sym_224 (Nat.le_self_pow two_ne_zero a)
  have E := ((((n 100).mul (b.add (n 1))).mul hK).mul
      ((((((n (10 ^ 4)).mul (b.pow 2)).mul hb).mul hK).add (n 1)))).mono
    (c' := 20) (by decide)
  have Ab := (((n 4).mul A).mul (((n 5).add ((b.add (n 2)).mul E)).add ((n 2).mul b))).mono
      (c' := 30) (by decide)
  have H := aux_lem_6451
    (((aux_lem_6451 (n 3) (show 25 + a ^ 2 ≤ 2 ^ (i + 5) by rw [pow_add]; omega)).mul
      (aux_lem_6451 E (show a ^ 2 + 2 ≤ 2 ^ (i + 5) by rw [pow_add]; omega))).mono
          (c' := 22) (by decide))
    (show 8 * a ^ 2 ≤ 2 ^ (i + 3) by rw [pow_add]; omega)
  have up : ∀ {c z : ℕ}, AuxNs1162 0 y c z → c ≤ 30 → AuxNs1162 0 (y + 2 * i + 30) 0 z :=
      fun h hc => aux_lem_22129 h (by omega)
  have Y := (((((((up (n 7) (by decide)).mul (up A (by decide))).mul (aux_lem_22129 H (by omega))).mul
    (up b (by decide))).mul ((up E (by decide)).pow 3)).mul ((up Ab le_rfl).pow 2))).mono (c' := 20)
        (by decide)
  have Z := aux_lem_6451 Y (show 2 * a ^ 2 ≤ 2 ^ (i + 1) by rw [pow_add]; omega)
  have X := (((((n 100).mul b).mul A).mul (E.pow 3)).mul Ab).mono (c' := 40) (by decide)
  exact aux_lem_22129 ((((aux_lem_22129 X (show _ ≤ y + 3 * i + 60 by omega)).mul
      (aux_lem_22129 Z (by omega))).add
    (aux_lem_22129 (n 100) (by omega))).mono (c' := 4) (by decide)) (by omega)

end aux_sym_5167.AuxNs258
