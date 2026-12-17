import Proofs.Topology.ZmodPrimeTendstoLe
import Proofs.Topology.ZmodPrimeFilter
import Proofs.Measure.MeasureZmodPrime48
import Proofs.Measure.MeasurePrimeFilterMem

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs1028.AuxNs5013

structure LogStruct7 (n b C : ℕ) (c₀ J t : ℝ) : Prop where
  aux_sym_1586 : Real.log J ≤ t
  fld_979 : 20 ≤ J
  fld_1177 : 20 ≤ b
  fld_2889 : (C : ℝ) ≤ t ∧ 11 * (n : ℝ) + 20 ≤ t ∧ c₀ ≤ t ^ 2
  fld_2932 : t ^ C ≤ J
  fld_2533 : t ^ (10 * (b + 30)) ≤ J

structure AuxNs3457 {A : aux_sym_279} (d : AuxNs273 A) (n : ℕ) where
  fld_506 : ℕ
  fld_339 : ℕ
  aux_sym_9884 : ℝ
  scale : ℝ
  aux_sym_9712 : d.aux_decl_646 aux_sym_9884
  aux_sym_9646 : LogStruct7 n fld_506 fld_339 aux_sym_9884 scale (Real.log scale)
  aux_sym_5969 : ∀ P : Nat.Primes, AuxNs5297 (p := P) (A.res P) n
  fld_1627 : ∀ P : Nat.Primes, AuxNs5297 (p := P) (A.res P) n
  aux_sym_7346 : AuxNs4072 d fld_506 fld_339 scale
    (aux_sym_8493 (1 / 2) (aux_sym_36 scale) (Real.log scale ^ fld_506)) aux_sym_5969
  aux_sym_5309 : ∀ P : Nat.Primes, scale ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * scale ^ 10 →
    AuxNs4096.AuxNs3623.AuxNs5031 (aux_sym_36 scale)
      (aux_sym_8493 (1 / 2) (aux_sym_36 scale) (Real.log scale ^ fld_506))
      (aux_sym_7722 fld_506 scale) (fld_1627 P) (aux_sym_5969 P)

namespace AuxNs3457
variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ}

def logDef_146 (W : AuxNs3457 d n) : ℝ := Real.log W.scale

def logFinsetDef_4 (W : AuxNs3457 d n) : Finset ℝ :=
  aux_sym_8493 (1 / 2) (aux_sym_36 W.scale) (Real.log W.scale ^ W.fld_506)

end AuxNs3457

def auxDef_9478 : ℝ := 10 ^ 30

def filterDef_4 {A : aux_sym_279} (d : AuxNs273 A) (n : ℕ) : Filter (AuxNs3457 d n) :=
  Filter.principal {W | auxDef_9478 ≤ W.logDef_146}

class AuxNs5186 (Q x : ℝ) (w : outParam ℤ) : Prop where
  abs_le : |x| ≤ Q ^ w

def primeFinsetDef_10 (J : ℝ) : Finset Nat.Primes :=
  ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime).subtype Nat.Prime

namespace AuxNs3457
variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (W : AuxNs3457 d n)

def aux_sym_9537 : ℕ := ⌊W.logDef_146 ^ (W.fld_506 + 5)⌋₊

def aux_sym_4213 : ℝ := 3 / √W.logDef_146

def aux_sym_2456 : ℝ :=
  2 * W.logDef_146 ^ 2 * (W.logDef_146 ^ (W.fld_506 + W.fld_339) +
    2 * W.aux_sym_9884 * W.logDef_146 ^ (2 * W.fld_506 + 10))

def aux_sym_3221 : ℝ := 2 * W.logDef_146 ^ 2 * (3 + 2 * W.logDef_146 ^ (W.fld_506 - 5))

def aux_sym_2535 : ℝ := √(2 * n) * aux_sym_36 W.scale * (aux_sym_7722 W.fld_506 W.scale : ℝ)

def aux_sym_3088 (k : ℕ) (s : ℝ) : ℝ := aux_sym_36 W.scale * (n * aux_sym_10288 W.scale W.logFinsetDef_4) +
  2 * n * k * (2 + 2 * n + n * s) * (W.logFinsetDef_4.card + 1) ^ 2 *
    (aux_sym_7722 W.fld_506 W.scale : ℝ) ^ 2 / ⌈W.scale ^ 10⌉₊

end AuxNs3457

end aux_sym_4781
