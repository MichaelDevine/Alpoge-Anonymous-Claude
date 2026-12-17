import Proofs.Prime.CoprimeLogNnreal
import Proofs.Measure.MeasureIntegrableIntegralLe53
import Proofs.Measure.MeasureIntegralFilterIff2
import Proofs.Measure.MeasureEventuallyFilter28
import Proofs.Measure.MeasureMatrixEventually3
import Proofs.Polynomial.PolyMatrixDetEq36
import Proofs.Measure.MeasureSubgroupTendstoDefs2
import Proofs.Measure.MeasureIntegralFilter12

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs124
open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_10020

variable {A : aux_sym_279} (d : AuxNs273 A)

def AuxNs3026 (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) : ℝ := d.deg T + Real.log q * A.aux_sym_7820 q T n

def logDef_120 (q : Nat.Primes) (n : A.X q) (y : A.M.F) : ℝ := d.D y - Real.log q * (A.pl q).b y n

def logDef_89 (A : aux_sym_279) (q : Nat.Primes) (U U' : A.M.Sub Unit) : ℝ :=
  AuxNs1675.logSumDef_10 A U U' - Real.log q * A.auxDef_9267 q U U'

def aux_sym_953 {k : ℕ} (E : AuxNs3693 A k) : ℝ :=
  ∑ v, d.D (E.z v) - d.D (E.aux_sym_347 (0, 1)) + 186 * (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * E.H * E.aux_sym_5734)

abbrev aux_decl_657 (A : aux_sym_279) (g : aux_sym_4202 aux_sym_247) (T : A.M.Sub Unit) : A.M.Sub Unit := (A.act.hom g).app Unit T

def auxDef_12172 (I : Finset aux_sym_247) (g : aux_sym_4202 aux_sym_247) : Prop := ∃ K, Disjoint I K ∧ Renaming g.1 K

structure AuxNs215 (A : aux_sym_279) (I : Finset aux_sym_247) (Φ : A.M.F → ℝ) (aux_sym_4644 : ℕ) (a a' μ : ℝ) : Prop where
  box : ∀ y z, A.AuxNs1526 y → A.AuxNs1526 z → aux_sym_10033.AuxNs2652 y aux_sym_4644 → aux_sym_10033.AuxNs2652 z aux_sym_4644 → Φ y + Φ z - μ ≤ Φ (y ⊞₂ z)
  inv : ∀ g y, auxDef_12172 I g → A.AuxNs1526 y → aux_sym_10033.AuxNs2652 y aux_sym_4644 → Φ y - a' * aux_sym_2804 y.aux_sym_2728 ≤ Φ (A.toAuxStruct53.aux_sym_192 g y)
  le : ∀ y, A.AuxNs1526 y → aux_sym_10033.AuxNs2652 y aux_sym_4644 → Φ y ≤ a * aux_sym_2804 y.aux_sym_2728

end aux_sym_5167.E.AuxNs124
