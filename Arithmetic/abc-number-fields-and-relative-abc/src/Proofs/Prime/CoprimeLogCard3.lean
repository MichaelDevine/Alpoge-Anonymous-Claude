import Proofs.MvPolynomial.MvpolyCoprimeLog
import Proofs.MvPolynomial.MvpolyZmodPrime3
import Proofs.General.AuxLemmas1307
import Proofs.NumberField.NumberFieldCard4
import Proofs.General.AuxLemmas1303
import Proofs.Measure.MeasurableMeasureZmodEq3
import Proofs.Measure.MeasureZmodPrimeDefs12
import Proofs.Topology.ZmodPrimeTendsto3
import Proofs.Topology.FilterNnrealLt
import Proofs.MvPolynomial.MvpolyAlgHomPrime10
import Proofs.MvPolynomial.MvpolySubmodulePrime21
import Proofs.WittVector.WittMvpolyFinrankLt
import Proofs.MvPolynomial.MvpolyPolyAlgHomNeZero6
import Proofs.Finset.FinsetSumEq18
import Proofs.MvPolynomial.MvpolySubmodulePrime23
import Proofs.MvPolynomial.MvpolySubmoduleAlgHomMem11
import Proofs.MvPolynomial.MvpolySubmodulePrime20
import Proofs.WittVector.WittMvpolySubmodule117
import Proofs.WittVector.WittMvpolySubmodule100
import Proofs.WittVector.WittMvpolyRingHom3
import Proofs.NumberField.NumberFieldMvpolyCoeff
import Proofs.WittVector.WittNumberFieldMvpoly73
import Proofs.WittVector.WittMvpolyLinearMapEq
import Proofs.WittVector.WittMvpolyRingHom7
import Proofs.NumberField.NumberFieldPolyFinsetLe6
import Proofs.NumberField.NumberFieldMvpolyFinsetLe8
import Proofs.NumberField.NumberFieldPlaceFinrank66
import Proofs.NumberField.NumberFieldMvpolyFinrank131
import Proofs.NumberField.NumberFieldFinrankRingHomLe3
import Proofs.NumberField.NumberFieldPlaceFinrankLe92
import Proofs.NumberField.NumberFieldIdealLogEq3
import Proofs.NumberField.NumberFieldIdealLogEq2
import Proofs.MvPolynomial.Mvpoly43
import Proofs.MvPolynomial.Mvpoly44
import Proofs.WittVector.WittMvpolyAlgHom5
import Proofs.WittVector.WittMvpolyRingHomDefs2
import Proofs.MvPolynomial.MvpolyPrimeAeval
import Proofs.MvPolynomial.MvpolyPrimeFinsetEq8
import Proofs.MvPolynomial.MvpolyAlgHomFinsetEqZero2
import Proofs.MvPolynomial.MvpolySubmodulePrimeLe19
import Proofs.General.NnrealCardLe
import Proofs.Topology.FilterNnrealSumLe3
import Proofs.Finset.ExpLogNnreal5
import Proofs.Topology.PrimeFilterNnrealLe5
import Proofs.Topology.PrimeFilterNnrealLe6
import Proofs.Metric.DistNnrealFinsetLe9
import Proofs.Topology.FilterNnrealFinset
import Proofs.Prime.PrimeLogFinsetLe14
import Proofs.General.AuxLemmas1393
import Proofs.General.AuxLemmas1370
import Proofs.MvPolynomial.Mvpoly46
import Proofs.Measure.MeasureZmodPrimeLe30
import Proofs.Topology.ZmodPrimeFilter16
import Proofs.MvPolynomial.MvpolyPrimeFinset14

namespace aux_sym_5167.aux_sym_6479
open E
def auxDef_11267 (a s n k : ℕ) : ℕ := (2 * k + 2) ^ ((4 * s + 14) * ((2 * s + 3) * a * n) + 10 *
    (s + 2))
def auxDef_13421 (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (10 ^ 4 * k ^ 8 * (F ((4 * s + 2) * a) s n (1000 * k ^ 8) + 1)) ^ 2

def auxDef_1745 (j : ℕ) : ℕ := 4 * j - j / 11 - 2
def depth (j : ℕ) : ℕ := 2 ^ auxDef_1745 j
def aux_decl_356 (j : ℕ) : ℕ := 600 * j
def aux_sym_303 (j : ℕ) : ℕ := 40 * (depth j + 1) ^ 2
def auxDef_2848 (j : ℕ) : ℕ := 10 * aux_sym_303 j * (2 * auxDef_1745 j + 5)
def auxDef_9395 (j : ℕ) : ℕ := 2 * auxDef_2848 j + 77 * aux_sym_303 j
def size (j : ℕ) : ℕ := auxDef_5837 (aux_decl_356 j) (auxDef_9395 j)
    (aux_sym_9444.aux_decl_936 2 (depth j) (auxDef_9395 j))
def aux_sym_8016 (B : ℕ → ℕ → ℕ → ℕ → ℕ) (j : ℕ) : ℕ :=
  B (3 * aux_decl_356 j + 5) 2 (depth j + 1) (size j) + 2
end aux_sym_5167.aux_sym_6479

noncomputable section
namespace aux_sym_5167.aux_sym_6479
open E aux_sym_4249

def cardDef_135 (C : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ], ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a →
      Fintype.card κ ≤ a →
    Fintype.card φ ≤ a → 0 < a → a ≤ k → 0 < n → n ≤ k → s ≤ k →
        C ι κ φ n s k (F a s n k) (F a s n k)

def auxDef_3064 : Prop := ∀ F, cardDef_135 mvpolyPrimeLogDef_3 F → cardDef_135 AuxStruct12 (auxDef_13421 F)

def auxDef_11104 : Prop := ∀ j : ℕ, 2 ≤ j → size j ≤ 2 ^ (48 * j * (depth j + 1))
def auxDef_8597 : Prop := ∀ n B x : ℕ, B ≤ aux_sym_4157.aux_sym_8097 2 x → coprimeLogDef_4 (n + 2) B →
  aux_sym_4157.NaturalInequalityAtInternal (1 / (n + 1)) (aux_sym_4157.aux_sym_8097 3 (x + 1) : ℕ)
def coprimeLogDef_5 (A C : ℝ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
  C < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) → Real.log c - Real.log (aux_sym_4157.aux_sym_9553 (a * b * c)) ≤
    A * Real.log c / (Real.logb 2 (Real.logb 2 (Real.logb 2 c)) - C)
def auxDef_13257 : Prop := ∀ A C : ℕ, 0 < A →
    (∀ j, 2 ≤ j → ∃ B ≤ aux_sym_4157.aux_sym_8097 2 (A * j + C), coprimeLogDef_4 j B) →
  coprimeLogDef_5 A (A + C + 1 : ℕ)

end aux_sym_5167.aux_sym_6479
