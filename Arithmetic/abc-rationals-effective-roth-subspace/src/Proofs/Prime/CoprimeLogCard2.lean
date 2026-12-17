import Proofs.MvPolynomial.MvpolySubmoduleRingHom8
import Proofs.MvPolynomial.MvpolyPrimeLog9
import Proofs.General.AuxLemmas1307
import Proofs.General.AuxLemmas1303
import Proofs.Measure.MeasurableZmodPrimeEq
import Proofs.Measure.MeasureZmodPrimeDefs11
import Proofs.Topology.ZmodPrimeFilter11
import Proofs.General.Nnreal22
import Proofs.Topology.FilterNnrealSumLe2
import Proofs.Finset.ExpLogNnreal3
import Proofs.Topology.PrimeFilterNnrealLe3
import Proofs.Topology.PrimeFilterNnrealLe4
import Proofs.Metric.DistNnrealFinsetLe7
import Proofs.General.AuxLemmas1309
import Proofs.Measure.MeasureZmodPrimeLe28
import Proofs.MvPolynomial.MvpolyPrimeFinset12

namespace aux_sym_5167.aux_sym_6479
open E
def auxDef_11267 (a s n k : ℕ) : ℕ := (2 * k + 2) ^ ((4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2))
def auxDef_13421 (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (10 ^ 4 * k ^ 8 * (F ((4 * s + 2) * a) s n (1000 * k ^ 8) + 1)) ^ 2

def auxDef_1745 (j : ℕ) : ℕ := 4 * j - j / 11 - 2
def depth (j : ℕ) : ℕ := 2 ^ auxDef_1745 j
def aux_decl_356 (j : ℕ) : ℕ := 600 * j
def aux_sym_303 (j : ℕ) : ℕ := 40 * (depth j + 1) ^ 2
def auxDef_2848 (j : ℕ) : ℕ := 10 * aux_sym_303 j * (2 * auxDef_1745 j + 5)
def auxDef_9395 (j : ℕ) : ℕ := 2 * auxDef_2848 j + 77 * aux_sym_303 j
def size (j : ℕ) : ℕ := auxDef_5837 (aux_decl_356 j) (auxDef_9395 j) (aux_sym_9444.aux_decl_936 2 (depth j) (auxDef_9395 j))
def aux_sym_8016 (B : ℕ → ℕ → ℕ → ℕ → ℕ) (j : ℕ) : ℕ := B (3 * aux_decl_356 j + 5) 2 (depth j + 1) (size j) + 2
end aux_sym_5167.aux_sym_6479

noncomputable section
namespace aux_sym_5167.aux_sym_6479
open E aux_sym_4249

def cardDef_135 (C : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ], ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a → Fintype.card κ ≤ a →
    Fintype.card φ ≤ a → 0 < a → a ≤ k → 0 < n → n ≤ k → s ≤ k → C ι κ φ n s k (F a s n k) (F a s n k)

def auxDef_3064 : Prop := ∀ F, cardDef_135 mvpolyPrimeLogDef_3 F → cardDef_135 AuxStruct12 (auxDef_13421 F)

def logDef_51 : Prop := ∀ h t : ℕ, 1000 ≤ t →
  AuxNs2379.AuxNs1240 3 (2 ^ h) (10 * t * (2 * h + 5)) (5 * t) (2 * (10 * t * (2 * h + 5)) + 77 * t) (20 * t / Real.log 2)
def auxDef_13270 : Prop := ∀ j : ℕ, 2 ≤ j → AuxNs4035 j (aux_decl_356 j) (depth j) (auxDef_2848 j) (auxDef_9395 j) ∧ 1000 ≤ aux_sym_303 j ∧
  3 * aux_decl_356 j + 5 ≤ size j ∧ depth j + 1 ≤ size j
def auxDef_10852 : Prop := logDef_51 → auxDef_13270 → auxDef_12009 → auxDef_6854 →
  ∀ B, cardDef_135 AuxStruct12 B → ∀ j, 2 ≤ j → coprimeLogDef_4 j (aux_sym_8016 B j)
def auxDef_11104 : Prop := ∀ j : ℕ, 2 ≤ j → size j ≤ 2 ^ (48 * j * (depth j + 1))
def auxDef_8597 : Prop := ∀ n B x : ℕ, B ≤ aux_sym_4157.aux_sym_8097 2 x → coprimeLogDef_4 (n + 2) B →
  aux_sym_4157.NaturalInequalityAtInternal (1 / (n + 1)) (aux_sym_4157.aux_sym_8097 3 (x + 1) : ℕ)
def coprimeLogDef_5 (A C : ℝ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
  C < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) → Real.log c - Real.log (aux_sym_4157.aux_sym_9553 (a * b * c)) ≤
    A * Real.log c / (Real.logb 2 (Real.logb 2 (Real.logb 2 c)) - C)
def auxDef_13257 : Prop := ∀ A C : ℕ, 0 < A → (∀ j, 2 ≤ j → ∃ B ≤ aux_sym_4157.aux_sym_8097 2 (A * j + C), coprimeLogDef_4 j B) →
  coprimeLogDef_5 A (A + C + 1 : ℕ)

end aux_sym_5167.aux_sym_6479
