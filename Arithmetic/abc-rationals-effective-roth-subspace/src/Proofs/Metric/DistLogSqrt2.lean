import Proofs.Measure.MeasureMatrixTendstoEq2
import Proofs.Measure.MeasureTendstoNhdsLe3
import Proofs.Measure.MeasureFilterDist8
import Proofs.ZMod.ZmodPrimeNnreal5
import Proofs.Measure.MeasureMatrixDetLe2
import Proofs.Measure.MeasureIntegralMatrix10
import Proofs.Measure.MeasureIntegrableFilterDefs
import Proofs.General.LogEnnrealNnreal2
import Proofs.Measure.MeasurePrimeTendsto
import Proofs.Measure.MeasureMatrixEventuallyMem
import Proofs.Measure.MeasureIntegralMatrix9
import Proofs.Measure.MeasureIntegralFilterExists
import Proofs.Measure.MeasureMatrixDetEq3
import Proofs.Measure.MeasurePolyMatrix7

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4781.AuxNs4896
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxStruct315
open aux_sym_4249.AuxNs1028.AuxStruct10 (aux_decl_429)

def aux_sym_10995 (A : aux_sym_279) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ aux_decl_429 m, Real.log ℓ * AuxNs6456.auxDef_12955 ℓ (φ * m.factorization ℓ) U U'

def logSumDef_32 (A : aux_sym_279) (U U' : A.M.Sub Unit) : ℝ :=
  ∑' ℓ : Nat.Primes, Real.log ℓ * A.auxDef_9267 ℓ U U'

def aux_sym_8553 {α : Type} : aux_sym_7815 α → ℕ
  | .atom _ => 1
  | .sup x y => aux_sym_8553 x + aux_sym_8553 y
  | .inf x y => aux_sym_8553 x + aux_sym_8553 y

def auxDef_10681 {α : Type} (g : α → ℝ) : aux_sym_7815 α → ℝ
  | .atom a => g a
  | .sup x y => auxDef_10681 g x + auxDef_10681 g y
  | .inf x y => auxDef_10681 g x + auxDef_10681 g y

def evalDef_7 (A : aux_sym_279) (P : Nat.Primes) {α : Type} (f : α → A.M.Sub Unit) : aux_sym_7815 α → ℝ
  | .atom _ => 0
  | .sup x y => evalDef_7 A P f x + evalDef_7 A P f y + A.auxDef_9267 P (x.eval f) (y.eval f)
  | .inf x y => evalDef_7 A P f x + evalDef_7 A P f y + A.auxDef_9267 P (x.eval f) (y.eval f)

def logDef_81 : Prop := ∀ (A : aux_sym_279) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit), 0 ≤ φ →
  0 ≤ aux_sym_10995 A m φ U U' ∧ aux_sym_10995 A m φ U U' ≤ Real.log m * φ * rel U U'

def auxDef_4457 : Prop :=
  ∀ (A : aux_sym_279) (m : ℕ) (φ : ℝ) (U U' h_step_3945 : A.M.Sub Unit), 0 ≤ φ →
    aux_sym_10995 A m φ U h_step_3945 ≤ aux_sym_10995 A m φ U U' + aux_sym_10995 A m φ U' h_step_3945

def auxDef_1439 : Prop :=
  ∀ (A : aux_sym_279) (d : AuxNs273 A) (U U' : A.M.Sub Unit), A.AuxNs457 U → A.AuxNs457 U' →
    0 ≤ logSumDef_32 A U U' ∧ logSumDef_32 A U U' ≤ 4 - d.deg U - d.deg U' ∧
    d.deg U + d.deg U' - 4 ≤ d.deg (U ⊔ U') ∧ d.deg U + d.deg U' - 4 ≤ d.deg (U ⊓ U')

def evalDef_5 : Prop :=
  ∀ (A : aux_sym_279) (d : AuxNs273 A) (α : Type) (f : α → A.M.Sub Unit) (D : ℝ) (x : aux_sym_7815 α),
    x.AuxNs366 (fun a => A.AuxNs457 (f a) ∧ -D ≤ d.deg (f a)) →
      A.AuxNs457 (x.eval f) ∧ -d.deg (x.eval f) + 4 ≤ aux_sym_8553 x * (D + 4)

def logFinsetCardDef_12 : Prop :=
  ∀ (f : Nat.Primes → ℝ) (X η : ℝ), (∀ P, 0 ≤ f P) →
    Summable (fun P : Nat.Primes => Real.log P * f P) →
    ∑' P : Nat.Primes, Real.log P * f P ≤ X → 0 < η →
    ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P, P ∉ B → f P ≤ η

def logFinsetCardDef : Prop := ∀ (s : Finset Nat.Primes) (f : Nat.Primes → ℝ) (X η : ℝ),
  (∀ P ∈ s, 0 ≤ f P) → ∑ P ∈ s, Real.log P * f P ≤ X → 0 < η →
  ∃ B ⊆ s, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P ∈ s, P ∉ B → f P ≤ η

def logFinsetCardDef_13 : Prop :=
  ∀ (A : aux_sym_279) (d : AuxNs273 A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ) (x : aux_sym_7815 α),
    x.AuxNs366 (fun a => A.AuxNs457 (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
    ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ aux_sym_8553 x * (4 + aux_sym_8553 x * (D + 4)) / (η * Real.log 2) ∧
      ∀ P, P ∉ B → evalDef_7 A P f x ≤ aux_sym_8553 x * η

def auxDef_13655 : Prop :=
  ∀ (A : aux_sym_279) (_ : AuxNs273 A) (P : Nat.Primes) (U U' : A.M.Sub Unit), A.AuxNs457 U → A.AuxNs457 U' →
    aux_decl_247 (A.red P (U ⊔ U')) (A.red P U ⊔ A.red P U') ≤ A.auxDef_9267 P U U' ∧
    aux_decl_247 (A.red P (U ⊓ U')) (A.red P U ⊓ A.red P U') ≤ A.auxDef_9267 P U U'

def evalDef : Prop :=
  ∀ (A : aux_sym_279) (_ : AuxNs273 A) (P : Nat.Primes) (α : Type) (f : α → A.M.Sub Unit)
    (V : α → (A.res P).M.Sub Unit) (x : aux_sym_7815 α), x.AuxNs366 (fun a => A.AuxNs457 (f a)) →
    aux_decl_247 (A.red P (x.eval f)) (x.eval V) ≤
      auxDef_10681 (fun a => aux_decl_247 (A.red P (f a)) (V a)) x + evalDef_7 A P f x

def logFinsetCardDef_10 : Prop :=
  ∀ (A : aux_sym_279) (d : AuxNs273 A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ) (x : aux_sym_7815 α),
    x.AuxNs366 (fun a => A.AuxNs457 (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
    ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ aux_sym_8553 x * (4 + aux_sym_8553 x * (D + 4)) / (η * Real.log 2) ∧
      ∀ P, P ∉ B → ∀ V : α → (A.res P).M.Sub Unit,
        aux_decl_247 (A.red P (x.eval f)) (x.eval V) ≤
          auxDef_10681 (fun a => aux_decl_247 (A.red P (f a)) (V a)) x + aux_sym_8553 x * η

def sqrtDef_22 : Prop := ∀ (d b b' : ℝ), 0 < d →
  |auxDef_3573 d b - auxDef_3573 d b'| ≤ |b - b'| / (d * Real.sqrt (2 * Real.pi))

def sqrtNnrealDef : Prop := ∀ (L : Type) [aux_sym_7861 L] (y : aux_sym_6440 L) (v : ℝ≥0), 0 < v →
  y.aux_decl_3 = ProbabilityTheory.gaussianReal 0 v →
    ∀ c : ℝ, val (y.step c) = auxDef_3573 (Real.sqrt v) c

def distSqrtNnrealDef : Prop :=
  ∀ (L : Type) [aux_sym_7861 L] (x w : aux_sym_6440 L) (v : ℝ≥0) (e r b : ℝ), 0 < v → 0 < r →
    w.aux_decl_3 = ProbabilityTheory.gaussianReal 0 v → dist x w ≤ e →
    aux_decl_247 (x.step b) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

def distSqrtNnrealDef_2 : Prop :=
  ∀ (A : aux_sym_279) (P : Nat.Primes) (y : A.M.F) (w : (A.res P).M.F) (v : ℝ≥0) (e r b : ℝ),
    0 < v → 0 < r → w.aux_decl_3 = ProbabilityTheory.gaussianReal 0 v →
    dist (A.auxDef_6224 P y) w ≤ e →
    aux_decl_247 (A.red P (y.step b)) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

def auxDef_7582 : Prop :=
  logDef_81 ∧ auxDef_4457 ∧ auxDef_1439 ∧ evalDef_5 ∧
    logFinsetCardDef_12 ∧ logFinsetCardDef ∧ logFinsetCardDef_13 ∧ auxDef_13655 ∧ evalDef ∧
    logFinsetCardDef_10 ∧ sqrtDef_22 ∧ sqrtNnrealDef ∧ distSqrtNnrealDef ∧
    distSqrtNnrealDef_2

end aux_sym_4781.AuxNs4896
