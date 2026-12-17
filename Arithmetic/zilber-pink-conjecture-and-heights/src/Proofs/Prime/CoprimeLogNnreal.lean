module

public import Proofs.Measure.MeasureTendstoEventuallyEq5
public import Proofs.Measure.MeasureTendstoNhdsLe10
public import Proofs.Measure.MeasureFilterDist35
public import Proofs.ZMod.ZmodPrimeNnreal42
public import Proofs.Measure.MeasureMatrixDetLe7
public import Proofs.Measure.MeasureIntegralMatrix16
public import Proofs.Measure.MeasureIntegrableEventuallyDefs
public import Proofs.General.LogEnnrealNnreal5
public import Proofs.Measure.MeasurePrimeTendsto2
public import Proofs.Measure.MeasureMatrixEventuallyMem2
public import Proofs.Measure.MeasureIntegralMatrix9
public import Proofs.Measure.MeasureIntegralFilterExists2
public import Proofs.Measure.MeasureMatrixDetEq11
public import Proofs.Measure.MeasurePolyMatrix14

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_5167.E.AuxNs1675
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxStruct315
open aux_sym_4249.AuxNs1028.AuxStruct10 (aux_decl_429)

def logSumDef_29 (A : aux_sym_279) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ aux_decl_429 m, Real.log ℓ * AuxNs6456.auxDef_12955 ℓ (φ * m.factorization ℓ) U U'

theorem aux_eq_lem_12711 {R : AuxNs6363} (S : AuxStruct10 R) (m : ℕ) (φ : ℝ) (U U' : S.A.M.Sub Unit) :
    S.logSumDef_29 m φ U U' = logSumDef_29 S.A m φ U U' := rfl

def logSumDef_10 (A : aux_sym_279) (U U' : A.M.Sub Unit) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * A.auxDef_9267 ℓ U U'

def aux_sym_6548 {α : Type} : aux_sym_7815 α → ℕ
  | .atom _ => 1
  | .sup x y => aux_sym_6548 x + aux_sym_6548 y
  | .inf x y => aux_sym_6548 x + aux_sym_6548 y

def aux_sym_10681 {α : Type} (g : α → ℝ) : aux_sym_7815 α → ℝ
  | .atom a => g a
  | .sup x y => aux_sym_10681 g x + aux_sym_10681 g y
  | .inf x y => aux_sym_10681 g x + aux_sym_10681 g y

def evalDef_8 (A : aux_sym_279) (P : Nat.Primes) {α : Type} (f : α → A.M.Sub Unit) : aux_sym_7815 α → ℝ
  | .atom _ => 0
  | .sup x y => evalDef_8 A P f x + evalDef_8 A P f y + A.auxDef_9267 P (x.eval f) (y.eval f)
  | .inf x y => evalDef_8 A P f x + evalDef_8 A P f y + A.auxDef_9267 P (x.eval f) (y.eval f)

def aux_sym_10280 : Prop := ∀ (A : aux_sym_279) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit), 0 ≤ φ →
  0 ≤ logSumDef_29 A m φ U U' ∧ logSumDef_29 A m φ U U' ≤ Real.log m * φ * rel U U'

def AuxNs119 : Prop := ∀ (A : aux_sym_279) (m : ℕ) (φ : ℝ) (U U' h_step_3945 : A.M.Sub Unit), 0 ≤ φ →
  logSumDef_29 A m φ U h_step_3945 ≤ logSumDef_29 A m φ U U' + logSumDef_29 A m φ U' h_step_3945

def aux_sym_2639 : Prop := ∀ (A : aux_sym_279) (d : AuxNs273 A) (m : ℕ) (φ : ℝ) (U U' V : A.M.Sub Unit), 0 ≤ φ → A.AuxNs457 U → A.AuxNs457 U' →
  logSumDef_29 A m φ (U ⊔ U') V ≤ logSumDef_29 A m φ U V + logSumDef_29 A m φ U' V + logSumDef_10 A U U' ∧
  logSumDef_29 A m φ V (U ⊓ U') ≤ logSumDef_29 A m φ V U + logSumDef_29 A m φ V U' + logSumDef_10 A U U'

def logDef_20 : Prop := ∀ (A : aux_sym_279) (d : AuxNs273 A) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit), 0 ≤ φ → A.AuxNs457 U → A.AuxNs457 U' →
  Real.log m * φ * rel U U' - logSumDef_29 A m φ U U' ≤ logSumDef_10 A U U'

def aux_sym_6929 : Prop := ∀ (A : aux_sym_279) (d : AuxNs273 A) (ι : Type) [Fintype ι] (m : ι → ℕ) (φ : ι → ℝ) (U U' : A.M.Sub Unit),
  (∀ f, 0 ≤ φ f) → Pairwise (fun f f' => Nat.Coprime (m f) (m f')) → A.AuxNs457 U → A.AuxNs457 U' →
  ∑ f, (Real.log (m f) * φ f * rel U U' - logSumDef_29 A (m f) (φ f) U U') ≤ logSumDef_10 A U U'

def aux_sym_8671 : Prop := ∀ (A : aux_sym_279) (d : AuxNs273 A) (U U' : A.M.Sub Unit), A.AuxNs457 U → A.AuxNs457 U' →
  0 ≤ logSumDef_10 A U U' ∧ logSumDef_10 A U U' ≤ 4 - d.deg U - d.deg U' ∧
  d.deg U + d.deg U' - 4 ≤ d.deg (U ⊔ U') ∧ d.deg U + d.deg U' - 4 ≤ d.deg (U ⊓ U')

def aux_sym_4170 : Prop := ∀ (A : aux_sym_279) (d : AuxNs273 A) (α : Type) (f : α → A.M.Sub Unit) (D : ℝ) (x : aux_sym_7815 α),
  x.AuxNs366 (fun a => A.AuxNs457 (f a) ∧ -D ≤ d.deg (f a)) → A.AuxNs457 (x.eval f) ∧ -d.deg (x.eval f) + 4 ≤ aux_sym_6548 x * (D + 4)

def aux_sym_2206 : Prop := ∀ (f : Nat.Primes → ℝ) (X η : ℝ), (∀ P, 0 ≤ f P) → Summable (fun P : Nat.Primes => Real.log P * f P) →
  ∑' P : Nat.Primes, Real.log P * f P ≤ X → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P, P ∉ B → f P ≤ η

def auxDef_8778 : Prop := ∀ (s : Finset Nat.Primes) (f : Nat.Primes → ℝ) (X η : ℝ), (∀ P ∈ s, 0 ≤ f P) →
  ∑ P ∈ s, Real.log P * f P ≤ X → 0 < η →
  ∃ B ⊆ s, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P ∈ s, P ∉ B → f P ≤ η

def aux_sym_6736 : Prop := ∀ (A : aux_sym_279) (d : AuxNs273 A) (P : Nat.Primes) (U U' : A.M.Sub Unit), A.AuxNs457 U → A.AuxNs457 U' →
  aux_decl_247 (A.red P (U ⊔ U')) (A.red P U ⊔ A.red P U') ≤ A.auxDef_9267 P U U' ∧
  aux_decl_247 (A.red P (U ⊓ U')) (A.red P U ⊓ A.red P U') ≤ A.auxDef_9267 P U U'

def aux_sym_7689 : Prop := ∀ (A : aux_sym_279) (d : AuxNs273 A) (P : Nat.Primes) (α : Type) (f : α → A.M.Sub Unit)
  (V : α → (A.res P).M.Sub Unit) (x : aux_sym_7815 α), x.AuxNs366 (fun a => A.AuxNs457 (f a)) →
  aux_decl_247 (A.red P (x.eval f)) (x.eval V) ≤ aux_sym_10681 (fun a => aux_decl_247 (A.red P (f a)) (V a)) x + evalDef_8 A P f x

def AuxNs358 : Prop := ∀ (A : aux_sym_279) (d : AuxNs273 A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ) (x : aux_sym_7815 α),
  x.AuxNs366 (fun a => A.AuxNs457 (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ aux_sym_6548 x * (4 + aux_sym_6548 x * (D + 4)) / (η * Real.log 2) ∧
    ∀ P, P ∉ B → evalDef_8 A P f x ≤ aux_sym_6548 x * η

end aux_sym_5167.E.AuxNs1675
