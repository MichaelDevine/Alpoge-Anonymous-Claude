module
public import Proofs.Measure.MeasureSubgroupZmod4
public import Proofs.Measure.MeasurePrimeEventuallyDefs
public import Proofs.Measure.MeasureZmodEventually10

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
variable [aux_sym_5167.aux_sym_57.AuxNs34]
open aux_sym_10020
variable {A : aux_sym_279} (d : AuxNs273 A) (n C₀ : ℕ)
def _root_.aux_sym_5167.aux_sym_57.AuxNs4656 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in aux_sym_5167.aux_sym_57.aux_decl_282, ∀ (𝒮 : AuxStruct302 A n C₀ s) (V : aux_sym_1797 → ℤ), AuxNs2627 s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.aux_decl_53 n C₀ (ex n j)) →
  ∃ y, IsRat d y (s.t + 1) (s.lam ^ c) ∧ AuxNs1031 𝒮 (s.aux_sym_5656 a) (s.aux_sym_5656 a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
variable (n C₀)
def _root_.aux_sym_5167.aux_sym_57.AuxNs21 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in aux_sym_5167.aux_sym_57.aux_decl_282, ∀ 𝒮 : AuxStruct302 A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 3) (s.lam ^ c) ∧ AuxNs6603 (s.aux_sym_5656 a) fun p => ∃ yo, AuxStruct242 (𝒮 p).T j (s.aux_sym_5656 a * s.lam) yo ∧
    AuxStruct325 (𝒮 p).T s j (s.aux_sym_5656 a * s.lam) (s.aux_decl_53 n C₀ (ex n j)) yo ∧
    dist (A.auxDef_6224 p.1 y) ((𝒮 p).aux_decl_62 (yo (aux_sym_271 (s.aux_decl_53 n C₀ (ex n j + 1)) l))) ≤ s.aux_sym_5656 a * s.lam
def _root_.aux_sym_5167.aux_sym_57.AuxNs258 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in aux_sym_5167.aux_sym_57.aux_decl_282, ∀ 𝒮 : AuxStruct302 A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 4) (s.lam ^ c) ∧ AuxNs6603 (s.aux_sym_5656 a) fun p => ∃ yh, aux_sym_7899 (𝒮 p).T j (s.aux_sym_5656 a * s.lam) yh ∧
    ∀ E, aux_sym_7357 s E (aux_sym_1850 (aux_sym_271 (s.aux_decl_53 n C₀ (ex n (j + 1) + 1)) l)) →
      dist (A.auxDef_6224 p.1 y) ((𝒮 p).aux_decl_62 (yh E)) ≤ s.aux_sym_5656 a * s.lam
def _root_.aux_sym_5167.aux_sym_57.AuxNs391 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in aux_sym_5167.aux_sym_57.aux_decl_282, ∀ 𝒮 : AuxStruct302 A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 5) (s.lam ^ c) ∧
    AuxNs1031 𝒮 (s.aux_sym_5656 a) (s.aux_sym_5656 a * s.lam) y (fun p => (𝒮 p).T.q j) (aux_sym_1850 (aux_sym_271 (s.aux_decl_53 n C₀ (ex n (j + 1) + 1)) l))
variable {n C₀}
variable (n C₀)
def _root_.aux_sym_5167.aux_sym_57.AuxNs606 (C₁ : ℝ) (j a c : ℕ) : Prop := ∀ᶠ s : Sc in aux_sym_5167.aux_sym_57.aux_decl_282, ∀ (𝒮 : AuxStruct302 A n C₀ s) (z : ℝ), 10 * s.AuxNs4597 n C₀ ≤ z →
  z ≤ C₁ * s.J → zmodDef_297 d 𝒮 (fun p => (𝒮 p).T.G j) z (s.aux_sym_5656 a) (s.AuxNs336 * j * z + s.lam ^ c)
end aux_sym_4249.aux_sym_1256
