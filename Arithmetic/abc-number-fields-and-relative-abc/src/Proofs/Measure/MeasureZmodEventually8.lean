import Proofs.Measure.MeasureSubgroupZmod
import Proofs.Measure.MeasurePrimeEventuallyDefs4
import Proofs.Measure.MeasureZmodEventually7
import Proofs.Measure.MeasureZmodEventually

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
variable [aux_sym_5167.aux_sym_2357.AuxNs34]
open aux_sym_10020
variable {A : aux_sym_279} (d : AuxNs273 A) (n C₀ : ℕ)
def _root_.aux_sym_5167.aux_sym_2357.AuxNs4656 (j a c : ℕ) : Prop :=
  ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n C₀ s) (V : aux_sym_1797 → ℤ), AuxNs2627 s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.aux_decl_53 n C₀ (ex n j)) →
  ∃ y, IsRat d y ((aux_sym_5167.aux_sym_2357.aux_decl_268 s) + 1) (s.lam ^ c) ∧
      aux_sym_5167.aux_sym_2357.AuxNs1031 𝒮 ((aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a) ((aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
variable (n C₀)
variable {n C₀}
def _root_.aux_sym_5167.aux_sym_2357.zmodDef_297 {s : Sc} (𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n C₀ s)
    (x : ∀ p : aux_sym_4191 C₀ s.J, (aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F)
    (z ε D : ℝ) : Prop :=
  ∀ L, AuxNs131 s.J z L → ∃ y, IsRat d y ((aux_sym_5167.aux_sym_2357.aux_decl_268 s) + 1) D ∧ aux_sym_5167.aux_sym_2357.AuxNs1031 𝒮 ε ε y x L
def _root_.aux_sym_5167.aux_sym_2357.AuxNs336 (s : Sc) : ℝ :=
  (1 + 3 / √(aux_sym_5167.aux_sym_2357.aux_decl_268 s)) * lo (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam * aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s)
variable (n C₀)
def _root_.aux_sym_5167.aux_sym_2357.AuxNs606 (C₁ : ℝ) (j a c : ℕ) : Prop :=
  ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n C₀ s) (z : ℝ), 10 * s.AuxNs4597 n C₀ ≤ z →
  z ≤ C₁ * s.J → aux_sym_5167.aux_sym_2357.zmodDef_297 d 𝒮 (fun p => (𝒮 p).T.G j) z ((aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a)
      ((aux_sym_5167.aux_sym_2357.AuxNs336 s) * j * z + s.lam ^ c)
end aux_sym_4249.aux_sym_1256
