import Proofs.Measure.MeasureEventuallyFilterLe23
import Proofs.Measure.MeasureZmodEventually
import Proofs.Measure.MeasurePrimeEventuallyDefs3
import Proofs.Measure.MeasureZmodEventually6
import Proofs.Measure.MeasureEventuallyFilterLe38
import Proofs.Measure.MeasureZmodEventuallyLe2
import Proofs.Measure.MeasureIntegrableIntegral25

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs284
variable [aux_sym_5167.aux_sym_2357.AuxNs34]
open aux_sym_10020
variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n C₀ : ℕ}
structure _root_.aux_sym_5167.aux_sym_2357.AuxStruct10 (d : AuxNs273 A) {s : Sc} (𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ) where
  X : aux_sym_1797 → ℤ
  Y : aux_sym_1797 → ℤ
  aux_sym_575 : Loc X
  aux_sym_5191 : Loc Y
  y₁ : A.M.F
  y₂ : A.M.F
  fld_677 : IsRat d y₁ ((aux_sym_5167.aux_sym_2357.aux_decl_268 s) + 1) D₁
  fld_1268 : IsRat d y₂ ((aux_sym_5167.aux_sym_2357.aux_decl_268 s) + 1) D₂
  aux_sym_1834 : aux_sym_5167.aux_sym_2357.AuxNs1031 𝒮 ε₁ ε₁ y₁ (fun p => (𝒮 p).T.aux_sym_10526 j α) X
  lift₂ : aux_sym_5167.aux_sym_2357.AuxNs1031 𝒮 ε₂ ε₂ y₂ (fun p => (𝒮 p).T.G j) Y
  g : Fin k → auxDef_4947
  E₁ : ∀ p : aux_sym_4191 C₀ s.J, aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n)
  E₂ : ∀ p : aux_sym_4191 C₀ s.J, aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n)
  aux_sym_4795 : ∀ p, AuxNs2909 (aux_sym_352 (E₁ p) (E₂ p))
  hat : ∀ p v, aux_sym_7357 s (aux_decl_292 (E₁ p) (E₂ p) (aux_sym_118 k v)) (aux_decl_574 (g v) X) ∧ aux_sym_7357 s (E₂ p) (aux_decl_574 (g v) Y)
abbrev _root_.aux_sym_5167.aux_sym_2357.AuxStruct10.x {s : Sc} {𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n C₀ s} {j k α ε₁ ε₂ D₁ D₂} (U : aux_sym_5167.aux_sym_2357.AuxStruct10 d 𝒮 j k α ε₁ ε₂ D₁ D₂) (p : aux_sym_4191 C₀ s.J)
    (v : Fin k) : (𝒮 p).W.M.F := aux_sym_5829 (𝒮 p).T j α (aux_decl_292 (U.E₁ p) (U.E₂ p) (aux_sym_118 k v)) (U.E₂ p)
variable (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀)
include hA h₀
end aux_sym_4249.aux_sym_1256.AuxNs284
