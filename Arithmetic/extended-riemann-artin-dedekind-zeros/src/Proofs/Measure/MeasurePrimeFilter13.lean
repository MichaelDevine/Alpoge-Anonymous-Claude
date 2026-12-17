module
public import Proofs.Measure.MeasureMatrixZmod11
public import Proofs.Measure.MeasureSubmoduleLinearMap17
public import Proofs.Measure.MeasureSubmoduleLinearMap11
public import Proofs.Measure.MeasurePrimeFilter21
public import Proofs.Measure.MeasureSubmoduleZmodEq4
public import Proofs.Measure.MeasurePrimeEventuallyEq2
public import Proofs.Measure.MeasurePrimeFilterEq8

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020

variable {p m : ℕ} [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ)

theorem aux_lem_20425 (k : ℕ →₀ ℤ) (w : aux_sym_7019 p m) (j : ℕ) : AuxNs3780 (X.aux_decl_439 k) p fun _ (_ : Unit) => X.ζ (aux_decl_292 w j) := by
  exact MeasureSubmoduleNs4.aux_lem_20425 X k w j

theorem finset_of_nnreal_lem (k : ℕ →₀ ℤ) {ι : Type} [Fintype ι] (w : ι → aux_sym_7019 p m) (j : ι → ℕ) (a : ι → ℝ≥0) :
    AuxNs3780 (X.aux_decl_439 k) p fun _ (_ : Unit) => aux_sym_4518 Finset.univ fun i => a i • X.ζ (aux_decl_292 (w i) (j i)) := by
  exact MeasurePrimeNs2.finset_of_nnreal_lem X k w j a

theorem aux_eq_zero_lem_793 (hκ : 0 < κ) {k : ℕ →₀ ℤ} (hk : k ≠ 0) (a : ℝ) : (X.aux_decl_439 k).up.aux_decl_3 {a} = 0 := by
  exact MeasureSubmoduleNs2.aux_eq_zero_lem_793 X hκ hk a

theorem aux_eq_lem_8072 (k k' : ℕ →₀ ℤ) : (X.aux_decl_439 (k + k')).up = (X.aux_decl_439 k).up ⊞₂ (X.aux_decl_439 k').up := by
  exact MeasurePrimeNs6.aux_eq_lem_8072 X k k'

theorem nnreal_eq_lem_11 {k : ℕ →₀ ℤ} (hk : ∀ l, 0 ≤ k l) :
    (X.aux_decl_439 k).up = aux_sym_4518 k.support fun l => ((k l).toNat : ℝ≥0) • X.ζ (aux_sym_251 (aux_sym_253 l : aux_sym_7019 p m)) := by
  exact MeasurePrimeNs6.nnreal_eq_lem_11 X hk

theorem aux_lem_19940 {k : ℕ →₀ ℤ} {ι : Type} {y : ℕ → ι → Ω.F} (h : AuxNs3780 (X.aux_decl_439 k) p y) (t : ι → (aux_sym_7932 p)ˣ) :
    AuxNs2139 p (fun D i => auxDef_4375 ((X.aux_decl_439 (-k)).tor p D (t i))⁻¹ • y D i)
      fun D i => auxDef_4375 ((X.aux_decl_439 k).tor p D (t i)) • y D i := by
  exact MeasurePrimeNs.aux_lem_19940 X h t

end aux_sym_10207.AuxNs829
