module
public import Proofs.Measure.MeasureZmodDistLe78
public import Proofs.Measure.MeasurableMeasureIntegralEqZero7
public import Proofs.Measure.MeasureIntegrableIntegral115
public import Proofs.Measure.MeasurableMeasureIntegral124

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem eq_of_finset_lem_423 {K : Type} [Field K] {W : AuxStruct53 K} (c : Core W) {ι : Type} (s : Finset ι)
    (u : ι → c.W'.M.F) : c.aux_decl_62 (aux_sym_4518 s u) = aux_sym_4518 s fun i => c.aux_decl_62 (u i) := by
  unfold aux_sym_4518
  generalize s.toList = l
  induction l with
  | nil => simp [c.aux_eq_zero_lem_633]
  | cons x l ih => simp [c.aux_eq_lem_1073, ih]

private theorem eq_zero_of_finset_lem_8 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {ι : Type} (s : Finset ι) {u : ι → X}
    (h : ∀ i, u i = 0) : aux_sym_4518 s u = 0 := by
  unfold aux_sym_4518
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons x l ih => simp [h x, ih]

namespace AuxNs1686
variable (w : AuxNs1686) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ}
include hP

theorem eq_of_zmod_nnreal_lem_21 (a : σ → ℕ → ℝ → ℝ≥0) (E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) :
    w.aux_decl_413 P n a E = (w.core P).aux_decl_62 (Cone.aux_decl_413 (w.sys P hP) n a fun o α => E α o) := by
  unfold AuxNs1686.aux_decl_413 Cone.aux_decl_413
  rw [eq_of_finset_lem_423]
  congr 1
  funext α
  simp [AuxNs1686.aux_decl_194, hP]

theorem aux_eq_lem_7198 {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, AuxNs5949 n (a α)) (hb : ∀ α, AuxNs5949 n (b α))
    {E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 fun o α => E α o) :
    w.aux_decl_413 P n (a + b) E = w.aux_decl_413 P n a E ⊞₂ w.aux_decl_413 P n b E := by
  rw [eq_of_zmod_nnreal_lem_21 w P hP, eq_of_zmod_nnreal_lem_21 w P hP, eq_of_zmod_nnreal_lem_21 w P hP, Cone.aux_eq_lem_7198 (w.sys P hP) ha hb hE,
    Core.aux_eq_lem_1073]

theorem eq_of_nnreal_lem_142 {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, AuxNs5949 n (a α)) (t : ℝ≥0)
    {E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 fun o α => E α o) :
    w.aux_decl_413 P n (t • a) E = t • w.aux_decl_413 P n a E := by
  rw [eq_of_zmod_nnreal_lem_21 w P hP, eq_of_zmod_nnreal_lem_21 w P hP, Cone.eq_of_nnreal_lem_142 (w.sys P hP) ha t hE, Core.eq_of_nnreal_lem_250]

theorem nnreal_eq_zero_of_zmod_lem {E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 fun o α => E α o) :
    w.aux_decl_413 P n (0 : σ → ℕ → ℝ → ℝ≥0) E = 0 := by
  rw [eq_of_zmod_nnreal_lem_21 w P hP]
  have h0 : Cone.aux_decl_413 (w.sys P hP) n (0 : σ → ℕ → ℝ → ℝ≥0) (fun o α => E α o) = 0 := by
    unfold Cone.aux_decl_413
    exact eq_zero_of_finset_lem_8 _ fun α => Cone.aux_eq_zero_lem_1251 (w.sys P hP) ((aux_iff_lem_1763.1 hE).1 α)
  rw [h0, Core.aux_eq_zero_lem_633]

theorem eq_of_zmod_nnreal_lem_92 {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, AuxNs5949 n (a α)) (g : auxDef_4947)
    {E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 fun o α => E α o) :
    g • w.aux_decl_413 P n a E = w.aux_decl_413 P n a fun α => aux_decl_574 g (E α) := by
  rw [eq_of_zmod_nnreal_lem_21 w P hP, eq_of_zmod_nnreal_lem_21 w P hP, ← Core.aux_sym_5140]
  congr 1
  exact (Cone.aux_lem_11819 (w.sys P hP) ha).eqv g _ hE

theorem eq_of_zmod_nnreal_lem_35 {τ : Type} [Fintype τ] [DecidableEq τ] {a : σ ⊕ τ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, AuxNs5949 n (a α))
    {E : σ ⊕ τ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 fun o α => E α o) :
    w.aux_decl_413 P n a E = w.aux_decl_413 P n (fun α => a (Sum.inl α)) (fun α => E (Sum.inl α)) ⊞₂
      w.aux_decl_413 P n (fun α => a (Sum.inr α)) (fun α => E (Sum.inr α)) := by
  rw [eq_of_zmod_nnreal_lem_21 w P hP, eq_of_zmod_nnreal_lem_21 w P hP, eq_of_zmod_nnreal_lem_21 w P hP, Cone.eq_of_zmod_nnreal_lem_35 (w.sys P hP) ha hE,
    Core.aux_eq_lem_1073]

end AuxNs1686

end aux_sym_9833
