module
public import Proofs.Measure.MeasureZmodDistLe78
public import Proofs.Measure.MeasurableMeasureIntegralEqZero7
public import Proofs.Measure.MeasureIntegrableIntegral115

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

theorem eq_of_finset_lem_219 {K : Type} [Field K] {W : AuxStruct53 K} (c : Core W) {ι : Type} (s : Finset ι)
    (u : ι → c.W'.M.F) : c.aux_decl_62 (aux_sym_4518 s u) = aux_sym_4518 s fun i => c.aux_decl_62 (u i) := by
  unfold aux_sym_4518
  induction s.toList with
  | nil => simp [c.aux_eq_zero_lem_633]
  | cons x l ih => simp [List.map_cons, List.foldr_cons, c.aux_eq_lem_1073, ih]

namespace AuxNs1686
variable (w : AuxNs1686) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ}
include hP

theorem eq_of_zmod_nnreal_lem_69 (a : σ → ℕ → ℝ → ℝ≥0) (E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) :
    w.aux_decl_413 P n a E = (w.core P).aux_decl_62 (Cone.aux_decl_413 (w.sys P hP) n a fun o α => E α o) := by
  unfold AuxNs1686.aux_decl_413 Cone.aux_decl_413
  rw [eq_of_finset_lem_219]
  congr 1
  funext α
  simp only [AuxNs1686.aux_decl_194, dif_pos hP]

theorem eq_zero_of_zmod_nnreal_lem_6 {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, AuxNs5949 n (a α)) {E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)}
    (hE : AuxNs2909 fun o α => E α o) : (w.aux_decl_413 P n a E).aux_sym_181 = 0 := by
  rw [eq_of_zmod_nnreal_lem_69 w P hP, ((w.core P).aux_eq_lem_13823 _).2]
  exact AuxNs3846.aux_sym_181 ((Cone.aux_lem_11819 (w.sys P hP) ha).aux_sym_3123 _ hE)

theorem log_card_le_of_nnreal_lem_3 {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, AuxNs5949 n (a α)) {ϱ : ℝ≥0}
    (h : ∀ α, ∀ μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 (P : ℕ), a α 0 μ ≤ ϱ) {E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)}
    (hE : AuxNs2909 fun o α => E α o) :
    aux_sym_2804 (w.aux_decl_413 P n a E) ≤ ϱ * Real.sqrt (Fintype.card σ * n * Real.log P) := by
  rw [eq_of_zmod_nnreal_lem_69 w P hP, ((w.core P).aux_eq_lem_14581 _ 0).2]
  exact Cone.log_card_le_of_nnreal_lem_3 (w.sys P hP) ha h hE

theorem integrable_integral_le_of_zmod_lem {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, AuxNs5949 n (a α)) {E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)}
    (hE : AuxNs2909 fun o α => E α o) (k : ℕ) :
    Integrable (fun t : ℝ => t ^ (2 * k)) (w.aux_decl_413 P n a E).aux_decl_3 ∧
      ∫ t, t ^ (2 * k) ∂(w.aux_decl_413 P n a E).aux_decl_3 ≤
        (Nat.doubleFactorial (2 * k - 1) : ℝ) * aux_sym_2804 (w.aux_decl_413 P n a E) ^ (2 * k) := by
  rw [eq_of_zmod_nnreal_lem_69 w P hP, ((w.core P).aux_eq_lem_13823 _).1, ((w.core P).aux_eq_lem_14581 _ 0).2]
  exact Cone.aux_lem_18253 (w.sys P hP) ha hE k

theorem zmod_lem_109 {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, AuxNs5949 n (a α)) {α γ : σ} (hαγ : α ≠ γ) (i : Fin 2)
    (h : ∀ m, ∀ μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 (P : ℕ), a α (m + i) μ ≤ a γ m μ) (β : (ZMod ((P : ℕ) ^ n))ˣ)
    (χ : ZMod ((P : ℕ) ^ n)) {E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 fun o α => E α o) :
    w.aux_decl_413 P n a (Function.update E α fun o => β * E α o + ((P : ℕ) : ZMod ((P : ℕ) ^ n)) ^ (i : ℕ) * χ * E γ o) =
      w.aux_decl_413 P n a E := by
  rw [eq_of_zmod_nnreal_lem_69 w P hP, eq_of_zmod_nnreal_lem_69 w P hP, ← Cone.zmod_lem_109 (w.sys P hP) ha hαγ i h β χ hE]
  congr 2
  funext o β'
  by_cases hb : β' = α
  · subst hb
    simp
  · simp [Function.update_of_ne hb]

theorem dist_sum_eq_lem_10 {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, AuxNs5949 n (a α)) (hb : ∀ α, AuxNs5949 n (b α))
    {E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 fun o α => E α o) :
    dist (w.aux_decl_413 P n a E) (w.aux_decl_413 P n b E) ^ 2 = ∑ α, Cone.aux_sym_6029 (P : ℕ) n (a α) (b α) := by
  rw [eq_of_zmod_nnreal_lem_69 w P hP, eq_of_zmod_nnreal_lem_69 w P hP, (w.core P).aux_lem_6748.dist_eq]
  exact Cone.dist_sum_eq_lem_10 (w.sys P hP) ha hb hE
end AuxNs1686

end aux_sym_9833
