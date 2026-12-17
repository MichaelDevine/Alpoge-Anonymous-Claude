module
public import Proofs.Measure.MeasureZmodPrime130
import Proofs.Measure.MeasureZmodLog11
import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142.AuxNs4769
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.aux_sym_142

theorem of_zmod_lem_126 {m N : ℕ} [NeZero N] {E : aux_sym_1797 → Unit × Fin (m + 1) → ZMod N} (hE : AuxNs2909 E) :
    AuxNs2909 fun o (i : Fin (m + 1)) => E o ((), i) := by
  have h := aux_sym_4249.AuxNs1028.AuxNs1232.aux_lem_17925 hE
    ((Equiv.uniqueProd (Fin (m + 1)) Unit).arrowCongr (Equiv.refl (ZMod N)))
  convert h using 1
  funext o i
  simp [Equiv.arrowCongr_apply, Equiv.uniqueProd]

theorem of_zmod_nnreal_lem_11 {w : aux_sym_9833.AuxNs1686} (r m k n : ℕ) (g : aux_sym_6503) (i₀ kl aux_sym_2565 : ℕ) (P : Nat.Primes)
    (hP : 7 ≤ (P : ℕ)) (hmn : m ≤ n) {δ : ℝ}
    {x : (aux_sym_1797 → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) → (w.core P).W'.M.F}
    (h : distDef_23 δ x fun E => aux_sym_4518 Finset.univ (fun α : Unit × Fin (m + 1) =>
        ((5 * r - k : ℕ) : ℝ≥0) • aux_sym_9505 (w.core P).W' fun o => E o α) ⊞₂
      aux_sym_9833.Cone.aux_decl_413 (w.sys P hP) n
        (fun i => (5 * m : ℝ≥0) • AuxNs77.nnrealFinsetIndicatorDef_8 g (κ := 1) i₀ kl aux_sym_2565 ((0 : Fin 1), i)) fun o i => E o ((), i)) :
    distDef_23 δ x (zmodDef_80 (w := w) r m k n g i₀ kl aux_sym_2565 P) := by
  intro E E' hE
  have h_step_42058 : AuxNs2909 E' := aux_sym_1069.aux_sym_10511 hE
  rw [nnreal_finset_of_zmod_lem_3 r m k n g i₀ kl aux_sym_2565 P hP hmn E' (of_zmod_lem_126 h_step_42058)]
  exact h E E' hE

end aux_sym_10207.aux_sym_142.AuxNs4769
