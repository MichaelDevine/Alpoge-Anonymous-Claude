module
public import Proofs.Measure.MeasureZmodFilter23
public import Proofs.Measure.MeasureZmodFilter41
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasureZmodPrimeEq48
public import Proofs.Measure.MeasureMatrixZmodEq11
public import Proofs.Measure.MeasurableMeasureZmod42
public import Proofs.Measure.MeasureMatrixDet16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142.MeasureZmodNs63

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.aux_sym_142

def auxDef_6302 (m : ℕ) (R : Type) : (Fin (m + 1) → R) ≃ (Unit × Fin (m + 1) → R) where
  toFun v x := v x.2
  invFun u i := u ((), i)
  left_inv _ := rfl
  right_inv _ := funext fun _ => rfl

theorem of_zmod_prime_lem_12 {w : aux_sym_9833.AuxNs1686} {P : Nat.Primes} [Fact (P : ℕ).Prime] {n m : ℕ} {δ : ℝ}
    {X Y : (aux_sym_1797 → Fin (m + 1) → ZMod ((P : ℕ) ^ n)) → (w.core P).W'.M.F}
    (h : distDef_23 δ (fun E : aux_sym_1797 → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n) => X fun o i => E o ((), i))
      (fun E => Y fun o i => E o ((), i))) : distDef_23 δ X Y := by
  intro E E' hU
  have hU' := AuxNs207.aux_lem_24513
    (AuxNs207.aux_lem_18682 ((auxDef_6302 m (ZMod ((P : ℕ) ^ n))).prodCongr (auxDef_6302 m (ZMod ((P : ℕ) ^ n))))) _ hU
  have key := h (fun o => auxDef_6302 m (ZMod ((P : ℕ) ^ n)) (E o)) (fun o => auxDef_6302 m (ZMod ((P : ℕ) ^ n)) (E' o)) hU'
  exact key

end aux_sym_10207.aux_sym_142.MeasureZmodNs63

namespace aux_sym_10207.aux_sym_142.AuxNs6290
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.aux_sym_142

theorem of_prime_nnreal_lem_2 {w : aux_sym_9833.AuxNs1686} {n : ℕ} {ϖ : ℝ≥0} {g : aux_sym_6503} {f : ℕ → ℕ} {r m k i₀ kl aux_sym_2565 : ℕ}
    (aux_sym_1068 : m + k = r) (hrn : r ≤ n) {P : Nat.Primes} [Fact (P : ℕ).Prime] (h7 : 7 ≤ (P : ℕ)) (h_step_29253 : r < (P : ℕ)) (hn : 1 ≤ n)
    (hϖ : 0 < ϖ) (hB : aux_sym_305.AuxNs3906 P n ϖ (finsetSumDef_115 g f)) (h_step_30432 : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + aux_sym_2565)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : distDef_23 δ (aux_sym_10693 n ϖ m k g f P) (zmodDef_80 (w := w) r m k n g i₀ kl aux_sym_2565 P)) :
    distDef_23 (√(4 * δ * √(primeSumDef P n (aux_sym_305.aux_sym_3755 r m k (finsetSumDef_115 g f)) (aux_sym_305.aux_sym_3755 r m k (finsetSumDef_115 g f)))))
      (zmodDef_54 (w := w) n (aux_sym_305.aux_decl_837 r k (aux_sym_305.aux_sym_3755 r m k (finsetSumDef_115 g f))) P)
      (fun E => aux_sym_10693 n ϖ m k g f P (zmodDef_229 k m E)) := by
  have h' : distDef_23 δ (fun E : aux_sym_1797 → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n) =>
      aux_sym_305.aux_decl_212 (w.sys P h7) n ϖ m k (finsetSumDef_115 g f) fun o i => E o ((), i))
      (fun E => aux_sym_9833.Cone.aux_decl_413 (w.sys P h7) n (aux_sym_6869 r m k n g i₀ kl aux_sym_2565) fun o i => E o ((), i)) := by
    intro E E' hU
    have key := h E E' hU
    simp only [aux_sym_10693, zmodDef_80, dif_pos h7] at key
    exact key
  have hD := MeasureZmodNs121.of_prime_nnreal_lem (w := w) aux_sym_1068 hrn h7 hn hϖ hB h_step_30432 hδ (MeasureZmodNs63.of_zmod_prime_lem_12 h')
  have hC := MeasureMatrixNs13.of_zmod_prime_lem_13 (w := w) aux_sym_1068 h7 h_step_29253 (aux_sym_305.aux_lem_17467 hB) hD
  simp only [aux_sym_10693, dif_pos h7]
  exact hC

end aux_sym_10207.aux_sym_142.AuxNs6290
