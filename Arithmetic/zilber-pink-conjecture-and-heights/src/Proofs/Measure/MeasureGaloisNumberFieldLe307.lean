module
public import Proofs.Measure.MeasureGaloisNumberField332
public import Proofs.Galois.GaloisNumberFieldMatrixLe24
public import Proofs.Galois.GaloisNumberFieldDetLe2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256
namespace AuxNs4812
open AuxNs4158
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {k : ℕ}

theorem sum_le_lem_149 (hk : 1 ≤ k) (E : h.AuxNs4061 k) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}
    (hW : h.AuxStruct61 E s W) (n : ℤ) :
    aux_sym_3844.aux_sym_6360 ((iInfDef_7 E s n (2 * ∑ v, s v + 1)).aux_sym_6126
        (aux_sym_10033.aux_sym_3244 fun p : (Σ v, Fin (s v)) => (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ))) ≤
      ((3 * ∑ v, s v + 1 : ℕ) : ℝ) * aux_sym_3844.aux_sym_6360 (W (n - 3)) := by
  have aux_sym_5024 : ∀ p : (Σ v, Fin (s v)),
      (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ) ≤ W (n - 3) := by
    intro p
    have h1 : (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ) ≤ (E.z p.1).step ((n : ℝ) * s p.1) := by
      refine (E.z p.1).anti ?_
      have hp : ((p.2 : ℕ) : ℝ) + 1 ≤ s p.1 := by exact_mod_cast p.2.isLt
      push_cast
      linarith
    exact h1.trans ((hW.ge p.1 n).trans (hW.anti (by omega)))
  rw [aux_sym_3844.aux_eq_lem_431, aux_sym_10033.sum_eq_lem_866]
  have h1 := GaloisNumberFieldNs89.sum_le_lem_368 E hW hk n
  have h2 : ∑ p : (Σ v, Fin (s v)), aux_sym_3844.aux_sym_6360 ((E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ)) ≤
      ∑ _p : (Σ v, Fin (s v)), aux_sym_3844.aux_sym_6360 (W (n - 3)) :=
    Finset.sum_le_sum fun p _ => aux_sym_3844.aux_le_lem_1915 (aux_sym_5024 p)
  have h3 : ∑ _p : (Σ v, Fin (s v)), aux_sym_3844.aux_sym_6360 (W (n - 3)) = (∑ v, s v : ℕ) * aux_sym_3844.aux_sym_6360 (W (n - 3)) := by
    simp [Finset.sum_const, Fintype.card_sigma]
  push_cast at h1 h2 h3 ⊢
  linarith

end AuxNs4812
end aux_sym_9833.Field
