module
public import Proofs.Measure.MeasureGaloisNumberField332
import Proofs.Galois.GaloisNumberFieldPoly10

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs4812.GaloisNumberFieldNs89
open aux_sym_4249 aux_sym_10020 aux_sym_1256
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {k : ℕ}

theorem sum_le_lem_368 (E : h.AuxNs4061 k) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}
    (hW : h.AuxStruct61 E s W) (hk : 1 ≤ k) (n : ℤ) :
    aux_sym_3844.aux_sym_6360 (AuxNs4158.iInfDef_7 E s n (2 * ∑ v, s v + 1)) ≤ (2 * ∑ v, s v + 1) * aux_sym_3844.aux_sym_6360 (W (n - 3)) := by
  classical
  have aux_sym_5024 : ∀ (v : Fin k) (m : ℤ) (i : ℕ), i < s v →
      aux_sym_3844.aux_sym_6360 ((E.z v).step ((m : ℝ) * s v - i)) ≤ aux_sym_3844.aux_sym_6360 (W (m - 2)) := by
    intro v m i hi
    apply aux_sym_3844.aux_le_lem_1915
    have h1 : (E.z v).step ((m : ℝ) * s v - i) ≤ (E.z v).step (((m - 1 : ℤ) : ℝ) * s v) := by
      apply (E.z v).anti
      have : (i : ℝ) ≤ s v := by exact_mod_cast hi.le
      push_cast
      nlinarith
    have h2 := hW.ge v (m - 1)
    rw [show m - 1 - 1 = m - 2 by ring] at h2
    exact h1.trans h2
  have hsum : ∀ m : ℤ, n - 1 ≤ m →
      ∑ v, ∑ i ∈ Finset.range (s v), aux_sym_3844.aux_sym_6360 ((E.z v).step ((m : ℝ) * s v - i)) ≤
        (∑ v, (s v : ℝ)) * aux_sym_3844.aux_sym_6360 (W (n - 3)) := by
    intro m hm
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ => ?_
    calc ∑ i ∈ Finset.range (s v), aux_sym_3844.aux_sym_6360 ((E.z v).step ((m : ℝ) * s v - i))
        ≤ ∑ i ∈ Finset.range (s v), aux_sym_3844.aux_sym_6360 (W (n - 3)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact (aux_sym_5024 v m i (Finset.mem_range.mp hi)).trans (aux_sym_3844.aux_le_lem_1915 (hW.anti (by omega)))
      _ = (s v : ℝ) * aux_sym_3844.aux_sym_6360 (W (n - 3)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hbot : aux_sym_3844.aux_sym_6360 (AuxNs4158.iInfDef_7 E s (n - 2) 1) ≤ aux_sym_3844.aux_sym_6360 (W (n - 3)) := by
    let v0 : Fin k := ⟨0, hk⟩
    have hle : AuxNs4158.iInfDef_7 E s (n - 2) 1 ≤ AuxNs4158.auxDef_3330 E v0 ((n - 2) * s v0) 1 := iInf_le _ v0
    refine (aux_sym_3844.aux_le_lem_1915 hle).trans ?_
    unfold AuxNs4158.auxDef_3330
    rw [aux_sym_10033.AuxNs777.eq_of_matrix_lem_640 (aux_sym_10033.AuxNs777.eq_of_matrix_det_lem_51 (aux_sym_10033.det_ne_zero_of_matrix_lem_22 (E.det v0) 1)), aux_sym_10033.sum_eq_lem_866,
      Fin.sum_univ_one]
    apply aux_sym_3844.aux_le_lem_1915
    have h2 := hW.ge v0 (n - 2)
    rw [show n - 2 - 1 = n - 3 by ring] at h2
    convert h2 using 2
    push_cast
    simp
  have h1 := AuxNs4158.AuxNs5904.finset_sum_le_lem_7 E s (n - 1) (∑ v, s v + 1)
  have h2 := AuxNs4158.AuxNs5904.finset_sum_le_lem_7 E s (n - 2) 1
  rw [show n - 1 + 1 = n by ring] at h1
  rw [show n - 2 + 1 = n - 1 by ring, show 1 + ∑ v, s v = ∑ v, s v + 1 by ring] at h2
  rw [show 2 * ∑ v, s v + 1 = ∑ v, s v + 1 + ∑ v, s v by ring]
  have h3 := hsum n (by omega)
  have h4 := hsum (n - 1) le_rfl
  push_cast at h1 h2 h3 h4 ⊢
  nlinarith

end aux_sym_9833.Field.AuxNs4812.GaloisNumberFieldNs89
