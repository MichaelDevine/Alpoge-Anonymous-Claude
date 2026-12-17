module
public import Proofs.Measure.MeasureGaloisNumberField323
public import Proofs.Measure.MeasureGaloisNumberFieldEq123
public import Proofs.Measure.MeasureGaloisNumberFieldLe342
public import Proofs.Measure.MeasureIntegralGalois20

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256
namespace AuxNs4158
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {k : ℕ}

theorem log_finset_le_lem_6 {c : ℝ}
    (hG : ∀ {r q : ℕ}, q ≤ r → ∀ {G : h.W.M.Sub (Fin r)}, h.W.AuxNs457 G →
      h.auxDef_6549 G - c * ((r : ℝ) * (1 + (Nat.clog 2 r : ℝ)) * Real.log 2) ≤
        ∑ i ∈ Finset.range q, h.auxDef_6549 (aux_decl_958 h i G) + h.auxDef_6549 (auxDef_1284 h q G))
    (E : h.AuxNs4061 k) (h₀ : E.aux_sym_10349 (0, 1)) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit} (hW : h.AuxStruct61 E s W)
    {N : ℕ} (hN : ∀ v, aux_sym_10033.AuxNs2652 (E.z v) (N * s v)) (t : ℕ) :
    h.auxDef_6549 (iInfDef_7 E s ((N : ℤ) - t) (3 * ∑ v, s v + 1)) -
        c * (((3 * ∑ v, s v + 1 : ℕ) : ℝ) * (1 + (Nat.clog 2 (3 * ∑ v, s v + 1) : ℝ)) * Real.log 2) ≤
      ∑ i ∈ Finset.range (∑ v, s v),
          h.auxDef_6549 ((E.aux_sym_347 (0, 1)).step ((((N : ℤ) - t - 3) * (∑ v, s v : ℕ) + i : ℤ) : ℝ)) +
        h.auxDef_6549 (iInfDef_7 E s ((N : ℤ) - t) (2 * ∑ v, s v + 1)) := by
  set sg := ∑ v, s v with hsg
  have key := hG (r := 3 * sg + 1) (q := sg) (by omega) (aux_lem_23224 E s ((N : ℤ) - t) (3 * sg + 1))
  have htail := aux_eq_lem_2027 E h₀ s ((N : ℤ) - t) (e := 3 * sg + 1) (i := sg) (by omega)
  have h3 : 3 * sg + 1 - sg = 2 * sg + 1 := by omega
  have aux_sym_8921 : h.auxDef_6549 (auxDef_1284 h sg (iInfDef_7 E s ((N : ℤ) - t) (3 * sg + 1))) =
      h.auxDef_6549 (iInfDef_7 E s ((N : ℤ) - t) (2 * sg + 1)) := by
    rw [htail, h3]
  have hgr : ∀ i ∈ Finset.range sg, h.auxDef_6549 (aux_decl_958 h i (iInfDef_7 E s ((N : ℤ) - t) (3 * sg + 1))) =
      h.auxDef_6549 ((E.aux_sym_347 (0, 1)).step ((((N : ℤ) - t - 3) * (sg : ℕ) + i : ℤ) : ℝ)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hte := aux_eq_lem_2027 E h₀ s ((N : ℤ) - t) (e := 3 * sg + 1) (i := i) (by omega)
    have aux_sym_398 := sum_le_lem_250 E h₀ hW hN t (e := 3 * sg + 1 - i) (by omega)
    simp only [aux_decl_958, hte, matrix_eq_lem_211, aux_sym_398]
    congr 3
    simp only [← hsg]
    push_cast [Nat.cast_sub (show i ≤ 3 * sg + 1 by omega)]
    ring
  rw [aux_sym_8921, Finset.sum_congr rfl hgr] at key
  exact key

end AuxNs4158
end aux_sym_9833.Field
