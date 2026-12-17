module

public import Proofs.Finset.DetNnrealFinset
public import Proofs.Polynomial.PolyNnrealEq

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_1256

variable {A : aux_sym_279} {k : ℕ}

theorem aux_eq_lem_3857 (e : ℕ) : aux_sym_9362 ℚ (aux_sym_10033.aux_sym_271 ℤ e 0) = aux_sym_10033.aux_sym_8762 ((0 : ℚ), (1 : ℚ)) e := by
  ext u j
  by_cases h : (j : ℕ) = 0
  · simp [aux_sym_10033.aux_sym_271, aux_sym_10033.aux_sym_8762, h]
  · simp [aux_sym_10033.aux_sym_271, aux_sym_10033.aux_sym_8762, h, zero_pow h]

theorem aux_lem_23224 (E : aux_sym_279.AuxNs3693 A k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) : A.AuxNs457 (iInfDef_7 E s n e) :=
  aux_sym_279.i_inf_lem_4 fun v => aux_sym_279.of_matrix_lem_316 _ (aux_sym_279.aux_lem_25029 fun _ => (E.fin v).2 _)

theorem log_finset_le_lem_6 (d : AuxNs273 A) (E : aux_sym_279.AuxNs3693 A k) (h₀ : E.aux_sym_10349 (0, 1)) {s : Fin k → ℕ}
    {W : ℤ → A.M.Sub Unit} (hW : AuxNs5809 E s W) {N : ℕ} (hN : ∀ v, aux_sym_10033.AuxNs2652 (E.z v) (N * s v)) (t : ℕ) :
    d.deg (iInfDef_7 E s ((N : ℤ) - t) (3 * ∑ v, s v + 1)) -
        ((3 * ∑ v, s v + 1 : ℕ) : ℝ) * (1 + (Nat.clog 2 (3 * ∑ v, s v + 1) : ℝ)) * Real.log 2 ≤
      ∑ i ∈ Finset.range (∑ v, s v),
          d.deg ((E.aux_sym_347 (0, 1)).step ((((N : ℤ) - t - 3) * (∑ v, s v : ℕ) + i : ℤ) : ℝ)) +
        d.deg (iInfDef_7 E s ((N : ℤ) - t) (2 * ∑ v, s v + 1)) := by
  set sg := ∑ v, s v with hsg
  have key := log_finset_le_lem_15 d (q := sg) (r := 3 * sg + 1) (by omega)
    (aux_lem_23224 E s ((N : ℤ) - t) (3 * sg + 1))
  have htail := aux_eq_lem_2027 E h₀ s ((N : ℤ) - t) (e := 3 * sg + 1) (i := sg) (by omega)
  have h3 : 3 * sg + 1 - sg = 2 * sg + 1 := by omega
  have aux_sym_8921 : d.deg (auxDef_1284 sg (iInfDef_7 E s ((N : ℤ) - t) (3 * sg + 1))) =
      d.deg (iInfDef_7 E s ((N : ℤ) - t) (2 * sg + 1)) := by
    rw [htail, h3]
  have hgr : ∀ i ∈ Finset.range sg, d.deg (aux_decl_958 i (iInfDef_7 E s ((N : ℤ) - t) (3 * sg + 1))) =
      d.deg ((E.aux_sym_347 (0, 1)).step ((((N : ℤ) - t - 3) * (sg : ℕ) + i : ℤ) : ℝ)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hte := aux_eq_lem_2027 E h₀ s ((N : ℤ) - t) (e := 3 * sg + 1) (i := i) (by omega)
    have aux_sym_398 := sum_le_lem_250 E h₀ hW hN t (e := 3 * sg + 1 - i) (by omega)
    simp only [aux_decl_958, aux_sym_279.aux_sym_4418, hte, aux_eq_lem_3857, aux_sym_398]
    congr 2
    simp only [← hsg]
    push_cast [Nat.cast_sub (show i ≤ 3 * sg + 1 by omega)]
    ring
  rw [aux_sym_8921, Finset.sum_congr rfl hgr] at key
  push_cast at key ⊢
  linarith

end aux_sym_9833
