import Proofs.MatrixLinear.PolynomialRingsNs106PolynomialRingsNs74
import Proofs.MatrixLinear.PolynomialRingsNs106LinearMatrixLinearMem

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_10284 : IsMatrixLinearEqPred1134 := by
  intro cl hK hSK val_fld_6544 prop_fld_2140 h_eq_hyp_9522 h_mem_hyp_258 k F _ _ _ _ X hg Q hS Δ hΔ o m i hm s hs hs0 P hP
  have matrix_linear_eq_lem_7804 := (hK k F X).2
  obtain ⟨inj, matrix_linear_mem_lem_2820, -⟩ := val_fld_6544 k F X hg Q
  obtain ⟨K0, -, unit, -⟩ := (hSK k F X hg Q).2 P hP
  have matrix_eq_lem_1490 := (prop_fld_2140 k F X hg Q Δ hΔ i).1
  have hg' : (2 : ℤ) ≤ genus k F := by exact_mod_cast hg
  have hι : Q.ι s ≠ 0 := (map_ne_zero_iff _ inj).2 hs0
  have reg : ∀ R, Q.PolynomialRingsNs910 R → ∀ t, R.suppSumProdDef 0 (Q.ι t) := fun R hR t => matrix_linear_prop_of_submodule_lem_96 (p := fun t => R.suppSumProdDef 0 (Q.ι t))
    (fun u _ q _ => by simpa [Q.matrix_linear_eq_lem_6696] using R.matrix_linear_le_lem_176 cl.val_eq_lem_308 (R.artin_galois_eq_lem_1500 cl.val_fld_270 (Q.i u)) (hR q))
    (fun s s' h h' => by rw [map_add]; exact cl.artinGaloisDef_482 _ _ R 0 _ _ h h') (submodule_abs_mem_lem_24 t)
  have lift : ∀ (n : ℤ) (E : SchemesCurvesNs8 k F), ∀ t ∈ box (matrixDef_200 k E) (matrixDef_200 k E), genus k F + E.deg_ne_lem ≤ n * (2 * genus k F - 2) →
      Δ.suppSumProdDef i (Q.ι t) → Q.ι t ≠ 0 → ∃ s' ∈ CoreArithmeticNs3092 X n n i, s' ≠ 0 ∧ P.nat_deg_exists_lem (Q.ι s') = P.nat_deg_exists_lem (Q.ι t) := by
    intro n E t ht hd h1 h2
    obtain ⟨η, hη, h_lt_hyp_1032⟩ := (matrix_linear_eq_lem_7804 (n • X.K + 0 - E)).2.2.2.1 (by rw [tot_deg_le_of_mvpoly_poly_lem_258, add_zero, matrix_linear_eq_lem_10116, cl.val_fld_2456]; omega)
    have mul : ∀ f ∈ matrixDef_200 k E, η * f ∈ X.R n 0 := fun f hf => by
      simpa only [sub_add_cancel, Frame.R] using (matrix_linear_eq_lem_7804 _).2.1 E η hη f hf
    have h3 : Q.j η ≠ 0 := by simpa using h_lt_hyp_1032
    have h4 : Q.i η ≠ 0 := by simpa using h_lt_hyp_1032
    refine ⟨η ⊗ₜ η * t, ⟨matrix_linear_mem_lem_1666 mul mul ht, (matrix_eq_lem_1490 _).2 ?_⟩, fun h => ?_, ?_⟩
    · simpa only [map_mul, zero_add] using Δ.matrix_linear_le_lem_176 cl.val_eq_lem_308 (reg Δ hΔ.1 (η ⊗ₜ η)) h1
    · have := congrArg Q.ι h
      simp [Q.matrix_linear_eq_lem_6696, h_lt_hyp_1032, h2] at this
    · rw [map_mul, Q.matrix_linear_eq_lem_6696, mul_assoc, P.matrix_linear_eq_lem_1704 cl.val_eq_lem_308 cl.val_fld_270 h4, cl.val_eq_lem_308 _ _ P _ _ h3 h2, unit,
        zero_add]
  have low := (P.matrix_linear_iff_lem_570 hι).1 (reg P hP s)
  have high : P.nat_deg_exists_lem (Q.ι s) ≤ 6 * genus k F - 6 := by
    obtain ⟨s', h1, h2, h3⟩ := lift 3 _ s hs.1 (by rw [polynomial_rings_eq_lem_1690]; omega) ((matrix_eq_lem_1490 _).1 hs.2) hι
    have := ((hK _ _ Q.Y).2 _).2.2.2.2.2.1 _ (matrix_linear_mem_lem_2820 3 s' (matrix_linear_subset_lem_60 le_top le_rfl h1.1))
      ((map_ne_zero_iff _ inj).2 h2) {P}
    rw [Finset.sum_singleton, add_zero, matrix_linear_eq_lem_10116, cl.val_fld_2456, Q.finrank_mem_lem_8, Finsupp.smul_apply, K0, smul_zero, h3] at this
    omega
  refine ⟨⟨low, high⟩, lift 12 _ s hs.1 (by rw [polynomial_rings_eq_lem_1690]; omega) ((matrix_eq_lem_1490 _).1 hs.2) hι, fun coeff_ne_zero_of_val_lem => ?_⟩
  obtain ⟨tan, cross⟩ := h_mem_hyp_258 k F X hg Q Δ hΔ
  obtain ⟨y, hy⟩ := cross P hP coeff_ne_zero_of_val_lem
  obtain ⟨d, a, ha⟩ := hS y
  obtain ⟨a', A, hA⟩ := Q.deriv_sum_eq_of_coeff_lem d a ha.1
  have iter : ∀ n : ℕ, n ≤ P.nat_deg_exists_lem (Q.ι s) → ∃ t ∈ box (matrixDef_200 k (.single o (m + n) + .single y (2 * n)))
      (matrixDef_200 k (.single o (m + n) + .single y (2 * n))),
        Δ.suppSumProdDef i (Q.ι t) ∧ Q.ι t ≠ 0 ∧ P.nat_deg_exists_lem (Q.ι t) = P.nat_deg_exists_lem (Q.ι s) - n := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨s, by simpa using hs.1, (matrix_eq_lem_1490 _).1 hs.2, hι, by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨t, ht, h1, h2, h3⟩ := ih (by omega)
      obtain ⟨t', ht', e⟩ := h_eq_hyp_9522 k F X hg Q o y d a a' A ha hA _ _ t ht
      obtain ⟨h4, h5⟩ := hy d a a' A ha hA (Q.ι t) (by omega)
      refine ⟨t', ?_, e ▸ tan a a' A hA _ _ h1, e ▸ h4, by rw [e]; omega⟩
      simpa only [Nat.cast_succ, mul_add, mul_one, add_assoc] using ht'
  obtain ⟨t, ht, h1, h2, h3⟩ := iter (P.nat_deg_exists_lem (Q.ι s)).toNat (by omega)
  obtain ⟨s', h4, h5, core_arithmetic_eq_lem_23628⟩ := lift 12 _ t ht (by rw [witt_subspace_le_lem_1044, polynomial_rings_eq_lem_1690, polynomial_rings_eq_lem_1690]; omega) h1 h2
  exact ⟨s', h4, h5, by omega⟩

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
