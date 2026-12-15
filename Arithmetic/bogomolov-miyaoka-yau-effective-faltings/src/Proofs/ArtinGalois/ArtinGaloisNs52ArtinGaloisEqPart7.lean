import Proofs.MatrixLinear.ArtinGaloisNs52PolynomialRingsLe

noncomputable section

namespace Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52

open CoreArithmeticNs3662 IntermediateField Module Set
open scoped NNReal Classical

theorem artin_galois_eq_lem_9398 : IsSchemesCurvesEqPred132 := by
  intro key G _ C IsPolynomialRingsExistsPred180 r l X w P hP N hN H hH ε hε hs
  have co := w.toComplexAnalyticNs
  obtain ⟨τ, hτ, h⟩ := key r
  obtain ⟨u, hu⟩ := exists_nat_ge (2 * τ / ε)
  have hu0 : 0 < u := by exact_mod_cast (show 0 < 2 * τ / ε by positivity).trans_le hu
  rw [div_le_iff₀ hε] at hu
  obtain ⟨c, hc⟩ := w.dom H hH N hN
  obtain ⟨d, hd⟩ := w.dom H hH X w.mem
  have coreArithmeticDef_776 := co.abs_mem_lem_84 (co.sub hH)
  have hl : ∀ A ∈ C, ∀ B ∈ C, ∀ b : ℕ, 0 < b → l A (b • B) = b * l A B := fun A hA B hB b hb => by
    simpa using w.hom A hA B hB 1 b one_pos hb
  have step : ∀ j : ℕ, (∃ n : ℕ, (n + 1) • (u • (P - N) + j • H - H) ∈ IsPolynomialRingsExistsPred180) → ∃ n : ℕ, n • (P - N) - H ∈ IsPolynomialRingsExistsPred180 := by
    intro j
    induction j with
    | zero => exact fun ⟨n, hn⟩ => ⟨(n + 1) * u, by convert co.prop_fld_132 _ hn _ (coreArithmeticDef_776 n) using 1; module⟩
    | succ j ih =>
      rintro ⟨n, hn⟩
      have m1 := co.core_arithmetic_mem_lem_36 hP hu0
      have log_sum_prod_exists_lem := co.core_arithmetic_mem_lem_36 hH j.succ_pos
      obtain ⟨m, hm, h1⟩ := h G C IsPolynomialRingsExistsPred180 l X w _ (co.mvpoly_poly_deriv_exists_lem_52 _ m1 _ log_sum_prod_exists_lem) _ (co.core_arithmetic_mem_lem_36 hN hu0) _ (co.core_arithmetic_mem_lem_36 hH two_pos)
        ((n + 1) * (d + 1)) (by positivity) (by
          convert co.prop_fld_132 _ (co.prop_fld_132 _ (co.abs_mem_lem_84 hn (d + 1)) _ hd) _ (coreArithmeticDef_776 (n * (d + 1) + 1)) using 1
          rw [Nat.succ_eq_add_one]; module) fun A hA => by
          rw [w.add A hA _ m1 _ log_sum_prod_exists_lem, hl A hA P hP u hu0, hl A hA N hN u hu0, hl A hA H hH 2 two_pos]
          have := mul_le_mul_of_nonneg_left (hs A hA) u.cast_nonneg
          have := mul_le_mul_of_nonneg_right hu (w.pos A hA H hH).le
          have := w.pos A hA _ log_sum_prod_exists_lem
          push_cast
          linarith
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      exact ih ⟨m, by convert h1 using 2; rw [Nat.succ_eq_add_one]; module⟩
  exact step (u * c + 1) ⟨0, by convert co.abs_mem_lem_84 (co.prop_fld_132 _ hc _ (co.sub hP)) u using 1; module⟩

end Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52
