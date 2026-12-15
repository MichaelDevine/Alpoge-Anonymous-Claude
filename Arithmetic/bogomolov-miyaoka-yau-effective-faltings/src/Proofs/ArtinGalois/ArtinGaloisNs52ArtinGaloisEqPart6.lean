import Proofs.MatrixLinear.ArtinGaloisNs52PolynomialRingsLe

noncomputable section

namespace Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52

open CoreArithmeticNs3662 IntermediateField Module Set
open scoped NNReal Classical

theorem artin_galois_eq_lem_6998 : IsMatrixLinearEqPred122 := by
  intro matrix_linear_eq_zero_lem_1342 r
  obtain ⟨κ, hκ, h⟩ := matrix_linear_eq_zero_lem_1342 r
  refine ⟨2 * (r + 1) * κ, by positivity, fun G _ C IsPolynomialRingsExistsPred180 l X w P hP N hN H hH c hc he hs => ?_⟩
  have co := w.toComplexAnalyticNs
  obtain ⟨A, hA, k, hk, h1, h2⟩ := h G C IsPolynomialRingsExistsPred180 l X w P hP N hN c hc he
  have h3 := w.hom A hA H hH 1 k one_pos hk
  simp only [one_smul, Nat.cast_one, one_pow, one_mul] at h3
  have h4 : 2 * (r + 1) * (k * l A H) ≤ l A A := le_of_mul_le_mul_left
    (by nlinarith [mul_le_mul_of_nonneg_left (hs A hA) k.cast_nonneg]) hκ
  obtain ⟨n, hn, h5, -⟩ := w.convex_measure_eq_lem_7024 A hA _ (co.core_arithmetic_mem_lem_36 hH hk) 0 le_rfl (by rw [h3]; linarith [w.pos A hA A hA]) 1
  exact ⟨n * k, by positivity, by convert co.prop_fld_132 _ (co.abs_mem_lem_84 h1 n) _ h5 using 1; module⟩

end Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52
