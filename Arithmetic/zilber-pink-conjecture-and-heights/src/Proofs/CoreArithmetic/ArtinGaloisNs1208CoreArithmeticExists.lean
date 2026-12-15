import Proofs.CoreArithmetic.MatrixLinearNs1368MvpolyPolyLe
import Proofs.MatrixLinear.ArtinGaloisNs1208MatrixLinearEq

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.PolynomialRingsNs1568.H.ArtinGaloisNs1208
open Matrix W
theorem core_arithmetic_exists_lem_876 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (jac : MvpolyPolyMatrixStruct36) {n : ℕ} (det_eq_lem_278 : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.MatrixLinearNs1368.IsMvpolyPolyCardExistsPred10 (fun h : IsDetExistsPred32 => h n) c) :
    ∃ c ≤ PureShimuraBounds.A 2 submoduleAbsDef_18, PureShimuraBounds.MatrixLinearNs1368.IsMvpolyPolyCardExistsPred10 (fun h : IsDetLogAbsExistsPred => h n) c := by
  obtain ⟨c, s₀, H⟩ := det_eq_lem_278
  replace H := fun D => H D
  refine ⟨3 * c + 1, PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 (PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 (PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide)) s₀) (PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide)), fun D D' r r' M M' w w' z z' Δ β β' lam h_step_hyp_60558 B N ν l m m' k k' b MatrixLinearNs996 h_lt_hyp_206 e e' a a' => ?_⟩
  by_cases l' : D'.n ≤ n
  swap
  · refine ⟨1, one_ne_zero, ⟨isIntegral_one, fun σ => ?_⟩, fun α h => (l' (h.2.1.trans_le l)).elim⟩
    rw [map_one, norm_one, ← Nat.cast_mul]
    exact Real.one_le_exp (by have := Real.log_natCast_nonneg (N * ν); positivity)
  have linear_recurrence_eq_lem_476 : ∀ D : PolynomialRingsNs280, 0 < (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs := fun D =>
    Int.natAbs_pos.2 (Int.cast_ne_zero.1 ((Int.cast_det _).trans_ne (L.det_ne_zero_lem_14 (R := ℚ) D.mem)))
  have mvpolyPolyDef_182 : ∀ {D : PolynomialRingsNs280} {r M w} {z : _ → Fin r → ℂ} {β lam}, MatrixLinearNs596 D M w z β lam ((Δ + 2) ^ (3 * c + 1)) B →
      MatrixLinearNs596 D M w z β lam ((Δ + 2) ^ c) B := fun ⟨a, b, S, s, t⟩ =>
    ⟨a, b, S, ⟨s.1, fun k q => s.2 k (q.trans (Nat.pow_le_pow_right (by omega) (by omega)))⟩, t⟩
  have L1 := mul_pos (pow_pos MatrixLinearNs996 2) (linear_recurrence_eq_lem_476 D')
  have le := polynomial_rings_le_lem_48 c b MatrixLinearNs996 h_lt_hyp_206 (linear_recurrence_eq_lem_476 D) (linear_recurrence_eq_lem_476 D') (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le k))
    (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le k'))
  obtain ⟨d, d0, hd, h⟩ := H D D' r r' M M' w w' z z' Δ β β' lam h_step_hyp_60558 B _ ν l l' m m' b L1 h_lt_hyp_206 e e' (mvpolyPolyDef_182 a) (mvpolyPolyDef_182 a')
  obtain ⟨d', h_finrank_le_hyp_128, hd', h'⟩ := H D' D r' r M' M w' w z' z Δ β' β h_step_hyp_60558 lam B _ ν l' l m' m b (mul_pos (pow_pos L1 2) (linear_recurrence_eq_lem_476 D)) h_lt_hyp_206 e' e
    (mvpolyPolyDef_182 a') (mvpolyPolyDef_182 a)
  refine ⟨d * d', mul_ne_zero d0 h_finrank_le_hyp_128, polynomial_rings_eq_lem_5390 hd hd' le, fun α i deriv_norm_integral_le_lem_2 c1 c2 => ?_⟩
  obtain ⟨α', i', h_le_hyp_9062, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := complex_analytic_prop_lem_94 i deriv_norm_integral_le_lem_2 L1
  obtain ⟨J, t⟩ := det_exists_lem_16 jac i deriv_norm_integral_le_lem_2 MatrixLinearNs996 a.1 a'.1
  obtain ⟨J', t'⟩ := det_exists_lem_16 jac i' h_le_hyp_9062 L1 a'.1 a.1
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (h_step_hyp_60558 ^ w / lam ^ w') e'.pos.2.2.2.1
  have matrix_linear_eq_lem_12938 := matrix_linear_eq_lem_6272 c2 t'.on.1 t'.on.2
  simp only [matrix_linear_eq_lem_7718 core_arithmetic_le_lem_4728] at matrix_linear_eq_lem_12938
  obtain ⟨φ, f, g⟩ := t.artin_galois_prop_lem_1672.2.1
  exact ⟨fun y => ρ * J y ^ w, ⟨fun x => ρ * φ x ^ w, (f.pow w).const_mul ρ, fun y u => congrArg (ρ * · ^ w) (g y u)⟩,
    matrix_linear_prop_lem_744 (J' := fun y => J' (coreArithmeticDef_224 α y)) (h _ J t c1) (fun j => matrix_linear_eq_lem_2284 (h' _ J' t' matrix_linear_eq_lem_12938 j) le_rfl t.on.1 fun y _ => by rw [matrix_linear_eq_lem_7718 core_arithmetic_le_lem_2850])
      hd hd' le a.2.1 a'.2.1 hρ (matrix_lt_lem_42 t t' (matrix_linear_eq_lem_7718 core_arithmetic_le_lem_2850) e' a'.1)⟩
end PureShimura.PolynomialRingsNs1568.H.ArtinGaloisNs1208
