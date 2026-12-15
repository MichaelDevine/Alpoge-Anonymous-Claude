import Proofs.CoreArithmetic.PolynomialRingsNs78CoreArithmeticNs2530

set_option autoImplicit false
namespace PureShimuraBounds.PolynomialRingsNs78
open ArtinGaloisNs2270
theorem core_arithmetic_exists_lem_1274 {f : ℕ → ℕ} (a : PureShimura.PolynomialRingsNs606.MatrixLinearNs1606.ArtinGaloisNs42 f) {b : ℕ} (l : f 2 ≤ b) : ∃ c ≤ b, ∀ W, 2 ≤ W → f W ≤ W ^ c :=
  a.elim fun p a => ⟨_, l, fun W h => by
    have := (matrix_linear_eq_lem_8402 p (x := W) (by exact_mod_cast h)).1
    rw [a, a]
    exact_mod_cast (card_norm_le_of_coeff_lem p (le_refl (W : ℝ))).trans ((le_add_of_nonneg_right zero_le_one).trans this)⟩
theorem inf_place_fin_place_ne_zero_of_sum_lem {n x : ℕ} {f : Fin n → ℤ} (p : ∀ i, |f i| ≤ x) : ∑ i, |f i| ≤ (n * x : ℕ) :=
  (Finset.sum_le_card_nsmul _ _ _ fun i _ => p i).trans_eq (by simp)
theorem abs_le_lem_158 {D : PureShimura.PolynomialRingsNs280} {R : ℕ} (h : ArtinGaloisNs2270.MatrixLinearNs466 D R) (i k) : |PureShimura.matrix_linear_mem_lem_2370 D.L ℤ i k| ≤ (D.n * (D.n * (R * R)) : ℕ) := by
  have c : ∀ i j k, |D.L.c i j k| ≤ R := fun i j k => (Int.natCast_natAbs _).symm.trans_le (by exact_mod_cast h.2 i j k)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (inf_place_fin_place_ne_zero_of_sum_lem fun a => (Finset.abs_sum_le_sum_abs _ _).trans (inf_place_fin_place_ne_zero_of_sum_lem fun b =>
    (abs_mul _ _).trans_le ((mul_le_mul (c ..) (c ..) (abs_nonneg _) (by positivity)).trans_eq (by simp))))
def matrixLinearDef_1228 (D : PureShimura.PolynomialRingsNs280) (P : PureShimura.matrixLinearDef_768 D.n) (c : ℝ) := IsMvpolyPolyCardExistsPred10 fun h : PureShimura.IsAbsExistsPred70 ∧ 0 < c => h.1 D P c h.2
end PureShimuraBounds.PolynomialRingsNs78
