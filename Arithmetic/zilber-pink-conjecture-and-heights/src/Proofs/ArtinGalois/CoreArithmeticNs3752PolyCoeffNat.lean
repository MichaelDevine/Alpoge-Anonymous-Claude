import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.MatrixLinearNs1292LinearRecurrenceNs94
import Proofs.MatrixLinear.MatrixLinearNs310ArtinGaloisStruct252
import Proofs.MatrixLinear.CoreArithmeticNs300MatrixLinearLe
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs3752
open PureShimura Polynomial
variable {R : ℕ}
theorem poly_coeff_nat_deg_eq_lem {q : ℚ} (h : (CoreArithmeticNs3798 q).p R) : PolynomialRingsNs410 R q := by
  have d : 1 ≤ R := q.den_pos.trans_le h.2
  refine ⟨C (q.den : ℤ) * X - C q.num, fun e => ?_, ?_, fun i => ?_, ?_⟩
  · have := congrArg (coeff · 1) e
    simp only [coeff_sub, coeff_C_mul, coeff_X_one, coeff_C_ne_zero one_ne_zero, mul_one, sub_zero, coeff_zero] at this
    exact q.den_ne_zero (by exact_mod_cast this)
  · exact le_trans (by compute_degree) d
  · have a : (q.num.natAbs : ℤ) ≤ R := Nat.cast_le.2 h.1
    have b : (q.den : ℤ) ≤ R := Nat.cast_le.2 h.2
    rw [coeff_sub, coeff_C_mul, coeff_X, coeff_C]
    split_ifs <;> simp_all
  · simp [Rat.den_mul_eq_num]
theorem core_arithmetic_prop_of_sum_lem_68 {q : ℚ} (h : PolynomialRingsNs410 R q) : (CoreArithmeticNs3798 q).p R := ⟨by have := (PureShimura.CoreArithmeticNs300.matrix_linear_eq_lem_12876 h).1; show q.num.natAbs ≤ R; omega, (PureShimura.CoreArithmeticNs300.matrix_linear_eq_lem_12876 h).2⟩
theorem artin_galois_iff_of_matrix_lem {σ τ : Type} {A : Matrix σ τ ℚ} : (CoreArithmeticNs3798 A).p R ↔ MatrixLinearNs1734 R A := ⟨fun h i j => poly_coeff_nat_deg_eq_lem (h i j), fun h i j => core_arithmetic_prop_of_sum_lem_68 (h i j)⟩
theorem artin_galois_iff_lem_370 {D : PolynomialRingsNs280} : (CoreArithmeticNs3798 D).p R ↔ ArtinGaloisNs818 D R := ⟨fun ⟨_, l, a, b, c⟩ => ⟨a.trans l, ⟨b.1.trans l, fun i j k => (b.2 i j k).trans (by exact_mod_cast l)⟩,
  (IsArtinGaloisEqPred2082 _).mono c l⟩, fun h => ⟨R, le_rfl, h⟩⟩
theorem poly_le_lem_50 {n : ℕ} {y : IsPolynomialRingsEqPred490 n ℝ} : (IsArtinGaloisEqPred2082 y).p R ↔ IsArtinGaloisEqPred1018 ℝ R y := ⟨fun h j => h j.1, fun h i => h (i, ())⟩
theorem polynomial_rings_le_lem_1476 {K : Type} [CommRing K] {x : K} {R' : ℕ} (h : PolynomialRingsNs410 R x) (l : R ≤ R') : PolynomialRingsNs410 R' x := (IsArtinGaloisEqPred2082 fun _ : Unit => x).mono (fun _ => h) l ()
theorem artin_galois_iff_lem_796 {D : PolynomialRingsNs280} : (PolynomialRingsNs1074 D).p R ↔ MatrixLinearNs1292.ArtinGaloisNs1596 R D := ⟨fun ⟨s, _, l, J, m, E, r, A, P, a, b, c, d, e, f⟩ => ⟨artin_galois_iff_lem_370.1 s, J, m, E, r, A, P, a, b, c, d,
  e.trans (IntermediateField.adjoin.mono _ _ _ fun _ h => ⟨h.1, polynomial_rings_le_lem_1476 h.2 l⟩), fun i => ⟨(IsArtinGaloisEqPred2082 _).mono (f i).1 l, (IsArtinGaloisEqPred2082 _).mono (f i).2 l⟩⟩,
  fun h => ⟨artin_galois_iff_lem_370.2 h.1, R, le_rfl, h.2⟩⟩
theorem poly_tot_deg_sum_eq_zero_lem_2 {D : PolynomialRingsNs280} {y t} (h : MatrixLinearNs1292.ArtinGaloisNs3176 R D y t) : (MatrixLinearNs332 D y t).p R := ⟨artin_galois_iff_lem_796.2 h.2.1, h.2.2.1, fun i => artin_galois_iff_of_matrix_lem.2 (h.2.2.2 i)⟩
theorem matrix_eq_lem_836 {D H : PolynomialRingsNs280} {t φ c} (h : MatrixLinearNs1292.ArtinGaloisNs1778 R D t H φ c) : (PolynomialRingsNs988 H φ c).p R := ⟨artin_galois_iff_lem_370.2 h.2.1, artin_galois_iff_of_matrix_lem.2 h.2.2.1, h.2.2.2⟩
section
variable {D : PolynomialRingsNs280} {m k : ℕ} {ρ : Fin D.n → CoreArithmeticNs1920 m ℚ} {ψ a e : CoreArithmeticNs1920 m ℚ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {φ : Matrix (Fin D.n) (Fin k) ℚ}
theorem artin_galois_eq_lem_9352 (h : MatrixLinearNs1292.ArtinGaloisNs2990 R ρ ψ a y φ e) : (matrixDef_674 ρ ψ a φ e).p R := ⟨artin_galois_iff_of_matrix_lem.2 h.2.1, R, le_rfl, h.2.2⟩
theorem artin_galois_eq_lem_2350 (u : CoreArithmeticNs3740.CoreArithmeticNs466 ρ ψ a y φ e) (h : (matrixDef_674 ρ ψ a φ e).p R) : MatrixLinearNs1292.ArtinGaloisNs2990 R ρ ψ a y φ e := let ⟨s, _, l, Ψ, p, q⟩ := h
  ⟨u, artin_galois_iff_of_matrix_lem.1 s, Ψ, fun i j => ⟨(p i j).1.trans l, fun μ => polynomial_rings_le_lem_1476 ((p i j).2 μ) l⟩, q⟩
end
theorem artin_galois_eq_lem_8408 {D : PolynomialRingsNs280} {y t} (h : MatrixLinearNs1292.ArtinGaloisNs842 R D y t) : CoreArithmeticNs3740.ArtinGaloisNs842 D y t ∧ (CoreArithmeticNs1934 D y t).p R := let ⟨m, ρ, ψ, a, z, e, d, s, u⟩ := h
  ⟨⟨m, ρ, ψ, a, z, e, d.1⟩, poly_tot_deg_sum_eq_zero_lem_2 d.2, R, le_rfl, m, ρ, ψ, a, z, e, d.1, ⟨poly_tot_deg_sum_eq_zero_lem_2 d.2, s.1, fun i => artin_galois_iff_of_matrix_lem.2 (s.2.1 i), artin_galois_iff_of_matrix_lem.2 s.2.2.1,
    artin_galois_iff_of_matrix_lem.2 s.2.2.2.1, fun p => s.2.2.2.2.1 p.1 p.2, fun i => artin_galois_iff_of_matrix_lem.2 (s.2.2.2.2.2 i)⟩, fun i => let ⟨H, φ, c, y', t', h1, h2, v⟩ := u i
      ⟨H, φ, c, y', t', h1.1, h2.1, ⟨poly_tot_deg_sum_eq_zero_lem_2 h2, matrix_eq_lem_836 h1⟩, fun j => let ⟨H', φ', c', e', g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := v j
        ⟨H', φ', c', e', g1.1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278.1, matrix_eq_lem_836 g1, artin_galois_eq_lem_9352 artin_galois_eq_lem_10278⟩⟩⟩
theorem artin_galois_eq_lem_3188 {D : PolynomialRingsNs280} (h : (CoreArithmeticNs3798 D).p R) : MatrixLinearNs310.PolynomialRingsNs1906 R D := ⟨(artin_galois_iff_lem_370.1 h).2.1.1, fun i j k => by
  simpa [ad, Pi.single_apply] using (artin_galois_iff_lem_370.1 h).2.1.2 i j k⟩
abbrev matrix_linear_eq_of_mvpoly_poly_lem_4 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) : Sc := ⟨F, g.mono, fun R => (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (j := 1) (by decide)).trans (g.le R)⟩
theorem abs_le_lem_1068 (F : ℕ → ℕ) (i : ℕ) : IsCombinatoricsGraphLePred60^[i] F = F^[99 ^ i] := by
  induction i with
  | zero => rfl
  | succ i h => rw [Function.iterate_succ_apply', h, pow_succ, Function.iterate_mul]; rfl
theorem artin_galois_le_lem_424 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) {h i : ℕ} (l : 7 * h ≤ i) (R : ℕ) : @MatrixLinearNs2282 (matrix_linear_eq_of_mvpoly_poly_lem_4 g) (convex_measure_le_lem_54 h) R ≤ IsCombinatoricsGraphLePred60^[i] F R := by
  rw [abs_le_lem_1068]
  exact @mono_eq_lem_126 (matrix_linear_eq_of_mvpoly_poly_lem_4 g) _ _ _ _ ((Nat.pow_le_pow_left (show 10 ^ 12 ≤ 99 ^ 7 by norm_num) h).trans
    ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by decide) l))) le_rfl
variable [Sc]
theorem artin_galois_eq_lem_7656 : PolynomialRingsNs712 (MatrixLinearNs2282 9) := ⟨fun _ _ => mono_eq_lem_126 le_rfl, core_arithmetic_le_lem_2526 9⟩
theorem artin_galois_eq_lem_9150 (R : ℕ) : IsCombinatoricsGraphLePred60 (MatrixLinearNs2282 9) R = MatrixLinearNs2282 891 R := (congrFun (Function.iterate_mul Sc.F 9 99) R).symm
end PureShimuraBounds.CoreArithmeticNs3752
