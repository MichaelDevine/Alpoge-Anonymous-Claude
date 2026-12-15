import Proofs.CombinatoricsGraph.BAbsIff140
import Proofs.MatrixLinear.BMatrixLinearExpansion
import Proofs.MatrixLinear.RLinearRecurrenceEq
import Proofs.CoreArithmetic.UCoreArithmeticLe
import Proofs.MatrixLinear.TopMatrixEq772

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.B
attribute [local irreducible] CoreArithmeticNs1418.E CoreArithmeticNs1418.absDef_436
open Matrix PureShimura
open MatrixLinearNs2372 (ArtinGaloisNs1088 artin_galois_exists_of_submodule_lem TensorLiouvilleNs68)
open CoreArithmeticNs1418 (ContainsSpecialLinear E Le IsMvpolyPolyAbsExistsPred30 matrix_linear_eq_lem_192 matrix_linear_prop_of_surj_lem_4 up core_arithmetic_le_lem_5026 core_arithmetic_le_lem_4468)
open CoreArithmeticNs1418.U (A)

theorem OptimalBound.mono {n : ℕ} {L : MatrixMatrixSumStruct n} {J Γ} {C C' : ℕ → ℕ} (h : OptimalBound L J Γ C) (l : ∀ δ, C δ ≤ C' δ) : OptimalBound L J Γ C' :=
  fun V v => ⟨(h V v).1, fun δ c => let ⟨a, b, d⟩ := (h V v).2 δ c
    ⟨a, b.trans (l δ), fun W w => let ⟨Z, ⟨T, t1, t2⟩, z⟩ := d W w
      ⟨Z, ⟨T, fun f m => (t1 f m).imp fun _ k => ⟨k.1.trans (l δ), k.2⟩, t2⟩, z⟩⟩⟩
theorem MatrixLinearExpansionNs.mono {D : PolynomialRingsNs280} {R R' : ℕ} (h : MatrixLinearExpansionNs D R) (l : R ≤ R') : MatrixLinearExpansionNs D R' :=
  ⟨h.1.mono l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩,
    h.2.2.imp fun _ a => ⟨a.1, fun i => (a.2 i).trans (Nat.cast_le.2 l)⟩⟩
theorem polynomial_rings_le_lem_448 {n g m R R' : ℕ} {L : MatrixMatrixSumStruct n} {J} {c : MatrixLinearNs642.CombinatoricsGraphNs30 L J g m} (h : IsCoreArithmeticLePred402 c R) (l : R ≤ R') : IsCoreArithmeticLePred402 c R' :=
  ⟨h.1.trans l, h.2.1.trans l, fun i a b => artin_galois_le_lem_3564 (h.2.2.1 i a b) l, fun i a b => artin_galois_le_lem_3564 (h.2.2.2 i a b) l⟩
theorem IsArtinGaloisLtPred2 {n R R' : ℕ} {L : MatrixMatrixSumStruct n} {J Γ} (h : WittSubspaceNs16 L J Γ R) (l : R ≤ R') : WittSubspaceNs16 L J Γ R' :=
  ⟨h.1, h.2.imp fun _ a => ⟨a.1.trans l, a.2⟩⟩
theorem polynomial_rings_iff_lem_218 {κ : Type} {a b : ℕ} {P : MvPolynomial κ ℂ} (h : CoreArithmeticNs1418.PolynomialRingsNs232 Set.univ a P) (l : a ≤ b) : CoreArithmeticNs1418.PolynomialRingsNs232 Set.univ b P :=
  ⟨h.1.imp fun _ k => ⟨k.1.trans l, k.2⟩, h.2⟩
theorem abs_le_lem_1766 {m x k a : ℕ} (artin_galois_eq_lem_2998 : ContainsSpecialLinear x) (h : A m x k a) (j : ℕ) : A m x (k + 2 * j) (E j a) := by
  induction j with
  | zero => rwa [CoreArithmeticNs1418.core_arithmetic_eq_lem_9652]
  | succ j ih => rw [add_comm j, ← CoreArithmeticNs1418.abs_le_lem_1444, mul_add, add_comm (2 * 1), ← add_assoc]; exact ih.CoreArithmeticNs3744 artin_galois_eq_lem_2998
theorem computable_eq_lem_826 (M y : ℕ) (b : ContainsSpecialLinear y) (l : M ≤ y) (n : ℕ) : A 3 y (3 * n) ((fun δ => ack 8 (δ + M + 3))^[n] y) := by
  induction n with
  | zero => exact A.coreArithmeticDef_56 le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (A.linearRecurrenceDef b (Le.add (Le.add (Le.coreArithmeticDef_56 ih) (Le.coreArithmeticDef_56 (A.coreArithmeticDef_56 l))) Le.abelian_heights_le_lem_14)).core_arithmetic_le_lem_54
theorem fin (x : ℕ) : ack 10 (x + 65536 + 400) ≤ ack 12 (x + 1) := by
  have a : x + 12 ≤ ack 12 x := (add_comm x 12).trans_le (add_lt_ack 12 x).le
  refine le_trans ?_ ((ack_le_ack (le_refl 11) a).trans_eq (ack_succ_succ 11 x).symm)
  refine CoreArithmeticNs1418.U.core_arithmetic_le_lem_980 10 (y := x + 11) (le_trans ?_ (CoreArithmeticNs1418.U.core_arithmetic_le_lem_980 10 (y := x + 10) (add_lt_ack _ _).le))
  refine le_trans ?_ (ack_le_ack (show 3 ≤ 10 by norm_num) le_rfl)
  have := Nat.lt_two_pow_self (n := x)
  rw [ack_three, show 10 + 1 + (x + 10) + 3 = x + 24 by ring, pow_add]
  omega
theorem abelian_heights_le_lem_14 {s g R M N q b Δ R' δ : ℕ} (g1 : g ≤ E 8 (s + 65536)) (r : R = E 8 (s + 65536) + E 20 (CoreArithmeticNs1418.core_arithmetic_eq_of_matrix_lem_476 g)) (m : M ≤ E 21 R) (n : N ≤ M)
    (witt_subspace_eq_lem_336 : q ≤ R) (mvpoly_poly_eq_lem_1986 : b ≤ E 1 M) (d : Δ ≤ E 60 R) (r' : R' ≤ E 60 R) :
    E 1 (2 * q * b * ((fun δ => ack 8 (δ + M + 3))^[g ^ 2 + 2] (Δ * (2 * b * E 1 (δ + R')) + ack 8 (Δ + M + 3)) ^ (g ^ 2 + 2) + 4 ^ g) + R') ≤
      ack 12 (δ + s + 1) := by
  refine le_trans ?_ (fin (δ + s))
  have artin_galois_eq_lem_2998 : ContainsSpecialLinear (δ + s + 65536) := Nat.le_add_left _ _
  have a0 : A 4 (δ + s + 65536) 16 (E 8 (s + 65536)) := abs_le_lem_1766 artin_galois_eq_lem_2998 (A.coreArithmeticDef_56 (k := 0) (by omega)) 8
  have complex_analytic_eq_lem_432 : A 4 (δ + s + 65536) 16 g := g1.trans a0
  have a1 : A 4 (δ + s + 65536) 21 (CoreArithmeticNs1418.core_arithmetic_eq_of_matrix_lem_476 g) := A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.core_arithmetic_eq_lem_178 (Le.coreArithmeticDef_56 (A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.add (Le.coreArithmeticDef_56 complex_analytic_eq_lem_432) Le.abelian_heights_le_lem_14)).core_arithmetic_le_lem_54))
  have a2 : A 4 (δ + s + 65536) 63 R := r.trans_le (A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.add (Le.coreArithmeticDef_56 a0.mono) (Le.coreArithmeticDef_56 (abs_le_lem_1766 artin_galois_eq_lem_2998 a1 20))))
  have a3 : A 4 (δ + s + 65536) 183 (E 60 R) := abs_le_lem_1766 artin_galois_eq_lem_2998 a2 60
  have am : A 4 (δ + s + 65536) 183 M := (up m).trans a3
  have matrixLinearDef_184 : A 4 (δ + s + 65536) 185 b := mvpoly_poly_eq_lem_1986.trans (am.CoreArithmeticNs3744 artin_galois_eq_lem_2998)
  have polynomial_rings_le_lem_1128 : A 4 (δ + s + 65536) 186 (ack 8 (Δ + M + 3)) := (A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.add (Le.add (Le.coreArithmeticDef_56 (d.trans a3)) (Le.coreArithmeticDef_56 am)) Le.abelian_heights_le_lem_14)).core_arithmetic_le_lem_54
  have polynomial_rings_le_lem_1056 : A 4 (δ + s + 65536) 187 (E 1 (δ + R')) := (A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.add (Le.coreArithmeticDef_56 (A.coreArithmeticDef_56 (by omega))) (Le.coreArithmeticDef_56 (r'.trans a3)))).CoreArithmeticNs3744 artin_galois_eq_lem_2998
  have l : M + 65536 ≤ ack 8 (Δ + M + 3) := by
    refine le_trans ?_ (CoreArithmeticNs1418.U.core_arithmetic_le_lem_980 7 (y := Δ + M + 2) (CoreArithmeticNs1418.U.core_arithmetic_le_lem_980 7 (y := Δ + M + 1) (add_lt_ack _ _).le))
    refine le_trans ?_ (ack_le_ack (show 3 ≤ 7 by norm_num) (add_lt_ack _ _).le)
    have := Nat.lt_two_pow_self (n := Δ + M)
    rw [ack_three, show 7 + (7 + 1 + (Δ + M + 1)) + 3 = Δ + M + 19 by ring, pow_add _ _ 19]
    omega
  have polynomial_rings_exists_lem_148 : A 4 (δ + s + 65536) 189 (Δ * (2 * b * E 1 (δ + R')) + ack 8 (Δ + M + 3)) := A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.add (Le.mul (Le.coreArithmeticDef_56
    (d.trans a3.mono)) (Le.mul (Le.mul Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 matrixLinearDef_184.mono)) (Le.coreArithmeticDef_56 polynomial_rings_le_lem_1056))) (Le.coreArithmeticDef_56 polynomial_rings_le_lem_1128.mono))
  have i := computable_eq_lem_826 M (Δ * (2 * b * E 1 (δ + R')) + ack 8 (Δ + M + 3)) (le_trans (by omega) (l.trans (Nat.le_add_left _ _)))
    (le_trans (by omega) (l.trans (Nat.le_add_left _ _))) (g ^ 2 + 2)
  have gg : ∀ k j, Le (j + 3) (ack (4 + 6) (δ + s + 65536 + (16 + k))) (g ^ 2 + 2) := fun k j =>
    Le.add (Le.pow (Le.coreArithmeticDef_56 (complex_analytic_eq_lem_432.mono (Nat.le_add_right _ _))) Le.abelian_heights_le_lem_14) Le.abelian_heights_le_lem_14
  have a7 := i.trans (A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.add (Le.coreArithmeticDef_56 polynomial_rings_exists_lem_148) (Le.mul Le.abelian_heights_le_lem_14 (gg 173 _)))).core_arithmetic_le_lem_54
  exact ((A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.add (Le.mul (Le.mul (Le.mul Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 (witt_subspace_eq_lem_336.trans a2.mono))) (Le.coreArithmeticDef_56 matrixLinearDef_184.mono)) (Le.add (Le.pow (Le.coreArithmeticDef_56 a7)
    (gg 176 _)) (Le.pow Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 complex_analytic_eq_lem_432.mono)))) (Le.coreArithmeticDef_56 (r'.trans a3.mono)))).CoreArithmeticNs3744 artin_galois_eq_lem_2998).mono

theorem top (pt : MatrixLinearNs642.IsPolynomialRingsExistsPred100) (on : MatrixLinearNs642.IsMatrixLinearExistsPred158) : IsMatrixLinearEqPred862 := fun artin_galois_eq_lem_5126 bal convex_eq_lem_2 den sep polyIdealPrimeDef matrix_linear_eq_lem_9676 mul artin_galois_prop_lem_2776 polynomial_rings_eq_lem_2430 fib h_step_hyp_40054 abs_sum_le_of_matrix_det_lem artin_galois_eq_lem_7748 artin_galois_eq_lem_6736 primeDef_258 good abs_exists_lem_68
    n L J₀ Γ s g₀ m₀ c₀ h₀ h₁ h₂ h₃ h₄ => by
  let D : PolynomialRingsNs280 := ⟨n, L, J₀, h₀⟩
  have n0 : MatrixLinearExpansionNs D (s + 65536) := ⟨Nat.le_add_left _ _, ⟨h₁.1.trans (Nat.le_add_right _ _), fun i j k => (h₁.2 i j k).trans
    (Nat.cast_le.2 (Nat.le_add_right _ _))⟩, h₄.imp fun _ a => ⟨a.1, fun i => (a.2 i).trans (Nat.cast_le.2 (Nat.le_add_right _ _))⟩⟩
  obtain ⟨g, m, c, q, q0, witt_subspace_eq_lem_336, cs, matrixLinearDef_486⟩ := bal D g₀ m₀ c₀ _ n0 (polynomial_rings_le_lem_448 h₃ (Nat.le_add_right _ _))
  obtain ⟨y, u, tr, -⟩ := artin_galois_eq_lem_5126 D _ n0
  choose! τ mvpoly_poly_le_of_submodule_lem using on g _ m _ _ c D.mem
  obtain ⟨R, hR⟩ : ∃ R, R = E 8 (s + 65536) + E 20 (CoreArithmeticNs1418.core_arithmetic_eq_of_matrix_lem_476 g) := ⟨_, rfl⟩
  have r1 : E 8 (s + 65536) ≤ R := (Nat.le_add_right _ _).trans_eq hR.symm
  have r2 : E 20 (CoreArithmeticNs1418.core_arithmetic_eq_of_matrix_lem_476 g) ≤ R := (Nat.le_add_left _ _).trans_eq hR.symm
  have n1 := n0.mono ((core_arithmetic_le_lem_4468 8 _).trans r1)
  have b := n1.1
  have c1 := polynomial_rings_le_lem_448 cs r1
  have matrixLinearDef_936 := good g _ (Nat.factorial_pos _) dvd_rfl
  have IsMvpolyPolyCoeffEventuallyPred : (0 : ℝ) < 1 / MatrixLinearNs2372.N.zmodZmodDef g := one_div_pos.2 (by exact_mod_cast MatrixLinearNs2372.N.abelian_heights_lt_lem_88 g)
  have coreArithmeticDef_224 : (1 / MatrixLinearNs2372.N.zmodZmodDef g : ℝ)⁻¹ ≤ R := by rw [one_div, inv_inv]; exact_mod_cast matrixLinearDef_936.red.2.2.trans r2
  have matrix_linear_exists_lem_470 : ∀ k, IsMatrixLinearExistsPred262 g (E k R) := fun k => ⟨_, IsMvpolyPolyCoeffEventuallyPred, CoreArithmeticNs1418.core_arithmetic_le_lem_154 k coreArithmeticDef_224, fun σ h => (matrixLinearDef_936.red.1 σ h).imp fun _ => matrixLinearDef_936.red.2.1 _⟩
  obtain ⟨B, mvpoly_poly_eq_lem_1986, IsNormLePred22⟩ := convex_eq_lem_2 D g m c R n1 c1 q τ q0 matrixLinearDef_486 mvpoly_poly_le_of_submodule_lem
  obtain ⟨N₀, d1, d2⟩ := den D g m c R n1 c1
  obtain ⟨N, MatrixLinearNs996, WittSubspaceWeightNs10, sp⟩ := sep D g m c R n1 c1 (CoreArithmeticNs1418.core_arithmetic_eq_lem_9652 R ▸ matrix_linear_exists_lem_470 0) τ mvpoly_poly_le_of_submodule_lem
  obtain ⟨M, hM⟩ : ∃ M, M = 3 * N * CoreArithmeticNs1418.core_arithmetic_eq_of_matrix_lem_476 g := ⟨_, rfl⟩
  have M0 : 0 < M := (Nat.mul_pos (Nat.mul_pos three_pos MatrixLinearNs996) (Nat.factorial_pos _)).trans_eq hM.symm
  have MatrixLinearNs328 : M ≤ E 21 R := hM.trans_le (matrix_linear_eq_lem_192 b (.mul (.mul .abelian_heights_le_lem_14 (.coreArithmeticDef_56 WittSubspaceWeightNs10)) (.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 _ ((core_arithmetic_le_lem_4468 20 _).trans r2)))))
  have M2 : ∀ k, E k M ≤ E (k + 21) R := fun k => (CoreArithmeticNs1418.matrix_linear_le_lem_1746 k MatrixLinearNs328).trans_eq (CoreArithmeticNs1418.abs_le_lem_1444 _ _ _)
  have finrankDef_12 : CoreArithmeticNs1418.core_arithmetic_eq_of_matrix_lem_476 g ∣ M := by rw [hM]; exact dvd_mul_left _ _
  obtain ⟨bM, polynomialRingsDef_390⟩ := CoreArithmeticNs1418.U.core_arithmetic_le_lem_6266 M0 finrankDef_12
  obtain ⟨lv, prod_eq_of_matrix_sum_lem, IsProdLePred14⟩ := abs_sum_le_of_matrix_det_lem g M M0 finrankDef_12
  obtain ⟨coreArithmeticDef_2492, cg⟩ := mul g M _ lv.1
  obtain ⟨𝒥, mvpolyPolyDef_720⟩ := matrix_linear_eq_lem_9676 D g _ τ B q y u IsNormLePred22 tr
  have fx : ∀ v : IsPolynomialRingsEqPred490 D.n ℝ, W.artin_galois_iff_lem_86 1 *ᵥ v = v := fun v => by rw [show W.artin_galois_iff_lem_86 1 = 1 from PureShimura.L.matrix_eq_lem_870, one_mulVec]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Subgroup (matrixLinearDef_768 D.n), ∀ γ, γ ∈ Λ ↔ ∃ δ ∈ artin_galois_exists_of_submodule_lem g M, IsFinrankEqPred22 τ γ δ :=
    ⟨(CoreArithmeticNs3740.R.CoreArithmeticInjNs2 IsNormLePred22 1 ⊓ (artin_galois_exists_of_submodule_lem g M).comap (MonoidHom.snd _ _)).map (MonoidHom.fst _ _), fun γ =>
      ⟨by rintro ⟨a, ⟨m, m'⟩, rfl⟩; exact ⟨a.2, m', m.1, fun x hx => m.2.2.2 x ⟨hx, fx x⟩⟩, fun ⟨δ, m', m⟩ =>
        ⟨(γ, δ), ⟨⟨m.1, fun _ _ => one_dvd _, (mul_one _).trans (one_mul _).symm, fun x hx => m.2 x hx.1⟩, m'⟩, rfl⟩⟩⟩
  have lm : MatrixLinearNs596 τ M Λ := ⟨hΛ, fun δ d x hx x' hx' e => by
    have val_iff_lem_160 : (N : ℤ) ∣ (2 * M : ℕ) := Int.natCast_dvd_natCast.2 (by rw [hM]; exact ((dvd_mul_left N 3).mul_right _).mul_left 2)
    obtain k | k := (good g M M0 finrankDef_12).base.polynomial_rings_prop_of_mvpoly_poly_lem_702 δ d
    · exact sp δ (fun i j => val_iff_lem_160.trans (k i j)) x hx x' hx' e
    have matrix_linear_eq_lem_8260 := fun x hx => CoreArithmeticNs192.Top.polynomial_rings_eq_lem_4328 MatrixLinearNs2372.abelian_heights_eq_lem_1568 δ (mvpoly_poly_le_of_submodule_lem x hx).1.1
    obtain ⟨γ, t⟩ := sp ⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩ (fun i j => val_iff_lem_160.trans (by
      rw [← dvd_neg, ← Matrix.neg_apply, neg_sub', neg_neg]; exact k i j)) x hx x' hx' (e.trans (matrix_linear_eq_lem_8260 x hx).symm)
    exact ⟨γ, t.1, fun x hx => (t.2 x hx).trans (matrix_linear_eq_lem_8260 x hx)⟩⟩
  have core_arithmetic_le_lem_4728 := polyIdealPrimeDef D g _ τ B q (2 * M ^ 2) (E 22 R) Λ (n1.mono (core_arithmetic_le_lem_4468 _ _)) IsNormLePred22 (matrix_linear_exists_lem_470 22) (core_arithmetic_le_lem_5026 _ c1.1) (up mvpoly_poly_eq_lem_1986) (core_arithmetic_le_lem_5026 _ (witt_subspace_eq_lem_336.trans r1))
    (by positivity) (matrix_linear_eq_lem_192 b (.mul .abelian_heights_le_lem_14 (.pow (.coreArithmeticDef_56 MatrixLinearNs328) .abelian_heights_le_lem_14))) (fun γ h => ((hΛ γ).1 h).elim fun _ k => CoreArithmeticNs3740.R.polynomial_rings_eq_lem_90 k.2.1)
    fun γ δ k t => (hΛ γ).2 ⟨δ, cg δ k, t⟩
  have ad := MatrixLinearNs642.B.val_eq_lem_8 MatrixLinearNs2372.abs_mem_lem_390 (mvpoly_poly_le_of_submodule_lem _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62)
  obtain ⟨⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩, up'⟩ := h_step_hyp_40054 g M _ _ _ lv ad (fib g M _ _ (E 44 R) N₀ _ _ (good g M M0 finrankDef_12) prod_eq_of_matrix_sum_lem (up (M2 20)) (M2 23)
    ((abs_exists_lem_68 g _ R b c1.1 IsMvpolyPolyCoeffEventuallyPred coreArithmeticDef_224).mono (CoreArithmeticNs1418.core_arithmetic_le_lem_6560 le_rfl)) ad d2 (up d1))
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at core_arithmetic_le_lem_4728 matrix_linear_mem_lem_1776 up'
  have matrix_linear_eq_lem_4104 : 0 < 8 * M ^ 2 * (Fintype.card (MatrixLinearNs2372.MatrixLinearNs1568 g M)).factorial := by positivity
  have polynomial_rings_eq_lem_4406 : 8 * M ^ 2 * (Fintype.card (MatrixLinearNs2372.MatrixLinearNs1568 g M)).factorial ≤ E 1 M := matrix_linear_prop_of_surj_lem_4 bM (.mul (.mul .abelian_heights_le_lem_14 (.pow (.coreArithmeticDef_56 le_rfl) .abelian_heights_le_lem_14))
    (.core_arithmetic_eq_lem_178 (.core_arithmetic_le_lem_78 (by simp) (.pow (.coreArithmeticDef_56 le_rfl) (.add (.coreArithmeticDef_56 polynomialRingsDef_390) (.coreArithmeticDef_56 polynomialRingsDef_390))))))
  have ev : Even (8 * M ^ 2 * (Fintype.card (MatrixLinearNs2372.MatrixLinearNs1568 g M)).factorial) := ((show Even 8 by decide).mul_right _).mul_right _
  generalize 8 * M ^ 2 * (Fintype.card (MatrixLinearNs2372.MatrixLinearNs1568 g M)).factorial = β at coreArithmeticDef_2492 matrix_linear_eq_lem_4104 polynomial_rings_eq_lem_4406 ev
  have cm : Monotone fun δ => ack 8 (δ + M + 3) := fun _ _ h => ack_le_ack le_rfl (by omega)
  have am : Monotone fun k => E (2 + 44) R * (2 * β * k) + ack 8 (E (2 + 44) R + M + 3) := fun _ _ h => by beta_reduce; gcongr
  have matrix_linear_le_lem_2088 : 3 ∣ M := by rw [hM]; exact (dvd_mul_right 3 N).mul_right _
  refine OptimalBound.mono (primeDef_258 D Λ Γ _ _ (b.E _) core_arithmetic_le_lem_4728 (IsArtinGaloisLtPred2 h₂ (core_arithmetic_le_lem_5026 _ ((Nat.le_add_right _ _).trans ((core_arithmetic_le_lem_4468 8 _).trans r1)))) ?_
    (artin_galois_eq_lem_6736 D g m c τ M Λ _ (fun ω => 2 * q * β * (ω + 4 ^ g)) _ mvpoly_poly_le_of_submodule_lem lv lm am
      (fun x => (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (by positivity)))
      (artin_galois_prop_lem_2776 D g m c τ M _ Λ _ β 𝒥 mvpoly_poly_le_of_submodule_lem lv.1 matrix_linear_le_lem_2088 lm (by omega) matrix_linear_eq_lem_4104 ev coreArithmeticDef_2492 mvpolyPolyDef_720) (fun k f h => ?_) fun δ V v o =>
        artin_galois_eq_lem_7748 g M _ _ _ V lv cm (fun x => le_trans (by omega) (lt_ack_right 8 _).le) IsProdLePred14 matrix_linear_ne_zero_lem_38.1 (((IsProdLePred14 _ Z matrix_linear_mem_lem_1776).2.2 _ matrix_linear_ne_zero_lem_38).imp fun _ k =>
          ⟨fun P p => polynomial_rings_iff_lem_218 (k.1 P p) (Nat.le_add_left _ _), k.2⟩) v o))
    fun δ => abelian_heights_le_lem_14 cs.1 hR MatrixLinearNs328 le_rfl (witt_subspace_eq_lem_336.trans r1) polynomial_rings_eq_lem_4406 (up le_rfl) (up le_rfl)
  · exact fun _ _ h => Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.pow_le_pow_left (cm.iterate _ (am h)) _) _)
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := polynomial_rings_eq_lem_2430 D g m c τ M _ Λ _ β 𝒥 mvpoly_poly_le_of_submodule_lem lv.1 matrix_linear_le_lem_2088 lm (by omega) matrix_linear_eq_lem_4104 ev coreArithmeticDef_2492 mvpolyPolyDef_720 k f h
  have e : τ '' card_iff_lem_18 D f = {σ ∈ MatrixLinearNs2372.IsAbsExistsPred6 c.complexAnalyticDef_2 | w σ = 0} := Set.ext fun σ => ⟨by
    rintro ⟨x, hx, rfl⟩
    exact ⟨(mvpoly_poly_le_of_submodule_lem x hx.1).1, (complexAnalyticDef_38 x hx.1).2 hx⟩, fun ⟨h1, h2⟩ => by
      obtain ⟨x, hx, o⟩ := pt g _ m _ _ c D.mem σ h1
      obtain rfl : τ x = σ := (MatrixLinearNs2372.matrix_linear_eq_lem_7998 g).2.1 (mvpoly_poly_le_of_submodule_lem x hx).1.1 h1.1 ((mvpoly_poly_le_of_submodule_lem x hx).2.trans o.2.symm)
      exact ⟨x, (complexAnalyticDef_38 x hx).1 h2, rfl⟩⟩
  rw [e]
  exact ⟨(up' _ w abelianHeightsDef_260).1, fun Y core_arithmetic_le_lem_1694 y2 h_val_hyp_172 => ((up' _ w abelianHeightsDef_260).2 Y core_arithmetic_le_lem_1694 y2 h_val_hyp_172).imp fun _ k => ⟨polynomial_rings_iff_lem_218 k.1 (Nat.le_add_right _ _), k.2⟩⟩

end PureShimuraBounds.B
