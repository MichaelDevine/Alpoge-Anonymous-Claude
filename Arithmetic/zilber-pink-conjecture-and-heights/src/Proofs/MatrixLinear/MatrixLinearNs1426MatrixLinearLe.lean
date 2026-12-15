import Proofs.MatrixLinear.MatrixLinearNs1426ArtinGaloisNs1126
import Proofs.CoreArithmetic.WittSubspaceNs178CoreArithmeticExists
import Proofs.LinearRecurrence.ArtinGaloisNs2428LinearRecurrenceLe
import Proofs.MatrixLinear.ArtinGaloisNs2428ComplexAnalyticEq

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1402.MatrixLinearNs1426
open PureShimura Matrix PureShimura.L Function WittSubspaceNs178
open W (IsPolynomialRingsNeZeroPred)
open CoreArithmeticNs3740 (matrixMatrixDef_106 CoreArithmeticStepNs2 ConvexMeasureCellNs8 ArtinGaloisStruct496)
open CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62 IsCoreArithmeticEqPred2272)
section
variable {S j n : ℕ} (b : ContainsSpecialLinear S) {K : Type} [Field K] {x y : K} {H D : PolynomialRingsNs280}
include b
theorem matrix_linear_le_lem_32 : PolynomialRingsNs274.tensorPower^[4] (A j S) ≤ A (j + 1) S := (PolynomialRingsNs274.mvpoly_poly_le_lem_174 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 b)).trans_eq ArtinGaloisNs2270.core_arithmetic_eq_lem_4466.symm
theorem linear_recurrence_eq_lem_954 (h : PolynomialRingsNs410 (A j S) x) (k : PolynomialRingsNs410 (A j S) y) : PolynomialRingsNs410 (A (j + 1) S) (x * y) := matrix_linear_le_lem_554 (PolynomialRingsNs274.card_sum_le_lem_134 h k (ArtinGaloisNs2270.IsAbelianHeightsLePred24 b (by norm_num))) (matrix_linear_le_lem_32 b)
theorem core_arithmetic_eq_lem_5204 (h : PolynomialRingsNs410 (A j S) x) (k : PolynomialRingsNs410 (A j S) y) : PolynomialRingsNs410 (A (j + 1) S) (x + y) := matrix_linear_le_lem_554 (PolynomialRingsNs274.polynomial_rings_le_lem_932 h k (ArtinGaloisNs2270.IsAbelianHeightsLePred24 b (by norm_num))) (matrix_linear_le_lem_32 b)
theorem matrix_linear_le_lem_990 (h : PolynomialRingsNs410 (A j S) x) (k : PolynomialRingsNs410 (A j S) y) : PolynomialRingsNs410 (A (j + 2) S) (x - y) := by
  have o : 1 ≤ A j S := ArtinGaloisNs2270.IsAbelianHeightsLePred24 b (by norm_num)
  have := core_arithmetic_eq_lem_5204 b (matrix_linear_le_lem_554 h (core_arithmetic_le_lem_4240 j.le_succ S)) (linear_recurrence_eq_lem_954 b (PolynomialRingsNs274.polynomial_rings_le_of_abs_lem_8 (c := -1) (by rw [abs_neg, abs_one]; exact_mod_cast o) o) k)
  rwa [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at this
theorem matrix_linear_prop_of_prime_lem_2 (l : n ≤ S) {f : Fin n → K} (h : ∀ i, PolynomialRingsNs410 (A j S) (f i)) : PolynomialRingsNs410 (A (j + 1) S) (∑ i, f i) :=
  matrix_linear_le_lem_554 (PolynomialRingsNs274.card_sum_prod_le_lem_10 ((Finset.card_fin n).trans_le (ArtinGaloisNs2270.IsIdealAbsExistsPred l)) fun i _ => h i) (matrix_linear_le_lem_32 b)
theorem matrix_linear_prop_of_matrix_lem_10 {σ τ : Type} {P : Matrix σ (Fin n) ℚ} {Q : Matrix (Fin n) τ ℚ} (l : n ≤ S) (h : MatrixLinearNs1734 (A j S) P) (k : MatrixLinearNs1734 (A j S) Q) :
    MatrixLinearNs1734 (A (j + 2) S) (P * Q) := fun i t => matrix_linear_prop_of_prime_lem_2 b l fun a => linear_recurrence_eq_lem_954 b (h i a) (k a t)
theorem complex_analytic_eq_lem_576 {n' : ℕ} {P : Matrix (Fin n') (Fin n) ℚ} {v : IsPolynomialRingsEqPred490 n ℝ} (l : n ≤ S) (h : MatrixLinearNs1734 S P) (s : ∀ i, PolynomialRingsNs410 (A j S) (v i)) (i) :
    PolynomialRingsNs410 (A (j + 2) S) ((submoduleMatrixMatrixDef_2 P *ᵥ v) i) := matrix_linear_prop_of_prime_lem_2 b l fun a => linear_recurrence_eq_lem_954 b (matrix_linear_le_lem_554 (K.MatrixLinearNs2644.coeff_ne_zero_lem_18 (Rat.castHom ℝ) (h i a)) (matrix_linear_le_lem_576 j S)) (s a)
theorem matrix_linear_le_lem_1748 (s : ConvexMeasurePermNs D.L S) : MatrixLinearNs1734 (A 3 S) (matrix_linear_mem_lem_2370 D.L ℚ) := fun i k => by
  have o : 1 ≤ S := le_trans (by norm_num) b
  show PolynomialRingsNs410 _ (((D.L.c i * D.L.c k).trace : ℤ) : ℚ)
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
  exact matrix_linear_prop_of_prime_lem_2 b s.1 fun a => matrix_linear_prop_of_prime_lem_2 b s.1 fun t => linear_recurrence_eq_lem_954 (j := 0) b (PolynomialRingsNs274.polynomial_rings_le_of_abs_lem_8 (s.2 ..) o) (PolynomialRingsNs274.polynomial_rings_le_of_abs_lem_8 (s.2 ..) o)
theorem artin_galois_exists_lem_488 {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {q : ℚ} (zmodZmodDef_122 : ConvexMeasurePermNs H.L S) (h_step_hyp_36044 : ConvexMeasurePermNs D.L S) (s : IsPolynomialRingsNeZeroPred H) (h : MatrixLinearNs1734 (A 3 S) φ)
    (k : φᵀ * matrix_linear_mem_lem_2370 D.L ℚ * φ = q • matrix_linear_mem_lem_2370 H.L ℚ) (q0 : 0 ≤ q) {Z : ℕ} (l : A 8 S ≤ Z) :
    ∃ a : ℕ, (Z.factorial : ℝ) * q = a ∧ a ≤ Z.factorial * Z := by
  obtain ⟨i, t, n⟩ : ∃ i t, matrix_linear_mem_lem_2370 H.L ℚ i t ≠ 0 := by
    by_contra! z
    have : NeZero H.n := ⟨(MatrixLinearNs1676.MatrixLinearNs2072.polynomial_rings_exists_of_coeff_lem_6 s).ne'⟩
    exact det_ne_zero_lem_14 (R := ℚ) H.mem (by rw [show matrix_linear_mem_lem_2370 H.L ℚ = 0 from Matrix.ext z, det_zero])
  have a := matrix_linear_prop_of_matrix_lem_10 b h_step_hyp_36044.1 (matrix_linear_prop_of_matrix_lem_10 b h_step_hyp_36044.1 (P := φᵀ) (fun i j => h j i) (matrix_linear_le_lem_1748 b h_step_hyp_36044)) (core_arithmetic_le_of_matrix_lem_48 h (core_arithmetic_le_lem_4240 (by omega) S)) i t
  rw [k, Matrix.smul_apply, smul_eq_mul] at a
  have := linear_recurrence_eq_lem_954 b a (K.MatrixLinearNs2644.poly_coeff_nat_deg_ne_zero_lem (matrix_linear_le_lem_554 (matrix_linear_le_lem_1748 b zmodZmodDef_122 i t) (core_arithmetic_le_lem_4240 (by omega) S)))
  rw [mul_inv_cancel_right₀ n] at this
  obtain ⟨d, u⟩ := (K.CoreArithmeticNs186.norm_le_lem_130 _ _ (K.MatrixLinearNs2644.coeff_ne_zero_lem_18 (Rat.castHom ℂ) this)).2.2.2.2.2.2 q rfl
  obtain ⟨c, hc⟩ := Nat.dvd_factorial q.den_pos (d.trans l)
  refine ⟨c * q.num.natAbs, ?_, Nat.mul_le_mul (Nat.le_of_dvd Z.factorial_pos (Dvd.intro_left _ hc.symm))
    ((Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le u)).trans l)⟩
  rw [hc, Nat.cast_mul, Nat.cast_mul, Nat.cast_natAbs, abs_of_nonneg (Rat.num_nonneg.2 q0), mul_comm (q.den : ℝ), mul_assoc]
  exact congrArg _ (by exact_mod_cast q.den_mul_eq_num)
end
variable {F : ℕ → ℕ} {D : PolynomialRingsNs280} {R : ℕ}
theorem matrix_linear_exists_lem_22 (h : CoreArithmeticNs3728 F) (s : ArtinGaloisNs818 D R) : ∃ m E π ι, ArtinGaloisNs78 (m := m) D E π ι ∧ ∀ j, ConvexMeasurePermNs (E j).L (F R) ∧ MatrixLinearNs1734 (F R) (π j) ∧ MatrixLinearNs1734 (F R) (ι j) := by
  obtain ⟨m, E, π, ι, a, p⟩ := h D R s
  have x := fun j => artinGaloisDef_8 (a j).2.2.2.2.1 mvpoly_poly_coeff_le_lem_62
  refine ⟨m, fun j => IsCoreArithmeticEqPred2272 (x j), π, ι, ⟨fun j => ⟨fun e => (a j).2.1.1 ?_, (a j).2.1.2⟩, fun j => ⟨(a j).2.2.2.2.1.1, fun y t =>
    (CombinatoricsGraphNs1064.P.norm_mem_lem (x j)).ge ((a j).2.2.2.2.1.2 y t)⟩, fun j => (a j).2.2.2.2.2.1, fun i j => (a j).2.2.2.2.2.2 i, fun y t =>
      (Finset.sum_congr rfl fun j _ => (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ y) (matrix_eq_lem_2850 (ι j) (π j)).symm)).trans (p y t),
        fun _ => rfl⟩, fun j => ⟨(a j).1.2.1, (a j).2.2.1, (a j).2.2.2.1⟩⟩
  obtain ⟨g, g', -, -, u, f⟩ := Z.PolynomialRingsNs1000.combinatorics_graph_exists_lem_284 (x j)
  rw [← one_mulVec (E j).y₀, ← mul_eq_one_comm.1 u, ← mulVec_mulVec, f.trans e, mulVec_zero]
theorem IsTensorLiouvilleLtPred {M w r Z : ℕ} {η : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} (h : MatrixLinearNs826.ComplexAnalyticNs18 M w η) (l : w ≤ Z) {ι : Type} [Finite ι] (v : ι → IsPolynomialRingsEqPred490 D.n ℝ)
    (m : ∀ i, v i ∈ D.X) : ∃ g ∈ PolynomialRingsNs514 D (D.core_arithmetic_eq_of_matrix_lem_476 M) Z.factorial, ∀ i, g (v i) ≠ 0 := by
  obtain ⟨⟨𝒯, a, -⟩, polynomial_rings_lt_lem_158, f, -⟩ := h
  obtain ⟨t, ht⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ) (fun i => η (v i)) fun i => a.model.ne _ (m i)
  obtain ⟨e, he⟩ := Nat.dvd_factorial polynomial_rings_lt_lem_158 l
  have s : (∑ i, (t fun j => if i = j then 1 else 0) • fun y => η y i) ∈ PolynomialRingsNs514 D (D.core_arithmetic_eq_of_matrix_lem_476 M) w :=
    sum_mem fun i _ => Submodule.smul_mem _ _ (f i)
  refine ⟨_ ^ e, ⟨pow_mem (S := CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 D) s.1 e, fun γ c y u => by
    rw [Pi.pow_apply, Pi.pow_apply, s.2 γ c y u, mul_pow, ← pow_mul, he]⟩, fun i => pow_ne_zero e fun z => ht i (Eq.trans ?_ z)⟩
  rw [LinearMap.pi_apply_eq_sum_univ, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem matrix_linear_eq_lem_4374 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (tensorKronecker : ArtinGaloisStruct496) (sum_eq_lem_2258 : MatrixLinearNs1676.IsCoprimeMemPred4) (g : PolynomialRingsNs712 F) : IsPolynomialRingsEqPred146 F := fun de mvpoly_poly_le_of_submodule_lem hs D D' α z M R s s' lv sq az p => by
  obtain ⟨m, E, π, ι, c, e⟩ := matrix_linear_exists_lem_22 de s
  have h : ArtinGaloisNs1126 D D' (submoduleMatrixMatrixDef_2 α) z := ⟨ArtinGaloisNs2428.complex_analytic_eq_of_mvpoly_poly_lem_2 p.lie, p.cen.1, p.mem⟩
  have r := abs_eq_lem_1510 g R
  have b : ContainsSpecialLinear (F R) := le_trans s.1 r
  have r1 := matrix_linear_le_lem_576 9 (F R)
  have r2 : F (A 9 (F R)) ≤ F (F (F R)) := g.mono (g.le _)
  have matrix_linear_le_lem_238 := (abs_eq_lem_1510 g _).trans r2
  have polynomialRingsDef_480 := s.2.1.1.trans r
  have sumDef_200 : ∀ i, PolynomialRingsNs410 (A 0 (F R)) (D.y₀ i) := fun i => matrix_linear_le_lem_554 (s.2.2 (i, ())) r
  have core_arithmetic_le_lem_1694 := fun j => complex_analytic_eq_lem_576 b polynomialRingsDef_480 (e j).2.1 sumDef_200
  have artinGaloisDef_678 : ∀ j, ArtinGaloisNs818 (E j) (A 9 (F R)) := fun j => ⟨ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 b, ⟨(e j).1.1.trans r1, fun i k t => ((e j).1.2 i k t).trans (Nat.cast_le.2 r1)⟩,
    fun i => by rw [c.b j]; exact matrix_linear_le_lem_554 (core_arithmetic_le_lem_1694 j i.1) (core_arithmetic_le_lem_4240 (by omega) _)⟩
  have h_mem_hyp_3732 := fun j => matrix_linear_prop_of_matrix_lem_10 (j := 0) b polynomialRingsDef_480 (core_arithmetic_le_of_matrix_lem_48 sq r) (e j).2.2
  choose q matrix_linear_eq_lem_6312 using fun j => ArtinGaloisNs2428.matrix_linear_eq_lem_7690 (E j) D' _ (c.s j) (sum_eq_lem_6 c p.lie j)
  choose a matrixLinearDef_184 al using fun j => artin_galois_exists_lem_488 b (e j).1 (matrix_linear_eq_lem_12628 s' r).2.1 (c.s j) (core_arithmetic_le_of_matrix_lem_48 (h_mem_hyp_3732 j) (core_arithmetic_le_lem_4240 (by omega) _)) (matrix_linear_eq_lem_6312 j) (complex_analytic_le_lem_20 c h p.lie (matrix_linear_eq_lem_6312 j))
    ((core_arithmetic_le_lem_4240 (by omega) _).trans matrix_linear_le_lem_238)
  choose Γ l1 sqrtNormIntegralDef using fun j => mvpoly_poly_le_of_submodule_lem (E j) D' _ (absMeasurableDef π ι α z j D.y₀) M _ (artinGaloisDef_678 j) (matrix_linear_eq_lem_12628 s' (r.trans r1)) (c.s j) (core_arithmetic_le_lem_6596 lv (r.trans r1))
    (core_arithmetic_le_of_matrix_lem_48 (h_mem_hyp_3732 j) (core_arithmetic_le_lem_4240 (by omega) _)) (fun i => core_arithmetic_eq_lem_5204 b (complex_analytic_eq_lem_576 b polynomialRingsDef_480 (core_arithmetic_le_of_matrix_lem_48 sq r) (fun t => matrix_linear_le_lem_990 b (matrix_linear_le_lem_554 (sumDef_200 t) (core_arithmetic_le_lem_4240 (by omega) _))
      (complex_analytic_eq_lem_576 b (e j).1.1 (e j).2.2 (core_arithmetic_le_lem_1694 j) t)) i.1) (matrix_linear_le_lem_554 (az i) (r.trans (matrix_linear_le_lem_576 8 _)))) (sum_eq_lem_6 c p.lie j) (convexMeasureDef_830 c h j _) (matrix_linear_ne_zero_lem_350 c h mvpoly_poly_coeff_le_lem_62 _ mvpoly_poly_coeff_le_lem_62)
  have n' := s'.2.1.1.trans (r.trans (r1.trans matrix_linear_le_lem_238))
  have h_step_hyp_61738 := polynomialRingsDef_480.trans (r1.trans matrix_linear_le_lem_238)
  have deriv_norm_integral_le_lem_2 := fun j => IsArtinGaloisLtPred2 (S := CombinatoricsGraphNs618 (π j)) (fun β i => c.deriv_norm_integral_le_lem_2 (fun j => core_arithmetic_exists_lem_52 (core_arithmetic_le_of_matrix_lem_48 (e j).2.1 (r1.trans matrix_linear_le_lem_238)))
    (fun j => core_arithmetic_exists_lem_52 (core_arithmetic_le_of_matrix_lem_48 (e j).2.2 (r1.trans matrix_linear_le_lem_238))) dvd_rfl i j) (l1 j).2.1.ne'
  have polynomial_rings_iff_lem_218 : ∀ j, ∃ w r η, w ≤ F (F (F R)) ∧ MatrixLinearNs826.ComplexAnalyticNs18 (D := E j) 3 w (r := r) η := fun j =>
    let ⟨w, r, η, _, u, v, _⟩ := hs _ _ (artinGaloisDef_678 j) _ le_rfl 3 1 ⟨three_pos, dvd_rfl, ArtinGaloisNs2270.IsAbelianHeightsLePred24 b (by norm_num)⟩ one_pos (ArtinGaloisNs2270.IsAbelianHeightsLePred24 b (by norm_num))
    ⟨w, r, η, (le_self_add.trans u).trans r2, v.1⟩
  have o : ∀ {x}, x ≤ A 5 (F (F (F R))) → x ≤ IsCombinatoricsGraphLePred60 F R := fun t => core_arithmetic_le_lem_6682 g t
  replace b : ContainsSpecialLinear (F (F (F R))) := le_trans b (r1.trans matrix_linear_le_lem_238)
  generalize F (F (F R)) = Z at r2 matrixLinearDef_184 al n' h_step_hyp_61738 deriv_norm_integral_le_lem_2 polynomial_rings_iff_lem_218 o b
  have f1 := ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 b (j := 0) (le_refl Z)
  have u : ∀ {x i j}, x ≤ A i Z → i ≤ j → x ≤ A j Z := fun t l => t.trans (core_arithmetic_le_lem_4240 l Z)
  refine ⟨(⨅ j, polynomialRingsDef_2 (CombinatoricsGraphNs618 (π j)) (D.core_arithmetic_eq_of_matrix_lem_476 (3 * (Z.factorial * Z.factorial))) (Γ j)) ⊓ D.core_arithmetic_eq_of_matrix_lem_476 (3 * (Z.factorial * Z.factorial)),
    Z.factorial * Z.factorial * Z.factorial, Z.factorial * Z * Z.factorial * Z.factorial, core_arithmetic_le_lem_1238 (matrix_linear_prop_lem_2062 (Y := Z ^ m) inf_le_right ?_
      (by positivity) (dvd_mul_right _ _)) (o (ArtinGaloisNs2270.core_arithmetic_le_lem_90 b (u (ArtinGaloisNs2270.tensorPower b (j := 0) (le_refl Z) (c.combinatorics_graph_le_lem_680.trans h_step_hyp_61738)) (by omega))
        (ArtinGaloisNs2270.tensorPower b (ArtinGaloisNs2270.core_arithmetic_le_lem_90 b (ArtinGaloisNs2270.IsAbelianHeightsLePred24 b (by norm_num)) (ArtinGaloisNs2270.core_arithmetic_le_lem_90 b f1 f1)) (u (ArtinGaloisNs2270.tensorPower b (j := 0) h_step_hyp_61738 (ArtinGaloisNs2270.IsAbelianHeightsLePred24 b (by norm_num))) (by omega))))),
    by positivity, o (ArtinGaloisNs2270.ad b (u (ArtinGaloisNs2270.core_arithmetic_le_lem_90 b (ArtinGaloisNs2270.core_arithmetic_le_lem_90 b f1 f1) (u f1 (by omega))) (by omega))
      (ArtinGaloisNs2270.core_arithmetic_le_lem_90 b (ArtinGaloisNs2270.core_arithmetic_le_lem_90 b (ArtinGaloisNs2270.core_arithmetic_le_lem_90 b f1 (matrix_linear_le_lem_576 1 Z)) (u f1 (by omega))) (u f1 (by omega)))), fun Ξ t => matrix_linear_prop_of_matrix_lem c h p.lie cn tensorKronecker sum_eq_lem_2258 lv.2.1 matrix_linear_eq_lem_6312 matrixLinearDef_184 n'
        (fun j => Nat.mul_le_mul_right _ (al j)) (fun β i => ?_) t fun j => ?_⟩
  · rw [Subgroup.inf_relIndex_right]
    exact ⟨Subgroup.relIndex_iInf_ne_zero fun j => (deriv_norm_integral_le_lem_2 j).1, (Subgroup.relIndex_iInf_le _).trans ((Finset.prod_le_pow_card _ _ _
      fun j _ => (deriv_norm_integral_le_lem_2 j).2.trans ((l1 j).2.2.trans r2)).trans_eq (by rw [Finset.card_fin]))⟩
  · refine ⟨la (Subgroup.mem_inf.1 i).2, fun j => ?_⟩
    obtain ⟨-, δ, d, k⟩ := diff_on_diff_norm_iff_lem.1 (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 i).1 j)
    exact ⟨δ, (l1 j).1 d, k, sqrtNormIntegralDef j δ d⟩
  · obtain ⟨w, r, η, v, k⟩ := polynomial_rings_iff_lem_218 j
    obtain ⟨f, x, y⟩ := IsTensorLiouvilleLtPred k v (fun i : Ξ => submoduleMatrixMatrixDef_2 (π j) *ᵥ i.1) fun i => artinGaloisDef_8 (c.h j) (t i.2)
    exact ⟨f, x, fun i m => y ⟨i, m⟩⟩
end PureShimuraBounds.PolynomialRingsNs1402.MatrixLinearNs1426
