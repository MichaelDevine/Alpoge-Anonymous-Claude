import Proofs.WittSubspace.CurvesPolynomialRings362
import Proofs.MatrixLinear.ExplicitBoundsMatrixLinear140
import Proofs.MatrixLinear.ExplicitBoundsCombinatoricsGraphEq

noncomputable section

namespace ExplicitBounds.Curves

open NumberField Polynomial Module PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

section
variable {F : Type} [Field F] [NumberField F]

def PolynomialRingsNs1692 (P : (𝓞 F)[X][X]) (B : ℝ) : Prop := ∀ e : ℕ × ℕ, house ((polynomialRingsDef_182 P e : 𝓞 F) : F)
    ≤ B

private theorem PolynomialRingsNs1692.tensor_liouville_le_lem_6 {P : (𝓞 F)[X][X]} {B : ℝ} (h : PolynomialRingsNs1692 P B) :
    0 ≤ B :=
  (combinatorics_graph_eq_zero_lem_210 _).trans (h (0, 0))

private theorem polynomial_rings_le_lem_110 {c : 𝓞 F} {B : ℝ} (n : ℕ) (h : house (c : F) ≤ B) :
    house ((c * n : 𝓞 F) : F) ≤ n * B := by
  refine (combinatorics_graph_le_lem_2788 _ _).trans ?_
  rw [show ((n : 𝓞 F) : F) = n by simp, combinatorics_graph_eq_lem_4902, mul_comm]
  gcongr

private theorem sum_le_lem_460 {i A : ℕ} {B : ℝ} (hB : 0 ≤ B) (f : ℕ × ℕ → 𝓞 F)
    (h0 : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal i, A < x.1 → f x = 0)
    (hf : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal i, house ((f x : 𝓞 F) : F) ≤ B) :
    house ((∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, f x : 𝓞 F) : F) ≤ (A + 1) * B := by
  rw [← Finset.sum_filter_of_ne (p := fun x => x.1 ≤ A) fun x hx h => not_lt.1 (mt (h0 x hx) h)]
  refine (card_sum_le_lem_114 _ _ fun x hx => hf x (Finset.mem_filter.1 hx).1).trans ?_
  gcongr
  have : ((Finset.HasAntidiagonal.antidiagonal i).filter fun x => x.1 ≤ A).card ≤
      (Finset.range (A + 1)).card :=
    Finset.card_le_card_of_injOn Prod.fst (fun x hx => by simp_all) fun x hx y hy h => by
      simp at hx hy
      exact Prod.ext h (by omega)
  exact_mod_cast this.trans (Finset.card_range _).le

theorem PolynomialRingsNs1692.mono {P : (𝓞 F)[X][X]} {B B' : ℝ} (h : PolynomialRingsNs1692 P B) (hB : B ≤ B') :
    PolynomialRingsNs1692 P B' :=
  fun e => (h e).trans hB

theorem PolynomialRingsNs1692.add {P Q : (𝓞 F)[X][X]} {B C : ℝ} (hP : PolynomialRingsNs1692 P B) (hQ :
    PolynomialRingsNs1692 Q C) :
    PolynomialRingsNs1692 (P + Q) (B + C) := fun e => by
  rw [matrix_linear_eq_lem_4354]
  exact (combinatorics_graph_le_lem_2054 _ _).trans (add_le_add (hP e) (hQ e))

theorem PolynomialRingsNs1692.mvpoly_poly_eq_lem_14 {P : (𝓞 F)[X][X]} {B : ℝ} (hP : PolynomialRingsNs1692 P B) : PolynomialRingsNs1692
    (-P) B := fun e => by
  rw [matrix_linear_eq_zero_lem_834, mvpoly_poly_eq_lem_970]
  exact hP e

theorem PolynomialRingsNs1692.core_arithmetic_prop_lem_12 {P Q : (𝓞 F)[X][X]} {B C : ℝ} (hP : PolynomialRingsNs1692 P B) (hQ :
    PolynomialRingsNs1692 Q C) :
    PolynomialRingsNs1692 (P - Q) (B + C) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.mvpoly_poly_eq_lem_14

theorem PolynomialRingsNs1692.mul {P Q : (𝓞 F)[X][X]} {A T : ℕ} {B C : ℝ} (prod_prop_lem : CoreArithmeticNs1364 A T P) (hP :
    PolynomialRingsNs1692 P B)
    (hQ : PolynomialRingsNs1692 Q C) : PolynomialRingsNs1692 (P * Q) ((A + 1) * (T + 1) * (B * C)) := by
  rintro ⟨i, j⟩
  have hBC := mul_nonneg hP.tensor_liouville_le_lem_6 hQ.tensor_liouville_le_lem_6
  simp only [polynomialRingsDef_182, coeff_mul, finsetSum_coeff]
  rw [mul_assoc]
  refine sum_le_lem_460 (mul_nonneg (by positivity) hBC) _
    (fun x _ hx => by simp [coeff_eq_zero_of_natDegree_lt (prod_prop_lem.1.trans_lt hx)]) fun x _ => ?_
  refine sum_le_lem_460 hBC _
    (fun y _ hy => by simp [coeff_eq_zero_of_natDegree_lt ((prod_prop_lem.2 x.1).trans_lt hy)]) fun y _ => ?_
  exact (combinatorics_graph_le_lem_2788 _ _).trans
    (mul_le_mul (hP (x.1, y.1)) (hQ (x.2, y.2)) (combinatorics_graph_eq_zero_lem_210 _) hP.tensor_liouville_le_lem_6)

theorem PolynomialRingsNs1692.mvpoly_poly_deriv_mem_lem {P : (𝓞 F)[X][X]} {A T : ℕ} {B : ℝ} (prod_prop_lem : CoreArithmeticNs1364 A T P) (hP
    : PolynomialRingsNs1692 P B) :
    PolynomialRingsNs1692 (Polynomial.derivative P) (A * B) := by
  rintro ⟨i, j⟩
  simp only [polynomialRingsDef_182, coeff_derivative]
  rcases le_or_gt (i + 1) A with hi | hi
  · rw [← Nat.cast_succ, coeff_mul_natCast]
    exact (polynomial_rings_le_lem_110 _ (hP (i + 1, j))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hP.tensor_liouville_le_lem_6)
  · simp [coeff_eq_zero_of_natDegree_lt (prod_prop_lem.1.trans_lt hi), witt_subspace_eq_zero_lem_18,
      mul_nonneg (Nat.cast_nonneg A) hP.tensor_liouville_le_lem_6]

theorem PolynomialRingsNs1692.derivSuppCoeffDef {P : (𝓞 F)[X][X]} {A T : ℕ} {B : ℝ} (prod_prop_lem : CoreArithmeticNs1364 A T P)
    (hP : PolynomialRingsNs1692 P B) :
    PolynomialRingsNs1692 (derivSuppCoeffDef P) (T * B) := by
  rintro ⟨i, j⟩
  simp only [polynomialRingsDef_182, deriv_coeff_eq_lem_22, coeff_derivative]
  rcases le_or_gt (j + 1) T with hj | hj
  · rw [← Nat.cast_succ]
    exact (polynomial_rings_le_lem_110 _ (hP (i, j + 1))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hP.tensor_liouville_le_lem_6)
  · simp [coeff_eq_zero_of_natDegree_lt ((prod_prop_lem.2 i).trans_lt hj), witt_subspace_eq_zero_lem_18,
      mul_nonneg (Nat.cast_nonneg T) hP.tensor_liouville_le_lem_6]

private theorem polynomial_rings_prop_lem_240 (e : ℕ × ℕ) :
    PolynomialRingsNs1692 (polynomial_rings_prop_lem_984 e : (𝓞 F)[X][X]) 1 := fun f => by
  rw [core_arithmetic_eq_lem_8476]
  split_ifs <;> simp [witt_subspace_le_lem_220, witt_subspace_eq_zero_lem_18]

private theorem exp_prop_of_mvpoly_poly_lem_4 {a N : ℕ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]}
    {Λ : ℝ} (hG : MvpolyPolyStruct242 a N G)
    (hΛ : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) :
    PolynomialRingsNs1692 (mvpolyPolyMvpolyDef_408 G) (Real.exp Λ) := by
  classical
  rintro ⟨i, j⟩
  rw [supp_coeff_mem_of_mvpoly_poly_lem_162, ← Finset.sum_filter]
  have hcard : ((G.coeff i).support.filter fun m => j = m 1).card ≤ 1 := by
    refine Finset.card_le_one.2 fun m hm m' hm' => ?_
    rw [Finset.mem_filter] at hm hm'
    have h := (witt_subspace_le_of_mvpoly_poly_lem_48 hG hm.1).2
    have h' := (witt_subspace_le_of_mvpoly_poly_lem_48 hG hm'.1).2
    ext k
    fin_cases k <;> simp <;> omega
  refine (card_sum_le_lem_114 _ _ fun m _ => mvpoly_poly_log_le_lem_4 (hΛ i m)).trans ?_
  exact mul_le_of_le_one_left (Real.exp_pos _).le (by exact_mod_cast hcard)

end

private theorem polynomial_rings_le_lem_222 {n m : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m) (E : ℝ) :
    4 * ((n + 1) * (m + 1)) ^ 2 * n ^ 2 * m * E ^ 2 ≤ 64 * (n + 1) ^ 6 * (m + 1) ^ 4 * E ^ 2 := by
  have hx : 1 ≤ n + 1 := by linarith
  have hy : 1 ≤ m + 1 := by linarith
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg E)
  calc 4 * ((n + 1) * (m + 1)) ^ 2 * n ^ 2 * m
      ≤ 4 * ((n + 1) * (m + 1)) ^ 2 * (n + 1) ^ 2 * (m + 1) := by gcongr <;> linarith
    _ = 4 * ((n + 1) ^ 4 * (m + 1) ^ 3) := by ring
    _ ≤ 64 * ((n + 1) ^ 6 * (m + 1) ^ 4) := by gcongr <;> norm_num
    _ = 64 * (n + 1) ^ 6 * (m + 1) ^ 4 := by ring

private theorem polynomial_rings_le_lem_784 {n m c E : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m)
    (hc : c ≤ n + 1) (hE : 1 ≤ E) :
    (n + 1) * (m + 1) * (c * E) ≤ 64 * (n + 1) ^ 6 * (m + 1) ^ 4 * E ^ 2 := by
  have hx : 1 ≤ n + 1 := by linarith
  have hy : 1 ≤ m + 1 := by linarith
  calc (n + 1) * (m + 1) * (c * E) ≤ (n + 1) * (m + 1) * ((n + 1) * E) := by gcongr
    _ = 1 * ((n + 1) ^ 2 * (m + 1) ^ 1 * E ^ 1) := by ring
    _ ≤ 64 * ((n + 1) ^ 6 * (m + 1) ^ 4 * E ^ 2) := by gcongr <;> norm_num
    _ = 64 * (n + 1) ^ 6 * (m + 1) ^ 4 * E ^ 2 := by ring

section

def polynomialRingsDef_518 (a N : ℕ) : ℕ := 64 * (N + 1) ^ 6 * (a * N + 1) ^ 4

end

theorem mvpoly_poly_log_le_lem_6 :
    ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (ArtinGaloisNs1534 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (Λ : ℝ),
      0 ≤ Λ →
      MvpolyPolyStruct242 a N ArtinGaloisNs1534 → (∀ i m, Real.log (max 1 (house (((ArtinGaloisNs1534.coeff i).coeff m : 𝓞 F) :
          F))) ≤ Λ) →
      (∀ i j, Real.log (max 1 (house ((matrixDef_782 a N (mvpolyPolyMvpolyDef_408 ArtinGaloisNs1534) i j : 𝓞 F) : F)))
          ≤
        2 * Λ + Real.log (polynomialRingsDef_518 a N)) ∧
      (∀ i j, Real.log (max 1 (house ((matrixDef_50 a N (mvpolyPolyMvpolyDef_408 ArtinGaloisNs1534) i j :
          𝓞
        F) : F))) ≤ 2 * Λ + Real.log (polynomialRingsDef_518 a N)) := by
  intro a N F _ _ ArtinGaloisNs1534 Λ hΛ hG h_step_hyp_40776
  set E := Real.exp Λ
  set n : ℝ := (N : ℝ)
  set m : ℝ := ((a * N : ℕ) : ℝ)
  have hE : 1 ≤ E := Real.one_le_exp hΛ
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hK : (polynomialRingsDef_518 a N : ℝ) = 64 * (n + 1) ^ 6 * (m + 1) ^ 4 := by
    simp [polynomialRingsDef_518, n, m]
  have diff_on_diff_exists_lem_8 : ∀ x : 𝓞 F, house (x : F) ≤ polynomialRingsDef_518 a N * E ^ 2 →
      Real.log (max 1 (house (x : F))) ≤ 2 * Λ + Real.log (polynomialRingsDef_518 a N) := fun x hx => by
    have hK1 : (1 : ℝ) ≤ polynomialRingsDef_518 a N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by
      simp [polynomialRingsDef_518])
    refine log_le_of_exp_lem_52 (by positivity [Real.log_nonneg hK1]) ?_
    rwa [Real.exp_add, Real.exp_log (by positivity), mul_comm, show (2 : ℝ) * Λ = (2 : ℕ) * Λ by
      norm_num, Real.exp_nat_mul]
  have prod_prop_lem := witt_subspace_prop_of_mvpoly_poly_lem_82 hG
  have h_ne_zero_hyp_1506 := exp_prop_of_mvpoly_poly_lem_4 hG h_step_hyp_40776
  have hg := h_ne_zero_hyp_1506.mvpoly_poly_deriv_mem_lem prod_prop_lem
  have ht := h_ne_zero_hyp_1506.derivSuppCoeffDef prod_prop_lem
  have h_eq_hyp_2066 := prod_prop_lem.mvpoly_poly_deriv_mem_lem
  have h_eq_hyp_8796 := prod_prop_lem.derivSuppCoeffDef
  have hk : ∀ k, CoreArithmeticNs1364 N (a * N) (polynomial_rings_prop_lem_984 (IsMatrixLinearLePred90 (N - 1) (a * N) k) : (𝓞 F)[X][X]) :=
    fun k => (core_arithmetic_le_lem_6638 _).mono ((submodule_le_lem_168 k).1.trans (Nat.sub_le _ _))
      (submodule_le_lem_168 k).2
  have hu := fun k => polynomial_rings_prop_lem_240 (F := F) (IsMatrixLinearLePred90 (N - 1) (a * N) k)
  have matrixLinearDef_1242 : ∀ {P : (𝓞 F)[X][X]} {c : ℝ}, c ≤ n + 1 →
      PolynomialRingsNs1692 P ((n + 1) * (m + 1) * (c * E)) →
      PolynomialRingsNs1692 P (polynomialRingsDef_518 a N * E ^ 2) := fun hc hP =>
    hP.mono (hK ▸ polynomial_rings_le_lem_784 hn hm hc hE)
  refine ⟨fun o c => diff_on_diff_exists_lem_8 _ ?_, fun o c => diff_on_diff_exists_lem_8 _ ?_⟩
  · induction c using Fin.addCases with
    | left c =>
      simp only [matrixDef_782, Fin.addCases_left, derivDef_120, mvpolyPolyDetDef_2]
      have h_le_hyp_8266 := (hg.mul h_eq_hyp_2066 ((hu c).derivSuppCoeffDef (hk c))).core_arithmetic_prop_lem_12
        (ht.mul h_eq_hyp_8796 ((hu c).mvpoly_poly_deriv_mem_lem (hk c)))
      have h_le_hyp_9148 := (hg.mul h_eq_hyp_2066 (hg.derivSuppCoeffDef h_eq_hyp_2066)).core_arithmetic_prop_lem_12 (ht.mul h_eq_hyp_8796 (hg.mvpoly_poly_deriv_mem_lem h_eq_hyp_2066))
      refine ((hg.mul h_eq_hyp_2066 h_le_hyp_8266).core_arithmetic_prop_lem_12 ((hu c).mul (hk c) h_le_hyp_9148)).mono ?_ _
      rw [hK]
      exact (le_of_eq (by ring)).trans (polynomial_rings_le_lem_222 hn hm E)
    | right c =>
      simp only [matrixDef_782, Fin.addCases_right]
      exact matrixLinearDef_1242 (c := 1) (by linarith)
        ((h_ne_zero_hyp_1506.mul prod_prop_lem (polynomial_rings_prop_lem_240 _)).mvpoly_poly_eq_lem_14.mono (le_of_eq (by ring))) _
  · induction c using Fin.addCases with
    | left c =>
      simp only [matrixDef_50, Fin.addCases_left]
      exact matrixLinearDef_1242 (c := 1) (by linarith) (((hu c).mul (hk c) h_ne_zero_hyp_1506).mono (le_of_eq (by ring))) _
    | right c =>
      simp only [matrixDef_50, Fin.addCases_right]
      exact matrixLinearDef_1242 (c := n) (by linarith) (((hu c).mul (hk c) hg).mono (le_of_eq (by ring))) _

end ExplicitBounds.Curves
