module
public import Proofs.CoreArithmetic.CoreArithmeticNs1810PolyProd16
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs766MvpolyPolySupp
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs952CoeffNormSum

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666

namespace CoreArithmeticNs3950

namespace CombinatoricsGraphNs924

theorem combinatorics_graph_eq_lem_3106 {p q : ℤ[X]} (hp : p.Monic) (hq : q.Monic) (f : ℤ[X]) :
    f /ₘ p /ₘ q = f /ₘ (p * q) := by
  refine ((div_modByMonic_unique (f /ₘ p /ₘ q) (f %ₘ p + p * (f /ₘ p %ₘ q)) (Polynomial.Monic.mul hp hq) ⟨?_, ?_⟩).1).symm
  · have e1 := modByMonic_add_div f p
    have e2 := modByMonic_add_div (f /ₘ p) q
    linear_combination e1 + p * e2
  · have h1 : degree (f %ₘ p) < degree (p * q) :=
      (degree_modByMonic_lt f hp).trans_le (degree_le_mul_left p (Polynomial.Monic.ne_zero hq))
    have h2 : degree (p * (f /ₘ p %ₘ q)) < degree (p * q) := by
      rw [degree_mul, degree_mul]
      exact WithBot.add_lt_add_left (degree_eq_bot.not.mpr (Polynomial.Monic.ne_zero hp)) (degree_modByMonic_lt _ hq)
    exact (degree_add_le _ _).trans_lt (max_lt h1 h2)

variable {k : ℕ} (node : Fin k → ℤ)

theorem combinatorics_graph_eq_lem_2640 : (polyProdDef_16 node).Monic :=
  monic_prod_of_monic _ _ fun w _ => monic_X_sub_C (node w)

theorem nat_deg_eq_lem_124 (v : Fin k) : (polyMatrixProdDef node v).Monic :=
  monic_prod_of_monic _ _ fun w _ => monic_X_sub_C (node w)

theorem card_nat_deg_eq_lem_24 : (polyProdDef_16 node).natDegree = k := by
  unfold polyProdDef_16
  rw [natDegree_prod_of_monic _ _ fun w _ => monic_X_sub_C (node w)]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

theorem card_nat_deg_sum_mem_lem (v : Fin k) : (polyMatrixProdDef node v).natDegree = k - 1 := by
  unfold polyMatrixProdDef
  rw [natDegree_prod_of_monic _ _ fun w _ => monic_X_sub_C (node w)]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

theorem sum_mem_lem_526 (f : ℤ[X]) (N : ℕ) :
    ∑ j ∈ Finset.range N, IsCombinatoricsGraphIffPred node f j * polyProdDef_16 node ^ j + polyProdDef_16 node ^ N * (f /ₘ polyProdDef_16 node ^ N) = f := by
  induction N with
  | zero => simp [divByMonic_one]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have e := modByMonic_add_div (f /ₘ polyProdDef_16 node ^ N) (polyProdDef_16 node)
    rw [combinatorics_graph_eq_lem_3106 (Polynomial.Monic.pow (combinatorics_graph_eq_lem_2640 node) N) (combinatorics_graph_eq_lem_2640 node), ← pow_succ] at e
    have hd : IsCombinatoricsGraphIffPred node f N = (f /ₘ polyProdDef_16 node ^ N) %ₘ polyProdDef_16 node := rfl
    rw [← hd] at e
    linear_combination ih + polyProdDef_16 node ^ N * e

theorem abs_eq_of_sum_lem {f : ℤ[X]} (b : ℕ) (hf : f.natDegree < 2 * b * k) :
    ∑ j ∈ Finset.range (2 * b), IsCombinatoricsGraphIffPred node f j * polyProdDef_16 node ^ j = f := by
  have hm : (polyProdDef_16 node ^ (2 * b)).Monic := Polynomial.Monic.pow (combinatorics_graph_eq_lem_2640 node) _
  have h0 : f /ₘ polyProdDef_16 node ^ (2 * b) = 0 := by
    rw [divByMonic_eq_zero_iff hm]
    refine degree_lt_degree ?_
    rw [Polynomial.Monic.natDegree_pow (combinatorics_graph_eq_lem_2640 node), card_nat_deg_eq_lem_24]
    simpa [mul_comm, mul_assoc, mul_left_comm] using hf
  have := sum_mem_lem_526 node f (2 * b)
  rwa [h0, mul_zero, add_zero] at this

theorem poly_coeff_eq_of_sum_lem (f : ℤ[X]) (j : ℕ) :
    ∑ i : Fin k, (IsCombinatoricsGraphIffPred node f j).coeff i • (Polynomial.X : ℤ[X]) ^ (i : ℕ) = IsCombinatoricsGraphIffPred node f j := by
  have hd : (IsCombinatoricsGraphIffPred node f j).degree < (k : ℕ) := by
    have := degree_modByMonic_lt (f /ₘ polyProdDef_16 node ^ j) (combinatorics_graph_eq_lem_2640 node)
    rwa [degree_eq_natDegree (Polynomial.Monic.ne_zero (combinatorics_graph_eq_lem_2640 node)), card_nat_deg_eq_lem_24] at this
  simp_rw [smul_X_eq_monomial]
  rw [sum_fin (fun i c => monomial i c) (fun i => monomial_zero_right i) hd]
  exact sum_monomial_eq _

theorem poly_coeff_sum_eq_lem (a : ℤ) : taylor a (Polynomial.X - C a) = Polynomial.X := by
  rw [map_sub, taylor_X, taylor_C, add_sub_cancel_right]

theorem poly_coeff_sum_eq_lem_2 (b : ℕ) (c : Fin (2 * b) × Fin k → ℤ) (mv : Fin (2 * b) × Fin k) :
    (IsPolynomialRingsExistsPred124 node b *ᵥ c) mv = (taylor (node mv.2)
      (∑ matrix_eq_lem_2552 : Fin (2 * b) × Fin k, c matrix_eq_lem_2552 • ((Polynomial.X : ℤ[X]) ^ (matrix_eq_lem_2552.2 : ℕ) * polyProdDef_16 node ^ (matrix_eq_lem_2552.1 : ℕ)))).coeff mv.1 := by
  simp only [mulVec, dotProduct, IsPolynomialRingsExistsPred124, Matrix.of_apply, map_sum, map_smul, finset_sum_coeff, coeff_smul,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem poly_eq_of_sum_lem_2 (b : ℕ) (mv : Fin (2 * b) × Fin k) :
    ∑ matrix_eq_lem_2552 : Fin (2 * b) × Fin k, PolynomialRingsNs1260 node b matrix_eq_lem_2552 mv • ((Polynomial.X : ℤ[X]) ^ (matrix_eq_lem_2552.2 : ℕ) * polyProdDef_16 node ^ (matrix_eq_lem_2552.1 : ℕ)) =
      (Polynomial.X - C (node mv.2)) ^ (mv.1 : ℕ) * polyMatrixProdDef node mv.2 ^ (2 * b) := by
  set g := (Polynomial.X - C (node mv.2)) ^ (mv.1 : ℕ) * polyMatrixProdDef node mv.2 ^ (2 * b) with hg
  have IsPolyCoeffNatDegLePred6 : g.natDegree < 2 * b * k := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := mv.2.pos; omega⟩
    have hm := mv.1.isLt
    rw [hg, Polynomial.Monic.natDegree_mul (Polynomial.Monic.pow (monic_X_sub_C _) _)
      (Polynomial.Monic.pow (nat_deg_eq_lem_124 node _) _), Polynomial.Monic.natDegree_pow (monic_X_sub_C _),
      natDegree_X_sub_C, Polynomial.Monic.natDegree_pow (nat_deg_eq_lem_124 node _), card_nat_deg_sum_mem_lem, Nat.add_sub_cancel,
      mul_one]
    have e : 2 * b * (k' + 1) = 2 * b * k' + 2 * b := by ring
    rw [e]
    omega
  rw [Fintype.sum_prod_type]
  simp only [PolynomialRingsNs1260, Matrix.of_apply]
  rw [← hg]
  calc ∑ j : Fin (2 * b), ∑ i : Fin k, (IsCombinatoricsGraphIffPred node g j).coeff i • ((Polynomial.X : ℤ[X]) ^ (i : ℕ) * polyProdDef_16 node ^ (j : ℕ))
      = ∑ j : Fin (2 * b), IsCombinatoricsGraphIffPred node g j * polyProdDef_16 node ^ (j : ℕ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [← smul_mul_assoc]
        rw [← Finset.sum_mul, poly_coeff_eq_of_sum_lem]
    _ = g := by
        rw [Fin.sum_univ_eq_sum_range (fun j => IsCombinatoricsGraphIffPred node g j * polyProdDef_16 node ^ j)]
        exact abs_eq_of_sum_lem node b IsPolyCoeffNatDegLePred6

theorem poly_eq_of_matrix_lem_4 (b : ℕ) :
    IsPolynomialRingsExistsPred124 node b * PolynomialRingsNs1260 node b = Matrix.of fun mv h_step_hyp_63414 : Fin (2 * b) × Fin k =>
      if mv.2 = h_step_hyp_63414.2 then
        matrixCoeffDef_6 (Polynomial.taylor (node mv.2) (polyMatrixProdDef node mv.2 ^ (2 * b))) (2 * b) (2 * b) mv.1 h_step_hyp_63414.1
      else 0 := by
  ext mv h_step_hyp_63414
  have hcol : (IsPolynomialRingsExistsPred124 node b * PolynomialRingsNs1260 node b) mv h_step_hyp_63414 = (IsPolynomialRingsExistsPred124 node b *ᵥ fun matrix_eq_lem_2552 => PolynomialRingsNs1260 node b matrix_eq_lem_2552 h_step_hyp_63414) mv := by
    simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [hcol, poly_coeff_sum_eq_lem_2, poly_eq_of_sum_lem_2, Matrix.of_apply]
  split_ifs with core_arithmetic_eq_lem_15176
  · rw [← core_arithmetic_eq_lem_15176, taylor_mul, taylor_pow, poly_coeff_sum_eq_lem, matrixCoeffDef_6, mul_comm]
  · have hmem : mv.2 ∈ Finset.univ.erase h_step_hyp_63414.2 := Finset.mem_erase.mpr ⟨core_arithmetic_eq_lem_15176, Finset.mem_univ _⟩
    have hsplit : polyMatrixProdDef node h_step_hyp_63414.2 = (Polynomial.X - C (node mv.2)) * ∏ w ∈ (Finset.univ.erase h_step_hyp_63414.2).erase mv.2,
        (Polynomial.X - C (node w)) := (Finset.mul_prod_erase _ (fun w => Polynomial.X - C (node w)) hmem).symm
    have hX : taylor (node mv.2) ((Polynomial.X - C (node h_step_hyp_63414.2)) ^ (h_step_hyp_63414.1 : ℕ) * polyMatrixProdDef node h_step_hyp_63414.2 ^ (2 * b)) =
        Polynomial.X ^ (2 * b) * (taylor (node mv.2) (Polynomial.X - C (node h_step_hyp_63414.2)) ^ (h_step_hyp_63414.1 : ℕ) *
          taylor (node mv.2) (∏ w ∈ (Finset.univ.erase h_step_hyp_63414.2).erase mv.2, (Polynomial.X - C (node w))) ^ (2 * b)) := by
      rw [hsplit, taylor_mul, taylor_pow, taylor_pow, taylor_mul, poly_coeff_sum_eq_lem]
      ring
    rw [hX, coeff_X_pow_mul', if_neg (not_le.mpr mv.1.isLt)]

theorem det_coeff_eq_lem (p : ℤ[X]) (n : ℕ) : (matrixCoeffDef_6 p n n).det = p.coeff 0 ^ n := by
  rw [det_of_isLowerTriangular]
  · have hd : ∀ i : Fin n, matrixCoeffDef_6 p n n i i = p.coeff 0 := fun i => by
      simp [matrixCoeffDef_6, coeff_mul_X_pow']
    simp [hd]
  · intro i j hij
    have hij' : (i : ℕ) < j := hij
    simp [matrixCoeffDef_6, coeff_mul_X_pow', not_le.mpr hij']

theorem det_inj_ne_zero_lem (hinj : Function.Injective node) (v : Fin k) : (polyMatrixProdDef node v).eval (node v) ≠ 0 := by
  unfold polyMatrixProdDef
  rw [eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  simp only [eval_sub, eval_X, eval_C]
  exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hw).1 (hinj h).symm

theorem det_ne_zero_of_inj_lem (hinj : Function.Injective node) (b : ℕ) :
    (IsPolynomialRingsExistsPred124 node b * PolynomialRingsNs1260 node b).det ≠ 0 := by
  have h_step_hyp_9594 : IsPolynomialRingsExistsPred124 node b * PolynomialRingsNs1260 node b = blockDiagonal fun v =>
      matrixCoeffDef_6 (taylor (node v) (polyMatrixProdDef node v ^ (2 * b))) (2 * b) (2 * b) := by
    rw [poly_eq_of_matrix_lem_4]
    ext mv h_step_hyp_63414
    simp [blockDiagonal_apply]
  rw [h_step_hyp_9594, det_blockDiagonal, Finset.prod_ne_zero_iff]
  intro v _
  rw [det_coeff_eq_lem, taylor_coeff_zero, eval_pow]
  exact pow_ne_zero _ (pow_ne_zero _ (det_inj_ne_zero_lem node hinj v))

end CombinatoricsGraphNs924

open CombinatoricsGraphNs924

variable {k : ℕ} (node : Fin k → ℤ)

theorem abs_le_lem_840 {H : ℕ} (hH : 1 ≤ H) (hn : ∀ v, |node v| ≤ H) (b : ℕ) (x y : Fin (2 * b) × Fin k) :
    |IsPolynomialRingsExistsPred124 node b x y| ≤ (4 * H : ℤ) ^ (6 * k * b) :=
  CombinatoricsGraphNs766.abs_le_lem_532 node hH hn b x y

theorem abs_le_lem_2032 {H : ℕ} (hH : 1 ≤ H) (hn : ∀ v, |node v| ≤ H) (b : ℕ) (x y : Fin (2 * b) × Fin k) :
    |PolynomialRingsNs1260 node b x y| ≤ (4 * H : ℤ) ^ (20 * k * b) :=
  CombinatoricsGraphNs952.abs_le_lem_1988 node hH hn b x y

theorem poly_eq_of_matrix_lem_6 (b : ℕ) :
    IsPolynomialRingsExistsPred124 node b * PolynomialRingsNs1260 node b = Matrix.of fun mv h_step_hyp_63414 : Fin (2 * b) × Fin k =>
      if mv.2 = h_step_hyp_63414.2 then
        matrixCoeffDef_6 (Polynomial.taylor (node mv.2) (polyMatrixProdDef node mv.2 ^ (2 * b))) (2 * b) (2 * b) mv.1 h_step_hyp_63414.1
      else 0 :=
  poly_eq_of_matrix_lem_4 node b

theorem matrix_det_inj_eq_lem_2 (hinj : Function.Injective node) (b : ℕ) : Function.Injective (IsPolynomialRingsExistsPred124 node b).mulVec := by
  refine Matrix.mulVec_injective_of_det_ne_zero fun h => det_ne_zero_of_inj_lem node hinj b ?_
  rw [det_mul, h, zero_mul]

theorem matrix_det_inj_eq_lem (hinj : Function.Injective node) (b : ℕ) : Function.Injective (PolynomialRingsNs1260 node b).mulVec := by
  refine Matrix.mulVec_injective_of_det_ne_zero fun h => det_ne_zero_of_inj_lem node hinj b ?_
  rw [det_mul, h, mul_zero]

end CoreArithmeticNs3950

end ArtinDedekindLSeries.CoreArithmeticNs1810
