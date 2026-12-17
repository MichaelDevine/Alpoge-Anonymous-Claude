module
public import Proofs.Polynomial.PolyMatrixFinset11
public import Proofs.Polynomial.PolyFinsetCoeff12
public import Proofs.Polynomial.PolyFinsetCard17

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020

namespace AuxNs6776

namespace PolyMatrixNs35

theorem eq_of_poly_lem_149 {p q : ℤ[X]} (hp : p.Monic) (hq : q.Monic) (f : ℤ[X]) :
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

theorem poly_lem_71 : (polyProdDef_9 node).Monic :=
  monic_prod_of_monic _ _ fun w _ => monic_X_sub_C (node w)

theorem poly_lem_106 (v : Fin k) : (auxDef_5833 node v).Monic :=
  monic_prod_of_monic _ _ fun w _ => monic_X_sub_C (node w)

theorem poly_eq_lem_172 : (polyProdDef_9 node).natDegree = k := by
  unfold polyProdDef_9
  rw [natDegree_prod_of_monic _ _ fun w _ => monic_X_sub_C (node w)]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

theorem poly_eq_lem_100 (v : Fin k) : (auxDef_5833 node v).natDegree = k - 1 := by
  unfold auxDef_5833
  rw [natDegree_prod_of_monic _ _ fun w _ => monic_X_sub_C (node w)]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

theorem finset_sum_eq_of_poly_lem_2 (f : ℤ[X]) (N : ℕ) :
    ∑ j ∈ Finset.range N, aux_sym_102 node f j * polyProdDef_9 node ^ j + polyProdDef_9 node ^ N * (f /ₘ polyProdDef_9 node ^ N) = f := by
  induction N with
  | zero => simp [divByMonic_one]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have e := modByMonic_add_div (f /ₘ polyProdDef_9 node ^ N) (polyProdDef_9 node)
    rw [eq_of_poly_lem_149 (Polynomial.Monic.pow (poly_lem_71 node) N) (poly_lem_71 node), ← pow_succ] at e
    have hd : aux_sym_102 node f N = (f /ₘ polyProdDef_9 node ^ N) %ₘ polyProdDef_9 node := rfl
    rw [← hd] at e
    linear_combination ih + polyProdDef_9 node ^ N * e

theorem sum_eq_lem_140 {f : ℤ[X]} (b : ℕ) (hf : f.natDegree < 2 * b * k) :
    ∑ j ∈ Finset.range (2 * b), aux_sym_102 node f j * polyProdDef_9 node ^ j = f := by
  have hm : (polyProdDef_9 node ^ (2 * b)).Monic := Polynomial.Monic.pow (poly_lem_71 node) _
  have h0 : f /ₘ polyProdDef_9 node ^ (2 * b) = 0 := by
    rw [divByMonic_eq_zero_iff hm]
    refine degree_lt_degree ?_
    rw [Polynomial.Monic.natDegree_pow (poly_lem_71 node), poly_eq_lem_172]
    simpa [mul_comm, mul_assoc, mul_left_comm] using hf
  have := finset_sum_eq_of_poly_lem_2 node f (2 * b)
  rwa [h0, mul_zero, add_zero] at this

theorem poly_coeff_eq_lem_25 (f : ℤ[X]) (j : ℕ) :
    ∑ i : Fin k, (aux_sym_102 node f j).coeff i • (Polynomial.X : ℤ[X]) ^ (i : ℕ) = aux_sym_102 node f j := by
  have hd : (aux_sym_102 node f j).degree < (k : ℕ) := by
    have := degree_modByMonic_lt (f /ₘ polyProdDef_9 node ^ j) (poly_lem_71 node)
    rwa [degree_eq_natDegree (Polynomial.Monic.ne_zero (poly_lem_71 node)), poly_eq_lem_172] at this
  simp_rw [smul_X_eq_monomial]
  rw [sum_fin (fun i c => monomial i c) (fun i => monomial_zero_right i) hd]
  exact sum_monomial_eq _

theorem poly_eq_lem_26 (a : ℤ) : taylor a (Polynomial.X - C a) = Polynomial.X := by
  rw [map_sub, taylor_X, taylor_C, add_sub_cancel_right]

theorem poly_coeff_eq_lem_23 (b : ℕ) (c : Fin (2 * b) × Fin k → ℤ) (mv : Fin (2 * b) × Fin k) :
    (aux_sym_2849 node b *ᵥ c) mv = (taylor (node mv.2)
      (∑ aux_sym_9285 : Fin (2 * b) × Fin k, c aux_sym_9285 • ((Polynomial.X : ℤ[X]) ^ (aux_sym_9285.2 : ℕ) * polyProdDef_9 node ^ (aux_sym_9285.1 : ℕ)))).coeff mv.1 := by
  simp only [mulVec, dotProduct, aux_sym_2849, Matrix.of_apply, map_sum, map_smul, finset_sum_coeff, coeff_smul,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem poly_sum_lem_4 (b : ℕ) (mv : Fin (2 * b) × Fin k) :
    ∑ aux_sym_9285 : Fin (2 * b) × Fin k, aux_sym_5800 node b aux_sym_9285 mv • ((Polynomial.X : ℤ[X]) ^ (aux_sym_9285.2 : ℕ) * polyProdDef_9 node ^ (aux_sym_9285.1 : ℕ)) =
      (Polynomial.X - C (node mv.2)) ^ (mv.1 : ℕ) * auxDef_5833 node mv.2 ^ (2 * b) := by
  set g := (Polynomial.X - C (node mv.2)) ^ (mv.1 : ℕ) * auxDef_5833 node mv.2 ^ (2 * b) with hg
  have aux_sym_8921 : g.natDegree < 2 * b * k := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := mv.2.pos; omega⟩
    have hm := mv.1.isLt
    rw [hg, Polynomial.Monic.natDegree_mul (Polynomial.Monic.pow (monic_X_sub_C _) _)
      (Polynomial.Monic.pow (poly_lem_106 node _) _), Polynomial.Monic.natDegree_pow (monic_X_sub_C _),
      natDegree_X_sub_C, Polynomial.Monic.natDegree_pow (poly_lem_106 node _), poly_eq_lem_100, Nat.add_sub_cancel,
      mul_one]
    have e : 2 * b * (k' + 1) = 2 * b * k' + 2 * b := by ring
    rw [e]
    omega
  rw [Fintype.sum_prod_type]
  simp only [aux_sym_5800, Matrix.of_apply]
  rw [← hg]
  calc ∑ j : Fin (2 * b), ∑ i : Fin k, (aux_sym_102 node g j).coeff i • ((Polynomial.X : ℤ[X]) ^ (i : ℕ) * polyProdDef_9 node ^ (j : ℕ))
      = ∑ j : Fin (2 * b), aux_sym_102 node g j * polyProdDef_9 node ^ (j : ℕ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [← smul_mul_assoc]
        rw [← Finset.sum_mul, poly_coeff_eq_lem_25]
    _ = g := by
        rw [Fin.sum_univ_eq_sum_range (fun j => aux_sym_102 node g j * polyProdDef_9 node ^ j)]
        exact sum_eq_lem_140 node b aux_sym_8921

theorem matrix_eq_lem_232 (b : ℕ) :
    aux_sym_2849 node b * aux_sym_5800 node b = Matrix.of fun mv h_step_56152 : Fin (2 * b) × Fin k =>
      if mv.2 = h_step_56152.2 then
        polyMatrixCoeffDef_3 (Polynomial.taylor (node mv.2) (auxDef_5833 node mv.2 ^ (2 * b))) (2 * b) (2 * b) mv.1 h_step_56152.1
      else 0 := by
  ext mv h_step_56152
  have hcol : (aux_sym_2849 node b * aux_sym_5800 node b) mv h_step_56152 = (aux_sym_2849 node b *ᵥ fun aux_sym_9285 => aux_sym_5800 node b aux_sym_9285 h_step_56152) mv := by
    simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [hcol, poly_coeff_eq_lem_23, poly_sum_lem_4, Matrix.of_apply]
  split_ifs with aux_sym_6589
  · rw [← aux_sym_6589, taylor_mul, taylor_pow, poly_eq_lem_26, polyMatrixCoeffDef_3, mul_comm]
  · have hmem : mv.2 ∈ Finset.univ.erase h_step_56152.2 := Finset.mem_erase.mpr ⟨aux_sym_6589, Finset.mem_univ _⟩
    have hsplit : auxDef_5833 node h_step_56152.2 = (Polynomial.X - C (node mv.2)) * ∏ w ∈ (Finset.univ.erase h_step_56152.2).erase mv.2,
        (Polynomial.X - C (node w)) := (Finset.mul_prod_erase _ (fun w => Polynomial.X - C (node w)) hmem).symm
    have hX : taylor (node mv.2) ((Polynomial.X - C (node h_step_56152.2)) ^ (h_step_56152.1 : ℕ) * auxDef_5833 node h_step_56152.2 ^ (2 * b)) =
        Polynomial.X ^ (2 * b) * (taylor (node mv.2) (Polynomial.X - C (node h_step_56152.2)) ^ (h_step_56152.1 : ℕ) *
          taylor (node mv.2) (∏ w ∈ (Finset.univ.erase h_step_56152.2).erase mv.2, (Polynomial.X - C (node w))) ^ (2 * b)) := by
      rw [hsplit, taylor_mul, taylor_pow, taylor_pow, taylor_mul, poly_eq_lem_26]
      ring
    rw [hX, coeff_X_pow_mul', if_neg (not_le.mpr mv.1.isLt)]

theorem det_coeff_eq_of_poly_lem (p : ℤ[X]) (n : ℕ) : (polyMatrixCoeffDef_3 p n n).det = p.coeff 0 ^ n := by
  rw [det_of_isLowerTriangular]
  · have hd : ∀ i : Fin n, polyMatrixCoeffDef_3 p n n i i = p.coeff 0 := fun i => by
      simp [polyMatrixCoeffDef_3, coeff_mul_X_pow']
    simp [hd]
  · intro i j hij
    have hij' : (i : ℕ) < j := hij
    simp [polyMatrixCoeffDef_3, coeff_mul_X_pow', not_le.mpr hij']

theorem eval_ne_zero_lem_16 (hinj : Function.Injective node) (v : Fin k) : (auxDef_5833 node v).eval (node v) ≠ 0 := by
  unfold auxDef_5833
  rw [eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  simp only [eval_sub, eval_X, eval_C]
  exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hw).1 (hinj h).symm

theorem det_ne_zero_lem_8 (hinj : Function.Injective node) (b : ℕ) :
    (aux_sym_2849 node b * aux_sym_5800 node b).det ≠ 0 := by
  have h_step_8435 : aux_sym_2849 node b * aux_sym_5800 node b = blockDiagonal fun v =>
      polyMatrixCoeffDef_3 (taylor (node v) (auxDef_5833 node v ^ (2 * b))) (2 * b) (2 * b) := by
    rw [matrix_eq_lem_232]
    ext mv h_step_56152
    simp [blockDiagonal_apply]
  rw [h_step_8435, det_blockDiagonal, Finset.prod_ne_zero_iff]
  intro v _
  rw [det_coeff_eq_of_poly_lem, taylor_coeff_zero, eval_pow]
  exact pow_ne_zero _ (pow_ne_zero _ (eval_ne_zero_lem_16 node hinj v))

end PolyMatrixNs35

open PolyMatrixNs35

variable {k : ℕ} (node : Fin k → ℤ)

theorem aux_le_lem_3752 {H : ℕ} (hH : 1 ≤ H) (hn : ∀ v, |node v| ≤ H) (b : ℕ) (x y : Fin (2 * b) × Fin k) :
    |aux_sym_2849 node b x y| ≤ (4 * H : ℤ) ^ (6 * k * b) :=
  PolyFinsetNs4.aux_le_lem_2502 node hH hn b x y

theorem aux_le_lem_8684 {H : ℕ} (hH : 1 ≤ H) (hn : ∀ v, |node v| ≤ H) (b : ℕ) (x y : Fin (2 * b) × Fin k) :
    |aux_sym_5800 node b x y| ≤ (4 * H : ℤ) ^ (20 * k * b) :=
  PolyFinsetNs6.aux_le_lem_8557 node hH hn b x y

theorem poly_matrix_eq_lem_3 (b : ℕ) :
    aux_sym_2849 node b * aux_sym_5800 node b = Matrix.of fun mv h_step_56152 : Fin (2 * b) × Fin k =>
      if mv.2 = h_step_56152.2 then
        polyMatrixCoeffDef_3 (Polynomial.taylor (node mv.2) (auxDef_5833 node mv.2 ^ (2 * b))) (2 * b) (2 * b) mv.1 h_step_56152.1
      else 0 :=
  matrix_eq_lem_232 node b

theorem matrix_injective_lem_17 (hinj : Function.Injective node) (b : ℕ) : Function.Injective (aux_sym_2849 node b).mulVec := by
  refine Matrix.mulVec_injective_of_det_ne_zero fun h => det_ne_zero_lem_8 node hinj b ?_
  rw [det_mul, h, zero_mul]

theorem matrix_injective_lem_7 (hinj : Function.Injective node) (b : ℕ) : Function.Injective (aux_sym_5800 node b).mulVec := by
  refine Matrix.mulVec_injective_of_det_ne_zero fun h => det_ne_zero_lem_8 node hinj b ?_
  rw [det_mul, h, mul_zero]

end AuxNs6776

end aux_sym_10207.aux_sym_4778
