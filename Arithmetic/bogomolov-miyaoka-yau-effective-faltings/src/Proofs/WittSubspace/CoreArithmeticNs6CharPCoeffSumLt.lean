import Proofs.WittSubspace.CoreArithmeticNs6DefsSum32
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Homogenize

noncomputable section
namespace Arithmetic2.Flat.CoreArithmeticNs6
namespace WittSubspaceCharPNs2
open Polynomial Finset

variable {K : Type*} [Field K]

def IsCoeffSumLtPred2 (p : ℕ) : K[X] := ∑ j ∈ Ioo 0 p, C ((j : K)⁻¹) * X ^ j

lemma coeff_lt_lem_32 (p m : ℕ) :
    (IsCoeffSumLtPred2 p : K[X]).coeff m = if 0 < m ∧ m < p then (m : K)⁻¹ else 0 := by
  simp only [IsCoeffSumLtPred2, finset_sum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [mem_Ioo]

lemma coeff_nat_deg_le_lem_6 (p : ℕ) : (IsCoeffSumLtPred2 p : K[X]).natDegree ≤ p := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [coeff_lt_lem_32]
  have : ¬ (0 < m ∧ m < p) := by
    have : p < m := by exact_mod_cast hm
    omega
  simp [this]

def low (f : K[X]) (δ : ℕ) : K[X] := ∑ m ∈ range (δ + 1), C (f.coeff m) * X ^ m

def high (p : ℕ) (f : K[X]) (δ : ℕ) : K[X] := ∑ m ∈ range (δ + 1), C (f.coeff (m + p)) * X ^ m

lemma nat_deg_le_lem_88 (f : K[X]) (δ : ℕ) : (low f δ).natDegree ≤ δ := by
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (by simpa [Nat.lt_succ_iff] using hm)

lemma coeff_nat_deg_eq_zero_lem_10 (p : ℕ) (f : K[X]) (δ : ℕ) : (high p f δ).natDegree ≤ δ := by
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (by simpa [Nat.lt_succ_iff] using hm)

lemma witt_subspace_eq_of_coeff_nat_deg_lem {p δ : ℕ} (f : K[X]) (hδ : δ < p) (hf : f.natDegree ≤ p + δ)
    (hmid : ∀ m, δ < m → m < p → f.coeff m = 0) : f = low f δ + X ^ p * high p f δ := by
  ext m
  simp only [coeff_add, low, high, finset_sum_coeff, coeff_C_mul_X_pow, coeff_X_pow_mul']
  rw [Finset.sum_ite_eq]
  by_cases h1 : m ≤ δ
  · have : ¬ p ≤ m := by omega
    simp [this, mem_range, Nat.lt_succ_iff.mpr h1]
  · by_cases h2 : m < p
    · have : ¬ p ≤ m := by omega
      simp [this, mem_range, hmid m (by omega) h2, h1]
    · have h3 : p ≤ m := by omega
      simp only [h3, if_true]
      rw [Finset.sum_ite_eq]
      by_cases h4 : m - p ≤ δ
      · simp [mem_range, Nat.lt_succ_iff.mpr h4, Nat.sub_add_cancel h3]
        omega
      · have h5 : f.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        simp [mem_range, h5]
        omega

variable (K) in
def prodZmodDef_2 (n : ℕ) : K[X] := ∏ j ∈ Icc 1 n, (X + C (j : K))

lemma card_nat_deg_prod_le_lem_8 (n : ℕ) : (prodZmodDef_2 K n).natDegree ≤ n := by
  refine (natDegree_prod_le _ _).trans (le_of_eq ?_)
  simp only [natDegree_X_add_C, sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
  omega

lemma prod_mem_lem_314 (n : ℕ) (x : K) : (prodZmodDef_2 K n).eval x = ∏ j ∈ Icc 1 n, (x + j) := by
  simp [prodZmodDef_2, eval_prod]

def wittSubspaceDef_938 (n : ℕ) (s : Finset ℕ) (k : ℕ) : K :=
  Lagrange.nodalWeight s (fun k : ℕ => (k : K)) k * (prodZmodDef_2 K n).eval (k : K)

variable (K) in
def IsCoeffSumLePred (n : ℕ) (s : Finset ℕ) : K[X] := ∑ k ∈ s, C (wittSubspaceDef_938 n s k) * X ^ k

lemma coeff_sum_mem_lem_26 (n : ℕ) (s : Finset ℕ) (g : K[X]) (m : ℕ) (hs : ∀ k ∈ s, k ≤ m) :
    (IsCoeffSumLePred K n s * g).coeff m = ∑ k ∈ s, wittSubspaceDef_938 n s k * g.coeff (m - k) := by
  simp only [IsCoeffSumLePred, Finset.sum_mul, finset_sum_coeff, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  exact sum_congr rfl fun k hk => by simp [hs k hk]

section CharP
variable (p : ℕ) [hp : Fact p.Prime] [CharP K p]

lemma witt_subspace_eq_lem_2788 (s : Finset ℕ) (hs : ∀ k ∈ s, k < p) :
    Set.InjOn (fun k : ℕ => (k : K)) s := by
  intro a ha b hb hab
  have := (CharP.natCast_eq_natCast K p).mp hab
  exact Nat.ModEq.eq_of_lt_of_lt this (hs a ha) (hs b hb)

lemma witt_subspace_ne_lem_48 {a b : ℕ} (h1 : a < b) (h2 : b < a + p) : (b : K) ≠ (a : K) := by
  intro h
  have := (CharP.natCast_eq_natCast K p).mp h
  have h3 := (Nat.modEq_iff_dvd' h1.le).mp this.symm
  have := Nat.le_of_dvd (by omega) h3
  omega

lemma coeff_eq_of_card_lem (n : ℕ) (s : Finset ℕ) (m : ℕ) (mvpoly_poly_submodule_exists_lem_6 : ∀ k ∈ s, k < p) (hcard : n < s.card)
    (hs : ∀ k ∈ s, k < m ∧ m < k + p) :
    (Lagrange.nodal s (fun k : ℕ => (k : K))).eval (m : K) * (IsCoeffSumLePred K n s * IsCoeffSumLtPred2 p).coeff m =
      (prodZmodDef_2 K n).eval (m : K) := by
  have hinj := witt_subspace_eq_lem_2788 (K := K) p s mvpoly_poly_submodule_exists_lem_6
  have coreArithmeticDef_2740 : ∀ k ∈ s, (m : K) ≠ (fun k : ℕ => (k : K)) k :=
    fun k hk => witt_subspace_ne_lem_48 (K := K) p (hs k hk).1 (hs k hk).2
  have IsPolyCoeffNatDegLePred6 : (prodZmodDef_2 K n).degree < s.card := by
    have := card_nat_deg_prod_le_lem_8 (K := K) n
    calc (prodZmodDef_2 K n).degree ≤ (prodZmodDef_2 K n).natDegree := degree_le_natDegree
      _ < s.card := by exact_mod_cast (lt_of_le_of_lt this hcard)
  conv_rhs => rw [Lagrange.eq_interpolate hinj IsPolyCoeffNatDegLePred6]
  rw [Lagrange.eval_interpolate_not_at_node _ coreArithmeticDef_2740,
    coeff_sum_mem_lem_26 n s _ m fun k hk => (hs k hk).1.le]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have h1 := hs k hk
  rw [coeff_lt_lem_32, if_pos (by omega), Nat.cast_sub h1.1.le, wittSubspaceDef_938]
  ring

lemma witt_subspace_eq_zero_lem_68 {n m : ℕ} (hpn : p = 2 * n + 1) (h1 : n < m) (h2 : m < p) :
    (prodZmodDef_2 K n).eval (m : K) = 0 := by
  rw [prod_mem_lem_314]
  refine prod_eq_zero (i := p - m) (by rw [mem_Icc]; omega) ?_
  rw [← Nat.cast_add, Nat.add_sub_cancel' h2.le, CharP.cast_eq_zero]

lemma witt_subspace_ne_zero_lem_128 {n : ℕ} (hpn : p = 2 * n + 1) : (prodZmodDef_2 K n).eval 0 ≠ 0 := by
  rw [prod_mem_lem_314, prod_ne_zero_iff]
  intro j hj
  rw [mem_Icc] at hj
  rw [zero_add, ne_eq, CharP.cast_eq_zero_iff K p]
  intro hd
  have := Nat.le_of_dvd (by omega) hd
  omega

lemma coeff_nat_deg_le_lem_96 (n N : ℕ) (s : Finset ℕ) (hs : ∀ k ∈ s, k ≤ N) : (IsCoeffSumLePred K n s).natDegree ≤ N :=
  natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_C_mul_X_pow_le _ _).trans (hs k hk)

lemma coeff_ne_zero_lem_6 (n : ℕ) (s : Finset ℕ) : (IsCoeffSumLePred K n s).coeff 0 = if 0 ∈ s then wittSubspaceDef_938 n s 0 else 0 := by
  simp only [IsCoeffSumLePred, finset_sum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]

lemma witt_subspace_ne_zero_lem_158 (s : Finset ℕ) (m : ℕ) (hs : ∀ k ∈ s, k < m ∧ m < k + p) :
    (Lagrange.nodal s (fun k : ℕ => (k : K))).eval (m : K) ≠ 0 :=
  Lagrange.eval_nodal_not_at_node fun k hk => witt_subspace_ne_lem_48 (K := K) p (hs k hk).1 (hs k hk).2

theorem nat_deg_exists_lem_18 {n : ℕ} (hpn : p = 2 * n + 1) : ∃ (b a r : Fin 2 → K[X]) (κ : K), κ ≠ 0 ∧
    (∀ i : Fin 2, (b i).natDegree ≤ n + i ∧ (a i).natDegree ≤ n + i ∧ (r i).natDegree ≤ n + i ∧
      b i * IsCoeffSumLtPred2 p = a i + X ^ p * r i) ∧
    b 1 * a 0 - b 0 * a 1 = C κ * X ^ p := by
  have hn : 1 ≤ n := by have := hp.out.two_le; omega
  set s0 : Finset ℕ := range (n + 1)
  set s1 : Finset ℕ := Icc 1 (n + 1)
  set matrix_linear_eq_lem_4104 := IsCoeffSumLePred K n s0
  set mvpoly_poly_eq_lem_1986 := IsCoeffSumLePred K n s1
  have polynomial_rings_eq_lem_496 : matrix_linear_eq_lem_4104.natDegree ≤ n := coeff_nat_deg_le_lem_96 n n s0 fun k hk => by
    simp only [s0, mem_range] at hk; omega
  have hb1 : mvpoly_poly_eq_lem_1986.natDegree ≤ n + 1 := coeff_nat_deg_le_lem_96 n (n + 1) s1 fun k hk => by
    simp only [s1, mem_Icc] at hk; omega
  have hl := coeff_nat_deg_le_lem_6 (K := K) p
  have h_lt_hyp_1936 : ∀ k ∈ s0, k < p := fun k hk => by simp only [s0, mem_range] at hk; omega
  have h_lt_hyp_210 : ∀ k ∈ s1, k < p := fun k hk => by simp only [s1, mem_Icc] at hk; omega
  have hc0 : n < s0.card := by simp [s0]
  have hc1 : n < s1.card := by simp [s1]
  have norm_eq_zero_lem_40 : ∀ m, n < m → m < p → (matrix_linear_eq_lem_4104 * IsCoeffSumLtPred2 p).coeff m = 0 := by
    intro m h1 h2
    have hs : ∀ k ∈ s0, k < m ∧ m < k + p := fun k hk => by simp only [s0, mem_range] at hk; omega
    have key := coeff_eq_of_card_lem (K := K) p n s0 m h_lt_hyp_1936 hc0 hs
    rw [witt_subspace_eq_zero_lem_68 p hpn h1 h2] at key
    exact (mul_eq_zero.mp key).resolve_left (witt_subspace_ne_zero_lem_158 p s0 m hs)
  have h_lt_hyp_1662 : ∀ m, n + 1 < m → m < p → (mvpoly_poly_eq_lem_1986 * IsCoeffSumLtPred2 p).coeff m = 0 := by
    intro m h1 h2
    have hs : ∀ k ∈ s1, k < m ∧ m < k + p := fun k hk => by simp only [s1, mem_Icc] at hk; omega
    have key := coeff_eq_of_card_lem (K := K) p n s1 m h_lt_hyp_210 hc1 hs
    rw [witt_subspace_eq_zero_lem_68 p hpn (by omega) h2] at key
    exact (mul_eq_zero.mp key).resolve_left (witt_subspace_ne_zero_lem_158 p s1 m hs)
  have h_coeff_ne_zero_hyp : (mvpoly_poly_eq_lem_1986 * IsCoeffSumLtPred2 p).coeff p ≠ 0 := by
    have hs : ∀ k ∈ s1, k < p ∧ p < k + p := fun k hk => by simp only [s1, mem_Icc] at hk; omega
    have key := coeff_eq_of_card_lem (K := K) p n s1 p h_lt_hyp_210 hc1 hs
    rw [CharP.cast_eq_zero] at key
    intro h0
    rw [h0, mul_zero] at key
    exact witt_subspace_ne_zero_lem_128 p hpn key.symm
  have e0 := witt_subspace_eq_of_coeff_nat_deg_lem (matrix_linear_eq_lem_4104 * IsCoeffSumLtPred2 p) (show n < p by omega)
    ((natDegree_mul_le).trans (by omega)) norm_eq_zero_lem_40
  have e1 := witt_subspace_eq_of_coeff_nat_deg_lem (mvpoly_poly_eq_lem_1986 * IsCoeffSumLtPred2 p) (show n + 1 < p by omega)
    ((natDegree_mul_le).trans (by omega)) h_lt_hyp_1662
  set a0 := low (matrix_linear_eq_lem_4104 * IsCoeffSumLtPred2 p) n
  set abelianHeightsDef_526 := high p (matrix_linear_eq_lem_4104 * IsCoeffSumLtPred2 p) n
  set a1 := low (mvpoly_poly_eq_lem_1986 * IsCoeffSumLtPred2 p) (n + 1)
  set r1 := high p (mvpoly_poly_eq_lem_1986 * IsCoeffSumLtPred2 p) (n + 1)
  set g := matrix_linear_eq_lem_4104 * r1 - mvpoly_poly_eq_lem_1986 * abelianHeightsDef_526
  have diff_det_eq_of_matrix_lem_6 : mvpoly_poly_eq_lem_1986 * a0 - matrix_linear_eq_lem_4104 * a1 = X ^ p * g := by
    simp only [g]; linear_combination (-mvpoly_poly_eq_lem_1986) * e0 + matrix_linear_eq_lem_4104 * e1
  have IsPolyCoeffNatDegLePred6 : (mvpoly_poly_eq_lem_1986 * a0 - matrix_linear_eq_lem_4104 * a1).natDegree ≤ p := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by have : a0.natDegree ≤ n := nat_deg_le_lem_88 _ _; omega)
    · exact natDegree_mul_le.trans (by have : a1.natDegree ≤ n + 1 := nat_deg_le_lem_88 _ _; omega)
  have hg : g = C (g.coeff 0) := by
    by_cases hg0 : g = 0
    · rw [hg0]; simp
    · apply eq_C_of_natDegree_eq_zero
      rw [diff_det_eq_of_matrix_lem_6, natDegree_mul (pow_ne_zero _ X_ne_zero) hg0, natDegree_X_pow] at IsPolyCoeffNatDegLePred6
      omega
  have hκ : g.coeff 0 ≠ 0 := by
    have h_coeff_hyp_44 : mvpoly_poly_eq_lem_1986.coeff 0 = 0 := by rw [coeff_ne_zero_lem_6]; simp [s1]
    have h_coeff_ne_zero_hyp_20 : matrix_linear_eq_lem_4104.coeff 0 ≠ 0 := by
      rw [coeff_ne_zero_lem_6, if_pos (by simp [s0]), wittSubspaceDef_938]
      refine mul_ne_zero (Lagrange.nodalWeight_ne_zero (witt_subspace_eq_lem_2788 p s0 h_lt_hyp_1936) (by simp [s0])) ?_
      simpa using witt_subspace_ne_zero_lem_128 (K := K) p hpn
    have h_le_hyp_8432 : r1.coeff 0 = (mvpoly_poly_eq_lem_1986 * IsCoeffSumLtPred2 p).coeff p := by
      simp only [r1, high, finset_sum_coeff, coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq]; simp
    simp only [g, coeff_sub, mul_coeff_zero, h_coeff_hyp_44, zero_mul, sub_zero, h_le_hyp_8432]
    exact mul_ne_zero h_coeff_ne_zero_hyp_20 h_coeff_ne_zero_hyp
  refine ⟨![matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986], ![a0, a1], ![abelianHeightsDef_526, r1], g.coeff 0, hκ, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨polynomial_rings_eq_lem_496, nat_deg_le_lem_88 _ _, coeff_nat_deg_eq_zero_lem_10 _ _ _, e0⟩
    · exact ⟨hb1, nat_deg_le_lem_88 _ _, coeff_nat_deg_eq_zero_lem_10 _ _ _, e1⟩
  · show mvpoly_poly_eq_lem_1986 * a0 - matrix_linear_eq_lem_4104 * a1 = C (g.coeff 0) * X ^ p
    rw [diff_det_eq_of_matrix_lem_6, mul_comm]
    exact congrArg (· * X ^ p) hg

end CharP

lemma mvpoly_poly_nat_deg_le_lem_4 (f : K[X]) : (f.comp (X + 1)).natDegree ≤ f.natDegree := by
  refine natDegree_comp_le.trans ?_
  rw [show (X + 1 : K[X]) = X + C 1 by simp, natDegree_X_add_C, mul_one]

lemma mvpoly_poly_eq_lem_1746 (p : ℕ) :
    ((X + 1 : K[X]) ^ p).homogenize p = (MvPolynomial.X 0 + MvPolynomial.X 1) ^ p := by
  apply homogenize_eq_of_isHomogeneous
  · simpa using ((MvPolynomial.isHomogeneous_X K (0 : Fin 2)).add
      (MvPolynomial.isHomogeneous_X K (1 : Fin 2))).pow p
  · simp

lemma witt_subspace_lt_of_prime_lem_6 (p : ℕ) [hp : Fact p.Prime] [CharP K p] :
    ∀ j, j < p → (((p - 1).choose j : ℕ) : K) = (-1) ^ j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 : ((p.choose (j + 1) : ℕ) : K) = 0 := by
      rw [CharP.cast_eq_zero_iff K p]
      exact hp.out.dvd_choose_self (by omega) hj
    have h2 : p.choose (j + 1) = (p - 1).choose j + (p - 1).choose (j + 1) := by
      have := Nat.choose_succ_succ' (p - 1) j
      rwa [Nat.sub_add_cancel hp.out.one_lt.le] at this
    rw [h2, Nat.cast_add] at h1
    rw [pow_succ, ← ih (by omega)]
    linear_combination h1

lemma witt_teichmuller_eq_of_prime_lem_2 (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    (p : ℤ) * ((WittVector.teichmuller p (X - 1 : ℤ[X]) + 1).coeff 1).coeff k =
      ((X - 1 : ℤ[X]) ^ p + 1 - X ^ p).coeff k := by
  set z := WittVector.teichmuller p (X - 1 : ℤ[X]) + 1
  have hg : WittVector.ghostComponent 1 z = (X - 1) ^ p + 1 := by
    simp [z, WittVector.ghostComponent_teichmuller]
  rw [WittVector.ghostComponent_apply, wittPolynomial_one] at hg
  have h0 : z.coeff 0 = X := by
    simp [z, WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero]
  simp only [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_pow, h0] at hg
  have h3 : (p : ℤ[X]) * z.coeff 1 = (X - 1) ^ p + 1 - X ^ p := by
    rw [← hg]; simp
  rw [← h3, show (p : ℤ[X]) = C (p : ℤ) by simp, coeff_C_mul]

lemma mvpoly_poly_eq_of_prime_lem_20 (hSC : WittSubspaceNs846) (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    MvPolynomial.aeval ![(X - 1 : (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)[X]), 1] (sumDef_32 p) = IsCoeffSumLtPred2 p := by
  have matrix_linear_le_lem_250 := ((hSC p hp2).2 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)[X] (WittVector.teichmuller p (X - 1)) 1).1
  have t1 : (WittVector.teichmuller p (X - 1 : (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)[X])).coeff 1 = 0 := by
    apply WittVector.teichmuller_coeff_pos; norm_num
  have t2 : (1 : WittVector p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)[X]).coeff 1 = 0 := by
    apply WittVector.one_coeff_eq_of_pos; norm_num
  rw [t1, t2, WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero, zero_add, zero_add] at matrix_linear_le_lem_250
  rw [← matrix_linear_le_lem_250]
  have mvpoly_poly_coeff_eq_lem_106 : WittVector.map (Polynomial.mapRingHom (Int.castRingHom (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)))
      (WittVector.teichmuller p (X - 1 : ℤ[X]) + 1) = WittVector.teichmuller p (X - 1) + 1 := by
    simp [WittVector.map_teichmuller]
  rw [← mvpoly_poly_coeff_eq_lem_106, WittVector.map_coeff]
  ext k
  simp only [Polynomial.coe_mapRingHom, Polynomial.coeff_map, eq_intCast]
  set abs_mem_lem_412 := ((WittVector.teichmuller p (X - 1 : ℤ[X]) + 1).coeff 1).coeff k
  have hk := witt_teichmuller_eq_of_prime_lem_2 p k
  have hc : ((X - 1 : ℤ[X]) ^ p).coeff k = (-1) ^ (p - k) * (p.choose k : ℤ) := by
    rw [show (X - 1 : ℤ[X]) = X + C (-1) by simp [sub_eq_add_neg], coeff_X_add_C_pow]
  rw [coeff_sub, coeff_add, hc, coeff_one, coeff_X_pow] at hk
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  rw [coeff_lt_lem_32]
  split_ifs with h
  · obtain ⟨q, hq⟩ := hp.out.dvd_choose_self (show k ≠ 0 by omega) h.2
    have hz : abs_mem_lem_412 = (-1) ^ (p - k) * q := by
      rw [if_neg (by omega), if_neg (by omega), hq] at hk
      apply mul_left_cancel₀ hpz
      push_cast at hk ⊢
      linear_combination hk
    have norm_le_lem_540 : (p - 1).choose (k - 1) = q * k := by
      have := Nat.add_one_mul_choose_eq (p - 1) (k - 1)
      rw [Nat.sub_add_cancel hp.out.one_lt.le, Nat.sub_add_cancel (by omega : 1 ≤ k), hq] at this
      exact Nat.eq_of_mul_eq_mul_left hp.out.pos (by rw [this]; ring)
    have h1 := witt_subspace_lt_of_prime_lem_6 (K := PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) p (k - 1) (by omega)
    rw [norm_le_lem_540] at h1
    push_cast at h1
    apply eq_inv_of_mul_eq_one_left
    rw [hz]
    push_cast
    have h4 : ((-1 : PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) ^ (p - k)) * (-1) ^ (k - 1) = 1 := by
      rw [← pow_add, show p - k + (k - 1) = p - 1 by omega]
      exact (Nat.Odd.sub_odd hodd odd_one).neg_one_pow
    linear_combination ((-1 : PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) ^ (p - k)) * h1 + h4
  · have hz : abs_mem_lem_412 = 0 := by
      refine (mul_eq_zero.mp ?_).resolve_left hpz
      rw [hk]
      by_cases h0 : k = 0
      · subst h0
        simp [hodd.neg_one_pow, hp.out.ne_zero.symm]
      · by_cases hkp : k = p
        · subst hkp; simp [h0]
        · have : p < k := by omega
          simp [h0, hkp, Nat.choose_eq_zero_of_lt this]
    simp [hz]

lemma mvpoly_poly_eq_lem_1964 (q : MvPolynomial (Fin 2) K) :
    (MvPolynomial.aeval ![(X - 1 : K[X]), 1] q).comp (X + 1) = MvPolynomial.aeval ![X, 1] q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [add_comp, hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, mul_comp, hf, MvPolynomial.aeval_X]
    fin_cases i <;> simp

lemma witt_subspace_eq_of_prime_lem_110 (hSC : WittSubspaceNs846) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    sumDef_32 p = ((IsCoeffSumLtPred2 p : (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)[X]).comp (X + 1)).homogenize p := by
  symm
  apply homogenize_eq_of_isHomogeneous ((hSC p hp2).1)
  rw [← mvpoly_poly_eq_of_prime_lem_20 hSC p hp2, mvpoly_poly_eq_lem_1964]

end WittSubspaceCharPNs2

open WittSubspaceCharPNs2 Polynomial in
theorem witt_subspace_exists_lem_12 : WittSubspaceCharPNs2 := by
  intro hSC p _ hp2
  obtain ⟨n, hpn⟩ : ∃ n, p = 2 * n + 1 :=
    ⟨p / 2, by have := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2; omega⟩
  obtain ⟨b, a, r, κ, hκ, h, diff_det_eq_of_matrix_lem_6⟩ := nat_deg_exists_lem_18 (K := PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) p hpn
  have hl : ((IsCoeffSumLtPred2 p : (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)[X]).comp (X + 1)).natDegree ≤ p :=
    (mvpoly_poly_nat_deg_le_lem_4 _).trans (coeff_nat_deg_le_lem_6 p)
  have hX : ((X + 1 : (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)[X]) ^ p).natDegree ≤ p :=
    natDegree_pow_le.trans (by rw [show (X + 1 : (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)[X]) = X + C 1 by simp,
      natDegree_X_add_C, mul_one])
  refine ⟨fun i => ((b i).comp (X + 1)).homogenize (n + i),
    fun i => ((a i).comp (X + 1)).homogenize (n + i), κ, hκ, fun i => ⟨?_, ?_⟩, ?_⟩
  · have := i.isLt
    exact ⟨n + i, isHomogeneous_homogenize _, isHomogeneous_homogenize _, by omega, by omega⟩
  · obtain ⟨hb, ha, hr, e⟩ := h i
    have e' : (b i).comp (X + 1) * (IsCoeffSumLtPred2 p).comp (X + 1) =
        (a i).comp (X + 1) + (X + 1) ^ p * (r i).comp (X + 1) := by
      have h2 : (b i * IsCoeffSumLtPred2 p).comp (X + 1) = (a i + X ^ p * r i).comp (X + 1) := by rw [e]
      rwa [mul_comp, add_comp, mul_comp, X_pow_comp] at h2
    rw [witt_subspace_eq_of_prime_lem_110 hSC p hp2]
    refine ⟨-((r i).comp (X + 1)).homogenize (n + i), ?_⟩
    rw [← homogenize_one, ← homogenize_mul _ _ (by simp) ((mvpoly_poly_nat_deg_le_lem_4 _).trans ha),
      ← homogenize_mul _ _ ((mvpoly_poly_nat_deg_le_lem_4 _).trans hb) hl, add_comm (n + (i : ℕ)) p,
      ← homogenize_sub, ← mvpoly_poly_eq_lem_1746, mul_neg, ← homogenize_mul _ _ hX
        ((mvpoly_poly_nat_deg_le_lem_4 _).trans hr), ← homogenize_neg]
    congr 1
    linear_combination (-1 : (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)[X]) * e'
  · obtain ⟨polynomial_rings_eq_lem_496, ha0, -, -⟩ := h 0
    obtain ⟨hb1, polynomial_rings_lt_lem_106, -, -⟩ := h 1
    simp only [Fin.val_zero, Fin.val_one, add_zero] at polynomial_rings_eq_lem_496 ha0 hb1 polynomial_rings_lt_lem_106 ⊢
    rw [← homogenize_mul _ _ ((mvpoly_poly_nat_deg_le_lem_4 _).trans hb1)
        ((mvpoly_poly_nat_deg_le_lem_4 _).trans ha0),
      ← homogenize_mul _ _ ((mvpoly_poly_nat_deg_le_lem_4 _).trans polynomial_rings_eq_lem_496)
        ((mvpoly_poly_nat_deg_le_lem_4 _).trans polynomial_rings_lt_lem_106),
      show n + 1 + n = p by omega, show n + (n + 1) = p by omega, ← homogenize_sub,
      ← mvpoly_poly_eq_lem_1746, ← homogenize_C_mul]
    congr 1
    have h2 : (b 1 * a 0 - b 0 * a 1).comp (X + 1) = (C κ * X ^ p).comp (X + 1) := by rw [diff_det_eq_of_matrix_lem_6]
    rwa [sub_comp, mul_comp, mul_comp, mul_comp, C_comp, X_pow_comp] at h2

end Arithmetic2.Flat.CoreArithmeticNs6
