import Proofs.CoreArithmetic.PolynomialRingsNs50WittSubspaceNs56
import Proofs.MatrixLinear.BaseChangeMatrixLinear54
import Proofs.MatrixLinear.MatrixLinearNs2618SuppCoeffEq

noncomputable section

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus.PolynomialRingsNs1078

open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

def sumDef_536 (C : CoreArithmeticNs2430 R g) {N : ℕ} (t : Fin (4 * g + 1) → Fin (N + 1)) : R⸨X⸩ :=
  C.f (4 * g + 1) + ∑ j, ((t j : ℕ) : R) • C.f j

def sumDef_198 (C : CoreArithmeticNs2430 R g) {N : ℕ} (u : Fin (4 * g) → Fin (N + 1)) : R⸨X⸩ :=
  C.f (4 * g) + ∑ j, ((u j : ℕ) : R) • C.f j

private theorem artin_galois_mem_lem_482 (C : CoreArithmeticNs2430 R g) (j : ℕ) : C.f j ∈ C.ring := Algebra.subset_adjoin ⟨j, rfl⟩

theorem polynomial_rings_mem_lem_130 {C : CoreArithmeticNs2430 R g} {N : ℕ} (t : Fin (4 * g + 1) → Fin (N + 1)) : sumDef_536 C t ∈ C.ring :=
  C.ring.add_mem (artin_galois_mem_lem_482 C _) (C.ring.sum_mem fun _ _ => core_arithmetic_mem_lem_1086 _ _ (artin_galois_mem_lem_482 C _))

theorem coeff_sum_eq_zero_lem_22 {C : CoreArithmeticNs2430 R g} {N : ℕ} (u : Fin (4 * g) → Fin (N + 1)) : sumDef_198 C u ∈ C.ring :=
  C.ring.add_mem (artin_galois_mem_lem_482 C _) (C.ring.sum_mem fun _ _ => core_arithmetic_mem_lem_1086 _ _ (artin_galois_mem_lem_482 C _))

private theorem sum_prop_lem_64 {k : ℕ} {ι : Type} (s : Finset ι) (c : ι → R) (h : ι → R⸨X⸩) {x : R⸨X⸩}
    (hx : CoreArithmeticEchelonNs2 k x) (hh : ∀ i ∈ s, ∀ n ≤ -(k : ℤ), (h i).coeff n = 0) :
    CoreArithmeticEchelonNs2 k (x + ∑ i ∈ s, c i • h i) := by
  have key : ∀ n ≤ -(k : ℤ), (∑ i ∈ s, c i • h i).coeff n = 0 := by
    intro n hn
    rw [HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun i hi => by rw [HahnSeries.coeff_smul, hh i hi n hn, smul_zero]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_add, hx.1, key _ le_rfl, add_zero]
  · rw [HahnSeries.coeff_add, hx.2 n hn, key _ hn.le, add_zero]

private theorem coeff_eq_zero_lem_260 {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) {j k : ℕ} (hk : 2 * g ≤ k) (hjk : j < k) :
    ∀ n ≤ -(k : ℤ), (C.f j).coeff n = 0 := by
  intro n hn
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, n = -(l : ℤ) := ⟨(-n).toNat, by omega⟩
  rw [MatrixLinearNs2618.coeff_eq_lem_162 hC (MatrixLinearNs2618.coeff_eq_lem_112 hC (by omega))]
  split_ifs with h
  · omega
  · rfl

theorem polynomial_rings_prop_lem_1852 {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) {N : ℕ} (t : Fin (4 * g + 1) → Fin (N + 1)) :
    CoreArithmeticEchelonNs2 (4 * g + 1) (sumDef_536 C t) :=
  sum_prop_lem_64 _ _ (fun j : Fin (4 * g + 1) => C.f j) (MatrixLinearNs2618.combinatorics_graph_eq_lem_5658 hC (by omega))
    fun j _ => coeff_eq_zero_lem_260 hC (by omega) j.2

theorem polynomial_rings_prop_lem_1296 {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) {N : ℕ} (u : Fin (4 * g) → Fin (N + 1)) :
    CoreArithmeticEchelonNs2 (4 * g) (sumDef_198 C u) :=
  sum_prop_lem_64 _ _ (fun j : Fin (4 * g) => C.f j) (MatrixLinearNs2618.combinatorics_graph_eq_lem_5658 hC (by omega))
    fun j _ => coeff_eq_zero_lem_260 hC (by omega) j.2

theorem polynomial_rings_eq_lem_3454 {R' : Type} [CommRing R'] (ρ : R →+* R') (C : CoreArithmeticNs2430 R g) {N : ℕ}
    (t : Fin (4 * g + 1) → Fin (N + 1)) : (sumDef_536 C t).map ρ = sumDef_536 (C.map ρ) t := by
  rw [← BaseChange.matrix_linear_eq_lem_210, sumDef_536, sumDef_536, map_add, map_sum]
  simp only [BaseChange.matrix_linear_eq_lem_210, BaseChange.matrix_linear_eq_lem_216, map_natCast]
  rfl

theorem polynomial_rings_eq_lem_2216 {R' : Type} [CommRing R'] (ρ : R →+* R') (C : CoreArithmeticNs2430 R g) {N : ℕ}
    (u : Fin (4 * g) → Fin (N + 1)) : (sumDef_198 C u).map ρ = sumDef_198 (C.map ρ) u := by
  rw [← BaseChange.matrix_linear_eq_lem_210, sumDef_198, sumDef_198, map_add, map_sum]
  simp only [BaseChange.matrix_linear_eq_lem_210, BaseChange.matrix_linear_eq_lem_216, map_natCast]
  rfl

theorem mvpoly_poly_eq_lem_1952 {R' : Type} [CommRing R'] (ρ : R →+* R') (P : MvPolynomial (Fin 2) R) (y z : R⸨X⸩) :
    (MvPolynomial.aeval ![y, z] P).map ρ = MvPolynomial.aeval ![y.map ρ, z.map ρ] (MvPolynomial.map ρ P) := by
  have h : (BaseChange.matrixLinearDef_54 ρ).comp (MvPolynomial.aeval ![y, z]).toRingHom =
      (MvPolynomial.aeval ![y.map ρ, z.map ρ]).toRingHom.comp (MvPolynomial.map ρ) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [BaseChange.matrix_linear_eq_lem_210, matrix_linear_le_lem_1900, BaseChange.deriv_coeff_lt_lem_10]
    · intro i
      fin_cases i <;> simp [BaseChange.matrix_linear_eq_lem_210]
  exact RingHom.congr_fun h P

theorem mvpoly_poly_prop_lem_234 {R' : Type} [CommRing R'] (ρ : R →+* R') {a b : ℕ} {y z : R⸨X⸩}
    {F : MvPolynomial (Fin 2) R} (hF : IsMvpolyPolySuppEqZeroPred a b y z F) :
    IsMvpolyPolySuppEqZeroPred a b (y.map ρ) (z.map ρ) (MvPolynomial.map ρ F) := by
  refine ⟨?_, fun m hm => hF.2 m ?_⟩
  · rw [← mvpoly_poly_eq_lem_1952, hF.1]
    ext n
    simp
  · have : MvPolynomial.map ρ F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b =
        MvPolynomial.map ρ (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b) := by simp
    rw [this] at hm
    exact MvPolynomial.support_map_subset _ _ hm


private theorem coeff_abs_eq_lem_8 {a : ℕ} {y : R⸨X⸩} (hy : CoreArithmeticEchelonNs2 a y) (p : ℕ) : CoreArithmeticEchelonNs2 (p * a) (y ^ p) := by
  induction p with
  | zero =>
    refine ⟨by simp [HahnSeries.coeff_one], fun n hn => ?_⟩
    rw [pow_zero, HahnSeries.coeff_one]
    split_ifs <;> first | rfl | omega
  | succ p ih =>
    rw [pow_succ, show (p + 1) * a = p * a + a by ring]
    exact MatrixLinearNs2618.core_arithmetic_prop_lem_2280 ih hy

private theorem mvpoly_poly_coeff_eq_zero_lem_40 {a b W : ℕ} {y z : R⸨X⸩} (hy : CoreArithmeticEchelonNs2 a y) (hz : CoreArithmeticEchelonNs2 b z)
    (Q : MvPolynomial (Fin 2) R) (hQ : ∀ m ∈ Q.support, m 0 * a + m 1 * b < W) :
    ∀ n ≤ -(W : ℤ), (MvPolynomial.aeval ![y, z] Q).coeff n = 0 := by
  intro n hn
  conv_lhs => rw [Q.as_sum, map_sum]
  rw [HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hw := hQ m hm
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [matrix_linear_le_lem_1900, HahnSeries.single_zero_mul_eq_smul, HahnSeries.coeff_smul,
    (MatrixLinearNs2618.core_arithmetic_prop_lem_2280 (coeff_abs_eq_lem_8 hy (m 0)) (coeff_abs_eq_lem_8 hz (m 1))).2 n (by push_cast; omega),
    smul_zero]

theorem mvpoly_poly_deriv_prop_lem {a b : ℕ} {y z : R⸨X⸩} {F : MvPolynomial (Fin 2) R} (ha : 0 < a)
    (hu : IsUnit (a : R)) (hy : CoreArithmeticEchelonNs2 a y) (hz : CoreArithmeticEchelonNs2 b z) (hF : IsMvpolyPolySuppEqZeroPred a b y z F) :
    CoreArithmeticEchelonNs2 ((a - 1) * b) ((↑hu.unit⁻¹ : R) • MvPolynomial.aeval ![y, z] (MvPolynomial.pderiv 1 F)) := by
  classical
  set G := F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b with hG
  have hFG : F = G + MvPolynomial.X 1 ^ a - MvPolynomial.X 0 ^ b := by rw [hG]; ring
  have h_le_hyp_6002 : ∀ n ≤ -(((a - 1) * b : ℕ) : ℤ),
      (MvPolynomial.aeval ![y, z] (MvPolynomial.pderiv 1 G)).coeff n = 0 := by
    intro n hn
    conv_lhs => rw [G.as_sum, map_sum, map_sum]
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hw := hF.2 m hm
    rw [MvPolynomial.pderiv_monomial]
    by_cases h1 : m 1 = 0
    · simp [h1]
    refine mvpoly_poly_coeff_eq_zero_lem_40 hy hz _ (fun m' hm' => ?_) n hn
    rw [MvPolynomial.support_monomial] at hm'
    split_ifs at hm'
    · simp at hm'
    rw [Finset.mem_singleton] at hm'
    subst hm'
    have h0 : (m - Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 = m 0 := by simp
    have h_eq_hyp_8490 : (m - Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 1 = m 1 - 1 := by simp
    rw [h0, h_eq_hyp_8490]
    have e1 : (m 1 - 1) * b + b = m 1 * b := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h1)]
    have e2 : (a - 1) * b + b = a * b := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel ha]
    have := hw
    generalize (m 1 - 1) * b = P at e1 ⊢
    generalize (a - 1) * b = Q at e2 ⊢
    generalize m 1 * b = P' at e1 this
    generalize a * b = Q' at e2 this
    omega
  have hpd : MvPolynomial.pderiv 1 F = MvPolynomial.pderiv 1 G + a • MvPolynomial.X 1 ^ (a - 1) := by
    rw [hFG, map_sub, map_add, Derivation.leibniz_pow, Derivation.leibniz_pow, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    simp
  have hza := coeff_abs_eq_lem_8 hz (a - 1)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : MvPolynomial.aeval ![y, z] (MvPolynomial.pderiv 1 F) =
      MvPolynomial.aeval ![y, z] (MvPolynomial.pderiv 1 G) + a • z ^ (a - 1) := by
    rw [hpd, map_add, map_nsmul, map_pow, MvPolynomial.aeval_X]
    simp
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_smul, matrix_linear_eq_of_mvpoly_poly_lem_12, HahnSeries.coeff_add, h_le_hyp_6002 _ le_rfl, HahnSeries.coeff_nsmul, Pi.smul_apply, hza.1,
      zero_add, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact hu.val_inv_mul
  · rw [HahnSeries.coeff_smul, matrix_linear_eq_of_mvpoly_poly_lem_12, HahnSeries.coeff_add, h_le_hyp_6002 _ hn.le, HahnSeries.coeff_nsmul, Pi.smul_apply, hza.2 n hn]
    simp

end Arithmetic2.MilnorWood.Genus.PolynomialRingsNs1078
