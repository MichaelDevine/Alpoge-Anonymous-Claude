import Mathlib
import Proofs.AbelianHeights.XMvpolyPolyStruct20
import Proofs.AbelianHeights.PolynomialRingsNs188AbsAbelianHeightsEq
import Proofs.PolynomialRings.GCoeffSumMem
import Proofs.PolynomialRings.GPolynomialRingsNs612
import Proofs.PolynomialRings.PolynomialRingsNs188SuppCoeffSum
import Proofs.MatrixLinear.EMatrixLinearEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.X.PolynomialRingsNs188

open MvPolynomial NumberField IsDedekindDomain AbelianHeightsNs446.G AbelianHeightsNs446.E

noncomputable section

section Num

theorem polynomial_rings_le_lem_908 {δ a b e : ℕ} (hδ : 2 ≤ δ) (ha : a < e) (hb : b < e) : δ ^ a + δ ^ b ≤ δ ^ e := by
  have h1 : δ ^ a ≤ δ ^ (e - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : δ ^ b ≤ δ ^ (e - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have : δ ^ e = δ * δ ^ (e - 1) := by rw [← pow_succ']; congr 1; omega
  calc δ ^ a + δ ^ b ≤ δ ^ (e - 1) + δ ^ (e - 1) := Nat.add_le_add h1 h2
    _ = 2 * δ ^ (e - 1) := by ring
    _ ≤ δ * δ ^ (e - 1) := Nat.mul_le_mul_right _ hδ
    _ = δ ^ e := this.symm

theorem polynomial_rings_le_lem_4 {δ x y a b e : ℕ} (hδ : 2 ≤ δ) (hx : x ≤ 2 ^ δ ^ a) (hy : y ≤ 2 ^ δ ^ b) (ha : a < e)
    (hb : b < e) : x * y ≤ 2 ^ δ ^ e :=
  calc x * y ≤ 2 ^ δ ^ a * 2 ^ δ ^ b := Nat.mul_le_mul hx hy
    _ = 2 ^ (δ ^ a + δ ^ b) := (pow_add _ _ _).symm
    _ ≤ 2 ^ δ ^ e := Nat.pow_le_pow_right (by norm_num) (polynomial_rings_le_lem_908 hδ ha hb)

theorem polynomial_rings_le_lem_728 {δ x a e : ℕ} (hδ : 1 ≤ δ) (hx : x ≤ 2 ^ δ ^ a) (h : a ≤ e) : x ≤ 2 ^ δ ^ e :=
  hx.trans (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right hδ h))

theorem polynomial_rings_le_lem_990 {δ x y a b e : ℕ} (hδ : 2 ≤ δ) (hx : x ≤ 2 ^ δ ^ a) (hy : y ≤ 2 ^ δ ^ b) (ha : a < e)
    (hb : b < e) : x + y ≤ 2 ^ δ ^ e := by
  have h1 := polynomial_rings_le_lem_728 (by omega) hx (show a ≤ e - 1 by omega)
  have h2 := polynomial_rings_le_lem_728 (by omega) hy (show b ≤ e - 1 by omega)
  calc x + y ≤ 2 ^ δ ^ (e - 1) * 2 ^ δ ^ 0 := by simp; omega
    _ ≤ _ := polynomial_rings_le_lem_4 hδ le_rfl le_rfl (by omega) (by omega)

theorem polynomial_rings_le_lem_446 {δ x k a b e : ℕ} (hδ : 1 ≤ δ) (hx : x ≤ 2 ^ δ ^ a) (hk : k ≤ δ ^ b) (h : a + b ≤ e) :
    x ^ k ≤ 2 ^ δ ^ e :=
  calc x ^ k ≤ (2 ^ δ ^ a) ^ k := Nat.pow_le_pow_left hx k
    _ = 2 ^ (δ ^ a * k) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (δ ^ a * δ ^ b) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul le_rfl hk)
    _ = 2 ^ δ ^ (a + b) := by rw [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right hδ h)

theorem polynomial_rings_le_lem_1818 {δ x a : ℕ} (hx : x ≤ δ ^ a) : x ≤ 2 ^ δ ^ a :=
  hx.trans Nat.lt_two_pow_self.le

theorem polynomial_rings_le_lem_1064 {δ n a : ℕ} (hδ : 1 ≤ δ) (hn : n ≤ δ ^ a) : n.factorial ≤ 2 ^ δ ^ (2 * a) :=
  (Nat.factorial_le_pow n).trans (polynomial_rings_le_lem_446 hδ (polynomial_rings_le_lem_1818 hn) hn (by omega))

theorem core_arithmetic_le_lem_104 (δ K : ℕ) (hδ : 1024 ≤ δ) (hK1 : 1 ≤ K) (hK : K ≤ δ) :
    K * (10 * (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1)) ≤ δ ^ 673 ∧
    10 * (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1) + δ ^ 63 * (K * (10 * (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1))) + 1 ≤
      (20 * δ ^ 63 * K) * (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1) ∧
    10 * K * δ ^ 86 * (20 * δ ^ 63 * K) ^ 8 < δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1 ∧
    δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1 ≤ δ ^ 673 := by
  set A := 20 * δ ^ 63 * K with hA
  have core_arithmetic_eq_lem_3242 : 1 ≤ δ ^ 63 := Nat.one_le_pow _ _ (by omega)
  have hA1 : 20 * K ≤ A := by rw [hA]; nlinarith
  have combinatoricsGraphDef_90 : A ≤ 20 * δ ^ 64 := by rw [hA, pow_succ]; nlinarith
  have h_le_hyp_11598 : 20 ^ 10 ≤ δ ^ 5 := (show 20 ^ 10 ≤ 1024 ^ 5 by norm_num).trans (Nat.pow_le_pow_left hδ 5)
  have h_step_hyp_36170 : A ^ 9 ≤ 20 ^ 9 * δ ^ 576 := by
    calc A ^ 9 ≤ (20 * δ ^ 64) ^ 9 := Nat.pow_le_pow_left combinatoricsGraphDef_90 9
      _ = _ := by ring
  have hpos : 1 ≤ δ ^ 86 * A ^ 9 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hD1 : δ ^ 86 * A ^ 9 + 1 ≤ 2 * 20 ^ 9 * δ ^ 662 := by
    calc _ ≤ 2 * (δ ^ 86 * A ^ 9) := by omega
      _ ≤ 2 * (δ ^ 86 * (20 ^ 9 * δ ^ 576)) := by gcongr
      _ = _ := by ring
  have h_step_hyp_250 : δ ^ 662 * δ ^ 6 = δ ^ 668 := by rw [← pow_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc K * (10 * (δ ^ 86 * A ^ 9 + 1)) ≤ δ * (10 * (2 * 20 ^ 9 * δ ^ 662)) := by gcongr
      _ = 20 ^ 10 * δ ^ 663 := by ring
      _ ≤ δ ^ 5 * δ ^ 663 := by gcongr
      _ = δ ^ 668 := by rw [← pow_add]
      _ ≤ δ ^ 673 := Nat.pow_le_pow_right (by omega) (by omega)
  · have hX : 2 ≤ δ ^ 63 * K := by
      have : δ ≤ δ ^ 63 := Nat.le_self_pow (by norm_num) δ
      nlinarith
    set D := δ ^ 86 * A ^ 9 + 1 with h_step_hyp_8568
    have hD : 1 ≤ D := by omega
    have e2 : δ ^ 63 * (K * (10 * D)) = 10 * (δ ^ 63 * K * D) := by ring
    have matrix_linear_eq_lem_9940 : A * D = 20 * (δ ^ 63 * K * D) := by rw [hA]; ring
    have h4 : 2 * D ≤ δ ^ 63 * K * D := Nat.mul_le_mul_right D hX
    rw [e2, matrix_linear_eq_lem_9940]; omega
  · calc 10 * K * δ ^ 86 * A ^ 8 < A * δ ^ 86 * A ^ 8 + 1 := by
          have : 0 < δ ^ 86 * A ^ 8 := by positivity
          nlinarith
      _ = _ := by ring
  · calc _ ≤ 2 * 20 ^ 9 * δ ^ 662 := hD1
      _ ≤ 20 ^ 10 * δ ^ 662 := by gcongr; norm_num
      _ ≤ δ ^ 5 * δ ^ 662 := by gcongr
      _ = δ ^ 667 := by rw [← pow_add]
      _ ≤ δ ^ 673 := Nat.pow_le_pow_right (by omega) (by omega)

theorem polynomial_rings_lt_lem_274 (δ K z ρ : ℕ) (hδ : 1024 ≤ δ) (hK1 : 1 ≤ K) (hK : K ≤ δ) (hz2 : 2 ≤ z) (hz : z ≤ 10)
    (hρ : ρ ≤ δ ^ 86) :
    K * (10 * (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1)) * ρ *
      (10 * (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1) + δ ^ 63 * (K * (10 * (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1))) + 1) ^ (z - 2) <
      (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1) ^ z := by
  obtain ⟨-, h2, h3, -⟩ := core_arithmetic_le_lem_104 δ K hδ hK1 hK
  set A := 20 * δ ^ 63 * K
  set D1 := δ ^ 86 * A ^ 9 + 1
  have hA : 1 ≤ A := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hD : 0 < D1 := by positivity
  calc _ ≤ (10 * K * D1) * δ ^ 86 * (A * D1) ^ (z - 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul (le_of_eq (by ring)) hρ) (Nat.pow_le_pow_left h2 _)
    _ = (10 * K * δ ^ 86 * A ^ (z - 2)) * D1 ^ (z - 1) := by
        rw [mul_pow, show z - 1 = (z - 2) + 1 by omega, pow_succ]; ring
    _ ≤ (10 * K * δ ^ 86 * A ^ 8) * D1 ^ (z - 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hA (by omega)))
    _ < D1 * D1 ^ (z - 1) := Nat.mul_lt_mul_of_pos_right h3 (by positivity)
    _ = D1 ^ z := by rw [← pow_succ']; congr 1; omega

end Num

section CoreArithmeticNs502

theorem mvpoly_poly_supp_ne_zero_lem_4 (n : ℤ) (hn : n ≠ 0) (p : MvpolyPolyStruct20) : (C n * p).support = p.support := by
  ext m
  rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, coeff_C_mul]
  exact not_congr ⟨fun h => (mul_eq_zero.1 h).resolve_left hn, fun h => by rw [h, mul_zero]⟩

theorem tot_deg_ne_zero_lem_12 (n : ℤ) (hn : n ≠ 0) (p : MvpolyPolyStruct20) : (C n * p).totalDegree = p.totalDegree := by
  simp only [totalDegree, mvpoly_poly_supp_ne_zero_lem_4 n hn]

theorem coeff_tot_deg_le_lem (j : Fin 10) (n : ℤ) (hn : n ≠ 0) (p : MvpolyPolyStruct20) (h : CombinatoricsGraphNs888 j p) : CombinatoricsGraphNs888 j (C n * p) := by
  refine ⟨⟨by rw [vars_C_mul n hn]; exact h.1.1, ?_⟩, by rw [tot_deg_ne_zero_lem_12 n hn]; exact h.2⟩
  rw [tot_deg_ne_zero_lem_12 n hn, coeff_C_mul]; exact mul_ne_zero hn h.1.2

theorem tot_deg_le_of_mvpoly_poly_lem_334 (p : MvpolyPolyStruct20) (h : p.IsHomogeneous 1) : p.totalDegree ≤ 1 := by
  by_cases hp : p = 0
  · simp [hp]
  · exact (h.totalDegree hp).le

variable (j : Fin 10) (c : Fin 10 → ℕ) (b : ℕ) (hc : ∀ i, c i ≤ b)
include hc

theorem witt_subspace_mem_lem_628 (H : MvpolyPolyStruct20) : (bind₁ (wittSubspaceDef_454 j c) H).totalDegree = H.totalDegree :=
  (polynomial_rings_eq_lem_3948 10 j c b hc H).1

theorem tot_deg_le_lem_104 (H : MvpolyPolyStruct20) : (bind₁ (IsMvpolyPolyLtPred6 j c) H).totalDegree = H.totalDegree :=
  (polynomial_rings_eq_lem_3948 10 j c b hc H).2.1

theorem exp_eventually_lem_16 (H : MvpolyPolyStruct20) : mvpolyPolySuppDef_6 (bind₁ (wittSubspaceDef_454 j c) H) ≤ mvpolyPolySuppDef_6 H * (b + 1) ^ H.totalDegree :=
  (polynomial_rings_eq_lem_3948 10 j c b hc H).2.2.1

theorem tot_deg_le_lem_26 (H : MvpolyPolyStruct20) : mvpolyPolySuppDef_6 (bind₁ (IsMvpolyPolyLtPred6 j c) H) ≤ mvpolyPolySuppDef_6 H * (b + 1) ^ H.totalDegree :=
  (polynomial_rings_eq_lem_3948 10 j c b hc H).2.2.2.1

theorem polynomial_rings_eq_lem_5728 (H : MvpolyPolyStruct20) : bind₁ (wittSubspaceDef_454 j c) (bind₁ (IsMvpolyPolyLtPred6 j c) H) = H :=
  (polynomial_rings_eq_lem_3948 10 j c b hc H).2.2.2.2.1

theorem polynomial_rings_lt_lem_44 (H : MvpolyPolyStruct20) : bind₁ (IsMvpolyPolyLtPred6 j c) (bind₁ (wittSubspaceDef_454 j c) H) = H :=
  (polynomial_rings_eq_lem_3948 10 j c b hc H).2.2.2.2.2.1

theorem poly_eq_lem_190 (j' : Fin 10) (hj : j < j') (H : MvpolyPolyStruct20) (h : CombinatoricsGraphNs888 j' H) : CombinatoricsGraphNs888 j' (bind₁ (wittSubspaceDef_454 j c) H) :=
  ⟨((polynomial_rings_eq_lem_3948 10 j c b hc H).2.2.2.2.2.2 j' hj).1 h.1, by rw [witt_subspace_mem_lem_628 j c b hc]; exact h.2⟩

theorem polynomial_rings_prop_of_poly_lem_2 (P : Polynomial MvpolyPolyStruct20) {a b' : ℕ} (h : ArtinGaloisJoinNs P a b') :
    ArtinGaloisJoinNs (P.map (bind₁ (wittSubspaceDef_454 j c) : MvpolyPolyStruct20 →ₐ[ℤ] MvpolyPolyStruct20).toRingHom) a b' :=
  polynomial_rings_prop_of_poly_tot_deg_lem _ (fun p => (witt_subspace_mem_lem_628 j c b hc p).le) h

theorem polynomial_rings_le_of_poly_lem_10 (P : Polynomial MvpolyPolyStruct20) (D : ℕ) (h : ArtinGaloisJoinNs P D 0) :
    suppCoeffSumDef_2 (P.map (bind₁ (wittSubspaceDef_454 j c) : MvpolyPolyStruct20 →ₐ[ℤ] MvpolyPolyStruct20).toRingHom) ≤ suppCoeffSumDef_2 P * (b + 1) ^ D :=
  polynomial_rings_le_of_poly_coeff_lem_4 _ P D _ (fun a ha => (exp_eventually_lem_16 j c b hc a).trans
    (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right (by omega) ha))) (fun n => by simpa using h n)

theorem polynomial_rings_eq_lem_2028 {F : Type*} [Field F] (ξ : Fin 10 → F) (i : Fin 10) :
    aeval (fun i => aeval ξ (IsMvpolyPolyLtPred6 j c i)) (wittSubspaceDef_454 j c i) = ξ i := by
  rw [← aeval_bind₁ ξ (IsMvpolyPolyLtPred6 j c), show wittSubspaceDef_454 j c i = bind₁ (wittSubspaceDef_454 j c) (X i) by simp,
    polynomial_rings_lt_lem_44 j c b hc]
  simp

end CoreArithmeticNs502

theorem coeff_nat_deg_eq_of_poly_lem (lam : Fin 10 → MvpolyPolyStruct20) (μ T' c : ℕ) (N MatrixLinearNs2128 : Polynomial MvpolyPolyStruct20) (α β' : MvpolyPolyStruct20) :
    (polyPolyDef_4 lam μ T' c N MatrixLinearNs2128 α β').coeff 0 =
      C (((T' + μ).factorial ^ MatrixLinearNs2128.natDegree : ℕ) : ℤ) * (α * N.coeff 0 + β' * MatrixLinearNs2128.leadingCoeff) := by
  unfold polyPolyDef_4
  rw [Finset.sum_range_succ']
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, mul_pow,
    pow_zero, mul_one, Nat.sub_zero, Polynomial.coeff_C_zero, Polynomial.leadingCoeff]
  have h0 : ∀ (i : ℕ) (p : Polynomial MvpolyPolyStruct20), (Polynomial.X ^ (i + 1) * p).coeff 0 = 0 := fun i p => by
    rw [Polynomial.coeff_X_pow_mul', if_neg (by omega)]
  simp only [h0, mul_zero, Finset.sum_const_zero, zero_add]
  ring

end
end AbelianHeightsNs446.X.PolynomialRingsNs188
