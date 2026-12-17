import Mathlib
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation14
import Proofs.NumberField.NumberFieldMvpolyPolyEq
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq6
import Proofs.Derivation.DerivationMvpolyFinset5
import Proofs.NumberField.NumberFieldMvpolyPoly34
import Proofs.MvPolynomial.MvpolyRingHomAlgHom7

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.X.AuxNs669

open MvPolynomial NumberField IsDedekindDomain aux_sym_8266.G aux_sym_8266.E

noncomputable section

section Num

theorem aux_le_lem_4918 {δ a b e : ℕ} (hδ : 2 ≤ δ) (ha : a < e) (hb : b < e) : δ ^ a + δ ^ b ≤ δ ^ e := by
  have h1 : δ ^ a ≤ δ ^ (e - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : δ ^ b ≤ δ ^ (e - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have : δ ^ e = δ * δ ^ (e - 1) := by rw [← pow_succ']; congr 1; omega
  calc δ ^ a + δ ^ b ≤ δ ^ (e - 1) + δ ^ (e - 1) := Nat.add_le_add h1 h2
    _ = 2 * δ ^ (e - 1) := by ring
    _ ≤ δ * δ ^ (e - 1) := Nat.mul_le_mul_right _ hδ
    _ = δ ^ e := this.symm

theorem aux_decl_118 {δ x y a b e : ℕ} (hδ : 2 ≤ δ) (hx : x ≤ 2 ^ δ ^ a) (hy : y ≤ 2 ^ δ ^ b) (ha : a < e)
    (hb : b < e) : x * y ≤ 2 ^ δ ^ e :=
  calc x * y ≤ 2 ^ δ ^ a * 2 ^ δ ^ b := Nat.mul_le_mul hx hy
    _ = 2 ^ (δ ^ a + δ ^ b) := (pow_add _ _ _).symm
    _ ≤ 2 ^ δ ^ e := Nat.pow_le_pow_right (by norm_num) (aux_le_lem_4918 hδ ha hb)

theorem aux_le_lem_3966 {δ x a e : ℕ} (hδ : 1 ≤ δ) (hx : x ≤ 2 ^ δ ^ a) (h : a ≤ e) : x ≤ 2 ^ δ ^ e :=
  hx.trans (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right hδ h))

theorem aux_decl_728 {δ x y a b e : ℕ} (hδ : 2 ≤ δ) (hx : x ≤ 2 ^ δ ^ a) (hy : y ≤ 2 ^ δ ^ b) (ha : a < e)
    (hb : b < e) : x + y ≤ 2 ^ δ ^ e := by
  have h1 := aux_le_lem_3966 (by omega) hx (show a ≤ e - 1 by omega)
  have h2 := aux_le_lem_3966 (by omega) hy (show b ≤ e - 1 by omega)
  calc x + y ≤ 2 ^ δ ^ (e - 1) * 2 ^ δ ^ 0 := by simp; omega
    _ ≤ _ := aux_decl_118 hδ le_rfl le_rfl (by omega) (by omega)

theorem aux_lem_7976 {δ x k a b e : ℕ} (hδ : 1 ≤ δ) (hx : x ≤ 2 ^ δ ^ a) (hk : k ≤ δ ^ b) (h : a + b ≤ e) :
    x ^ k ≤ 2 ^ δ ^ e :=
  calc x ^ k ≤ (2 ^ δ ^ a) ^ k := Nat.pow_le_pow_left hx k
    _ = 2 ^ (δ ^ a * k) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (δ ^ a * δ ^ b) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul le_rfl hk)
    _ = 2 ^ δ ^ (a + b) := by rw [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right hδ h)

theorem aux_le_lem_9910 {δ x a : ℕ} (hx : x ≤ δ ^ a) : x ≤ 2 ^ δ ^ a :=
  hx.trans Nat.lt_two_pow_self.le

theorem aux_le_lem_5799 {δ n a : ℕ} (hδ : 1 ≤ δ) (hn : n ≤ δ ^ a) : n.factorial ≤ 2 ^ δ ^ (2 * a) :=
  (Nat.factorial_le_pow n).trans (aux_lem_7976 hδ (aux_le_lem_9910 hn) hn (by omega))

theorem aux_decl_373 (δ K : ℕ) (hδ : 1024 ≤ δ) (hK1 : 1 ≤ K) (hK : K ≤ δ) :
    K * (10 * (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1)) ≤ δ ^ 673 ∧
    10 * (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1) + δ ^ 63 * (K * (10 * (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1))) + 1 ≤
      (20 * δ ^ 63 * K) * (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1) ∧
    10 * K * δ ^ 86 * (20 * δ ^ 63 * K) ^ 8 < δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1 ∧
    δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1 ≤ δ ^ 673 := by
  set A := 20 * δ ^ 63 * K with hA
  have aux_sym_1538 : 1 ≤ δ ^ 63 := Nat.one_le_pow _ _ (by omega)
  have hA1 : 20 * K ≤ A := by rw [hA]; nlinarith
  have aux_sym_1012 : A ≤ 20 * δ ^ 64 := by rw [hA, pow_succ]; nlinarith
  have h_step_41701 : 20 ^ 10 ≤ δ ^ 5 := (show 20 ^ 10 ≤ 1024 ^ 5 by norm_num).trans (Nat.pow_le_pow_left hδ 5)
  have h_step_31903 : A ^ 9 ≤ 20 ^ 9 * δ ^ 576 := by
    calc A ^ 9 ≤ (20 * δ ^ 64) ^ 9 := Nat.pow_le_pow_left aux_sym_1012 9
      _ = _ := by ring
  have hpos : 1 ≤ δ ^ 86 * A ^ 9 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hD1 : δ ^ 86 * A ^ 9 + 1 ≤ 2 * 20 ^ 9 * δ ^ 662 := by
    calc _ ≤ 2 * (δ ^ 86 * A ^ 9) := by omega
      _ ≤ 2 * (δ ^ 86 * (20 ^ 9 * δ ^ 576)) := by gcongr
      _ = _ := by ring
  have h_step_194 : δ ^ 662 * δ ^ 6 = δ ^ 668 := by rw [← pow_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc K * (10 * (δ ^ 86 * A ^ 9 + 1)) ≤ δ * (10 * (2 * 20 ^ 9 * δ ^ 662)) := by gcongr
      _ = 20 ^ 10 * δ ^ 663 := by ring
      _ ≤ δ ^ 5 * δ ^ 663 := by gcongr
      _ = δ ^ 668 := by rw [← pow_add]
      _ ≤ δ ^ 673 := Nat.pow_le_pow_right (by omega) (by omega)
  · have hX : 2 ≤ δ ^ 63 * K := by
      have : δ ≤ δ ^ 63 := Nat.le_self_pow (by norm_num) δ
      nlinarith
    set D := δ ^ 86 * A ^ 9 + 1 with h_step_7547
    have hD : 1 ≤ D := by omega
    have e2 : δ ^ 63 * (K * (10 * D)) = 10 * (δ ^ 63 * K * D) := by ring
    have aux_sym_7858 : A * D = 20 * (δ ^ 63 * K * D) := by rw [hA]; ring
    have h4 : 2 * D ≤ δ ^ 63 * K * D := Nat.mul_le_mul_right D hX
    rw [e2, aux_sym_7858]; omega
  · calc 10 * K * δ ^ 86 * A ^ 8 < A * δ ^ 86 * A ^ 8 + 1 := by
          have : 0 < δ ^ 86 * A ^ 8 := by positivity
          nlinarith
      _ = _ := by ring
  · calc _ ≤ 2 * 20 ^ 9 * δ ^ 662 := hD1
      _ ≤ 20 ^ 10 * δ ^ 662 := by gcongr; norm_num
      _ ≤ δ ^ 5 * δ ^ 662 := by gcongr
      _ = δ ^ 667 := by rw [← pow_add]
      _ ≤ δ ^ 673 := Nat.pow_le_pow_right (by omega) (by omega)

theorem aux_lem_33540 (δ K z ρ : ℕ) (hδ : 1024 ≤ δ) (hK1 : 1 ≤ K) (hK : K ≤ δ) (hz2 : 2 ≤ z) (hz : z ≤ 10)
    (hρ : ρ ≤ δ ^ 86) :
    K * (10 * (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1)) * ρ *
      (10 * (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1) + δ ^ 63 * (K * (10 * (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1))) + 1) ^ (z - 2) <
      (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1) ^ z := by
  obtain ⟨-, h2, h3, -⟩ := aux_decl_373 δ K hδ hK1 hK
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

section AuxNs972

theorem aux_eq_lem_6251 (n : ℤ) (hn : n ≠ 0) (p : aux_sym_703) : (C n * p).support = p.support := by
  ext m
  rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, coeff_C_mul]
  exact not_congr ⟨fun h => (mul_eq_zero.1 h).resolve_left hn, fun h => by rw [h, mul_zero]⟩

theorem mvpoly_eq_lem_218 (n : ℤ) (hn : n ≠ 0) (p : aux_sym_703) : (C n * p).totalDegree = p.totalDegree := by
  simp only [totalDegree, aux_eq_lem_6251 n hn]

theorem aux_lem_7726 (j : Fin 10) (n : ℤ) (hn : n ≠ 0) (p : aux_sym_703) (h : AuxNs5705 j p) : AuxNs5705 j (C n * p) := by
  refine ⟨⟨by rw [vars_C_mul n hn]; exact h.1.1, ?_⟩, by rw [mvpoly_eq_lem_218 n hn]; exact h.2⟩
  rw [mvpoly_eq_lem_218 n hn, coeff_C_mul]; exact mul_ne_zero hn h.1.2

theorem mvpoly_le_lem_329 (p : aux_sym_703) (h : p.IsHomogeneous 1) : p.totalDegree ≤ 1 := by
  by_cases hp : p = 0
  · simp [hp]
  · exact (h.totalDegree hp).le

variable (j : Fin 10) (c : Fin 10 → ℕ) (b : ℕ) (hc : ∀ i, c i ≤ b)
include hc

theorem aux_lem_31502 (H : aux_sym_703) : (bind₁ (aux_sym_4519 j c) H).totalDegree = H.totalDegree :=
  (aux_lem_17788 10 j c b hc H).1

theorem mvpoly_eq_lem_133 (H : aux_sym_703) : (bind₁ (auxDef_696 j c) H).totalDegree = H.totalDegree :=
  (aux_lem_17788 10 j c b hc H).2.1

theorem aux_lem_19449 (H : aux_sym_703) : aux_sym_1060 (bind₁ (aux_sym_4519 j c) H) ≤ aux_sym_1060 H * (b + 1) ^ H.totalDegree :=
  (aux_lem_17788 10 j c b hc H).2.2.1

theorem mvpoly_le_lem_44 (H : aux_sym_703) : aux_sym_1060 (bind₁ (auxDef_696 j c) H) ≤ aux_sym_1060 H * (b + 1) ^ H.totalDegree :=
  (aux_lem_17788 10 j c b hc H).2.2.2.1

theorem aux_eq_lem_12739 (H : aux_sym_703) : bind₁ (aux_sym_4519 j c) (bind₁ (auxDef_696 j c) H) = H :=
  (aux_lem_17788 10 j c b hc H).2.2.2.2.1

theorem aux_eq_lem_2810 (H : aux_sym_703) : bind₁ (auxDef_696 j c) (bind₁ (aux_sym_4519 j c) H) = H :=
  (aux_lem_17788 10 j c b hc H).2.2.2.2.2.1

theorem aux_lem_18204 (j' : Fin 10) (hj : j < j') (H : aux_sym_703) (h : AuxNs5705 j' H) : AuxNs5705 j' (bind₁ (aux_sym_4519 j c) H) :=
  ⟨((aux_lem_17788 10 j c b hc H).2.2.2.2.2.2 j' hj).1 h.1, by rw [aux_lem_31502 j c b hc]; exact h.2⟩

theorem alg_hom_of_poly_lem_2 (P : Polynomial aux_sym_703) {a b' : ℕ} (h : aux_sym_7815 P a b') :
    aux_sym_7815 (P.map (bind₁ (aux_sym_4519 j c) : aux_sym_703 →ₐ[ℤ] aux_sym_703).toRingHom) a b' :=
  of_mvpoly_poly_lem_44 _ (fun p => (aux_lem_31502 j c b hc p).le) h

theorem alg_hom_le_of_poly_lem (P : Polynomial aux_sym_703) (D : ℕ) (h : aux_sym_7815 P D 0) :
    aux_sym_2030 (P.map (bind₁ (aux_sym_4519 j c) : aux_sym_703 →ₐ[ℤ] aux_sym_703).toRingHom) ≤ aux_sym_2030 P * (b + 1) ^ D :=
  le_of_mvpoly_poly_lem_7 _ P D _ (fun a ha => (aux_lem_19449 j c b hc a).trans
    (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right (by omega) ha))) (fun n => by simpa using h n)

theorem aux_sym_3260 {F : Type*} [Field F] (ξ : Fin 10 → F) (i : Fin 10) :
    aeval (fun i => aeval ξ (auxDef_696 j c i)) (aux_sym_4519 j c i) = ξ i := by
  rw [← aeval_bind₁ ξ (auxDef_696 j c), show aux_sym_4519 j c i = bind₁ (aux_sym_4519 j c) (X i) by simp,
    aux_eq_lem_2810 j c b hc]
  simp

end AuxNs972

theorem poly_coeff_lem_4 (lam : Fin 10 → aux_sym_703) (μ T' c : ℕ) (N aux_sym_8204 : Polynomial aux_sym_703) (α β' : aux_sym_703) :
    (polyFinsetCoeffDef_11 lam μ T' c N aux_sym_8204 α β').coeff 0 =
      C (((T' + μ).factorial ^ aux_sym_8204.natDegree : ℕ) : ℤ) * (α * N.coeff 0 + β' * aux_sym_8204.leadingCoeff) := by
  unfold polyFinsetCoeffDef_11
  rw [Finset.sum_range_succ']
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, mul_pow,
    pow_zero, mul_one, Nat.sub_zero, Polynomial.coeff_C_zero, Polynomial.leadingCoeff]
  have h0 : ∀ (i : ℕ) (p : Polynomial aux_sym_703), (Polynomial.X ^ (i + 1) * p).coeff 0 = 0 := fun i p => by
    rw [Polynomial.coeff_X_pow_mul', if_neg (by omega)]
  simp only [h0, mul_zero, Finset.sum_const_zero, zero_add]
  ring

end
end aux_sym_8266.X.AuxNs669
