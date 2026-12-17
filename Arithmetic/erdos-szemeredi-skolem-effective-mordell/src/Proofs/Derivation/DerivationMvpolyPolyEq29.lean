module
public import Proofs.MvPolynomial.MvpolyPolyDet

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.aux_sym_9507
open MvPolynomial

namespace AuxNs4136

theorem aux_eq_lem_16477 {α : Type*} (f : α → α) (n : ℕ) (x : α) : f^[n + 1] x = f (f^[n] x) :=
  Function.iterate_succ_apply' f n x

theorem aux_eq_lem_590 {α : Type*} (f : α → α) (n : ℕ) (x : α) : f^[n + 1] x = f^[n] (f x) :=
  Function.iterate_succ_apply f n x

theorem aux_eq_lem_148 {R : Type*} [CommRing R] (d : R → R) (aux_sym_1264 : ∀ x y, d (x + y) = d x + d y) (n : ℕ)
    (x y : R) : d^[n] (x + y) = d^[n] x + d^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [aux_eq_lem_16477, ih, aux_sym_1264, aux_eq_lem_16477, aux_eq_lem_16477]

theorem aux_eq_lem_95 {R : Type*} [CommRing R] (d : R → R) (aux_sym_1264 : ∀ x y, d (x + y) = d x + d y)
    (hmul : ∀ x y, d (x * y) = d x * y + x * d y) (n : ℕ) (x y : R) :
    d^[n] (x * y) = ∑ aux_sym_9412 ∈ Finset.HasAntidiagonal.antidiagonal n, n.choose aux_sym_9412.1 • (d^[aux_sym_9412.1] x * d^[aux_sym_9412.2] y) := by
  have hsum : ∀ (s : Finset (ℕ × ℕ)) (F : ℕ × ℕ → R), d (∑ i ∈ s, F i) = ∑ i ∈ s, d (F i) :=
    fun s F => map_sum (AddMonoidHom.mk' d aux_sym_1264) F s
  have aux_sym_2955 : ∀ (k : ℕ) (z : R), d (k • z) = k • d z := fun k z => map_nsmul (AddMonoidHom.mk' d aux_sym_1264) k z
  have hs : ∀ (k : ℕ) (z : R), d (d^[k] z) = d^[k + 1] z := fun k z => (aux_eq_lem_16477 d k z).symm
  induction n with
  | zero => simp
  | succ n ih =>
    have key := Finset.sum_antidiagonal_choose_succ_nsmul (M := R) (fun i j => d^[i] x * d^[j] y) n
    rw [key, aux_eq_lem_16477, ih, hsum]
    simp only [aux_sym_2955, hmul, smul_add, Finset.sum_add_distrib, hs]
    refine (add_comm _ _).trans ?_
    congr 1
    exact Finset.sum_congr rfl fun aux_sym_9412 hij => by
      rw [Nat.choose_symm_of_eq_add (Finset.HasAntidiagonal.mem_antidiagonal.mp hij).symm]

theorem eq_of_prime_lem_43 {R : Type*} [CommRing R] (d : R → R) (aux_sym_1264 : ∀ x y, d (x + y) = d x + d y)
    (hmul : ∀ x y, d (x * y) = d x * y + x * d y) (p : ℕ) (hp : p.Prime)
    (hc : ∀ k, 0 < k → k < p → ∀ z : R, p.choose k • z = 0) (x y : R) :
    d^[p] (x * y) = d^[p] x * y + x * d^[p] y := by
  rw [aux_eq_lem_95 d aux_sym_1264 hmul, Finset.sum_eq_add_of_mem (p, 0) (0, p) (by simp) (by simp)
    (by simp [hp.ne_zero])]
  · simp
  · rintro ⟨i, j⟩ hij aux_sym_8036
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    simp only [ne_eq, Prod.mk.injEq] at aux_sym_8036
    exact hc i (by omega) (by omega) _

section
variable (p : ℕ) [Fact p.Prime] (b : ℕ)

def mvpolyPolySumDef_4 (f : aux_sym_1448 p) : aux_sym_1448 p := f.sum fun j q => Polynomial.monomial j (pderiv 0 q)

theorem mvpoly_coeff_eq_lem_43 (f : aux_sym_1448 p) (n : ℕ) : (mvpolyPolySumDef_4 p f).coeff n = pderiv 0 (f.coeff n) := by
  rw [mvpolyPolySumDef_4, Polynomial.sum_def, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff, ne_eq, ite_not]
  split_ifs with h <;> first | rfl | simp [h] | simp_all

theorem aux_eq_lem_12103 (f g : aux_sym_1448 p) : mvpolyPolySumDef_4 p (f + g) = mvpolyPolySumDef_4 p f + mvpolyPolySumDef_4 p g := by
  ext n
  simp only [mvpoly_coeff_eq_lem_43, Polynomial.coeff_add, map_add]

theorem aux_eq_lem_4386 (f g : aux_sym_1448 p) :
    mvpolyPolySumDef_4 p (f * g) = mvpolyPolySumDef_4 p f * g + f * mvpolyPolySumDef_4 p g := by
  refine Polynomial.ext fun n => ?_
  simp only [Polynomial.coeff_add, Polynomial.coeff_mul, mvpoly_coeff_eq_lem_43, map_sum, Derivation.leibniz,
    smul_eq_mul, Finset.sum_add_distrib]
  refine (add_comm _ _).trans ?_
  congr 1
  exact Finset.sum_congr rfl fun x _ => by ring

theorem mvpoly_poly_eq_lem_98 (q : aux_sym_7579 p) : mvpolyPolySumDef_4 p (Polynomial.C q) = Polynomial.C (pderiv 0 q) := by
  ext n
  rw [mvpoly_coeff_eq_lem_43, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp

theorem poly_eq_zero_lem_17 : mvpolyPolySumDef_4 p (Polynomial.X : aux_sym_1448 p) = 0 := by
  ext n
  rw [mvpoly_coeff_eq_lem_43, Polynomial.coeff_X, Polynomial.coeff_zero]
  split_ifs <;> simp

theorem poly_lem_76 (f : aux_sym_1448 p) : mvpolyPolySumDef_10 p b f =
    mvpolyPolySumDef_4 p f - Polynomial.C (C (b : aux_sym_7328 p) * X 1 ^ p * X 0 ^ (p - 1)) * Polynomial.derivative f := rfl

theorem aux_eq_lem_11245 (f g : aux_sym_1448 p) : mvpolyPolySumDef_10 p b (f + g) = mvpolyPolySumDef_10 p b f + mvpolyPolySumDef_10 p b g := by
  rw [poly_lem_76, poly_lem_76, poly_lem_76, aux_eq_lem_12103, Polynomial.derivative_add]
  ring

theorem aux_eq_lem_12694 (f g : aux_sym_1448 p) : mvpolyPolySumDef_10 p b (f * g) = mvpolyPolySumDef_10 p b f * g + f * mvpolyPolySumDef_10 p b g := by
  rw [poly_lem_76, poly_lem_76, poly_lem_76, aux_eq_lem_4386, Polynomial.derivative_mul]
  ring

theorem mvpoly_poly_eq_lem_78 (q : aux_sym_7579 p) : mvpolyPolySumDef_10 p b (Polynomial.C q) = Polynomial.C (pderiv 0 q) := by
  rw [poly_lem_76, mvpoly_poly_eq_lem_98, Polynomial.derivative_C, mul_zero, sub_zero]

theorem poly_eq_lem_155 : mvpolyPolySumDef_10 p b Polynomial.X = -Polynomial.C (C (b : aux_sym_7328 p) * X 1 ^ p * X 0 ^ (p - 1)) := by
  rw [poly_lem_76, poly_eq_zero_lem_17, Polynomial.derivative_X, mul_one, zero_sub]

theorem derivation_mvpoly_lem_2 (n : ℕ) (q : aux_sym_7579 p) :
    (mvpolyPolySumDef_10 p b)^[n] (Polynomial.C q) =
      Polynomial.C ((⇑(pderiv 0 : Derivation (aux_sym_7328 p) (aux_sym_7579 p) (aux_sym_7579 p)))^[n] q) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [aux_eq_lem_16477, ih, mvpoly_poly_eq_lem_78, aux_eq_lem_16477]

theorem derivation_mvpoly_lem (c q : aux_sym_7579 p) (hc : pderiv 0 c = 0) (n : ℕ) :
    (⇑(pderiv 0 : Derivation (aux_sym_7328 p) (aux_sym_7579 p) (aux_sym_7579 p)))^[n] (c * q) =
      c * (⇑(pderiv 0 : Derivation (aux_sym_7328 p) (aux_sym_7579 p) (aux_sym_7579 p)))^[n] q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [aux_eq_lem_16477, ih, Derivation.leibniz, hc, smul_zero, add_zero, smul_eq_mul,
      aux_eq_lem_16477]

theorem mvpoly_eq_lem_184 (m : ℕ) : pderiv 0 (X 0 ^ (m + 1) : aux_sym_7579 p) = ((m : aux_sym_7579 p) + 1) * X 0 ^ m := by
  simp [Derivation.leibniz_pow, pderiv_X_self, nsmul_eq_mul]

theorem derivation_mvpoly_eq_lem_2 (m : ℕ) :
    (⇑(pderiv 0 : Derivation (aux_sym_7328 p) (aux_sym_7579 p) (aux_sym_7579 p)))^[m] (X 0 ^ m) = (m.factorial : aux_sym_7579 p) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [aux_eq_lem_590, mvpoly_eq_lem_184, derivation_mvpoly_lem p _ _ (by simp), ih,
      Nat.factorial_succ]
    push_cast
    ring

theorem mvpoly_eq_zero_lem_71 (i : Fin 2) : pderiv 0 (pderiv 0 (X i : aux_sym_7579 p)) = 0 := by
  by_cases h : i = 0
  · subst h
    simp [pderiv_X_self]
  · simp [pderiv_X, Pi.single_apply, h]

theorem derivation_mvpoly_eq_zero_lem (q : aux_sym_7579 p) (hq : pderiv 0 (pderiv 0 q) = 0) :
    (⇑(pderiv 0 : Derivation (aux_sym_7328 p) (aux_sym_7579 p) (aux_sym_7579 p)))^[p] q = 0 := by
  have hp := (Fact.out : p.Prime).two_le
  have h : ∀ n, (⇑(pderiv 0 : Derivation (aux_sym_7328 p) (aux_sym_7579 p) (aux_sym_7579 p)))^[n + 1 + 1] q = 0 := fun n => by
    rw [aux_eq_lem_590, aux_eq_lem_590, hq]
    exact Function.iterate_fixed (map_zero _) n
  have h2 := h (p - 2)
  rwa [show p - 2 + 1 + 1 = p by omega] at h2

theorem aux_eq_lem_5556 : (((p - 1).factorial : ℕ) : aux_sym_7579 p) = -1 := by
  have hK : (((p - 1).factorial : ℕ) : aux_sym_7328 p) = -1 := by
    rw [← map_natCast (algebraMap (ZMod p) (aux_sym_7328 p)), ZMod.wilsons_lemma, map_neg, map_one]
  have hC : (((p - 1).factorial : ℕ) : aux_sym_7579 p) = C (((p - 1).factorial : ℕ) : aux_sym_7328 p) := by simp
  rw [hC, hK, map_neg, map_one]

theorem aux_eq_zero_lem_363 (k : ℕ) (hk : 0 < k) (hkp : k < p) (z : aux_sym_1448 p) : p.choose k • z = 0 := by
  have h0 : ((p.choose k : ℕ) : aux_sym_7328 p) = 0 := by
    rw [← map_natCast (algebraMap (ZMod p) (aux_sym_7328 p)),
      (CharP.cast_eq_zero_iff (ZMod p) p _).mpr ((Fact.out : p.Prime).dvd_choose_self hk.ne' hkp), map_zero]
  have h1 : ((p.choose k : ℕ) : aux_sym_1448 p) = Polynomial.C (C ((p.choose k : ℕ) : aux_sym_7328 p)) := by simp
  rw [nsmul_eq_mul, h1, h0, map_zero, map_zero, zero_mul]

theorem aux_eq_lem_13881 (x y : aux_sym_1448 p) :
    (mvpolyPolySumDef_10 p b)^[p] (x + y) = (mvpolyPolySumDef_10 p b)^[p] x + (mvpolyPolySumDef_10 p b)^[p] y :=
  aux_eq_lem_148 (mvpolyPolySumDef_10 p b) (aux_eq_lem_11245 p b) p x y

theorem aux_eq_lem_5689 (x y : aux_sym_1448 p) :
    (mvpolyPolySumDef_10 p b)^[p] (x * y) = (mvpolyPolySumDef_10 p b)^[p] x * y + x * (mvpolyPolySumDef_10 p b)^[p] y :=
  eq_of_prime_lem_43 (mvpolyPolySumDef_10 p b) (aux_eq_lem_11245 p b) (aux_eq_lem_12694 p b) p Fact.out (aux_eq_zero_lem_363 p) x y

theorem poly_eq_zero_lem_23 (q : aux_sym_7579 p) : (mvpolyPolySumDef_10 p b)^[p] (Polynomial.C q) = 0 := by
  induction q using MvPolynomial.induction_on
  next a => rw [derivation_mvpoly_lem_2, derivation_mvpoly_eq_zero_lem p _ (by simp), map_zero]
  next aux_sym_1323 aux_sym_1492 h1 h2 => rw [map_add Polynomial.C aux_sym_1323 aux_sym_1492, aux_eq_lem_13881, h1, h2, add_zero]
  next q i h =>
    rw [map_mul Polynomial.C q (X i), aux_eq_lem_5689, h, derivation_mvpoly_lem_2,
      derivation_mvpoly_eq_zero_lem p _ (mvpoly_eq_zero_lem_71 p i), map_zero, zero_mul, mul_zero, add_zero]

theorem poly_eq_lem_152 : (mvpolyPolySumDef_10 p b)^[p] Polynomial.X = Polynomial.C (C (b : aux_sym_7328 p) * X 1 ^ p) := by
  have hp := (Fact.out : p.Prime).one_lt
  have h := aux_eq_lem_590 (mvpolyPolySumDef_10 p b) (p - 1) Polynomial.X
  rw [Nat.sub_add_cancel hp.le] at h
  have hc : pderiv 0 (-(C (b : aux_sym_7328 p) * X 1 ^ p) : aux_sym_7579 p) = 0 := by
    simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, Pi.single_apply]
  rw [h, poly_eq_lem_155, ← Polynomial.C_neg, derivation_mvpoly_lem_2, ← neg_mul, derivation_mvpoly_lem p _ _ hc,
    derivation_mvpoly_eq_lem_2, aux_eq_lem_5556, mul_neg_one, neg_neg]

theorem poly_lem_22 (n : ℕ) : (mvpolyPolySumDef_10 p b)^[p] (Polynomial.X ^ n) =
    Polynomial.C (C (b : aux_sym_7328 p) * X 1 ^ p) * Polynomial.derivative (Polynomial.X ^ n : aux_sym_1448 p) := by
  induction n with
  | zero => rw [pow_zero, Polynomial.derivative_one, mul_zero, ← Polynomial.C_1, poly_eq_zero_lem_23]
  | succ n ih =>
    rw [pow_succ, aux_eq_lem_5689, ih, poly_eq_lem_152, Polynomial.derivative_mul, Polynomial.derivative_X]
    ring

end

end AuxNs4136

theorem aux_lem_11191 : AuxNs4136 := by
  intro p _ b f
  induction f using Polynomial.induction_on'
  next g h hg hh => rw [AuxNs4136.aux_eq_lem_13881, hg, hh, Polynomial.derivative_add, mul_add]
  next n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, AuxNs4136.aux_eq_lem_5689, AuxNs4136.poly_eq_zero_lem_23,
      AuxNs4136.poly_lem_22, Polynomial.derivative_C_mul]
    ring

end aux_sym_5167.AuxNs191.aux_sym_9507
