module
public import Mathlib

@[expose] public section

noncomputable section
namespace Arithmetic2.CurveReduction

abbrev WittSubspaceCarryNs (p : ℕ) (R : Type*) : Type _ := TruncatedWittVector p 2 R

def sumDef_32 (p : ℕ) {R : Type*} [CommRing R] (a b : R) : R :=
  -∑ i ∈ Finset.Ioo 0 p, a ^ i * b ^ (p - i) * ((p.choose i / p : ℕ) : R)

section Carry
variable {p : ℕ} {R S : Type*} [CommRing R] [CommRing S]

theorem prime_eq_lem_66 [Fact p.Prime] (a b : R) : (p : R) * sumDef_32 p a b = a ^ p + b ^ p - (a + b) ^ p := by
  rw [add_pow_prime_eq' (Fact.out : p.Prime) a b, sumDef_32]
  ring

theorem prime_eq_lem_102 (f : R →+* S) (a b : R) : f (sumDef_32 p a b) = sumDef_32 p (f a) (f b) := by
  simp [sumDef_32, map_sum]

theorem witt_subspace_eq_zero_lem_220 (a b : R) : sumDef_32 p a b = sumDef_32 p b a := by
  unfold sumDef_32
  congr 1
  refine Finset.sum_nbij' (fun i => p - i) (fun i => p - i) ?_ ?_ ?_ ?_ ?_ <;>
    intro i hi <;> simp only [Finset.mem_Ioo] at hi ⊢
  · omega
  · omega
  · omega
  · omega
  · rw [Nat.sub_sub_self hi.2.le, Nat.choose_symm hi.2.le]
    ring

@[simp] theorem core_arithmetic_eq_zero_lem_114 (a : R) : sumDef_32 p 0 a = 0 := by
  rw [sumDef_32, Finset.sum_eq_zero, neg_zero]
  intro i hi
  rw [Finset.mem_Ioo] at hi
  rw [zero_pow hi.1.ne', zero_mul, zero_mul]

@[simp] theorem mvpoly_poly_ideal_eq_zero_lem_16 (a : R) : sumDef_32 p a 0 = 0 := by
  rw [sumDef_32, Finset.sum_eq_zero, neg_zero]
  intro i hi
  rw [Finset.mem_Ioo] at hi
  rw [zero_pow (Nat.sub_pos_of_lt hi.2).ne', mul_zero, zero_mul]

end Carry

namespace WittSubspaceCarryNs
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

def wittDef_16 (a b : R) : WittSubspaceCarryNs p R := TruncatedWittVector.mk p ![a, b]

def trunc : WittVector p R →+* WittSubspaceCarryNs p R := WittVector.truncate 2

def wittSubspaceDef_76 : WittSubspaceCarryNs p R →+* R where
  toFun u := u.coeff 0
  map_one' := by
    show (1 : WittSubspaceCarryNs p R).coeff 0 = 1
    rw [← map_one (WittVector.truncate (p := p) (R := R) 2), WittVector.coeff_truncate]
    simp
  map_mul' u v := by
    obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p 2 R u
    obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p 2 R v
    show (WittVector.truncate 2 x * WittVector.truncate 2 y).coeff 0 = _
    rw [← map_mul, WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate]
    simpa using WittVector.mul_coeff_zero x y
  map_zero' := TruncatedWittVector.coeff_zero p 2 R 0
  map_add' u v := by
    obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p 2 R u
    obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p 2 R v
    show (WittVector.truncate 2 x + WittVector.truncate 2 y).coeff 0 = _
    rw [← map_add, WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate]
    simpa using WittVector.add_coeff_zero x y

def coeffDef_92 (u : WittSubspaceCarryNs p R) : R := u.coeff 1

def wittSubspaceDef_42 (a : R) : WittSubspaceCarryNs p R := wittDef_16 0 a

def witt_teichmuller_prop_lem_4 (a : R) : WittSubspaceCarryNs p R := wittDef_16 a 0

private theorem coeff_eq_lem_792 (u : WittSubspaceCarryNs p R) : wittSubspaceDef_76 u = u.coeff 0 := rfl

@[simp] theorem witt_prime_coeff_eq_lem (a b : R) : wittSubspaceDef_76 (wittDef_16 a b : WittSubspaceCarryNs p R) = a := by
  rw [coeff_eq_lem_792, wittDef_16, TruncatedWittVector.coeff_mk]
  rfl

omit [Fact p.Prime] [CommRing R] in
@[simp] theorem witt_coeff_eq_zero_lem_2 (a b : R) : coeffDef_92 (wittDef_16 a b : WittSubspaceCarryNs p R) = b := by
  rw [coeffDef_92, wittDef_16, TruncatedWittVector.coeff_mk]
  rfl

@[simp] theorem prime_eq_zero_lem_6 (a : R) : wittSubspaceDef_76 (wittSubspaceDef_42 a : WittSubspaceCarryNs p R) = 0 := witt_prime_coeff_eq_lem _ _

omit [Fact p.Prime] in
@[simp] theorem witt_subspace_eq_lem_1840 (a : R) : coeffDef_92 (wittSubspaceDef_42 a : WittSubspaceCarryNs p R) = a := witt_coeff_eq_zero_lem_2 _ _

@[simp] theorem prime_eq_zero_lem_64 (a : R) : wittSubspaceDef_76 (witt_teichmuller_prop_lem_4 a : WittSubspaceCarryNs p R) = a := witt_prime_coeff_eq_lem _ _

omit [Fact p.Prime] in
@[simp] theorem witt_coeff_eq_zero_lem (a : R) : coeffDef_92 (witt_teichmuller_prop_lem_4 a : WittSubspaceCarryNs p R) = 0 := witt_coeff_eq_zero_lem_2 _ _

@[simp] theorem witt_coeff_eq_lem_118 (w : WittVector p R) : wittSubspaceDef_76 (trunc w) = w.coeff 0 := by
  rw [coeff_eq_lem_792, trunc, WittVector.coeff_truncate]
  rfl

@[simp] theorem witt_coeff_eq_lem_64 (w : WittVector p R) : coeffDef_92 (trunc w) = w.coeff 1 := by
  rw [coeffDef_92, trunc, WittVector.coeff_truncate]
  rfl

theorem witt_subspace_eq_zero_lem_146 {u v : WittSubspaceCarryNs p R} (h₀ : wittSubspaceDef_76 u = wittSubspaceDef_76 v) (h₁ : coeffDef_92 u = coeffDef_92 v) : u = v := by
  rw [coeff_eq_lem_792, coeff_eq_lem_792] at h₀
  ext i
  fin_cases i
  exacts [h₀, h₁]

@[simp] theorem witt_coeff_eq_zero_lem_4 : coeffDef_92 (0 : WittSubspaceCarryNs p R) = 0 :=
  TruncatedWittVector.coeff_zero p 2 R 1

@[simp] theorem witt_subspace_eq_zero_lem_186 : coeffDef_92 (1 : WittSubspaceCarryNs p R) = 0 := by
  rw [← map_one (trunc (p := p) (R := R)), witt_coeff_eq_lem_64]
  exact WittVector.one_coeff_eq_of_pos (p := p) (R := R) 1 one_pos

private theorem witt_coeff_eq_lem_46 {A : Type*} [CommRing A] (w : WittVector p A) :
    WittVector.ghostComponent 1 w = p * w.coeff 1 + w.coeff 0 ^ p := by
  simp [WittVector.ghostComponent_apply, wittPolynomial_one]

private theorem coeff_eq_of_witt_lem_2 {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    (x y : WittVector p A) : (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + sumDef_32 p (x.coeff 0) (y.coeff 0) := by
  have hp : (p : A) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  apply mul_left_cancel₀ hp
  have h := map_add (WittVector.ghostComponent 1) x y
  rw [witt_coeff_eq_lem_46, witt_coeff_eq_lem_46, witt_coeff_eq_lem_46, WittVector.add_coeff_zero] at h
  rw [mul_add, prime_eq_lem_66]
  linear_combination h

private theorem coeff_eq_of_witt_lem_8 {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    (x y : WittVector p A) : (x * y).coeff 1 =
      x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 + p * (x.coeff 1 * y.coeff 1) := by
  have hp : (p : A) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  apply mul_left_cancel₀ hp
  have h := map_mul (WittVector.ghostComponent 1) x y
  rw [witt_coeff_eq_lem_46, witt_coeff_eq_lem_46, witt_coeff_eq_lem_46, WittVector.mul_coeff_zero] at h
  linear_combination h

private theorem cont_eq_lem_310 (x y : WittVector p R) :
    ∃ (f : MvPolynomial (Fin 2 × ℕ) ℤ →+* R) (x' y' : WittVector p (MvPolynomial (Fin 2 × ℕ) ℤ)),
      WittVector.map f x' = x ∧ WittVector.map f y' = y := by
  refine ⟨MvPolynomial.eval₂Hom (Int.castRingHom R) fun q => (![x, y] q.1).coeff q.2,
    WittVector.mk p fun n => MvPolynomial.X (0, n), WittVector.mk p fun n => MvPolynomial.X (1, n), ?_, ?_⟩ <;>
  · ext n
    simp [WittVector.map_coeff]

private theorem coeff_eq_of_witt_lem_62 (x y : WittVector p R) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + sumDef_32 p (x.coeff 0) (y.coeff 0) := by
  obtain ⟨f, x, y, rfl, rfl⟩ := cont_eq_lem_310 x y
  rw [← map_add (WittVector.map f) x y, WittVector.map_coeff, coeff_eq_of_witt_lem_2]
  simp only [WittVector.map_coeff, map_add, prime_eq_lem_102]

private theorem coeff_eq_of_witt_lem_20 (x y : WittVector p R) : (x * y).coeff 1 =
    x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 + p * (x.coeff 1 * y.coeff 1) := by
  obtain ⟨f, x, y, rfl, rfl⟩ := cont_eq_lem_310 x y
  rw [← map_mul (WittVector.map f) x y, WittVector.map_coeff, coeff_eq_of_witt_lem_8]
  simp only [WittVector.map_coeff, map_add, map_mul, map_pow, map_natCast]

theorem witt_subspace_eq_lem_2932 (u v : WittSubspaceCarryNs p R) :
    coeffDef_92 (u + v) = coeffDef_92 u + coeffDef_92 v + sumDef_32 p (wittSubspaceDef_76 u) (wittSubspaceDef_76 v) := by
  obtain ⟨x, rfl⟩ : ∃ x, trunc x = u := WittVector.truncate_surjective p 2 R u
  obtain ⟨y, rfl⟩ : ∃ y, trunc y = v := WittVector.truncate_surjective p 2 R v
  rw [← map_add]
  simp only [witt_coeff_eq_lem_64, witt_coeff_eq_lem_118, coeff_eq_of_witt_lem_62]

theorem witt_subspace_eq_lem_2780 (u v : WittSubspaceCarryNs p R) : coeffDef_92 (u * v) =
    wittSubspaceDef_76 u ^ p * coeffDef_92 v + wittSubspaceDef_76 v ^ p * coeffDef_92 u + p * (coeffDef_92 u * coeffDef_92 v) := by
  obtain ⟨x, rfl⟩ : ∃ x, trunc x = u := WittVector.truncate_surjective p 2 R u
  obtain ⟨y, rfl⟩ : ∃ y, trunc y = v := WittVector.truncate_surjective p 2 R v
  rw [← map_mul]
  simp only [witt_coeff_eq_lem_64, witt_coeff_eq_lem_118, coeff_eq_of_witt_lem_20]

theorem witt_subspace_eq_lem_2108 [CharP R p] (u v : WittSubspaceCarryNs p R) :
    coeffDef_92 (u * v) = wittSubspaceDef_76 u ^ p * coeffDef_92 v + wittSubspaceDef_76 v ^ p * coeffDef_92 u := by
  simp [witt_subspace_eq_lem_2780]

end WittSubspaceCarryNs
end Arithmetic2.CurveReduction
