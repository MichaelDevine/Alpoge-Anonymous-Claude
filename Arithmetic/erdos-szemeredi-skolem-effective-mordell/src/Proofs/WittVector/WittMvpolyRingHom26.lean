module
public import Mathlib

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096

abbrev AuxNs2295 (p : ℕ) (R : Type*) : Type _ := TruncatedWittVector p 2 R

def aux_decl_454 (p : ℕ) {R : Type*} [CommRing R] (a b : R) : R :=
  -∑ i ∈ Finset.Ioo 0 p, a ^ i * b ^ (p - i) * ((p.choose i / p : ℕ) : R)

section Carry
variable {p : ℕ} {R S : Type*} [CommRing R] [CommRing S]

theorem eq_of_prime_lem_22 [Fact p.Prime] (a b : R) : (p : R) * aux_decl_454 p a b = a ^ p + b ^ p - (a + b) ^ p := by
  rw [add_pow_prime_eq' (Fact.out : p.Prime) a b, aux_decl_454]
  ring

theorem aux_eq_lem_5860 (f : R →+* S) (a b : R) : f (aux_decl_454 p a b) = aux_decl_454 p (f a) (f b) := by
  simp [aux_decl_454, map_sum]

theorem aux_eq_lem_13007 (a b : R) : aux_decl_454 p a b = aux_decl_454 p b a := by
  unfold aux_decl_454
  congr 1
  refine Finset.sum_nbij' (fun i => p - i) (fun i => p - i) ?_ ?_ ?_ ?_ ?_ <;>
    intro i hi <;> simp only [Finset.mem_Ioo] at hi ⊢
  · omega
  · omega
  · omega
  · omega
  · rw [Nat.sub_sub_self hi.2.le, Nat.choose_symm hi.2.le]
    ring

@[simp] theorem aux_eq_zero_lem_233 (a : R) : aux_decl_454 p 0 a = 0 := by
  rw [aux_decl_454, Finset.sum_eq_zero, neg_zero]
  intro i hi
  rw [Finset.mem_Ioo] at hi
  rw [zero_pow hi.1.ne', zero_mul, zero_mul]

@[simp] theorem aux_eq_zero_lem_1718 (a : R) : aux_decl_454 p a 0 = 0 := by
  rw [aux_decl_454, Finset.sum_eq_zero, neg_zero]
  intro i hi
  rw [Finset.mem_Ioo] at hi
  rw [zero_pow (Nat.sub_pos_of_lt hi.2).ne', mul_zero, zero_mul]

end Carry

namespace AuxNs2295
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

def aux_sym_2525 (a b : R) : AuxNs2295 p R := TruncatedWittVector.mk p ![a, b]

def trunc : WittVector p R →+* AuxNs2295 p R := WittVector.truncate 2

def wittRingHomCoeffDef : AuxNs2295 p R →+* R where
  toFun u := u.coeff 0
  map_one' := by
    show (1 : AuxNs2295 p R).coeff 0 = 1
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

def coeffDef_43 (u : AuxNs2295 p R) : R := u.coeff 1

def auxDef_455 (a : R) : AuxNs2295 p R := aux_sym_2525 0 a

def aux_sym_8355 (a : R) : AuxNs2295 p R := aux_sym_2525 a 0

private theorem coeff_eq_lem_153 (u : AuxNs2295 p R) : wittRingHomCoeffDef u = u.coeff 0 := rfl

@[simp] theorem aux_eq_lem_10936 (a b : R) : wittRingHomCoeffDef (aux_sym_2525 a b : AuxNs2295 p R) = a := by
  rw [coeff_eq_lem_153, aux_sym_2525, TruncatedWittVector.coeff_mk]
  rfl

omit [Fact p.Prime] [CommRing R] in
@[simp] theorem aux_eq_lem_5688 (a b : R) : coeffDef_43 (aux_sym_2525 a b : AuxNs2295 p R) = b := by
  rw [coeffDef_43, aux_sym_2525, TruncatedWittVector.coeff_mk]
  rfl

@[simp] theorem aux_eq_zero_lem_319 (a : R) : wittRingHomCoeffDef (auxDef_455 a : AuxNs2295 p R) = 0 := aux_eq_lem_10936 _ _

omit [Fact p.Prime] in
@[simp] theorem aux_eq_lem_8525 (a : R) : coeffDef_43 (auxDef_455 a : AuxNs2295 p R) = a := aux_eq_lem_5688 _ _

@[simp] theorem aux_eq_lem_15928 (a : R) : wittRingHomCoeffDef (aux_sym_8355 a : AuxNs2295 p R) = a := aux_eq_lem_10936 _ _

omit [Fact p.Prime] in
@[simp] theorem aux_eq_zero_lem_26 (a : R) : coeffDef_43 (aux_sym_8355 a : AuxNs2295 p R) = 0 := aux_eq_lem_5688 _ _

@[simp] theorem coeff_eq_of_witt_lem_44 (w : WittVector p R) : wittRingHomCoeffDef (trunc w) = w.coeff 0 := by
  rw [coeff_eq_lem_153, trunc, WittVector.coeff_truncate]
  rfl

@[simp] theorem coeff_eq_of_witt_lem_22 (w : WittVector p R) : coeffDef_43 (trunc w) = w.coeff 1 := by
  rw [coeffDef_43, trunc, WittVector.coeff_truncate]
  rfl

theorem aux_eq_lem_8416 {u v : AuxNs2295 p R} (h₀ : wittRingHomCoeffDef u = wittRingHomCoeffDef v) (h₁ : coeffDef_43 u = coeffDef_43 v) : u = v := by
  rw [coeff_eq_lem_153, coeff_eq_lem_153] at h₀
  ext i
  fin_cases i
  exacts [h₀, h₁]

@[simp] theorem aux_eq_zero_lem_1013 : coeffDef_43 (0 : AuxNs2295 p R) = 0 :=
  TruncatedWittVector.coeff_zero p 2 R 1

@[simp] theorem aux_eq_zero_lem_1333 : coeffDef_43 (1 : AuxNs2295 p R) = 0 := by
  rw [← map_one (trunc (p := p) (R := R)), coeff_eq_of_witt_lem_22]
  exact WittVector.one_coeff_eq_of_pos (p := p) (R := R) 1 one_pos

private theorem witt_coeff_eq_lem_11 {A : Type*} [CommRing A] (w : WittVector p A) :
    WittVector.ghostComponent 1 w = p * w.coeff 1 + w.coeff 0 ^ p := by
  simp [WittVector.ghostComponent_apply, wittPolynomial_one]

private theorem coeff_eq_of_witt_lem_6 {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    (x y : WittVector p A) : (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + aux_decl_454 p (x.coeff 0) (y.coeff 0) := by
  have hp : (p : A) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  apply mul_left_cancel₀ hp
  have h := map_add (WittVector.ghostComponent 1) x y
  rw [witt_coeff_eq_lem_11, witt_coeff_eq_lem_11, witt_coeff_eq_lem_11, WittVector.add_coeff_zero] at h
  rw [mul_add, eq_of_prime_lem_22]
  linear_combination h

private theorem coeff_of_witt_lem {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    (x y : WittVector p A) : (x * y).coeff 1 =
      x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 + p * (x.coeff 1 * y.coeff 1) := by
  have hp : (p : A) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  apply mul_left_cancel₀ hp
  have h := map_mul (WittVector.ghostComponent 1) x y
  rw [witt_coeff_eq_lem_11, witt_coeff_eq_lem_11, witt_coeff_eq_lem_11, WittVector.mul_coeff_zero] at h
  linear_combination h

private theorem aux_lem_25395 (x y : WittVector p R) :
    ∃ (f : MvPolynomial (Fin 2 × ℕ) ℤ →+* R) (x' y' : WittVector p (MvPolynomial (Fin 2 × ℕ) ℤ)),
      WittVector.map f x' = x ∧ WittVector.map f y' = y := by
  refine ⟨MvPolynomial.eval₂Hom (Int.castRingHom R) fun q => (![x, y] q.1).coeff q.2,
    WittVector.mk p fun n => MvPolynomial.X (0, n), WittVector.mk p fun n => MvPolynomial.X (1, n), ?_, ?_⟩ <;>
  · ext n
    simp [WittVector.map_coeff]

private theorem coeff_eq_of_witt_lem_27 (x y : WittVector p R) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + aux_decl_454 p (x.coeff 0) (y.coeff 0) := by
  obtain ⟨f, x, y, rfl, rfl⟩ := aux_lem_25395 x y
  rw [← map_add (WittVector.map f) x y, WittVector.map_coeff, coeff_eq_of_witt_lem_6]
  simp only [WittVector.map_coeff, map_add, aux_eq_lem_5860]

private theorem coeff_of_witt_lem_4 (x y : WittVector p R) : (x * y).coeff 1 =
    x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 + p * (x.coeff 1 * y.coeff 1) := by
  obtain ⟨f, x, y, rfl, rfl⟩ := aux_lem_25395 x y
  rw [← map_mul (WittVector.map f) x y, WittVector.map_coeff, coeff_of_witt_lem]
  simp only [WittVector.map_coeff, map_add, map_mul, map_pow, map_natCast]

theorem aux_eq_lem_13689 (u v : AuxNs2295 p R) :
    coeffDef_43 (u + v) = coeffDef_43 u + coeffDef_43 v + aux_decl_454 p (wittRingHomCoeffDef u) (wittRingHomCoeffDef v) := by
  obtain ⟨x, rfl⟩ : ∃ x, trunc x = u := WittVector.truncate_surjective p 2 R u
  obtain ⟨y, rfl⟩ : ∃ y, trunc y = v := WittVector.truncate_surjective p 2 R v
  rw [← map_add]
  simp only [coeff_eq_of_witt_lem_22, coeff_eq_of_witt_lem_44, coeff_eq_of_witt_lem_27]

theorem aux_lem_26237 (u v : AuxNs2295 p R) : coeffDef_43 (u * v) =
    wittRingHomCoeffDef u ^ p * coeffDef_43 v + wittRingHomCoeffDef v ^ p * coeffDef_43 u + p * (coeffDef_43 u * coeffDef_43 v) := by
  obtain ⟨x, rfl⟩ : ∃ x, trunc x = u := WittVector.truncate_surjective p 2 R u
  obtain ⟨y, rfl⟩ : ∃ y, trunc y = v := WittVector.truncate_surjective p 2 R v
  rw [← map_mul]
  simp only [coeff_eq_of_witt_lem_22, coeff_eq_of_witt_lem_44, coeff_of_witt_lem_4]

theorem aux_eq_lem_9828 [CharP R p] (u v : AuxNs2295 p R) :
    coeffDef_43 (u * v) = wittRingHomCoeffDef u ^ p * coeffDef_43 v + wittRingHomCoeffDef v ^ p * coeffDef_43 u := by
  simp [aux_lem_26237]

end AuxNs2295
end aux_sym_5167.aux_sym_3096
