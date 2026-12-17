module
public import Mathlib

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3822
open Polynomial

variable {T T' : Type*} [CommRing T] [CommRing T'] {N : ℕ} {F G L L' : T[X]}

def AuxNs6662 (N : ℕ) (F L : T[X]) : Prop := X ^ N ∣ X * derivative F - F * L

theorem AuxNs6662.congr (h : AuxNs6662 N F L) (hL : X ^ N ∣ L - L') : AuxNs6662 N F L' := by
  unfold AuxNs6662 at *; convert dvd_add h (dvd_mul_of_dvd_right hL F) using 1; ring

theorem AuxNs6662.aux_sym_62 : AuxNs6662 N (1 : T[X]) 0 := ⟨0, by simp⟩

theorem AuxNs6662.mul (h : AuxNs6662 N F L) (h' : AuxNs6662 N G L') : AuxNs6662 N (F * G) (L + L') := by
  unfold AuxNs6662 at *; rw [derivative_mul]
  convert dvd_add (dvd_mul_of_dvd_right h G) (dvd_mul_of_dvd_right h' F) using 1; ring

theorem AuxNs6662.aux_decl_100 {ι : Type*} (s : Finset ι) {F L : ι → T[X]}
    (h : ∀ i ∈ s, AuxNs6662 N (F i) (L i)) :
    AuxNs6662 N (∏ i ∈ s, F i) (∑ i ∈ s, L i) := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact AuxNs6662.aux_sym_62
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).mul (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

theorem AuxNs6662.pow (h : AuxNs6662 N F L) (m : ℕ) : AuxNs6662 N (F ^ m) (m * L) := by
  induction m with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact AuxNs6662.aux_sym_62
  | succ m ih => simpa [pow_succ, add_mul] using ih.mul h

private theorem eq_of_ring_hom_lem_399 (f : T →+* T') :
    X * derivative (F.map f) - F.map f * L.map f = (X * derivative F - F * L).map f := by
  simp [derivative_map]

theorem AuxNs6662.map (h : AuxNs6662 N F L) (f : T →+* T') : AuxNs6662 N (F.map f) (L.map f) := by
  rw [AuxNs6662, eq_of_ring_hom_lem_399]
  simpa using Polynomial.map_dvd f h

theorem AuxNs6662.aux_lem_51 (f : T →+* T') (hf : Function.Injective f)
    (h : AuxNs6662 N (F.map f) (L.map f)) : AuxNs6662 N F L := by
  rw [AuxNs6662, eq_of_ring_hom_lem_399] at h
  refine X_pow_dvd_iff.2 fun m hm => hf ?_
  rw [map_zero, ← coeff_map]; exact X_pow_dvd_iff.1 h m hm

theorem AuxNs6662.comp (h : AuxNs6662 N F L) (c : T) {q : ℕ} (hq : q ≠ 0) :
    AuxNs6662 N (F.comp (C c * X ^ q)) (q * L.comp (C c * X ^ q)) := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hq
  set S : T[X] := C c * X ^ (r + 1) with hS
  have h_step_20085 : X * derivative S = ((r + 1 : ℕ) : T[X]) * S := by
    rw [hS, derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel, C_eq_natCast]
    ring
  have e : X * derivative (F.comp S) - F.comp S * (((r + 1 : ℕ) : T[X]) * L.comp S) =
      ((r + 1 : ℕ) : T[X]) * (X * derivative F - F * L).comp S := by
    simp only [derivative_comp, sub_comp, mul_comp, X_comp]
    linear_combination (derivative F).comp S * h_step_20085
  rw [AuxNs6662, e, hD, mul_comp, pow_comp, X_comp]
  have hX : X ∣ S := dvd_mul_of_dvd_right (dvd_pow_self X hq) _
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hX N) _) _

theorem coeff_eq_of_poly_lem_61 (F : T[X]) (m : ℕ) : (X * derivative F).coeff m = m * F.coeff m := by
  rcases m with _ | m
  · simp
  · rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]; exact mul_comm _ _

theorem AuxNs6662.aux_lem_392 [NoZeroDivisors T] [CharZero T] (h : AuxNs6662 N F L) (h' : AuxNs6662 N G L)
    (h0 : F.coeff 0 = G.coeff 0) (hL : L.coeff 0 = 0) : X ^ N ∣ F - G := by
  have hE : AuxNs6662 N (F - G) L := by
    unfold AuxNs6662 at *; rw [derivative_sub]; convert dvd_sub h h' using 1; ring
  refine X_pow_dvd_iff.2 fun m => ?_
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm
  have hs : ((F - G) * L).coeff m = 0 := by
    rw [coeff_mul]; refine Finset.sum_eq_zero fun aux_sym_9412 hij => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rcases Nat.eq_zero_or_pos aux_sym_9412.2 with h2 | h2
    · rw [h2, hL, mul_zero]
    · rw [ih aux_sym_9412.1 (by omega) (by omega), zero_mul]
  have hc := X_pow_dvd_iff.1 hE m hm
  rw [coeff_sub, coeff_eq_of_poly_lem_61, hs, sub_zero] at hc
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · rw [coeff_sub, h0, sub_self]
  · exact (mul_eq_zero.1 hc).resolve_left (Nat.cast_ne_zero.2 hpos.ne')

def aux_sym_23 (a : ℕ → T) (N : ℕ) : T[X] := ∑ i ∈ Finset.range N, C (a i) * X ^ i

theorem coeff_eq_lem_183 (a : ℕ → T) {m : ℕ} (hm : m < N) : (aux_sym_23 a N).coeff m = a m := by
  rw [aux_sym_23, finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]; simp [hm]

theorem eq_of_ring_hom_lem_196 (a : ℕ → T) (f : T →+* T') : (aux_sym_23 a N).map f = aux_sym_23 (fun i => f (a i)) N := by
  simp only [aux_sym_23, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]

theorem aux_eq_lem_10459 (a : ℕ → T) : aux_sym_23 a (N + 1) = aux_sym_23 a N + C (a N) * X ^ N := by
  simp only [aux_sym_23, Finset.sum_range_succ]

theorem of_finset_coeff_lem {a : ℕ → T}
    (h : ∀ m < N, m * a m = ∑ aux_sym_9412 ∈ Finset.HasAntidiagonal.antidiagonal m, a aux_sym_9412.1 * L.coeff aux_sym_9412.2) :
    AuxNs6662 N (aux_sym_23 a N) L := by
  refine X_pow_dvd_iff.2 fun m hm => ?_
  rw [coeff_sub, coeff_eq_of_poly_lem_61, coeff_eq_lem_183 a hm, h m hm, coeff_mul, sub_eq_zero]
  refine Finset.sum_congr rfl fun aux_sym_9412 hij => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij; rw [coeff_eq_lem_183 a (by omega)]

variable {p : ℕ}

variable (p) in
def polyFinsetSumDef_10 (w : ℕ → T) (J : ℕ) : T[X] := ∑ j ∈ Finset.range J, C (w j) * X ^ p ^ j

theorem eq_of_ring_hom_lem_453 (w : ℕ → T) (J : ℕ) (f : T →+* T') :
    (polyFinsetSumDef_10 p w J).map f = polyFinsetSumDef_10 p (fun j => f (w j)) J := by
  simp only [polyFinsetSumDef_10, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]

theorem coeff_eq_zero_lem_15 (hp : p ≠ 0) (w : ℕ → T) (J : ℕ) : (polyFinsetSumDef_10 p w J).coeff 0 = 0 := by
  rw [polyFinsetSumDef_10, finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [coeff_C_mul_X_pow]; simp [hp, (pow_ne_zero j hp).symm]

theorem aux_lem_32388 (hp : p ≠ 0) (w : ℕ → T) {J J' : ℕ} (aux_sym_5952 : N ≤ p ^ J) (hJ' : N ≤ p ^ J') :
    X ^ N ∣ polyFinsetSumDef_10 p w J - polyFinsetSumDef_10 p w J' := by
  have key : ∀ {A B : ℕ}, N ≤ p ^ A → A ≤ B → X ^ N ∣ polyFinsetSumDef_10 p w B - polyFinsetSumDef_10 p w A := by
    intro A B hA hAB
    rw [polyFinsetSumDef_10, polyFinsetSumDef_10, ← Finset.sum_range_add_sum_Ico _ hAB, add_sub_cancel_left]
    refine Finset.dvd_sum fun j hj => dvd_mul_of_dvd_right (pow_dvd_pow X ?_) _
    exact hA.trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hp) (Finset.mem_Ico.1 hj).1)
  rcases le_total J J' with hle | hle
  · rw [← neg_sub, dvd_neg]; exact key aux_sym_5952 hle
  · exact key hJ' hle

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3822
