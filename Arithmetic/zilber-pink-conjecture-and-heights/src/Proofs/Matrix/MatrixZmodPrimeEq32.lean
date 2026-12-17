import Mathlib
import Proofs.IntermediateField.IntermediateFieldMatrixFinrank12

set_option autoImplicit false

namespace aux_sym_6671.AuxNs64
open scoped Matrix

theorem aux_eq_lem_15929 {n : ℕ} (κ A A' : aux_sym_5046 n ℤ) (j l : Fin n) :
    (Aᵀ * κ * A') j l = (fun i => A i j) ⬝ᵥ (κ *ᵥ fun i => A' i l) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem aux_eq_lem_15071 {n : ℕ} (κ : aux_sym_5046 n ℤ) (hκ : κᵀ = κ) (v w : aux_sym_3583 n ℤ) :
    v ⬝ᵥ (κ *ᵥ w) = w ⬝ᵥ (κ *ᵥ v) := by
  have h : ∀ i j, κ i j = κ j i := fun i j => by rw [← Matrix.transpose_apply κ j i, hκ]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h]; ring

theorem aux_lem_12416 {n : ℕ} (κ : aux_sym_5046 n ℤ) (hκ : κᵀ = κ) (X c c' : aux_sym_3583 n ℤ) (s s' P : ℤ) :
    (s • X + P • c) ⬝ᵥ (κ *ᵥ (s' • X + P • c')) =
      s * s' * (X ⬝ᵥ (κ *ᵥ X)) + P * (s * (X ⬝ᵥ (κ *ᵥ c')) + s' * (X ⬝ᵥ (κ *ᵥ c))) +
        P ^ 2 * (c ⬝ᵥ (κ *ᵥ c')) := by
  have h := aux_eq_lem_15071 κ hκ c X
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  linear_combination P * s' * h

theorem eq_of_matrix_zmod_lem_52 {n p : ℕ} [NeZero p] (A : aux_sym_5046 n ℤ) (x u : aux_sym_3583 n (ZMod p))
    (h : A.map Int.cast = Matrix.vecMulVec x u) (j : Fin n) :
    ∃ c : aux_sym_3583 n ℤ, (fun i => A i j) = ((u j).val : ℤ) • (fun i => ((x i).val : ℤ)) + (p : ℤ) • c := by
  have hd : ∀ i, (p : ℤ) ∣ A i j - ((u j).val : ℤ) * ((x i).val : ℤ) := by
    intro i
    rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
    have h1 := congrFun (congrFun h i) j
    simp only [Matrix.map_apply, Matrix.vecMulVec_apply] at h1
    have e1 : ((((u j).val : ℕ) : ℤ) : ZMod p) = u j := by simp
    have e2 : ((((x i).val : ℕ) : ℤ) : ZMod p) = x i := by simp
    rw [Int.cast_sub, Int.cast_mul, e1, e2, h1, mul_comm, sub_self]
  choose c hc using hd
  refine ⟨c, funext fun i => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [hc i]

theorem aux_lem_25272 {p : ℤ} (hp : p ≠ 0) {a b : ℤ} (h : p ^ 2 ∣ p * a + p ^ 2 * b) : p ∣ a := by
  have h2 : p ^ 2 ∣ p * a := by
    have := dvd_sub h (dvd_mul_right (p ^ 2) b)
    rwa [add_sub_cancel_right] at this
  rw [pow_two] at h2
  exact (mul_dvd_mul_iff_left hp).mp h2

theorem zmod_ne_zero_of_prime_lem_11 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')

theorem of_zmod_prime_lem_16 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (q u0 aux_sym_5432 h_step_50467 aux_sym_2324 h_step_22060 h_step_54063 v0 aux_sym_849 h_step_15359 aux_sym_2124 aux_sym_6424 h_step_8962 C : ℤ)
    (hu0 : ((u0 : ℤ) : ZMod p) ≠ 0) (aux_sym_10642 : ((v0 : ℤ) : ZMod p) ≠ 0)
    (h_step_44196 : (p : ℤ) ^ 2 ∣ u0 * u0 * q + p * (u0 * aux_sym_5432 + u0 * aux_sym_5432) + p ^ 2 * h_step_50467)
    (hj0 : (p : ℤ) ^ 2 ∣ aux_sym_2324 * u0 * q + p * (aux_sym_2324 * aux_sym_5432 + u0 * h_step_22060) + p ^ 2 * h_step_54063)
    (h_step_35882 : (p : ℤ) ^ 2 ∣ v0 * v0 * q + p * (v0 * aux_sym_849 + v0 * aux_sym_849) + p ^ 2 * h_step_15359)
    (h_step_51346 : (p : ℤ) ^ 2 ∣ aux_sym_2124 * v0 * q + p * (aux_sym_2124 * aux_sym_849 + v0 * aux_sym_6424) + p ^ 2 * h_step_8962) :
    (p : ℤ) ^ 2 ∣ aux_sym_2324 * aux_sym_2124 * q + p * (aux_sym_2324 * aux_sym_6424 + aux_sym_2124 * h_step_22060) + p ^ 2 * C := by
  have h2 := zmod_ne_zero_of_prime_lem_11 hp2
  have hP : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have aux_sym_7755 : ∀ a : ℤ, (p : ℤ) ∣ a → ((a : ℤ) : ZMod p) = 0 :=
    fun a h => (CharP.intCast_eq_zero_iff (ZMod p) p a).mpr h
  have hq : (p : ℤ) ∣ q := by
    have h1 : (p : ℤ) ∣ u0 * u0 * q := by
      have h3 := (dvd_pow_self (p : ℤ) two_ne_zero).trans h_step_44196
      have h4 : (p : ℤ) ∣ p * (u0 * aux_sym_5432 + u0 * aux_sym_5432) + p ^ 2 * h_step_50467 :=
        dvd_add (dvd_mul_right _ _) ((dvd_pow_self (p : ℤ) two_ne_zero).trans (dvd_mul_right _ _))
      have h5 := dvd_sub h3 h4
      rwa [show u0 * u0 * q + p * (u0 * aux_sym_5432 + u0 * aux_sym_5432) + p ^ 2 * h_step_50467 -
        (p * (u0 * aux_sym_5432 + u0 * aux_sym_5432) + p ^ 2 * h_step_50467) = u0 * u0 * q by ring] at h5
    have aux_sym_10106 := aux_sym_7755 _ h1
    push_cast at aux_sym_10106
    rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
    exact (mul_eq_zero.mp aux_sym_10106).resolve_left (mul_ne_zero hu0 hu0)
  obtain ⟨q', rfl⟩ := hq
  have aux_sym_1305 := aux_sym_7755 _ (aux_lem_25272 hP (a := u0 * u0 * q' + (u0 * aux_sym_5432 + u0 * aux_sym_5432)) (b := h_step_50467)
    (by convert h_step_44196 using 1; ring))
  have fj := aux_sym_7755 _ (aux_lem_25272 hP (a := aux_sym_2324 * u0 * q' + (aux_sym_2324 * aux_sym_5432 + u0 * h_step_22060)) (b := h_step_54063)
    (by convert hj0 using 1; ring))
  have aux_sym_6713 := aux_sym_7755 _ (aux_lem_25272 hP (a := v0 * v0 * q' + (v0 * aux_sym_849 + v0 * aux_sym_849)) (b := h_step_15359)
    (by convert h_step_35882 using 1; ring))
  have aux_sym_8265 := aux_sym_7755 _ (aux_lem_25272 hP (a := aux_sym_2124 * v0 * q' + (aux_sym_2124 * aux_sym_849 + v0 * aux_sym_6424)) (b := h_step_8962)
    (by convert h_step_51346 using 1; ring))
  push_cast at aux_sym_1305 fj aux_sym_6713 aux_sym_8265
  have a0 : 2 * (aux_sym_5432 : ZMod p) + u0 * q' = 0 := by
    have h7 : (u0 : ZMod p) * (2 * aux_sym_5432 + u0 * q') = 0 := by linear_combination aux_sym_1305
    exact (mul_eq_zero.mp h7).resolve_left hu0
  have aux_sym_10368 : 2 * (h_step_22060 : ZMod p) + aux_sym_2324 * q' = 0 := by
    have h7 : (u0 : ZMod p) * (2 * h_step_22060 + aux_sym_2324 * q') = 0 := by
      linear_combination 2 * fj - (aux_sym_2324 : ZMod p) * a0
    exact (mul_eq_zero.mp h7).resolve_left hu0
  have aux_sym_3389 : 2 * (aux_sym_849 : ZMod p) + v0 * q' = 0 := by
    have h7 : (v0 : ZMod p) * (2 * aux_sym_849 + v0 * q') = 0 := by linear_combination aux_sym_6713
    exact (mul_eq_zero.mp h7).resolve_left aux_sym_10642
  have aux_sym_3452 : 2 * (aux_sym_6424 : ZMod p) + aux_sym_2124 * q' = 0 := by
    have h7 : (v0 : ZMod p) * (2 * aux_sym_6424 + aux_sym_2124 * q') = 0 := by
      linear_combination 2 * aux_sym_8265 - (aux_sym_2124 : ZMod p) * aux_sym_3389
    exact (mul_eq_zero.mp h7).resolve_left aux_sym_10642
  have hG : (p : ℤ) ∣ aux_sym_2324 * aux_sym_2124 * q' + (aux_sym_2324 * aux_sym_6424 + aux_sym_2124 * h_step_22060) := by
    rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
    push_cast
    have h7 : (2 : ZMod p) * (aux_sym_2324 * aux_sym_2124 * q' + (aux_sym_2324 * aux_sym_6424 + aux_sym_2124 * h_step_22060)) = 0 := by
      linear_combination (aux_sym_2324 : ZMod p) * aux_sym_3452 + (aux_sym_2124 : ZMod p) * aux_sym_10368
    exact (mul_eq_zero.mp h7).resolve_left h2
  obtain ⟨t, ht⟩ := hG
  exact ⟨t + C, by linear_combination (p : ℤ) * ht⟩

theorem aux_lem_7640 : zmodPrimeDef_12 := by
  intro n p κ B B' x hp hp2 hκ hA
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨hB, u, hu, h_step_53770⟩ := hA B (Set.mem_insert _ _)
  obtain ⟨hB', u', hu', h_step_23736⟩ := hA B' (Set.mem_insert_of_mem _ rfl)
  choose c hc using eq_of_matrix_zmod_lem_52 B x u h_step_53770
  choose c' hc' using eq_of_matrix_zmod_lem_52 B' x u' h_step_23736
  have aux_sym_6188 : ∀ A A' : aux_sym_5046 n ℤ, aux_sym_2711 (p ^ 2) (Aᵀ * κ * A') 0 → ∀ j l,
      (p : ℤ) ^ 2 ∣ (fun i => A i j) ⬝ᵥ (κ *ᵥ fun i => A' i l) := by
    intro A A' h j l
    have h1 := h j l
    rw [sub_zero, aux_eq_lem_15929] at h1
    exact_mod_cast h1
  obtain ⟨aux_sym_3336, hj0⟩ : ∃ j, u j ≠ 0 := by
    by_contra h; push_neg at h; exact hu (funext h)
  obtain ⟨aux_sym_7933, h_step_17229⟩ : ∃ l, u' l ≠ 0 := by
    by_contra h; push_neg at h; exact hu' (funext h)
  have aux_sym_3836 : ∀ a : ZMod p, ((((a.val : ℕ) : ℤ)) : ZMod p) = a := fun a => by simp
  have hu0 : ((((u aux_sym_3336).val : ℤ)) : ZMod p) ≠ 0 := by rw [aux_sym_3836]; exact hj0
  have aux_sym_10642 : ((((u' aux_sym_7933).val : ℤ)) : ZMod p) ≠ 0 := by rw [aux_sym_3836]; exact h_step_17229
  intro j l
  have h_step_44196 := aux_sym_6188 B B hB aux_sym_3336 aux_sym_3336
  rw [hc aux_sym_3336, aux_lem_12416 κ hκ] at h_step_44196
  have h_step_48126 := aux_sym_6188 B B hB j aux_sym_3336
  rw [hc j, hc aux_sym_3336, aux_lem_12416 κ hκ] at h_step_48126
  have h_step_35882 := aux_sym_6188 B' B' hB' aux_sym_7933 aux_sym_7933
  rw [hc' aux_sym_7933, aux_lem_12416 κ hκ] at h_step_35882
  have h_step_51346 := aux_sym_6188 B' B' hB' l aux_sym_7933
  rw [hc' l, hc' aux_sym_7933, aux_lem_12416 κ hκ] at h_step_51346
  rw [sub_zero, aux_eq_lem_15929, hc j, hc' l, aux_lem_12416 κ hκ]
  push_cast
  exact of_zmod_prime_lem_16 hp2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu0 aux_sym_10642 h_step_44196 h_step_48126 h_step_35882 h_step_51346

end aux_sym_6671.AuxNs64
