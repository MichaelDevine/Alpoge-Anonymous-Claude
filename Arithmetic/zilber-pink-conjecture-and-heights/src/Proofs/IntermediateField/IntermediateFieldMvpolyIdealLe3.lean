import Mathlib
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly23
import Proofs.General.ExpEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs3786

namespace IntermediateFieldMvpolyNs54

open AuxNs1566

theorem lift {y k k' a : ℕ} (ha : a ≤ aux_sym_8248 k y) (h : k ≤ k') : a ≤ aux_sym_8248 k' y :=
  ha.trans (aux_le_lem_2757 h y)

theorem aux_sym_351 {y k a b : ℕ} (hy : aux_sym_6058 y) (ha : a ≤ aux_sym_8248 k y) (hb : b ≤ aux_sym_8248 k y) : a * b ≤ aux_sym_8248 (k + 1) y :=
  up hy (c := 2) (by norm_num) (by rw [sq]; exact Nat.mul_le_mul ha hb)

theorem aux_sym_266 {y k a b : ℕ} (hy : aux_sym_6058 y) (ha : a ≤ aux_sym_8248 k y) (hb : b ≤ aux_sym_8248 k y) : a + b ≤ aux_sym_8248 (k + 1) y := by
  have ht : 65536 ≤ aux_sym_8248 k y := hy.aux_sym_8248 k
  refine up hy (c := 2) (by norm_num) ?_
  nlinarith

theorem aux_sym_32 {y k a b : ℕ} (hy : aux_sym_6058 y) (ha : a ≤ aux_sym_8248 k y) (hb : b ≤ aux_sym_8248 k y) : a ^ b ≤ aux_sym_8248 (k + 2) y :=
  aux_lem_23716 hy (c := 1) (by norm_num) (ha.trans (aux_le_lem_9098 k y)) (by rw [pow_one]; exact hb)

theorem small {y c : ℕ} (hy : aux_sym_6058 y) (hc : c ≤ 65536) (k : ℕ) : c ≤ aux_sym_8248 k y :=
  le_trans (le_trans hc hy) (aux_le_lem_8309 k y)

theorem aux_sym_420 {y B : ℕ} (hy : aux_sym_6058 y) (hB : B ≤ y) : aux_sym_10288 B ≤ aux_sym_8248 2 y := by
  have h1 : 10 ^ 58 ≤ aux_sym_8248 1 y := by
    rw [aux_eq_lem_13993, aux_lem_9788]
    calc (10 : ℕ) ^ 58 ≤ 2 ^ 200 := by norm_num
      _ ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hy)
  have h2 : B + 4 ≤ aux_sym_8248 1 y := aux_sym_266 hy hB (small hy (by norm_num) 0)
  unfold aux_sym_10288
  exact aux_sym_351 hy h1 h2

theorem aux_mono_lem_43 (n h : ℕ) : Monotone (aux_sym_344 n h) := fun a b hab => by
  unfold aux_sym_344; exact aux_lem_19385 _ (by omega)

theorem aux_lem_14459 (n h : ℕ) (x : ℕ) : x ≤ aux_sym_344 n h x := by
  unfold aux_sym_344; exact le_trans (by omega) (aux_le_lem_8309 _ _)

theorem aux_mono_lem_146 {ν : ℕ → ℕ} (hν : Monotone ν) (A B D n : ℕ) : Monotone (aux_sym_3818 ν A B D n) := fun a b hab => by
  unfold aux_sym_3818
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (hν (Nat.pow_le_pow_left hab _))) _

theorem aux_le_lem_8302 {n A B D y : ℕ} (hy : aux_sym_6058 y) (hn : n + 10 ≤ y) (hA : A ≤ y) (hB : B ≤ y) (hD : D ≤ y) :
    aux_sym_3818 (aux_sym_344 n (4 * aux_sym_10288 B)) A B D n y ≤ aux_sym_8248 (4 * n + 33) y := by
  have h0 : ∀ c, c ≤ 65536 → ∀ k, c ≤ aux_sym_8248 k y := fun c hc k => small hy hc k
  have hy0 : ∀ k, y ≤ aux_sym_8248 k y := fun k => aux_le_lem_8309 k y
  have hk := aux_sym_420 hy hB
  have h1 : ex n ≤ aux_sym_8248 3 y := by unfold ex; exact aux_lem_19385 3 (by omega)
  have h2 : n + 1 ≤ aux_sym_8248 3 y := le_trans (by omega) (hy0 3)
  have hE : ex n ^ (n + 1) ≤ aux_sym_8248 5 y := aux_sym_32 hy h1 h2
  have hz : y ^ ex n ^ (n + 1) ≤ aux_sym_8248 7 y := aux_sym_32 hy (hy0 5) hE
  have aux_sym_4153 : 8 * y ^ ex n ^ (n + 1) ≤ aux_sym_8248 8 y := aux_sym_351 hy (h0 8 (by norm_num) 7) hz
  have aux_sym_2090 : 4 * aux_sym_10288 B ≤ aux_sym_8248 8 y := lift (aux_sym_351 hy (h0 4 (by norm_num) 2) hk) (by norm_num)
  have aux_sym_8664 : 6 * n ≤ aux_sym_8248 9 y := lift (aux_sym_351 hy (h0 6 (by norm_num) 0) (by rw [aux_lem_9788]; omega)) (by norm_num)
  have h_step_21392 : 8 * y ^ ex n ^ (n + 1) + 4 * aux_sym_10288 B + 6 * n + 16 ≤ aux_sym_8248 11 y :=
    aux_sym_266 hy (aux_sym_266 hy (aux_sym_266 hy aux_sym_4153 aux_sym_2090) aux_sym_8664) (h0 16 (by norm_num) 10)
  have h_step_13830 : aux_sym_344 n (4 * aux_sym_10288 B) (y ^ ex n ^ (n + 1)) ≤ aux_sym_8248 (4 * n + 30) y := by
    unfold aux_sym_344
    calc aux_sym_8248 (4 * n + 19) (8 * y ^ ex n ^ (n + 1) + 4 * aux_sym_10288 B + 6 * n + 16)
        ≤ aux_sym_8248 (4 * n + 19) (aux_sym_8248 11 y) := aux_lem_19385 _ h_step_21392
      _ = aux_sym_8248 (4 * n + 30) y := by rw [aux_eq_lem_8616]
  have hAD : 4 * A * D ≤ aux_sym_8248 (4 * n + 30) y :=
    lift (aux_sym_351 hy (aux_sym_351 hy (h0 4 (by norm_num) 0) hA) (le_trans hD (hy0 1))) (by omega)
  have hV : 4 * A * D * aux_sym_344 n (4 * aux_sym_10288 B) (y ^ ex n ^ (n + 1)) ≤ aux_sym_8248 (4 * n + 31) y := aux_sym_351 hy hAD h_step_13830
  have h2p : 2 ^ (n + 10) ≤ aux_sym_8248 2 y := by
    refine le_trans ?_ (aux_le_lem_9098 1 y)
    rw [aux_eq_lem_13993, aux_lem_9788]; exact Nat.pow_le_pow_right (by norm_num) hn
  have hex : aux_sym_10288 B * 2 ^ (n + 10) ≤ aux_sym_8248 (4 * n + 31) y := lift (aux_sym_351 hy hk h2p) (by omega)
  have := aux_sym_32 hy hV hex
  unfold aux_sym_3818
  simpa [show 4 * n + 31 + 2 = 4 * n + 33 by omega] using this

theorem aux_le_lem_261 {f : ℕ → ℕ} (hf : Monotone f) {M c : ℕ} (hM : ∀ y, M ≤ y → f y ≤ aux_sym_8248 c y) :
    ∀ j, f^[j] M ≤ aux_sym_8248 (j * c) M
  | 0 => by rw [Function.iterate_zero_apply, Nat.zero_mul, aux_lem_9788]
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    calc f (f^[j] M) ≤ f (aux_sym_8248 (j * c) M) := hf (aux_le_lem_261 hf hM j)
      _ ≤ aux_sym_8248 c (aux_sym_8248 (j * c) M) := hM _ (aux_le_lem_8309 _ _)
      _ = aux_sym_8248 ((j + 1) * c) M := by rw [aux_eq_lem_8616]; congr 1; ring

theorem of_mvpoly_ideal_lem_10 {n : ℕ} {K : Set ℂ} {δ δ' : ℕ} {p : Ideal (MvPolynomial (Fin n) ℂ)} (h : complexDef_231 K δ p)
    (hδ : δ ≤ δ') : complexDef_231 K δ' p := by
  unfold complexDef_231 at h ⊢
  have hp : p.radical = p := by
    conv_lhs => rw [h]
    rw [Ideal.radical_idem]; exact h.symm
  apply le_antisymm
  · calc p = _ := h
      _ ≤ (Ideal.span {F | F ∈ p ∧ F.totalDegree ≤ δ' ∧ ∀ m, F.coeff m ∈ K}).radical :=
        Ideal.radical_mono (Ideal.span_mono fun F (hF : F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K) =>
          (⟨hF.1, hF.2.1.trans hδ, hF.2.2⟩ : F ∈ p ∧ F.totalDegree ≤ δ' ∧ ∀ m, F.coeff m ∈ K))
  · calc (Ideal.span {F | F ∈ p ∧ F.totalDegree ≤ δ' ∧ ∀ m, F.coeff m ∈ K}).radical ≤ p.radical :=
        Ideal.radical_mono (Ideal.span_le.2 fun F (hF : F ∈ p ∧ F.totalDegree ≤ δ' ∧ ∀ m, F.coeff m ∈ K) => hF.1)
      _ = p := hp

theorem aux_lem_8730 {n : ℕ} {K : Set ℂ} {ω ω' : ℕ} {p : Ideal (MvPolynomial (Fin n) ℂ)} (h : AuxNs1384 K ω p)
    (hω : ω ≤ ω') : AuxNs1384 K ω' p := by
  unfold AuxNs1384 at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2.trans hω, fun q hq => ?_⟩
  obtain ⟨a, b, c⟩ := h3 q hq
  refine ⟨fun S hS => ?_, fun i x hx aux_sym_6589 => ?_, fun i k N h1 h2 => (c i k N h1 h2).trans hω⟩
  · unfold mvpolyComplexDef_10 at a
    obtain ⟨G, hG, h0, hd, aux_sym_6589, hc⟩ := a S hS
    exact ⟨G, hG, h0, hd.trans hω, aux_sym_6589, hc⟩
  · have hb := b i x hx aux_sym_6589
    unfold AuxNs5915 at hb ⊢
    obtain ⟨τ, a', b', c', e1, e2, aux_sym_7858, aux_sym_755⟩ := hb
    exact ⟨τ, a', b', c', e1, e2, aux_sym_7858, aux_sym_755.trans (by exact_mod_cast hω)⟩

end IntermediateFieldMvpolyNs54

open AuxNs1566 IntermediateFieldMvpolyNs54

theorem aux_lem_7712 : aux_sym_1448 → intermediateFieldMvpolyIdealDef_7 → intermediateFieldMvpolyFinrankDef_4 := by
  intro h_step_38512 h_step_45595 A B hA habc n δ D r t K₀ p ht hfd hfr h_step_26491
  have hFG : AuxNs317 D (K₀.restrictScalars ℚ) := ⟨r, t, K₀, ht, hfd, hfr, rfl⟩
  have hk : 1 ≤ aux_sym_10288 B := Nat.succ_le_of_lt (by unfold aux_sym_10288; positivity)
  have hyp : AuxNs327 A B (aux_sym_344 n (4 * aux_sym_10288 B)) n :=
    ⟨hA, habc, aux_mono_lem_43 n _, aux_lem_14459 n _, h_step_38512 n _ (by omega)⟩
  have h_step_50155 : complexDef_231 ((K₀.restrictScalars ℚ : IntermediateField ℚ ℂ) : Set ℂ)
      (n + δ + A + B + D + 65536) p := of_mvpoly_ideal_lem_10 h_step_26491 (by omega)
  have hf := h_step_45595 A B (aux_sym_344 n (4 * aux_sym_10288 B)) n (n + δ + A + B + D + 65536) D (K₀.restrictScalars ℚ) p hyp hFG
    (by omega) (by omega) h_step_50155
  refine aux_lem_8730 hf ?_
  have h_step_17156 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  unfold aux_sym_1797
  rw [h_step_17156]
  calc (aux_sym_3818 (aux_sym_344 n (4 * aux_sym_10288 B)) A B D n)^[n + 2] (n + δ + A + B + D + 65536)
      ≤ aux_sym_8248 ((n + 2) * (4 * n + 33)) (n + δ + A + B + D + 65536) :=
        aux_le_lem_261 (aux_mono_lem_146 (aux_mono_lem_43 n _) A B D n)
          (fun y hy => aux_le_lem_8302 (show aux_sym_6058 y from le_trans (by omega) hy) (by omega) (by omega) (by omega)
            (by omega)) (n + 2)
    _ ≤ aux_sym_8248 ((n + 3) * (4 * n + 40)) (n + δ + A + B + D + 65536) := aux_le_lem_2757 (by nlinarith) _

end AuxNs3786
