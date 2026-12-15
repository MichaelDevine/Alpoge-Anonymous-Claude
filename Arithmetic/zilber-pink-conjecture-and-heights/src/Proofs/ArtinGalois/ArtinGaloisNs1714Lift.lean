import Mathlib
import Proofs.ArtinGalois.ArtinGaloisNs1714PolynomialRingsNs756
import Proofs.CoreArithmetic.MatrixLinearNs610AbsLe1250

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs1714

namespace ArtinGaloisNs2614

open MatrixLinearNs610

theorem lift {y k k' a : ℕ} (ha : a ≤ absDef_436 k y) (h : k ≤ k') : a ≤ absDef_436 k' y :=
  ha.trans (core_arithmetic_le_lem_1846 h y)

theorem tensor_liouville_le_lem_8 {y k a b : ℕ} (hy : ContainsSpecialLinear y) (ha : a ≤ absDef_436 k y) (hb : b ≤ absDef_436 k y) : a * b ≤ absDef_436 (k + 1) y :=
  up hy (c := 2) (by norm_num) (by rw [sq]; exact Nat.mul_le_mul ha hb)

theorem log_le_lem_14 {y k a b : ℕ} (hy : ContainsSpecialLinear y) (ha : a ≤ absDef_436 k y) (hb : b ≤ absDef_436 k y) : a + b ≤ absDef_436 (k + 1) y := by
  have ht : 65536 ≤ absDef_436 k y := hy.absDef_436 k
  refine up hy (c := 2) (by norm_num) ?_
  nlinarith

theorem artin_galois_le_of_nat_deg_lem {y k a b : ℕ} (hy : ContainsSpecialLinear y) (ha : a ≤ absDef_436 k y) (hb : b ≤ absDef_436 k y) : a ^ b ≤ absDef_436 (k + 2) y :=
  core_arithmetic_le_lem_4890 hy (c := 1) (by norm_num) (ha.trans (core_arithmetic_le_lem_5776 k y)) (by rw [pow_one]; exact hb)

theorem small {y c : ℕ} (hy : ContainsSpecialLinear y) (hc : c ≤ 65536) (k : ℕ) : c ≤ absDef_436 k y :=
  le_trans (le_trans hc hy) (core_arithmetic_le_lem_5336 k y)

theorem artin_galois_le_lem_42 {y B : ℕ} (hy : ContainsSpecialLinear y) (hB : B ≤ y) : ackermannBound B ≤ absDef_436 2 y := by
  have h1 : 10 ^ 58 ≤ absDef_436 1 y := by
    rw [artin_galois_eq_lem_8892, witt_subspace_eq_zero_lem_90]
    calc (10 : ℕ) ^ 58 ≤ 2 ^ 200 := by norm_num
      _ ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hy)
  have h2 : B + 4 ≤ absDef_436 1 y := log_le_lem_14 hy hB (small hy (by norm_num) 0)
  unfold ackermannBound
  exact tensor_liouville_le_lem_8 hy h1 h2

theorem mono_le_lem_42 (n h : ℕ) : Monotone (nu_2 n h) := fun a b hab => by
  unfold nu_2; exact abs_le_lem_1406 _ (by omega)

theorem mono_le_lem_54 (n h : ℕ) (x : ℕ) : x ≤ nu_2 n h x := by
  unfold nu_2; exact le_trans (by omega) (core_arithmetic_le_lem_5336 _ _)

theorem mono_le_lem_118 {ν : ℕ → ℕ} (hν : Monotone ν) (A B D n : ℕ) : Monotone (core_arithmetic_prop_lem_1306 ν A B D n) := fun a b hab => by
  unfold core_arithmetic_prop_lem_1306
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (hν (Nat.pow_le_pow_left hab _))) _

theorem artin_galois_le_lem_2934 {n A B D y : ℕ} (hy : ContainsSpecialLinear y) (hn : n + 10 ≤ y) (hA : A ≤ y) (hB : B ≤ y) (hD : D ≤ y) :
    core_arithmetic_prop_lem_1306 (nu_2 n (4 * ackermannBound B)) A B D n y ≤ absDef_436 (4 * n + 33) y := by
  have h0 : ∀ c, c ≤ 65536 → ∀ k, c ≤ absDef_436 k y := fun c hc k => small hy hc k
  have hy0 : ∀ k, y ≤ absDef_436 k y := fun k => core_arithmetic_le_lem_5336 k y
  have hk := artin_galois_le_lem_42 hy hB
  have h1 : ex n ≤ absDef_436 3 y := by unfold ex; exact abs_le_lem_1406 3 (by omega)
  have h2 : n + 1 ≤ absDef_436 3 y := le_trans (by omega) (hy0 3)
  have hE : ex n ^ (n + 1) ≤ absDef_436 5 y := artin_galois_le_of_nat_deg_lem hy h1 h2
  have hz : y ^ ex n ^ (n + 1) ≤ absDef_436 7 y := artin_galois_le_of_nat_deg_lem hy (hy0 5) hE
  have polynomial_rings_lt_lem_106 : 8 * y ^ ex n ^ (n + 1) ≤ absDef_436 8 y := tensor_liouville_le_lem_8 hy (h0 8 (by norm_num) 7) hz
  have matrix_linear_eq_lem_2406 : 4 * ackermannBound B ≤ absDef_436 8 y := lift (tensor_liouville_le_lem_8 hy (h0 4 (by norm_num) 2) hk) (by norm_num)
  have polynomial_rings_eq_lem_5864 : 6 * n ≤ absDef_436 9 y := lift (tensor_liouville_le_lem_8 hy (h0 6 (by norm_num) 0) (by rw [witt_subspace_eq_zero_lem_90]; omega)) (by norm_num)
  have h_step_hyp_24144 : 8 * y ^ ex n ^ (n + 1) + 4 * ackermannBound B + 6 * n + 16 ≤ absDef_436 11 y :=
    log_le_lem_14 hy (log_le_lem_14 hy (log_le_lem_14 hy polynomial_rings_lt_lem_106 matrix_linear_eq_lem_2406) polynomial_rings_eq_lem_5864) (h0 16 (by norm_num) 10)
  have h_eq_hyp_2426 : nu_2 n (4 * ackermannBound B) (y ^ ex n ^ (n + 1)) ≤ absDef_436 (4 * n + 30) y := by
    unfold nu_2
    calc absDef_436 (4 * n + 19) (8 * y ^ ex n ^ (n + 1) + 4 * ackermannBound B + 6 * n + 16)
        ≤ absDef_436 (4 * n + 19) (absDef_436 11 y) := abs_le_lem_1406 _ h_step_hyp_24144
      _ = absDef_436 (4 * n + 30) y := by rw [abs_le_lem_1250]
  have hAD : 4 * A * D ≤ absDef_436 (4 * n + 30) y :=
    lift (tensor_liouville_le_lem_8 hy (tensor_liouville_le_lem_8 hy (h0 4 (by norm_num) 0) hA) (le_trans hD (hy0 1))) (by omega)
  have hV : 4 * A * D * nu_2 n (4 * ackermannBound B) (y ^ ex n ^ (n + 1)) ≤ absDef_436 (4 * n + 31) y := tensor_liouville_le_lem_8 hy hAD h_eq_hyp_2426
  have h2p : 2 ^ (n + 10) ≤ absDef_436 2 y := by
    refine le_trans ?_ (core_arithmetic_le_lem_5776 1 y)
    rw [artin_galois_eq_lem_8892, witt_subspace_eq_zero_lem_90]; exact Nat.pow_le_pow_right (by norm_num) hn
  have hex : ackermannBound B * 2 ^ (n + 10) ≤ absDef_436 (4 * n + 31) y := lift (tensor_liouville_le_lem_8 hy hk h2p) (by omega)
  have := artin_galois_le_of_nat_deg_lem hy hV hex
  unfold core_arithmetic_prop_lem_1306
  simpa [show 4 * n + 31 + 2 = 4 * n + 33 by omega] using this

theorem abs_le_of_mono_lem_2 {f : ℕ → ℕ} (hf : Monotone f) {M c : ℕ} (hM : ∀ y, M ≤ y → f y ≤ absDef_436 c y) :
    ∀ j, f^[j] M ≤ absDef_436 (j * c) M
  | 0 => by rw [Function.iterate_zero_apply, Nat.zero_mul, witt_subspace_eq_zero_lem_90]
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    calc f (f^[j] M) ≤ f (absDef_436 (j * c) M) := hf (abs_le_of_mono_lem_2 hf hM j)
      _ ≤ absDef_436 c (absDef_436 (j * c) M) := hM _ (core_arithmetic_le_lem_5336 _ _)
      _ = absDef_436 ((j + 1) * c) M := by rw [abs_le_lem_1250]; congr 1; ring

theorem artin_galois_prop_of_mvpoly_poly_lem_70 {n : ℕ} {K : Set ℂ} {δ δ' : ℕ} {p : Ideal (MvPolynomial (Fin n) ℂ)} (h : IsMvpolyPolyAbsExistsPred30 K δ p)
    (hδ : δ ≤ δ') : IsMvpolyPolyAbsExistsPred30 K δ' p := by
  unfold IsMvpolyPolyAbsExistsPred30 at h ⊢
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

theorem artin_galois_prop_of_mvpoly_poly_lem_104 {n : ℕ} {K : Set ℂ} {ω ω' : ℕ} {p : Ideal (MvPolynomial (Fin n) ℂ)} (h : FewOptimal K ω p)
    (hω : ω ≤ ω') : FewOptimal K ω' p := by
  unfold FewOptimal at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2.trans hω, fun q hq => ?_⟩
  obtain ⟨a, b, c⟩ := h3 q hq
  refine ⟨fun S hS => ?_, fun i x hx core_arithmetic_eq_lem_15176 => ?_, fun i k N h1 h2 => (c i k N h1 h2).trans hω⟩
  · unfold IsMvpolyPolyExistsPred94 at a
    obtain ⟨G, hG, h0, hd, core_arithmetic_eq_lem_15176, hc⟩ := a S hS
    exact ⟨G, hG, h0, hd.trans hω, core_arithmetic_eq_lem_15176, hc⟩
  · have hb := b i x hx core_arithmetic_eq_lem_15176
    unfold ArtinGaloisNs2718 at hb ⊢
    obtain ⟨τ, a', b', c', e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := hb
    exact ⟨τ, a', b', c', e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662.trans (by exact_mod_cast hω)⟩

end ArtinGaloisNs2614

open MatrixLinearNs610 ArtinGaloisNs2614

theorem artin_galois_eq_lem_2386 : ArtinGaloisNs444 → IsMvpolyPolyIdealLePred18 → IsMvpolyPolyIdealLePred14 := by
  intro h_eq_hyp_6708 h_step_hyp_51478 A B hA habc n δ D r t K₀ p ht hfd hfr h_eq_hyp_4572
  have hFG : FinitelyGeneratedOfDegree D (K₀.restrictScalars ℚ) := ⟨r, t, K₀, ht, hfd, hfr, rfl⟩
  have hk : 1 ≤ ackermannBound B := Nat.succ_le_of_lt (by unfold ackermannBound; positivity)
  have hyp : MatrixLinearNs104 A B (nu_2 n (4 * ackermannBound B)) n :=
    ⟨hA, habc, mono_le_lem_42 n _, mono_le_lem_54 n _, h_eq_hyp_6708 n _ (by omega)⟩
  have h_step_hyp_56646 : IsMvpolyPolyAbsExistsPred30 ((K₀.restrictScalars ℚ : IntermediateField ℚ ℂ) : Set ℂ)
      (n + δ + A + B + D + 65536) p := artin_galois_prop_of_mvpoly_poly_lem_70 h_eq_hyp_4572 (by omega)
  have hf := h_step_hyp_51478 A B (nu_2 n (4 * ackermannBound B)) n (n + δ + A + B + D + 65536) D (K₀.restrictScalars ℚ) p hyp hFG
    (by omega) (by omega) h_step_hyp_56646
  refine artin_galois_prop_of_mvpoly_poly_lem_104 hf ?_
  have h_norm_lt_hyp_22 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  unfold towerBound
  rw [h_norm_lt_hyp_22]
  calc (core_arithmetic_prop_lem_1306 (nu_2 n (4 * ackermannBound B)) A B D n)^[n + 2] (n + δ + A + B + D + 65536)
      ≤ absDef_436 ((n + 2) * (4 * n + 33)) (n + δ + A + B + D + 65536) :=
        abs_le_of_mono_lem_2 (mono_le_lem_118 (mono_le_lem_42 n _) A B D n)
          (fun y hy => artin_galois_le_lem_2934 (show ContainsSpecialLinear y from le_trans (by omega) hy) (by omega) (by omega) (by omega)
            (by omega)) (n + 2)
    _ ≤ absDef_436 ((n + 3) * (4 * n + 40)) (n + δ + A + B + D + 65536) := core_arithmetic_le_lem_1846 (by nlinarith) _

end ArtinGaloisNs1714
