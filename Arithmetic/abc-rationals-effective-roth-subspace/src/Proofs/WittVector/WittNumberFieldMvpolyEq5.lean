import Proofs.Derivation.DerivationMvpolyPolyEq36
import Proofs.MvPolynomial.MvpolyPolyMatrixIff6
import Proofs.Polynomial.PolyFinsetCoeff10

noncomputable section

namespace aux_sym_4781.AuxNs6255

open NumberField Polynomial Module aux_sym_4249 aux_sym_5167 aux_sym_5167.D aux_sym_4249.AuxNs4096.aux_sym_9450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

private theorem aux_eq_lem_3810 {a N : ℕ} (hN : 1 ≤ N) :
    a * (N - 1) * (N - 1) + (a * N - a) = a * N * (N - 1) := by
  have haN : a ≤ a * N := Nat.le_mul_of_pos_right a hN
  zify [hN, haN]
  ring

private theorem aux_lem_26543 {p a N : ℕ} (hN : 1 ≤ N) (hD : (a + 1) * p ≤
    auxDef_3432 p a N) :
    p + p * (a * (N - 1) * (N - 1)) + (auxDef_3432 p a N - (a + 1) * p) + p * (a * N) =
      p * (a * N * (N - 1)) + auxDef_3432 p a N := by
  zify [hN, hD]
  simp only [auxDef_3432]
  push_cast
  ring

private theorem aux_lem_18793 {p a N : ℕ} (hN : 1 ≤ N) (haN : 1 ≤ a * N)
    (hD : (a + 1) * p ≤ auxDef_3432 p a N) (h2 : 2 * p ≤ p * (a * N * (N - 1)) +
        auxDef_3432 p a N) :
    p * (a * (N - 1) * (N - 1)) + (auxDef_3432 p a N - (a + 1) * p) + p * (a * N - 1) =
      p * (a * N * (N - 1)) + auxDef_3432 p a N - 2 * p := by
  zify [hN, haN, hD, h2]
  simp only [auxDef_3432]
  push_cast
  ring

theorem aux_lem_30228 : AuxNs6255.wittMvpolyPolyDef_9 := by
  intro p _ K _ _ _ a N aux_sym_5668 C0 b hL _ hA q qs aux_sym_626 R R' h_step_10557 h_step_50624 hq hqs hqt
  obtain ⟨α, β, lam, h_step_41128⟩ := hL.fld_1877
  have aux_sym_4336 := h_step_41128.fld_2949
  obtain ⟨aux_sym_4153, hN2, hmonic, aux_sym_8921, hwG, -, -, h_step_24442, hwb, h_step_6102, hwc, -, -, -⟩ := hA
  obtain ⟨hmul, aux_sym_1264, hmono, hdt, aux_sym_2511, aux_sym_2075, h_step_29593, -⟩ := AuxNs6255.aux_lem_28977 K a
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hN1 : 1 ≤ N := by omega
  have h_step_32749 : 1 ≤ a * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have h_step_7226 : a ≤ a * N := Nat.le_mul_of_pos_right a (by omega)
  have aux_sym_2568 : (a + 1) * p ≤ auxDef_3432 p a N :=
      by simp only [auxDef_3432]; nlinarith
  have h_step_16127 : 2 * p ≤ auxDef_3432 p a N := by simp only [auxDef_3432]; nlinarith
  have h_step_39059 : a * N ≤ a * N * (N - 1) := Nat.le_mul_of_pos_right _ (by omega)
  have aux_sym_4641 := aux_lem_26543 hN1 aux_sym_2568
  have h_step_2955 : 2 * p ≤ p * (a * N * (N - 1)) + auxDef_3432 p a N := by omega
  have aux_sym_9959 := aux_lem_18793 hN1 h_step_32749 aux_sym_2568 h_step_2955
  have aux_sym_6735 := aux_eq_lem_3810 (a := a) hN1
  simp only [polyDef_124]
  unfold polyDef_123 at h_step_50624
  generalize h_step_6257 : aux_sym_5668.map (MvPolynomial.map (wittRingHomPrimeDef (p := p) (K := K))) = aux_sym_5986 at *
  generalize hG : AuxNs6255.aux_sym_3584 aux_sym_5986 = G at *
  generalize hc : mvpolyPolyAevalDef C0 = c at *
  generalize hΔ : mvpolyPolyAevalDef_6 (aux_sym_81 aux_sym_5986 (derivative aux_sym_5986)) = Δ at *
  generalize hD : auxDef_3432 p a N = D at *
  generalize hδ : a * N * (N - 1) = δ at *
  generalize h_step_42796 : a * (N - 1) * (N - 1) = aux_sym_8738 at *
  generalize hk : auxDef_12160 p N = k at *
  have h_step_4092 : a * N ≤ p * δ + D - 2 * p := by
    have : a * N ≤ p * δ := le_trans h_step_39059 (Nat.le_mul_of_pos_left δ hp1)
    omega
  have h_step_39317 : ∀ {n m : ℤ} {u : K[X][X]}, n = m → aux_sym_5568 a n u → aux_sym_5568 a m u :=
      fun h hu => h ▸ hu
  have aux_sym_9586 : ∀ {n m : ℤ} {u : K[X][X]}, n ≤ m → aux_sym_5568 a n u → aux_sym_5568 a m u :=
    fun h hu => hmono _ _ _ h hu
  have h_step_52571 : ∀ {n m : ℕ} {u v : K[X][X]}, aux_sym_5568 a n u → aux_sym_5568 a m v →
      aux_sym_5568 a ((n + m : ℕ) : ℤ) (u * v) :=
    fun hu aux_sym_6589 => h_step_39317 (by push_cast; ring) (hmul _ _ _ _ hu aux_sym_6589)
  have h_step_18792 : ∀ {n : ℕ} {u v : K[X][X]}, aux_sym_5568 a n u → aux_sym_5568 a n v → aux_sym_5568 a n (u - v) :=
    fun hu aux_sym_6589 => (aux_sym_1264 _ _ _ hu aux_sym_6589).2
  have h_step_54584 : aux_sym_5568 a ((0 : ℕ) : ℤ) (1 : K[X][X]) := by
    intro i hi
    rcases eq_or_ne i 0 with rfl | h
    · simp
    · simp [Polynomial.coeff_one, h] at hi
  have h_step_35478 : ∀ {n : ℕ} {u : K[X][X]} (m : ℕ), aux_sym_5568 a n u → aux_sym_5568 a ((m * n : ℕ) : ℤ) (u ^
      m) := by
    intro n u m hu
    induction m with
    | zero => simpa using h_step_54584
    | succ m ih => rw [pow_succ, Nat.succ_mul]; exact h_step_52571 ih hu
  have h_step_11502 : aux_sym_5568 a ((D - (a + 1) * p : ℕ) : ℤ) qs :=
    h_step_39317 (by push_cast [Nat.cast_sub aux_sym_2568]; ring) hqs
  have h_step_49762 : aux_sym_5568 a ((D - 2 * p : ℕ) : ℤ) aux_sym_626 := h_step_39317
      (by push_cast [Nat.cast_sub h_step_16127]; ring) hqt
  have h_step_20824 : aux_sym_5568 a (aux_sym_8738 : ℕ) b := h_step_39317 (by rw [← h_step_42796]; push_cast [Nat.cast_sub hN1]; ring) hwb
  have h_step_7475 : aux_sym_5568 a ((p * (a * N) : ℕ) : ℤ) c := h_step_39317 (by push_cast; ring) hwc
  have h_step_27925 : aux_sym_5568 a ((a * N : ℕ) : ℤ) G := h_step_39317 (by push_cast; ring) hwG
  have h_step_26496 : aux_sym_5568 a ((a * N - a : ℕ) : ℤ) (derivative G) :=
    h_step_39317 (by push_cast [Nat.cast_sub h_step_7226]; ring) (aux_sym_2511 _ _ h_step_27925)
  have h_step_24628 : aux_sym_5568 a ((a * N - 1 : ℕ) : ℤ) (polySumDef_37 G) :=
    h_step_39317 (by push_cast [Nat.cast_sub h_step_32749]; ring) (hdt _ _ h_step_27925)
  have h_step_392 : Δ ≠ 0 := by
    rintro rfl
    rw [natDegree_zero] at h_step_24442
    omega
  have h_step_41132 : aux_sym_5568 a (δ : ℕ) (C Δ) := by
    have h' := (h_step_29593 ((0 : ℕ) : ℤ) Δ 1 h_step_392).2 h_step_54584
    rw [mul_one, h_step_24442] at h'
    exact h_step_39317 (by simp) h'
  have h_step_14946 : aux_sym_5568 a ((p * δ + D : ℕ) : ℤ) R := by
    refine aux_sym_9586 ?_ h_step_50624.1
    push_cast
    linarith [(Nat.cast_nonneg k : (0 : ℤ) ≤ k)]
  have h_step_47292 : aux_sym_5568 a ((p * δ + D - 2 * p : ℕ) : ℤ) R' := by
    refine aux_sym_9586 ?_ h_step_50624.2
    push_cast [Nat.cast_sub h_step_2955]
    linarith [(Nat.cast_nonneg k : (0 : ℤ) ≤ k)]
  obtain ⟨hb1, h_step_3237⟩ := h_step_6102
  have h_step_52298 : aux_sym_5568 a ((δ - a * N : ℕ) : ℤ) hb1 := by
    have hnum : aux_sym_5568 a (δ : ℕ) (C Δ - b * derivative G) :=
      h_step_18792 h_step_41132 (h_step_39317 (by rw [aux_sym_6735]) (h_step_52571 h_step_20824 h_step_26496))
    have h' := (aux_sym_2075 N _ G _ hmonic aux_sym_8921 hwG hnum).2
    rw [h_step_3237, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact h_step_39317 (by push_cast [Nat.cast_sub h_step_39059]; ring) h'
  obtain ⟨h1, h_step_23650⟩ := h_step_10557.1
  have h_step_7269 : aux_sym_5568 a ((p * δ + D - a * N : ℕ) : ℤ) h1 := by
    have t1 : aux_sym_5568 a ((p * δ + D : ℕ) : ℤ) (C (Δ ^ p) * q) := by
      rw [C_pow]
      exact h_step_52571 (h_step_35478 p h_step_41132) hq
    have t2 : aux_sym_5568 a ((p * δ + D : ℕ) : ℤ) (b ^ p * c * qs) :=
      aux_sym_9586 (by rw [← aux_sym_4641]; push_cast; linarith) (h_step_52571 (h_step_52571 (h_step_35478 p h_step_20824) h_step_7475) h_step_11502)
    have h' := (aux_sym_2075 N _ G _ hmonic aux_sym_8921 hwG (h_step_18792 (h_step_18792 t1 t2) h_step_14946)).2
    rw [h_step_23650, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact h_step_39317 (by push_cast [Nat.cast_sub (le_trans h_step_4092 (Nat.sub_le _ _))]; ring) h'
  obtain ⟨h2, h_step_269⟩ := h_step_10557.2
  have h_step_28138 : aux_sym_5568 a ((p * δ + D - 2 * p - a * N : ℕ) : ℤ) h2 := by
    have t1 : aux_sym_5568 a ((p * δ + D - 2 * p : ℕ) : ℤ) (C (Δ ^ p) * aux_sym_626) := by
      rw [C_pow]
      exact h_step_39317 (by congr 1; omega) (h_step_52571 (h_step_35478 p h_step_41132) h_step_49762)
    have t2 : aux_sym_5568 a ((p * δ + D - 2 * p : ℕ) : ℤ) (b ^ p * polySumDef_37 G ^ p * qs) :=
      h_step_39317 (by rw [← aux_sym_9959]; push_cast; ring) (h_step_52571 (h_step_52571 (h_step_35478 p h_step_20824) (h_step_35478 p h_step_24628)) h_step_11502)
    have h' := (aux_sym_2075 N _ G _ hmonic aux_sym_8921 hwG (h_step_18792 (h_step_18792 t1 t2) h_step_47292)).2
    rw [h_step_269, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact h_step_39317 (by push_cast [Nat.cast_sub h_step_4092]; ring) h'
  have hCF : AuxNs2396 a (a * N) aux_sym_5986 := by
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · rcases Nat.lt_or_ge N i with h | h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [aux_sym_4336.deg]; exact h)]
        exact MvPolynomial.isHomogeneous_zero _ _ _
      · rw [← Nat.mul_sub]
        exact aux_sym_4336.hom i h
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [aux_sym_4336.deg]; exact Nat.lt_of_mul_lt_mul_left hi)
  have h_step_18940 := hCF.aux_lem_224
  have h_step_27398 : (aux_sym_81 aux_sym_5986 (derivative aux_sym_5986)).IsHomogeneous δ := by
    have h' := of_coeff_lem_15 aux_sym_4336 h_step_18940.1 h_step_18940.2
    rwa [show N * (a * N - a) = δ by rw [← hδ]; zify [h_step_7226, hN1]; ring] at h'
  have ev : ∀ ξ : Fin 3 × Fin 2 → K, ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ξ (aux_decl_236 K (mvpolyEvalDef_25 aux_sym_5986)) =
        ξ (0, 0) ^ (a * N) * polyEvalDef_24 G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (aux_decl_236 K (MvPolynomial.pderiv 1 (mvpolyEvalDef_25 aux_sym_5986))) =
        ξ (0, 0) ^ (a * N - a) *
          polyEvalDef_24 (derivative G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (aux_decl_236 K (MvPolynomial.pderiv 2 (mvpolyEvalDef_25 aux_sym_5986))) =
        ξ (0, 0) ^ (a * N - 1) * polyEvalDef_24 (polySumDef_37 G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)
            ∧
      MvPolynomial.eval ξ (aux_decl_236 K C0) =
        ξ (0, 0) ^ (p * (a * N)) * polyEvalDef_24 c (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (aux_decl_236 K (MvPolynomial.rename ![(0 : Fin 3), 2] (aux_sym_81 aux_sym_5986 (derivative
          aux_sym_5986)))) =
        ξ (0, 0) ^ δ * Δ.eval (ξ (2, 0) / ξ (0, 0)) := by
    intro ξ hx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [mvpoly_eval_lem_13 hCF ξ hx, hG]
    · rw [mvpoly_eq_lem_160, mvpoly_eval_lem_13 h_step_18940 ξ hx, aux_eq_lem_14610, hG]
    · rw [mvpoly_eq_lem_142, mvpoly_eval_lem_13 hCF.aux_lem_27431 ξ hx, aux_eq_lem_2677, hG]
    · rw [mvpoly_eval_lem_17 hL.aux_sym_10902 ξ hx, hc]
    · rw [mvpoly_eval_lem_19 h_step_27398 ξ hx, hΔ]
  have aux_sym_6200 := hL.witt_mvpoly_fld
  rw [mvpoly_eq_of_ring_hom_lem_25, h_step_6257] at aux_sym_6200
  have h_step_26054 := mvpoly_lem_131 C0 (aux_lem_642 hCF)
  rw [← aux_sym_6200] at h_step_26054
  set aux_sym_4170 := (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittMvpolyDef_11 p K)
      (mvpolyEvalDef_25 aux_sym_5668)).coeff 1
  set h_step_35047 := aux_decl_236 K (MvPolynomial.rename ![(0 : Fin 3), 2] (aux_sym_81 aux_sym_5986 (derivative aux_sym_5986)))
  set aux_sym_5737 := aux_decl_236 K (mvpolyEvalDef_25 aux_sym_5986)
  set auxDef_3015 := aux_decl_236 K (MvPolynomial.pderiv 1 (mvpolyEvalDef_25 aux_sym_5986))
  set aux_sym_7093 := aux_decl_236 K (MvPolynomial.pderiv 2 (mvpolyEvalDef_25 aux_sym_5986))
  set x0 : mvpolyDef_105 K := MvPolynomial.X ((0 : Fin 3), (0 : Fin 2))
  have h_step_12015 : h_step_35047 - mvpolySumDef_27 a aux_sym_8738 b * auxDef_3015 = aux_sym_5737 * mvpolySumDef_27 a (δ - a * N) hb1 := by
    refine eq_of_mvpoly_eval_lem_5 ((0 : Fin 3), (0 : Fin 2)) fun ξ hx => ?_
    obtain ⟨e0, aux_sym_5223, -, -, h_step_30130⟩ := ev ξ hx
    have h_step_40528 := congrArg (fun u => polyEvalDef_24 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) h_step_3237
    simp only [aux_eq_lem_16108, aux_eq_lem_3116, aux_eq_lem_7426] at h_step_40528
    rw [map_sub, map_mul, map_mul, h_step_30130, aux_sym_5223, e0, mvpoly_eval_of_poly_lem h_step_20824 ξ hx, mvpoly_eval_of_poly_lem h_step_52298 ξ hx]
    set x := ξ (0, 0)
    have aux_sym_5336 : x ^ aux_sym_8738 * x ^ (a * N - a) = x ^ δ := by rw [← pow_add, aux_sym_6735]
    have aux_sym_5555 : x ^ (a * N) * x ^ (δ - a * N) = x ^ δ := by rw [← pow_add, Nat.add_sub_cancel' h_step_39059]
    linear_combination x ^ δ * h_step_40528 - (polyEvalDef_24 b _ _ * polyEvalDef_24 (derivative G) _ _) * aux_sym_5336 -
      (polyEvalDef_24 G _ _ * polyEvalDef_24 hb1 _ _) * aux_sym_5555
  have hB1 : h_step_35047 ^ p * mvpolySumDef_27 a D q - x0 ^ p * mvpolySumDef_27 a aux_sym_8738 b ^ p * mvpolySumDef_27 a (D - (a
      + 1) * p) qs *
      aux_decl_236 K C0 - mvpolySumDef_27 a (p * δ + D) R = aux_sym_5737 * mvpolySumDef_27 a (p * δ + D - a * N) h1 :=
          by
    refine eq_of_mvpoly_eval_lem_5 ((0 : Fin 3), (0 : Fin 2)) fun ξ hx => ?_
    obtain ⟨e0, -, -, aux_sym_2158, h_step_30130⟩ := ev ξ hx
    have h_step_40528 := congrArg (fun u => polyEvalDef_24 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) h_step_23650
    simp only [aux_eq_lem_16108, aux_eq_lem_3116, aux_eq_lem_3929, aux_eq_lem_7426, Polynomial.eval_pow] at h_step_40528
    simp only [x0, map_sub, map_mul, map_pow, MvPolynomial.eval_X]
    rw [h_step_30130, e0, aux_sym_2158, mvpoly_eval_of_poly_lem hq ξ hx, mvpoly_eval_of_poly_lem h_step_20824 ξ hx, mvpoly_eval_of_poly_lem h_step_11502 ξ hx,
      mvpoly_eval_of_poly_lem h_step_14946 ξ hx, mvpoly_eval_of_poly_lem h_step_7269 ξ hx]
    set x := ξ (0, 0)
    have aux_sym_5336 : (x ^ δ) ^ p * x ^ D = x ^ (p * δ + D) := by rw [← pow_mul, ← pow_add, mul_comm δ p]
    have aux_sym_5555 : x ^ p * (x ^ aux_sym_8738) ^ p * x ^ (D - (a + 1) * p) * x ^ (p * (a * N)) =
        x ^ (p * δ + D) := by
      rw [← aux_sym_4641]
      ring
    have aux_sym_3657 : x ^ (a * N) * x ^ (p * δ + D - a * N) = x ^ (p * δ + D) := by
      rw [← pow_add]
      congr 1
      omega
    linear_combination x ^ (p * δ + D) * h_step_40528 + (Δ.eval _ ^ p * polyEvalDef_24 q _ _) * aux_sym_5336 -
      (polyEvalDef_24 b _ _ ^ p * polyEvalDef_24 qs _ _ * polyEvalDef_24 c _ _) * aux_sym_5555 - (polyEvalDef_24 G _ _ * polyEvalDef_24 h1 _ _) *
          aux_sym_3657
  have aux_sym_4104 : h_step_35047 ^ p * mvpolySumDef_27 a (D - 2 * p) aux_sym_626 - mvpolySumDef_27 a aux_sym_8738 b ^ p * mvpolySumDef_27 a (D -
      (a + 1) * p) qs *
      aux_sym_7093 ^ p - mvpolySumDef_27 a (p * δ + D - 2 * p) R' = aux_sym_5737 * mvpolySumDef_27 a (p * δ + D - 2 * p - a *
          N) h2 := by
    refine eq_of_mvpoly_eval_lem_5 ((0 : Fin 3), (0 : Fin 2)) fun ξ hx => ?_
    obtain ⟨e0, -, aux_sym_3994, -, h_step_30130⟩ := ev ξ hx
    have h_step_40528 := congrArg (fun u => polyEvalDef_24 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) h_step_269
    simp only [aux_eq_lem_16108, aux_eq_lem_3116, aux_eq_lem_3929, aux_eq_lem_7426, Polynomial.eval_pow] at h_step_40528
    simp only [map_sub, map_mul, map_pow]
    rw [h_step_30130, e0, aux_sym_3994, mvpoly_eval_of_poly_lem h_step_49762 ξ hx, mvpoly_eval_of_poly_lem h_step_20824 ξ hx, mvpoly_eval_of_poly_lem h_step_11502 ξ hx,
      mvpoly_eval_of_poly_lem h_step_47292 ξ hx, mvpoly_eval_of_poly_lem h_step_28138 ξ hx]
    set x := ξ (0, 0)
    have aux_sym_5336 : (x ^ δ) ^ p * x ^ (D - 2 * p) = x ^ (p * δ + D - 2 * p) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      have := Nat.mul_comm δ p
      omega
    have aux_sym_5555 : (x ^ aux_sym_8738) ^ p * x ^ (D - (a + 1) * p) * (x ^ (a * N - 1)) ^ p =
        x ^ (p * δ + D - 2 * p) := by
      rw [← aux_sym_9959]
      ring
    have aux_sym_3657 : x ^ (a * N) * x ^ (p * δ + D - 2 * p - a * N) = x ^ (p * δ + D - 2 * p) := by
      rw [← pow_add]
      congr 1
      omega
    linear_combination x ^ (p * δ + D - 2 * p) * h_step_40528 + (Δ.eval _ ^ p * polyEvalDef_24 aux_sym_626 _ _) * aux_sym_5336 -
      (polyEvalDef_24 b _ _ ^ p * polyEvalDef_24 qs _ _ * polyEvalDef_24 (polySumDef_37 G) _ _ ^ p) * aux_sym_5555 - (polyEvalDef_24 G _ _ *
          polyEvalDef_24 h2 _ _) * aux_sym_3657
  have h_step_31670 : h_step_35047 ^ p = mvpolySumDef_27 a aux_sym_8738 b ^ p * auxDef_3015 ^ p + aux_sym_5737 ^ p * mvpolySumDef_27 a (δ - a * N) hb1 ^
      p := by
    rw [show h_step_35047 = mvpolySumDef_27 a aux_sym_8738 b * auxDef_3015 + aux_sym_5737 * mvpolySumDef_27 a (δ - a * N) hb1
        by linear_combination h_step_12015,
      add_pow_char, mul_pow, mul_pow]
  have key : h_step_35047 ^ p * (mvpolySumDef_27 a D q + mvpolySumDef_27 a (D - (a + 1) * p) qs * mvpolyDef_253 p a +
        mvpolySumDef_27 a (D - 2 * p) aux_sym_626 * mvpolyDef_328 p) =
      mvpolySumDef_27 a (p * δ + D) R + mvpolySumDef_27 a (p * δ + D - 2 * p) R' * mvpolyDef_328 p +
        aux_sym_5737 * (mvpolySumDef_27 a (p * δ + D - a * N) h1 + mvpolySumDef_27 a (p * δ + D - 2 * p - a * N) h2
            * mvpolyDef_328 p) +
        aux_sym_5737 ^ p * (mvpolySumDef_27 a (δ - a * N) hb1 ^ p * mvpolySumDef_27 a (D - (a + 1) * p) qs *
            mvpolyDef_253 p a -
          ((a * N : ℕ) : mvpolyDef_105 K) * MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) *
            mvpolySumDef_27 a aux_sym_8738 b ^ p * mvpolySumDef_27 a (D - (a + 1) * p) qs) +
        aux_sym_4170 * (x0 ^ p * mvpolySumDef_27 a aux_sym_8738 b ^ p * mvpolySumDef_27 a (D - (a + 1) * p) qs) := by
    linear_combination hB1 + mvpolyDef_328 p * aux_sym_4104 + (mvpolySumDef_27 a (D - (a + 1) * p) qs * mvpolyDef_253 p
        a) * h_step_31670 -
      (mvpolySumDef_27 a aux_sym_8738 b ^ p * mvpolySumDef_27 a (D - (a + 1) * p) qs) * h_step_26054
  refine ⟨?_, ?_, ?_⟩
  ·
    have wt : ∀ {φ : mvpolyDef_105 K} {m n : ℕ}, m = n → φ.IsWeightedHomogeneous (aux_sym_9031 a
        p) m →
        φ.IsWeightedHomogeneous (aux_sym_9031 a p) n := fun h hφ => h ▸ hφ
    have hX : ∀ (v : Fin 3 × Fin 2) (n : ℕ),
        ((MvPolynomial.X v : mvpolyDef_105 K) ^ n).IsWeightedHomogeneous (aux_sym_9031 a p) (n *
            aux_sym_9031 a p v) :=
      fun v n => (MvPolynomial.isWeightedHomogeneous_X K (aux_sym_9031 a p) v).pow n
    have hX1 : ∀ v : Fin 3 × Fin 2,
        (MvPolynomial.X v : mvpolyDef_105 K).IsWeightedHomogeneous (aux_sym_9031 a p)
            (aux_sym_9031 a p v) :=
      MvPolynomial.isWeightedHomogeneous_X K (aux_sym_9031 a p)
    have h_step_43722 : (MvPolynomial.C (a : K) : mvpolyDef_105 K) = (a : mvpolyDef_105 K) := map_natCast _ _
    have hS1 : (mvpolyDef_253 p a : mvpolyDef_105 K).IsWeightedHomogeneous (aux_sym_9031 a p) (p + p *
        a) := by
      rw [mvpolyDef_253, ← h_step_43722]
      exact (wt (by simp [aux_sym_9031, aux_sym_9140]) ((hX (0, 0) p).mul (hX1 (1, 1)))).sub
        (wt (by simp [aux_sym_9031, aux_sym_9140]; ring)
          (((MvPolynomial.isWeightedHomogeneous_C (aux_sym_9031 a p) (a : K)).mul
            (hX (1, 0) p)).mul (hX1 (0, 1))))
    have aux_sym_9572 : (mvpolyDef_328 p : mvpolyDef_105 K).IsWeightedHomogeneous (aux_sym_9031 a p) (2 * p) :=
        by
      rw [mvpolyDef_328]
      exact (wt
          (by simp [aux_sym_9031, aux_sym_9140]; ring) ((hX (0, 0) p).mul (hX1 (2, 1)))).sub
        (wt (by simp [aux_sym_9031, aux_sym_9140]; ring) ((hX (2, 0) p).mul (hX1 (0, 1))))
    have hap : (a + 1) * p = p + p * a := by ring
    have e2 := wt (n := D) (by omega) ((of_poly_lem_237 p h_step_11502).mul hS1)
    have aux_sym_7858 := wt (n := D) (by omega) ((of_poly_lem_237 p h_step_49762).mul aux_sym_9572)
    exact ((of_poly_lem_237 p hq).add e2).add aux_sym_7858
  ·
    obtain ⟨A1, hA1⟩ := mvpoly_of_poly_lem_3 h_step_50624.1 (D + k) (e := p * δ + D) (by push_cast; linarith)
    obtain ⟨A2, hA2⟩ := mvpoly_of_poly_lem_3 h_step_50624.2 (D + k) (e := p * δ + D - 2 * p)
      (by push_cast [Nat.cast_sub h_step_2955]; linarith)
    rw [key, hA1, hA2]
    have m0 : x0 ^ (D + k) ∈ Ideal.span {x0 ^ (D + k), aux_sym_5737, aux_sym_4170} := Ideal.subset_span (by simp)
    have h_step_21312 : aux_sym_5737 ∈ Ideal.span {x0 ^ (D + k), aux_sym_5737, aux_sym_4170} := Ideal.subset_span (by simp)
    have h_step_41198 : aux_sym_4170 ∈ Ideal.span {x0 ^ (D + k), aux_sym_5737, aux_sym_4170} := Ideal.subset_span (by simp)
    exact add_mem (add_mem (add_mem (add_mem (Ideal.mul_mem_right _ _ m0)
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ m0))) (Ideal.mul_mem_right _ _ h_step_21312))
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ h_step_21312 p hp1))) (Ideal.mul_mem_right _ _ h_step_41198)
  ·
    intro ξ h_step_15064 h_step_30772 hx _ h_step_10213 hQ
    have hk' := congrArg (MvPolynomial.eval ξ) key
    simp only [map_add, map_mul, map_sub, map_pow, hQ, h_step_15064, h_step_30772, mul_zero, zero_mul, add_zero,
      zero_pow (Nat.pos_iff_ne_zero.mp hp1)] at hk'
    rw [mvpoly_eval_of_poly_lem h_step_14946 ξ hx, mvpoly_eval_of_poly_lem h_step_47292 ξ hx] at hk'
    apply h_step_10213
    set x := ξ (0, 0)
    set t0 := ξ (2, 0) / x
    set s0 := ξ (1, 0) / x ^ a
    have aux_sym_9236 : x ^ (p * δ + D) = x ^ (p * δ + D - 2 * p) * x ^ (2 * p) := by
      rw [← pow_add]
      congr 1
      omega
    rw [aux_sym_9236] at hk'
    have h5 : x ^ (p * δ + D - 2 * p) *
        (x ^ (2 * p) * polyEvalDef_24 R t0 s0 + polyEvalDef_24 R' t0 s0 * MvPolynomial.eval ξ (mvpolyDef_328 p)) =
            0 := by
      linear_combination -hk'
    have aux_sym_10106 := (mul_eq_zero.mp h5).resolve_left (pow_ne_zero _ hx)
    field_simp
    linear_combination aux_sym_10106

end aux_sym_4781.AuxNs6255
