import Proofs.Derivation.DerivationMvpolyPolyEq12

noncomputable section
namespace aux_sym_5167.D
open Polynomial

theorem aux_eq_lem_8644 {a N : ℕ} (hN : 1 ≤ N) : a * (N - 1) * (N - 1) + (a * N - a) = a * N * (N - 1) := by
  have haN : a ≤ a * N := Nat.le_mul_of_pos_right a hN
  zify [hN, haN]
  ring

theorem aux_lem_24611 {p a N : ℕ} (hN : 1 ≤ N) (hD : (a + 1) * p ≤ aux_sym_6867 p a N) :
    p + p * (a * (N - 1) * (N - 1)) + (aux_sym_6867 p a N - (a + 1) * p) + p * (a * N) =
      p * (a * N * (N - 1)) + aux_sym_6867 p a N := by
  zify [hN, hD]
  simp only [aux_sym_6867]
  push_cast
  ring

theorem aux_lem_18879 {p a N : ℕ} (hN : 1 ≤ N) (haN : 1 ≤ a * N) (hD : (a + 1) * p ≤ aux_sym_6867 p a N)
    (h2 : 2 * p ≤ p * (a * N * (N - 1)) + aux_sym_6867 p a N) :
    p * (a * (N - 1) * (N - 1)) + (aux_sym_6867 p a N - (a + 1) * p) + p * (a * N - 1) =
      p * (a * N * (N - 1)) + aux_sym_6867 p a N - 2 * p := by
  zify [hN, haN, hD, h2]
  simp only [aux_sym_6867]
  push_cast
  ring

theorem of_coeff_lem_7 (h0 : auxDef_5949)
    (hres : ∀ {F : Type} [Field F] {a N w : ℕ} {G H : (AuxStruct153 F)[X]}, AuxNs781 a N G →
      (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) → (∀ i, w < a * i → H.coeff i = 0) →
      (aux_sym_81 G H).IsHomogeneous (N * w)) : wittMvpolyPolyDef_9 := by
  intro p _ K _ _ _ a N aux_sym_5668 C0 b hL _ hA q qs aux_sym_626 R R' h_step_10557 h_step_50624 hq hqs hqt
  obtain ⟨α, β, lam, h_step_41128⟩ := hL.data
  have aux_sym_4336 := h_step_41128.form
  have h_step_43476 := hL.hom
  have hw1 := hL.aux_sym_3055
  obtain ⟨aux_sym_4153, hN2, hmonic, aux_sym_8921, hwG, -, -, h_step_24442, hwb, h_step_6102, hwc, -, -, -⟩ := hA
  obtain ⟨hmul, aux_sym_1264, hmono, hdt, aux_sym_2511, aux_sym_2075, h_step_29593, -⟩ := h0 K a
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hN1 : 1 ≤ N := by omega
  have h_step_32749 : 1 ≤ a * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have h_step_7226 : a ≤ a * N := Nat.le_mul_of_pos_right a (by omega)
  have aux_sym_2568 : (a + 1) * p ≤ aux_sym_6867 p a N := by
    simp only [aux_sym_6867]
    nlinarith
  have h_step_16127 : 2 * p ≤ aux_sym_6867 p a N := by
    simp only [aux_sym_6867]
    nlinarith
  have h_step_39059 : a * N ≤ a * N * (N - 1) := Nat.le_mul_of_pos_right _ (by omega)
  have aux_sym_4641 := aux_lem_24611 hN1 aux_sym_2568
  have h_step_2955 : 2 * p ≤ p * (a * N * (N - 1)) + aux_sym_6867 p a N := by omega
  have aux_sym_9959 := aux_lem_18879 hN1 h_step_32749 aux_sym_2568 h_step_2955
  have aux_sym_6735 := aux_eq_lem_8644 (a := a) hN1
  simp only [aux_sym_3382]
  unfold aux_sym_10453 at h_step_50624
  generalize h_step_6257 : aux_sym_5668.map (MvPolynomial.map (aux_decl_983 (p := p) (K := K))) = aux_sym_5986 at *
  generalize hG : aux_sym_3706 aux_sym_5986 = G at *
  generalize hc : mvpolyPolyAevalDef_21 C0 = c at *
  generalize hΔ : mvpolyPolyAevalDef_23 (aux_sym_81 aux_sym_5986 (derivative aux_sym_5986)) = Δ at *
  generalize hD : aux_sym_6867 p a N = D at *
  generalize hδ : a * N * (N - 1) = δ at *
  generalize h_step_42796 : a * (N - 1) * (N - 1) = aux_sym_8738 at *
  generalize hk : aux_sym_5336 p N = k at *
  have h_step_4092 : a * N ≤ p * δ + D - 2 * p := by
    have : a * N ≤ p * δ := le_trans h_step_39059 (Nat.le_mul_of_pos_left δ hp1)
    omega
  have h_step_39317 : ∀ {n m : ℤ} {u : K[X][X]}, n = m → aux_sym_7418 a n u → aux_sym_7418 a m u := fun h hu => h ▸ hu
  have aux_sym_9586 : ∀ {n m : ℤ} {u : K[X][X]}, n ≤ m → aux_sym_7418 a n u → aux_sym_7418 a m u := fun h hu => hmono _ _ _ h hu
  have h_step_52571 : ∀ {n m : ℕ} {u v : K[X][X]}, aux_sym_7418 a n u → aux_sym_7418 a m v → aux_sym_7418 a ((n + m : ℕ) : ℤ) (u * v) :=
    fun hu aux_sym_6589 => h_step_39317 (by push_cast; ring) (hmul _ _ _ _ hu aux_sym_6589)
  have h_step_18792 : ∀ {n : ℕ} {u v : K[X][X]}, aux_sym_7418 a n u → aux_sym_7418 a n v → aux_sym_7418 a n (u - v) :=
    fun hu aux_sym_6589 => (aux_sym_1264 _ _ _ hu aux_sym_6589).2
  have h_step_54584 : aux_sym_7418 a ((0 : ℕ) : ℤ) (1 : K[X][X]) := by
    intro i hi
    rcases eq_or_ne i 0 with rfl | h
    · simp
    · simp [Polynomial.coeff_one, h] at hi
  have h_step_35478 : ∀ {n : ℕ} {u : K[X][X]} (m : ℕ), aux_sym_7418 a n u → aux_sym_7418 a ((m * n : ℕ) : ℤ) (u ^ m) := by
    intro n u m hu
    induction m with
    | zero => simpa using h_step_54584
    | succ m ih => rw [pow_succ, Nat.succ_mul]; exact h_step_52571 ih hu
  have h_step_11502 : aux_sym_7418 a ((D - (a + 1) * p : ℕ) : ℤ) qs := h_step_39317 (by push_cast [Nat.cast_sub aux_sym_2568]; ring) hqs
  have h_step_49762 : aux_sym_7418 a ((D - 2 * p : ℕ) : ℤ) aux_sym_626 := h_step_39317 (by push_cast [Nat.cast_sub h_step_16127]; ring) hqt
  have h_step_20824 : aux_sym_7418 a (aux_sym_8738 : ℕ) b := h_step_39317 (by rw [← h_step_42796]; push_cast [Nat.cast_sub hN1]; ring) hwb
  have h_step_7475 : aux_sym_7418 a ((p * (a * N) : ℕ) : ℤ) c := h_step_39317 (by push_cast; ring) hwc
  have h_step_27925 : aux_sym_7418 a ((a * N : ℕ) : ℤ) G := h_step_39317 (by push_cast; ring) hwG
  have h_step_26496 : aux_sym_7418 a ((a * N - a : ℕ) : ℤ) (derivative G) :=
    h_step_39317 (by push_cast [Nat.cast_sub h_step_7226]; ring) (aux_sym_2511 _ _ h_step_27925)
  have h_step_24628 : aux_sym_7418 a ((a * N - 1 : ℕ) : ℤ) (aux_decl_179 G) :=
    h_step_39317 (by push_cast [Nat.cast_sub h_step_32749]; ring) (hdt _ _ h_step_27925)
  have h_step_392 : Δ ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at h_step_24442
    omega
  have h_step_41132 : aux_sym_7418 a (δ : ℕ) (C Δ) := by
    have h' := (h_step_29593 ((0 : ℕ) : ℤ) Δ 1 h_step_392).2 h_step_54584
    rw [mul_one, h_step_24442] at h'
    exact h_step_39317 (by simp) h'
  have aux_sym_6142 : (0 : ℤ) ≤ k := Nat.cast_nonneg k
  have hD0 : (0 : ℤ) ≤ D := Nat.cast_nonneg D
  have h_step_14946 : aux_sym_7418 a ((p * δ + D : ℕ) : ℤ) R := by
    refine aux_sym_9586 ?_ h_step_50624.1
    push_cast
    linarith
  have h_step_47292 : aux_sym_7418 a ((p * δ + D - 2 * p : ℕ) : ℤ) R' := by
    refine aux_sym_9586 ?_ h_step_50624.2
    push_cast [Nat.cast_sub h_step_2955]
    linarith
  obtain ⟨hb1, h_step_3237⟩ := h_step_6102
  have h_step_52298 : aux_sym_7418 a ((δ - a * N : ℕ) : ℤ) hb1 := by
    have hnum : aux_sym_7418 a (δ : ℕ) (C Δ - b * derivative G) := h_step_18792 h_step_41132 (h_step_39317 (by rw [aux_sym_6735]) (h_step_52571 h_step_20824 h_step_26496))
    have h' := (aux_sym_2075 N _ G _ hmonic aux_sym_8921 hwG hnum).2
    rw [h_step_3237, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact h_step_39317 (by push_cast [Nat.cast_sub h_step_39059]; ring) h'
  obtain ⟨h1, h_step_23650⟩ := h_step_10557.1
  have h_step_7269 : aux_sym_7418 a ((p * δ + D - a * N : ℕ) : ℤ) h1 := by
    have t1 : aux_sym_7418 a ((p * δ + D : ℕ) : ℤ) (C (Δ ^ p) * q) := by
      rw [C_pow]
      exact h_step_52571 (h_step_35478 p h_step_41132) hq
    have t2 : aux_sym_7418 a ((p * δ + D : ℕ) : ℤ) (b ^ p * c * qs) :=
      aux_sym_9586 (by rw [← aux_sym_4641]; push_cast; linarith) (h_step_52571 (h_step_52571 (h_step_35478 p h_step_20824) h_step_7475) h_step_11502)
    have h' := (aux_sym_2075 N _ G _ hmonic aux_sym_8921 hwG (h_step_18792 (h_step_18792 t1 t2) h_step_14946)).2
    rw [h_step_23650, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact h_step_39317 (by push_cast [Nat.cast_sub (le_trans h_step_4092 (Nat.sub_le _ _))]; ring) h'
  obtain ⟨h2, h_step_269⟩ := h_step_10557.2
  have h_step_28138 : aux_sym_7418 a ((p * δ + D - 2 * p - a * N : ℕ) : ℤ) h2 := by
    have t1 : aux_sym_7418 a ((p * δ + D - 2 * p : ℕ) : ℤ) (C (Δ ^ p) * aux_sym_626) := by
      rw [C_pow]
      exact h_step_39317 (by congr 1; omega) (h_step_52571 (h_step_35478 p h_step_41132) h_step_49762)
    have t2 : aux_sym_7418 a ((p * δ + D - 2 * p : ℕ) : ℤ) (b ^ p * aux_decl_179 G ^ p * qs) :=
      h_step_39317 (by rw [← aux_sym_9959]; push_cast; ring) (h_step_52571 (h_step_52571 (h_step_35478 p h_step_20824) (h_step_35478 p h_step_24628)) h_step_11502)
    have h' := (aux_sym_2075 N _ G _ hmonic aux_sym_8921 hwG (h_step_18792 (h_step_18792 t1 t2) h_step_47292)).2
    rw [h_step_269, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact h_step_39317 (by push_cast [Nat.cast_sub h_step_4092]; ring) h'
  have hp0 : 0 < p := hp1
  have hCF : AuxNs2396 a (a * N) aux_sym_5986 := by
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · rcases Nat.lt_or_ge N i with h | h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [aux_sym_4336.deg]; exact h)]
        exact MvPolynomial.isHomogeneous_zero _ _ _
      · rw [← Nat.mul_sub]
        exact aux_sym_4336.hom i h
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [aux_sym_4336.deg]; exact Nat.lt_of_mul_lt_mul_left hi)
  have h_step_18940 := hCF.aux_lem_224
  have h_step_9630 := hCF.aux_sym_3308
  have h_step_27398 : (aux_sym_81 aux_sym_5986 (derivative aux_sym_5986)).IsHomogeneous δ := by
    have h' := hres aux_sym_4336 h_step_18940.1 h_step_18940.2
    rwa [show N * (a * N - a) = δ by rw [← hδ]; zify [h_step_7226, hN1]; ring] at h'
  have h_step_56080 := aux_lem_642 hCF
  have aux_sym_6200 : (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (aux_sym_10939 p K) (mvpolyEvalDef_53 aux_sym_5668)).coeff 1 =
      ∑ j, mvpolyAlgHomDef_11 K (MvPolynomial.pderiv j (mvpolyEvalDef_53 aux_sym_5986) ^ p) * MvPolynomial.X (j, 1) + mvpolyAlgHomDef_11 K C0 := by
    rw [hw1, mvpoly_eq_of_ring_hom_lem_25, h_step_6257]
  have ev : ∀ ξ : Fin 3 × Fin 2 → K, ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ξ (mvpolyAlgHomDef_11 K (mvpolyEvalDef_53 aux_sym_5986)) =
        ξ (0, 0) ^ (a * N) * aux_sym_7609 G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (mvpolyAlgHomDef_11 K (MvPolynomial.pderiv 1 (mvpolyEvalDef_53 aux_sym_5986))) =
        ξ (0, 0) ^ (a * N - a) * aux_sym_7609 (derivative G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (mvpolyAlgHomDef_11 K (MvPolynomial.pderiv 2 (mvpolyEvalDef_53 aux_sym_5986))) =
        ξ (0, 0) ^ (a * N - 1) * aux_sym_7609 (aux_decl_179 G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (mvpolyAlgHomDef_11 K C0) =
        ξ (0, 0) ^ (p * (a * N)) * aux_sym_7609 c (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (mvpolyAlgHomDef_11 K (MvPolynomial.rename ![(0 : Fin 3), 2] (aux_sym_81 aux_sym_5986 (derivative aux_sym_5986)))) =
        ξ (0, 0) ^ δ * Δ.eval (ξ (2, 0) / ξ (0, 0)) := by
    intro ξ hx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [mvpoly_eval_lem_18 hCF ξ hx, hG]
    · rw [mvpoly_eq_lem_160, mvpoly_eval_lem_18 h_step_18940 ξ hx, aux_eq_lem_14610, hG]
    · rw [mvpoly_eq_lem_142, mvpoly_eval_lem_18 h_step_9630 ξ hx, aux_eq_lem_2677, hG]
    · rw [mvpoly_eval_lem_5 h_step_43476 ξ hx, hc]
    · rw [mvpoly_eval_lem_14 h_step_27398 ξ hx, hΔ]
  have h_step_12015 : mvpolyAlgHomDef_11 K (MvPolynomial.rename ![(0 : Fin 3), 2] (aux_sym_81 aux_sym_5986 (derivative aux_sym_5986))) -
      mvpolyPolySumDef_6 a aux_sym_8738 b * mvpolyAlgHomDef_11 K (MvPolynomial.pderiv 1 (mvpolyEvalDef_53 aux_sym_5986)) = mvpolyAlgHomDef_11 K (mvpolyEvalDef_53 aux_sym_5986) * mvpolyPolySumDef_6 a (δ - a * N) hb1 := by
    apply eq_of_mvpoly_eval_lem_5 ((0 : Fin 3), (0 : Fin 2))
    intro ξ hx
    obtain ⟨e0, aux_sym_5223, -, -, h_step_30130⟩ := ev ξ hx
    have h_step_40528 := congrArg (fun u => aux_sym_7609 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) h_step_3237
    simp only [eq_of_poly_lem_16, eq_of_poly_lem_236, eval_eq_of_poly_lem_4] at h_step_40528
    rw [map_sub, map_mul, map_mul, h_step_30130, aux_sym_5223, e0, mvpoly_eval_of_poly_lem h_step_20824 ξ hx, mvpoly_eval_of_poly_lem h_step_52298 ξ hx]
    have aux_sym_5336 : ξ (0, 0) ^ aux_sym_8738 * ξ (0, 0) ^ (a * N - a) = ξ (0, 0) ^ δ := by rw [← pow_add, aux_sym_6735]
    have aux_sym_5555 : ξ (0, 0) ^ (a * N) * ξ (0, 0) ^ (δ - a * N) = ξ (0, 0) ^ δ := by
      rw [← pow_add, Nat.add_sub_cancel' h_step_39059]
    linear_combination ξ (0, 0) ^ δ * h_step_40528 -
      (aux_sym_7609 b (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        aux_sym_7609 (derivative G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * aux_sym_5336 -
      (aux_sym_7609 G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        aux_sym_7609 hb1 (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * aux_sym_5555
  have hB1 : mvpolyAlgHomDef_11 K (MvPolynomial.rename ![(0 : Fin 3), 2] (aux_sym_81 aux_sym_5986 (derivative aux_sym_5986))) ^ p * mvpolyPolySumDef_6 a D q -
      MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ p * mvpolyPolySumDef_6 a aux_sym_8738 b ^ p * mvpolyPolySumDef_6 a (D - (a + 1) * p) qs * mvpolyAlgHomDef_11 K C0 -
      mvpolyPolySumDef_6 a (p * δ + D) R = mvpolyAlgHomDef_11 K (mvpolyEvalDef_53 aux_sym_5986) * mvpolyPolySumDef_6 a (p * δ + D - a * N) h1 := by
    apply eq_of_mvpoly_eval_lem_5 ((0 : Fin 3), (0 : Fin 2))
    intro ξ hx
    obtain ⟨e0, -, -, aux_sym_2158, h_step_30130⟩ := ev ξ hx
    have h_step_40528 := congrArg (fun u => aux_sym_7609 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) h_step_23650
    simp only [eq_of_poly_lem_16, eq_of_poly_lem_236, eq_of_poly_lem_180, eval_eq_of_poly_lem_4, Polynomial.eval_pow] at h_step_40528
    simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_X]
    rw [h_step_30130, e0, aux_sym_2158, mvpoly_eval_of_poly_lem hq ξ hx, mvpoly_eval_of_poly_lem h_step_20824 ξ hx, mvpoly_eval_of_poly_lem h_step_11502 ξ hx, mvpoly_eval_of_poly_lem h_step_14946 ξ hx,
      mvpoly_eval_of_poly_lem h_step_7269 ξ hx]
    have aux_sym_5336 : (ξ (0, 0) ^ δ) ^ p * ξ (0, 0) ^ D = ξ (0, 0) ^ (p * δ + D) := by
      rw [← pow_mul, ← pow_add, mul_comm δ p]
    have aux_sym_5555 : ξ (0, 0) ^ p * (ξ (0, 0) ^ aux_sym_8738) ^ p * ξ (0, 0) ^ (D - (a + 1) * p) * ξ (0, 0) ^ (p * (a * N)) =
        ξ (0, 0) ^ (p * δ + D) := by
      rw [← aux_sym_4641]
      ring
    have aux_sym_3657 : ξ (0, 0) ^ (a * N) * ξ (0, 0) ^ (p * δ + D - a * N) = ξ (0, 0) ^ (p * δ + D) := by
      rw [← pow_add]
      congr 1
      omega
    linear_combination ξ (0, 0) ^ (p * δ + D) * h_step_40528 +
      ((Δ.eval (ξ (2, 0) / ξ (0, 0))) ^ p * aux_sym_7609 q (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * aux_sym_5336 -
      (aux_sym_7609 b (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ^ p *
        aux_sym_7609 qs (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        aux_sym_7609 c (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * aux_sym_5555 -
      (aux_sym_7609 G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        aux_sym_7609 h1 (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * aux_sym_3657
  have aux_sym_4104 : mvpolyAlgHomDef_11 K (MvPolynomial.rename ![(0 : Fin 3), 2] (aux_sym_81 aux_sym_5986 (derivative aux_sym_5986))) ^ p * mvpolyPolySumDef_6 a (D - 2 * p) aux_sym_626 -
      mvpolyPolySumDef_6 a aux_sym_8738 b ^ p * mvpolyPolySumDef_6 a (D - (a + 1) * p) qs * mvpolyAlgHomDef_11 K (MvPolynomial.pderiv 2 (mvpolyEvalDef_53 aux_sym_5986)) ^ p -
      mvpolyPolySumDef_6 a (p * δ + D - 2 * p) R' = mvpolyAlgHomDef_11 K (mvpolyEvalDef_53 aux_sym_5986) * mvpolyPolySumDef_6 a (p * δ + D - 2 * p - a * N) h2 := by
    apply eq_of_mvpoly_eval_lem_5 ((0 : Fin 3), (0 : Fin 2))
    intro ξ hx
    obtain ⟨e0, -, aux_sym_3994, -, h_step_30130⟩ := ev ξ hx
    have h_step_40528 := congrArg (fun u => aux_sym_7609 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) h_step_269
    simp only [eq_of_poly_lem_16, eq_of_poly_lem_236, eq_of_poly_lem_180, eval_eq_of_poly_lem_4, Polynomial.eval_pow] at h_step_40528
    simp only [map_sub, map_mul, map_pow]
    rw [h_step_30130, e0, aux_sym_3994, mvpoly_eval_of_poly_lem h_step_49762 ξ hx, mvpoly_eval_of_poly_lem h_step_20824 ξ hx, mvpoly_eval_of_poly_lem h_step_11502 ξ hx, mvpoly_eval_of_poly_lem h_step_47292 ξ hx,
      mvpoly_eval_of_poly_lem h_step_28138 ξ hx]
    have aux_sym_5336 : (ξ (0, 0) ^ δ) ^ p * ξ (0, 0) ^ (D - 2 * p) = ξ (0, 0) ^ (p * δ + D - 2 * p) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      have := Nat.mul_comm δ p
      omega
    have aux_sym_5555 : (ξ (0, 0) ^ aux_sym_8738) ^ p * ξ (0, 0) ^ (D - (a + 1) * p) * (ξ (0, 0) ^ (a * N - 1)) ^ p =
        ξ (0, 0) ^ (p * δ + D - 2 * p) := by
      rw [← aux_sym_9959]
      ring
    have aux_sym_3657 : ξ (0, 0) ^ (a * N) * ξ (0, 0) ^ (p * δ + D - 2 * p - a * N) = ξ (0, 0) ^ (p * δ + D - 2 * p) := by
      rw [← pow_add]
      congr 1
      omega
    linear_combination ξ (0, 0) ^ (p * δ + D - 2 * p) * h_step_40528 +
      ((Δ.eval (ξ (2, 0) / ξ (0, 0))) ^ p * aux_sym_7609 aux_sym_626 (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * aux_sym_5336 -
      (aux_sym_7609 b (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ^ p *
        aux_sym_7609 qs (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        aux_sym_7609 (aux_decl_179 G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ^ p) * aux_sym_5555 -
      (aux_sym_7609 G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        aux_sym_7609 h2 (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * aux_sym_3657
  have h_step_31670 : mvpolyAlgHomDef_11 K (MvPolynomial.rename ![(0 : Fin 3), 2] (aux_sym_81 aux_sym_5986 (derivative aux_sym_5986))) ^ p = mvpolyPolySumDef_6 a aux_sym_8738 b ^ p * mvpolyAlgHomDef_11 K (MvPolynomial.pderiv 1 (mvpolyEvalDef_53 aux_sym_5986)) ^ p + mvpolyAlgHomDef_11 K (mvpolyEvalDef_53 aux_sym_5986) ^ p * mvpolyPolySumDef_6 a (δ - a * N) hb1 ^ p := by
    rw [show mvpolyAlgHomDef_11 K (MvPolynomial.rename ![(0 : Fin 3), 2] (aux_sym_81 aux_sym_5986 (derivative aux_sym_5986))) = mvpolyPolySumDef_6 a aux_sym_8738 b * mvpolyAlgHomDef_11 K (MvPolynomial.pderiv 1 (mvpolyEvalDef_53 aux_sym_5986)) + mvpolyAlgHomDef_11 K (mvpolyEvalDef_53 aux_sym_5986) * mvpolyPolySumDef_6 a (δ - a * N) hb1 by linear_combination h_step_12015, add_pow_char, mul_pow, mul_pow]
  have h_step_26054 : MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ p * (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (aux_sym_10939 p K) (mvpolyEvalDef_53 aux_sym_5668)).coeff 1 - mvpolyAlgHomDef_11 K (MvPolynomial.pderiv 1 (mvpolyEvalDef_53 aux_sym_5986)) ^ p * mvpolyDef_297 p a - mvpolyAlgHomDef_11 K (MvPolynomial.pderiv 2 (mvpolyEvalDef_53 aux_sym_5986)) ^ p * AuxNs475 p - MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ p * mvpolyAlgHomDef_11 K C0 =
      ((a * N : ℕ) : aux_sym_1455 K) * MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) * mvpolyAlgHomDef_11 K (mvpolyEvalDef_53 aux_sym_5986) ^ p := by
    rw [aux_sym_6200]
    exact mvpoly_lem_131 C0 h_step_56080
  have key : mvpolyAlgHomDef_11 K (MvPolynomial.rename ![(0 : Fin 3), 2] (aux_sym_81 aux_sym_5986 (derivative aux_sym_5986))) ^ p * (mvpolyPolySumDef_6 a D q + mvpolyPolySumDef_6 a (D - (a + 1) * p) qs * mvpolyDef_297 p a + mvpolyPolySumDef_6 a (D - 2 * p) aux_sym_626 * AuxNs475 p) =
      mvpolyPolySumDef_6 a (p * δ + D) R + mvpolyPolySumDef_6 a (p * δ + D - 2 * p) R' * AuxNs475 p + mvpolyAlgHomDef_11 K (mvpolyEvalDef_53 aux_sym_5986) * (mvpolyPolySumDef_6 a (p * δ + D - a * N) h1 + mvpolyPolySumDef_6 a (p * δ + D - 2 * p - a * N) h2 * AuxNs475 p) +
      mvpolyAlgHomDef_11 K (mvpolyEvalDef_53 aux_sym_5986) ^ p * (mvpolyPolySumDef_6 a (δ - a * N) hb1 ^ p * mvpolyPolySumDef_6 a (D - (a + 1) * p) qs * mvpolyDef_297 p a - ((a * N : ℕ) : aux_sym_1455 K) * MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) * mvpolyPolySumDef_6 a aux_sym_8738 b ^ p * mvpolyPolySumDef_6 a (D - (a + 1) * p) qs) +
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (aux_sym_10939 p K) (mvpolyEvalDef_53 aux_sym_5668)).coeff 1 * (MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ p * mvpolyPolySumDef_6 a aux_sym_8738 b ^ p * mvpolyPolySumDef_6 a (D - (a + 1) * p) qs) := by
    linear_combination hB1 + AuxNs475 p * aux_sym_4104 + (mvpolyPolySumDef_6 a (D - (a + 1) * p) qs * mvpolyDef_297 p a) * h_step_31670 - (mvpolyPolySumDef_6 a aux_sym_8738 b ^ p * mvpolyPolySumDef_6 a (D - (a + 1) * p) qs) * h_step_26054
  refine ⟨?_, ?_, ?_⟩
  ·
    have wt : ∀ {φ : aux_sym_1455 K} {m n : ℕ}, m = n → φ.IsWeightedHomogeneous (aux_sym_2875 a p) m →
        φ.IsWeightedHomogeneous (aux_sym_2875 a p) n := fun h hφ => h ▸ hφ
    have hX : ∀ (v : Fin 3 × Fin 2) (n : ℕ),
        ((MvPolynomial.X v : aux_sym_1455 K) ^ n).IsWeightedHomogeneous (aux_sym_2875 a p) (n * aux_sym_2875 a p v) :=
      fun v n => (MvPolynomial.isWeightedHomogeneous_X K (aux_sym_2875 a p) v).pow n
    have h_step_43722 : (MvPolynomial.C (a : K) : aux_sym_1455 K) = (a : aux_sym_1455 K) := map_natCast _ _
    have hS1 : (mvpolyDef_297 p a : aux_sym_1455 K).IsWeightedHomogeneous (aux_sym_2875 a p) (p + p * a) := by
      rw [mvpolyDef_297, ← h_step_43722, ← pow_one (MvPolynomial.X ((1 : Fin 3), (1 : Fin 2)) : aux_sym_1455 K),
        ← pow_one (MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) : aux_sym_1455 K)]
      exact (wt (by simp [aux_sym_2875, aux_sym_9490]) ((hX (0, 0) p).mul (hX (1, 1) 1))).sub
        (wt (by simp [aux_sym_2875, aux_sym_9490] <;> ring) (((MvPolynomial.isWeightedHomogeneous_C (aux_sym_2875 a p) (a : K)).mul
          (hX (1, 0) p)).mul (hX (0, 1) 1)))
    have aux_sym_9572 : (AuxNs475 p : aux_sym_1455 K).IsWeightedHomogeneous (aux_sym_2875 a p) (2 * p) := by
      rw [AuxNs475, ← pow_one (MvPolynomial.X ((2 : Fin 3), (1 : Fin 2)) : aux_sym_1455 K),
        ← pow_one (MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) : aux_sym_1455 K)]
      exact (wt (by simp [aux_sym_2875, aux_sym_9490] <;> ring) ((hX (0, 0) p).mul (hX (2, 1) 1))).sub
        (wt (by simp [aux_sym_2875, aux_sym_9490] <;> ring) ((hX (2, 0) p).mul (hX (0, 1) 1)))
    have hap : (a + 1) * p = p + p * a := by ring
    have e2 := wt (n := D) (by omega) ((of_poly_lem_237 p h_step_11502).mul hS1)
    have aux_sym_7858 := wt (n := D) (by omega) ((of_poly_lem_237 p h_step_49762).mul aux_sym_9572)
    exact ((of_poly_lem_237 p hq).add e2).add aux_sym_7858
  ·
    obtain ⟨A1, hA1⟩ := mvpoly_of_poly_lem_3 h_step_50624.1 (D + k) (e := p * δ + D) (by push_cast; linarith)
    obtain ⟨A2, hA2⟩ := mvpoly_of_poly_lem_3 h_step_50624.2 (D + k) (e := p * δ + D - 2 * p) (by push_cast [Nat.cast_sub h_step_2955]; linarith)
    rw [key, hA1, hA2]
    have m0 : MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (D + k) ∈ Ideal.span {MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (D + k), mvpolyAlgHomDef_11 K (mvpolyEvalDef_53 aux_sym_5986), (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (aux_sym_10939 p K) (mvpolyEvalDef_53 aux_sym_5668)).coeff 1} := Ideal.subset_span (Set.mem_insert _ _)
    have h_step_21312 : mvpolyAlgHomDef_11 K (mvpolyEvalDef_53 aux_sym_5986) ∈ Ideal.span {MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (D + k), mvpolyAlgHomDef_11 K (mvpolyEvalDef_53 aux_sym_5986), (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (aux_sym_10939 p K) (mvpolyEvalDef_53 aux_sym_5668)).coeff 1} :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have h_step_41198 : (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (aux_sym_10939 p K) (mvpolyEvalDef_53 aux_sym_5668)).coeff 1 ∈ Ideal.span {MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (D + k), mvpolyAlgHomDef_11 K (mvpolyEvalDef_53 aux_sym_5986), (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (aux_sym_10939 p K) (mvpolyEvalDef_53 aux_sym_5668)).coeff 1} :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    exact add_mem (add_mem (add_mem (add_mem (Ideal.mul_mem_right _ _ m0)
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ m0))) (Ideal.mul_mem_right _ _ h_step_21312))
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ h_step_21312 p hp0))) (Ideal.mul_mem_right _ _ h_step_41198)
  ·
    intro ξ h_step_15064 h_step_30772 hx _ h_step_10213 hQ
    have hk' := congrArg (MvPolynomial.eval ξ) key
    simp only [map_add, map_mul, map_sub, map_pow, hQ, h_step_15064, h_step_30772, mul_zero, zero_mul, add_zero,
      zero_pow hp0.ne'] at hk'
    rw [mvpoly_eval_of_poly_lem h_step_14946 ξ hx, mvpoly_eval_of_poly_lem h_step_47292 ξ hx] at hk'
    apply h_step_10213
    have h_step_54353 : ξ (0, 0) ^ (p * δ + D - 2 * p) ≠ 0 := pow_ne_zero _ hx
    have hX2 : ξ (0, 0) ^ (2 * p) ≠ 0 := pow_ne_zero _ hx
    have aux_sym_9236 : ξ (0, 0) ^ (p * δ + D) = ξ (0, 0) ^ (p * δ + D - 2 * p) * ξ (0, 0) ^ (2 * p) := by
      rw [← pow_add]
      congr 1
      omega
    rw [aux_sym_9236] at hk'
    have h5 : ξ (0, 0) ^ (p * δ + D - 2 * p) * (ξ (0, 0) ^ (2 * p) * aux_sym_7609 R (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) +
        aux_sym_7609 R' (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) * MvPolynomial.eval ξ (AuxNs475 p)) = 0 := by
      linear_combination -hk'
    have aux_sym_10106 := (mul_eq_zero.mp h5).resolve_left h_step_54353
    field_simp
    linear_combination aux_sym_10106

end aux_sym_5167.D
