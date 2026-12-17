import Mathlib
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace10
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq6
import Proofs.Derivation.DerivationMvpolyFinset5
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation14

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.X.AuxNs3452

open MvPolynomial aux_sym_8266.G aux_sym_8266.E

theorem mvpoly_le_lem_347 (f g : aux_sym_703) : aux_sym_1060 (f + g) ≤ aux_sym_1060 f + aux_sym_1060 g ∧
    (f + g).totalDegree ≤ max f.totalDegree g.totalDegree := by
  have h := aux_lem_18040 (Fin 10) Bool Finset.univ (fun b => if b then f else g)
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false] at h
  refine ⟨h.1, h.2.trans ?_⟩
  apply Finset.sup_le
  intro b _
  cases b <;> simp

theorem aux_lem_6284 (f : aux_sym_703) : aux_sym_1060 (-f) = aux_sym_1060 f := by
  unfold aux_sym_1060
  rw [support_neg]
  apply Finset.sum_congr rfl
  intro m _
  rw [coeff_neg, Int.natAbs_neg]

theorem mvpoly_le_lem_280 (f g : aux_sym_703) : aux_sym_1060 (f - g) ≤ aux_sym_1060 f + aux_sym_1060 g ∧
    (f - g).totalDegree ≤ max f.totalDegree g.totalDegree := by
  have h := mvpoly_le_lem_347 f (-g)
  rw [← sub_eq_add_neg, aux_lem_6284, totalDegree_neg] at h
  exact h

theorem aux_lem_21317 (f : aux_sym_703) (n : ℕ) : aux_sym_1060 (f ^ n) ≤ aux_sym_1060 f ^ n ∧
    (f ^ n).totalDegree ≤ n * f.totalDegree := by
  induction n with
  | zero =>
    refine ⟨?_, by simp⟩
    rw [pow_zero, pow_zero]
    unfold aux_sym_1060
    rw [show (1 : aux_sym_703) = C 1 from rfl, support_C]
    simp
  | succ n ih =>
    have h := aux_lem_25414 (Fin 10) (f ^ n) f
    rw [pow_succ]
    refine ⟨h.1.trans (by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih.1), h.2.trans ?_⟩
    have := ih.2; rw [Nat.succ_mul]; omega

theorem aux_le_lem_3873 (a : ℤ) : aux_sym_1060 (C a : aux_sym_703) ≤ a.natAbs := by
  classical
  unfold aux_sym_1060
  by_cases ha : a = 0
  · subst ha; simp
  · rw [support_C, if_neg ha, Finset.sum_singleton, coeff_C, if_pos rfl]

theorem aux_le_lem_10097 (i : Fin 10) : aux_sym_1060 (X i : aux_sym_703) ≤ 1 := by
  classical
  unfold aux_sym_1060
  rw [support_X, Finset.sum_singleton, coeff_X]
  simp

theorem mvpoly_le_lem_78 (a : ℤ) (f : aux_sym_703) : aux_sym_1060 (C a * f) ≤ a.natAbs * aux_sym_1060 f ∧
    (C a * f).totalDegree ≤ f.totalDegree := by
  have h := aux_lem_25414 (Fin 10) (C a) f
  refine ⟨h.1.trans (Nat.mul_le_mul_right _ (aux_le_lem_3873 a)), h.2.trans (by rw [totalDegree_C, zero_add])⟩

theorem mvpoly_le_lem_28 : aux_sym_1060 auxDef_1531 ≤ 2 ∧ auxDef_1531.totalDegree ≤ 1 := by
  unfold auxDef_1531
  have h := mvpoly_le_lem_280 (mvpolyDef_290 0) (auxDef_2734 0)
  have h1 := aux_le_lem_10097 (Fin.natAdd 5 (0 : Fin 5))
  have h2 := aux_le_lem_10097 (Fin.castAdd 5 (0 : Fin 5))
  refine ⟨h.1.trans ?_, h.2.trans ?_⟩
  · simp only [mvpolyDef_290, auxDef_2734] at *; omega
  · simp [mvpolyDef_290, auxDef_2734, totalDegree_X]

theorem mvpoly_le_lem_195 (g : Y) : aux_sym_1060 (bind₁ auxDef_2734 g) ≤ aux_sym_1060 g ∧
    (bind₁ auxDef_2734 g).totalDegree ≤ g.totalDegree := by
  have h := aux_lem_28126 (Fin 5) (Fin 10) g auxDef_2734
  refine ⟨?_, h.2 (fun i => by simp [auxDef_2734, totalDegree_X])⟩
  have := h.1 1 le_rfl (fun i => aux_le_lem_10097 _)
  simpa using this

theorem sum_of_finset_lem_11 {ι : Type} (s : Finset ι) (f : ι → aux_sym_703) (B D : ℕ)
    (hB : ∀ i ∈ s, aux_sym_1060 (f i) ≤ B) (hD : ∀ i ∈ s, (f i).totalDegree ≤ D) :
    aux_sym_1060 (∑ i ∈ s, f i) ≤ s.card * B ∧ (∑ i ∈ s, f i).totalDegree ≤ D := by
  have h := aux_lem_18040 (Fin 10) ι s f
  refine ⟨h.1.trans ?_, h.2.trans (Finset.sup_le hD)⟩
  calc ∑ i ∈ s, aux_sym_1060 (f i) ≤ ∑ _i ∈ s, B := Finset.sum_le_sum hB
    _ = s.card * B := by rw [Finset.sum_const, smul_eq_mul]

def aux_sym_3127 (μ : ℕ) : ℕ := μ ^ μ * (100 * (μ + 1)) ^ μ * 2 ^ μ

theorem mvpoly_le_lem_303 (μ : ℕ) (i : Fin 5) : aux_sym_1060 (mvpolySumDef_5 μ i) ≤ (μ + 2) * aux_sym_3127 μ ∧
    (mvpolySumDef_5 μ i).totalDegree ≤ 3 * μ + 1 := by
  have hfac : μ.factorial ≤ μ ^ μ := Nat.factorial_le_pow μ
  have h_step_12338 : ∀ j ∈ Finset.range (μ + 1),
      aux_sym_1060 (((μ.factorial / j.factorial : ℕ) : aux_sym_703) * bind₁ auxDef_2734 ((D ℤ)^[j] (X i)) *
        (mvpolyDef_290 0 - auxDef_2734 0) ^ j) ≤ aux_sym_3127 μ ∧
      (((μ.factorial / j.factorial : ℕ) : aux_sym_703) * bind₁ auxDef_2734 ((D ℤ)^[j] (X i)) *
        (mvpolyDef_290 0 - auxDef_2734 0) ^ j).totalDegree ≤ 3 * μ + 1 := by
    intro j hj
    have h_step_26758 : j ≤ μ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hD := aux_lem_19739 j i
    have hY := mvpoly_le_lem_195 ((D ℤ)^[j] (X i))
    have ht := aux_lem_21317 (mvpolyDef_290 0 - auxDef_2734 0) j
    have aux_sym_9449 := mvpoly_le_lem_28
    simp only [auxDef_1531] at aux_sym_9449
    have hC := mvpoly_le_lem_78 ((μ.factorial / j.factorial : ℕ) : ℤ) (bind₁ auxDef_2734 ((D ℤ)^[j] (X i)))
    have hm := aux_lem_25414 (Fin 10) (C (((μ.factorial / j.factorial : ℕ) : ℤ)) *
      bind₁ auxDef_2734 ((D ℤ)^[j] (X i))) ((mvpolyDef_290 0 - auxDef_2734 0) ^ j)
    have e : ((μ.factorial / j.factorial : ℕ) : aux_sym_703) = C (((μ.factorial / j.factorial : ℕ) : ℤ)) :=
      (map_natCast (C (σ := Fin 10) (R := ℤ)) _).symm
    rw [e]
    constructor
    · refine hm.1.trans ?_
      unfold aux_sym_3127
      have h1 : aux_sym_1060 (C (((μ.factorial / j.factorial : ℕ) : ℤ)) * bind₁ auxDef_2734 ((D ℤ)^[j] (X i)))
          ≤ μ ^ μ * (100 * (μ + 1)) ^ μ := by
        refine hC.1.trans ?_
        rw [Int.natAbs_natCast]
        refine Nat.mul_le_mul ((Nat.div_le_self _ _).trans hfac) (hY.1.trans (hD.2.trans ?_))
        calc (100 * (j + 1)) ^ j ≤ (100 * (μ + 1)) ^ j :=
              Nat.pow_le_pow_left (by omega) j
          _ ≤ (100 * (μ + 1)) ^ μ := Nat.pow_le_pow_right (by omega) h_step_26758
      have h2 : aux_sym_1060 ((mvpolyDef_290 0 - auxDef_2734 0) ^ j) ≤ 2 ^ μ :=
        ht.1.trans ((Nat.pow_le_pow_left aux_sym_9449.1 j).trans (Nat.pow_le_pow_right (by omega) h_step_26758))
      exact Nat.mul_le_mul h1 h2
    · refine hm.2.trans ?_
      have := hC.2.trans (hY.2.trans hD.1)
      have := ht.2
      have : j * (mvpolyDef_290 0 - auxDef_2734 0).totalDegree ≤ j := by
        have := aux_sym_9449.2; nlinarith
      omega
  have hs := sum_of_finset_lem_11 (Finset.range (μ + 1)) _ (aux_sym_3127 μ) (3 * μ + 1) (fun j hj => (h_step_12338 j hj).1)
    (fun j hj => (h_step_12338 j hj).2)
  have hq : aux_sym_1060 ((μ.factorial : aux_sym_703) * mvpolyDef_290 i) ≤ μ ^ μ ∧
      ((μ.factorial : aux_sym_703) * mvpolyDef_290 i).totalDegree ≤ 1 := by
    have e : (μ.factorial : aux_sym_703) = C ((μ.factorial : ℕ) : ℤ) :=
      (map_natCast (C (σ := Fin 10) (R := ℤ)) _).symm
    rw [e]
    have h := mvpoly_le_lem_78 ((μ.factorial : ℕ) : ℤ) (mvpolyDef_290 i)
    refine ⟨h.1.trans ?_, h.2.trans (by simp [mvpolyDef_290, totalDegree_X])⟩
    rw [Int.natAbs_natCast]
    have := aux_le_lem_10097 (Fin.natAdd 5 i)
    calc μ.factorial * aux_sym_1060 (mvpolyDef_290 i) ≤ μ.factorial * 1 := Nat.mul_le_mul_left _ this
      _ ≤ μ ^ μ := by rw [mul_one]; exact hfac
  have hsub := mvpoly_le_lem_280 ((μ.factorial : aux_sym_703) * mvpolyDef_290 i) (∑ j ∈ Finset.range (μ + 1),
    ((μ.factorial / j.factorial : ℕ) : aux_sym_703) * bind₁ auxDef_2734 ((D ℤ)^[j] (X i)) *
      (mvpolyDef_290 0 - auxDef_2734 0) ^ j)
  unfold mvpolySumDef_5
  refine ⟨hsub.1.trans ?_, hsub.2.trans (max_le (by omega) hs.2)⟩
  rw [Finset.card_range] at hs
  have hT : μ ^ μ ≤ aux_sym_3127 μ := by
    unfold aux_sym_3127
    calc μ ^ μ = μ ^ μ * 1 * 1 := by ring
      _ ≤ μ ^ μ * (100 * (μ + 1)) ^ μ * 2 ^ μ := by
        apply Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.one_le_pow _ _ (by omega)))
          (Nat.one_le_two_pow)
  nlinarith [hq.1, hs.1]


theorem mvpoly_le_lem_281 (μ c : ℕ) : aux_sym_1060 (sumDef_144 μ c) ≤ μ ^ μ * 2 ^ (μ + 1) + 3 * ((c + 1) ^ 3 * ((μ + 2) * aux_sym_3127 μ)) ∧
    (sumDef_144 μ c).totalDegree ≤ 3 * μ + 1 := by
  have ht := aux_lem_21317 auxDef_1531 (μ + 1)
  have aux_sym_9449 := mvpoly_le_lem_28
  have h1 := mvpoly_le_lem_78 (μ.factorial : ℤ) (auxDef_1531 ^ (μ + 1))
  have h_step_35130 : aux_sym_1060 (C (μ.factorial : ℤ) * auxDef_1531 ^ (μ + 1)) ≤ μ ^ μ * 2 ^ (μ + 1) ∧
      (C (μ.factorial : ℤ) * auxDef_1531 ^ (μ + 1)).totalDegree ≤ 3 * μ + 1 := by
    refine ⟨h1.1.trans ?_, h1.2.trans (ht.2.trans ?_)⟩
    · rw [Int.natAbs_natCast]
      exact Nat.mul_le_mul (Nat.factorial_le_pow μ) (ht.1.trans (Nat.pow_le_pow_left aux_sym_9449.1 _))
    · have := aux_sym_9449.2; nlinarith
  have hs := sum_of_finset_lem_11 (Finset.univ : Finset (Fin 3))
    (fun i => C ((c : ℤ) ^ (i.val + 1)) * mvpolySumDef_5 μ (aux_sym_8266.M.auxDef_9338 i))
    ((c + 1) ^ 3 * ((μ + 2) * aux_sym_3127 μ)) (3 * μ + 1) (fun i _ => by
      have h := mvpoly_le_lem_78 ((c : ℤ) ^ (i.val + 1)) (mvpolySumDef_5 μ (aux_sym_8266.M.auxDef_9338 i))
      have hg := mvpoly_le_lem_303 μ (aux_sym_8266.M.auxDef_9338 i)
      refine h.1.trans (Nat.mul_le_mul ?_ hg.1)
      rw [Int.natAbs_pow, Int.natAbs_natCast]
      calc c ^ (i.val + 1) ≤ (c + 1) ^ (i.val + 1) := Nat.pow_le_pow_left (by omega) _
        _ ≤ (c + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega))
    (fun i _ => (mvpoly_le_lem_78 _ _).2.trans (mvpoly_le_lem_303 μ _).2)
  rw [Finset.card_univ, Fintype.card_fin] at hs
  have h := mvpoly_le_lem_347 (C (μ.factorial : ℤ) * auxDef_1531 ^ (μ + 1))
    (∑ i : Fin 3, C ((c : ℤ) ^ (i.val + 1)) * mvpolySumDef_5 μ (aux_sym_8266.M.auxDef_9338 i))
  unfold sumDef_144
  exact ⟨h.1.trans (Nat.add_le_add h_step_35130.1 hs.1), h.2.trans (max_le h_step_35130.2 hs.2)⟩

theorem aux_le_lem_8199 {x y a b : ℕ} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) := by
  rw [pow_add]; exact Nat.mul_le_mul hx hy

theorem aux_le_lem_3496 {x a : ℕ} (hx : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left hx k

theorem aux_le_lem_7627 {x a b : ℕ} (hx : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b :=
  hx.trans (Nat.pow_le_pow_right (by norm_num) hab)

theorem aux_le_lem_2090 (d c : ℕ) (hd : 1024 ≤ d) (hc : c ≤ 3 * d ^ 24) :
    (d ^ 28) ^ (d ^ 28) * 2 ^ (d ^ 28 + 1) + 3 * ((c + 1) ^ 3 * ((d ^ 28 + 2) * aux_sym_3127 (d ^ 28))) ≤
      2 ^ (d ^ 30) := by
  have aux_sym_5488 : d ≤ 2 ^ d := (Nat.lt_two_pow_self).le
  have h_step_31424 : d * d ^ 28 = d ^ 29 := by ring
  have h_step_27434 : d ^ 2 ≤ d ^ 29 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_step_12493 : 1024 * d ≤ d ^ 2 := by nlinarith
  have h_step_45654 : d ^ 28 ≤ d ^ 29 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hμ : d ^ 28 ≤ 2 ^ (d * 28) := aux_le_lem_3496 aux_sym_5488 28
  have h_step_14381 : (d ^ 28) ^ (d ^ 28) ≤ 2 ^ (28 * d ^ 29) := by
    have := aux_le_lem_3496 hμ (d ^ 28)
    refine this.trans (Nat.pow_le_pow_right (by norm_num) (le_of_eq ?_))
    rw [← h_step_31424]; ring
  have h_step_40367 : 100 * (d ^ 28 + 1) ≤ 2 ^ (d * 29) := by
    have h1 : 100 * (d ^ 28 + 1) ≤ 2 ^ 8 * 2 ^ (d * 28) := by
      have : 1 ≤ d ^ 28 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    refine h1.trans ?_
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h_step_12744 : (100 * (d ^ 28 + 1)) ^ (d ^ 28) ≤ 2 ^ (29 * d ^ 29) := by
    refine (aux_le_lem_3496 h_step_40367 _).trans (Nat.pow_le_pow_right (by norm_num) (le_of_eq ?_))
    rw [← h_step_31424]; ring
  have h_step_44424 : 2 ^ (d ^ 28) ≤ 2 ^ (d ^ 29) := Nat.pow_le_pow_right (by norm_num) h_step_45654
  have h_step_7668 : aux_sym_3127 (d ^ 28) ≤ 2 ^ (58 * d ^ 29) := by
    unfold aux_sym_3127
    refine (aux_le_lem_8199 (aux_le_lem_8199 h_step_14381 h_step_12744) h_step_44424).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h_step_55639 : d ^ 28 + 2 ≤ 2 ^ (d ^ 29) := by
    have h1 : d ^ 28 + 2 ≤ 2 ^ (d * 28) * 2 := by
      have : 2 ≤ 2 ^ (d * 28) :=
        (show 2 = 2 ^ 1 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    refine h1.trans ?_
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hc1 : (c + 1) ^ 3 ≤ 2 ^ (d ^ 29) := by
    have h1 : c + 1 ≤ 2 ^ (d * 24 + 2) := by
      have h_step_43846 : d ^ 24 ≤ 2 ^ (d * 24) := aux_le_lem_3496 aux_sym_5488 24
      have : 1 ≤ 2 ^ (d * 24) := Nat.one_le_two_pow
      calc c + 1 ≤ 2 ^ (d * 24) * 4 := by omega
        _ = 2 ^ (d * 24 + 2) := by rw [pow_add]; norm_num
    refine (aux_le_lem_3496 h1 3).trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
  have h3 : (3 : ℕ) ≤ 2 ^ (d ^ 29) := aux_le_lem_7627 (a := 2) (by norm_num) (by nlinarith)
  have h_step_29447 : 3 * ((c + 1) ^ 3 * ((d ^ 28 + 2) * aux_sym_3127 (d ^ 28))) ≤ 2 ^ (61 * d ^ 29) := by
    refine (aux_le_lem_8199 h3 (aux_le_lem_8199 hc1 (aux_le_lem_8199 h_step_55639 h_step_7668))).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h_step_35130 : (d ^ 28) ^ (d ^ 28) * 2 ^ (d ^ 28 + 1) ≤ 2 ^ (61 * d ^ 29) := by
    refine (aux_le_lem_8199 h_step_14381 (le_refl (2 ^ (d ^ 28 + 1)))).trans
      (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
  have hsum : (d ^ 28) ^ (d ^ 28) * 2 ^ (d ^ 28 + 1) +
      3 * ((c + 1) ^ 3 * ((d ^ 28 + 2) * aux_sym_3127 (d ^ 28))) ≤ 2 ^ (61 * d ^ 29 + 1) :=
    calc _ ≤ 2 ^ (61 * d ^ 29) + 2 ^ (61 * d ^ 29) := Nat.add_le_add h_step_35130 h_step_29447
      _ = 2 ^ (61 * d ^ 29 + 1) := by rw [pow_succ]; ring
  refine hsum.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have h_step_13922 : d ^ 30 = d * d ^ 29 := by ring
  have : 1 ≤ d ^ 29 := Nat.one_le_pow _ _ (by omega)
  rw [h_step_13922]; nlinarith

theorem mvpoly_le_lem_354 (δ c : ℕ) (hδ : 1024 ≤ δ) (hc : c ≤ 3 * δ ^ 24) (lam : Fin 10 → aux_sym_703)
    (hl : ∀ i, (lam i).totalDegree ≤ 1 ∧ aux_sym_1060 (lam i) ≤ 2 ^ (δ ^ 2)) :
    (bind₁ lam (auxDef_1531 ^ auxDef_7947 δ)).totalDegree ≤ 3 * δ ^ 28 + 1 ∧
      aux_sym_1060 (bind₁ lam (auxDef_1531 ^ auxDef_7947 δ)) ≤ 2 ^ (δ ^ 31) ∧
      (bind₁ lam (sumDef_144 (auxDef_7947 δ) c)).totalDegree ≤ 3 * δ ^ 28 + 1 ∧
      aux_sym_1060 (bind₁ lam (sumDef_144 (auxDef_7947 δ) c)) ≤ 2 ^ (δ ^ 31) := by
  have hM : 1 ≤ 2 ^ (δ ^ 2) := Nat.one_le_two_pow
  have hst := aux_lem_28126 (Fin 10) (Fin 10) (auxDef_1531 ^ auxDef_7947 δ) lam
  have aux_sym_4750 := aux_lem_28126 (Fin 10) (Fin 10) (sumDef_144 (auxDef_7947 δ) c) lam
  have ht := aux_lem_21317 auxDef_1531 (auxDef_7947 δ)
  have aux_sym_9449 := mvpoly_le_lem_28
  have aux_sym_6589 := mvpoly_le_lem_281 (auxDef_7947 δ) c
  have h_step_48820 := aux_le_lem_2090 δ c hδ hc
  unfold auxDef_7947 at *
  have h_step_54023 : (auxDef_1531 ^ δ ^ 28).totalDegree ≤ δ ^ 28 := by
    have := aux_sym_9449.2; nlinarith [ht.2]
  have h_step_40436 : ∀ i, (lam i).totalDegree ≤ 1 := fun i => (hl i).1
  have h_step_45654 : δ ^ 28 ≤ 3 * δ ^ 28 + 1 := by omega
  have h_step_32287 : δ ^ 31 = δ * δ ^ 30 := by ring
  have h_step_13922 : δ ^ 30 = δ ^ 2 * δ ^ 28 := by ring
  have h_step_38790 : 1 ≤ δ ^ 28 := Nat.one_le_pow _ _ (by omega)
  refine ⟨(hst.2 h_step_40436).trans (h_step_54023.trans h_step_45654), ?_, (aux_sym_4750.2 h_step_40436).trans aux_sym_6589.2, ?_⟩
  · refine (hst.1 _ hM (fun i => (hl i).2)).trans ?_
    have h1 : aux_sym_1060 (auxDef_1531 ^ δ ^ 28) ≤ 2 ^ (δ ^ 28) :=
      ht.1.trans (Nat.pow_le_pow_left aux_sym_9449.1 _)
    have h2 : (2 ^ (δ ^ 2)) ^ (auxDef_1531 ^ δ ^ 28).totalDegree ≤ 2 ^ (δ ^ 2 * δ ^ 28) := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ h_step_54023)
    refine (aux_le_lem_8199 h1 h2).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [← h_step_13922, h_step_32287]
    have h_step_48525 : δ ^ 28 ≤ δ ^ 30 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2' : 2 * δ ^ 30 ≤ δ * δ ^ 30 := Nat.mul_le_mul_right _ (by omega)
    omega
  · refine (aux_sym_4750.1 _ hM (fun i => (hl i).2)).trans ?_
    have h2 : (2 ^ (δ ^ 2)) ^ (sumDef_144 (δ ^ 28) c).totalDegree ≤ 2 ^ (δ ^ 2 * (3 * δ ^ 28 + 1)) := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ aux_sym_6589.2)
    refine (aux_le_lem_8199 (aux_sym_6589.1.trans h_step_48820) h2).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    have : δ ^ 2 ≤ δ ^ 30 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h_step_54981 : δ ^ 2 * (3 * δ ^ 28 + 1) = 3 * δ ^ 30 + δ ^ 2 := by rw [h_step_13922]; ring
    have h2' : 5 * δ ^ 30 ≤ δ * δ ^ 30 := Nat.mul_le_mul_right _ (by omega)
    rw [h_step_32287, h_step_54981]; omega

end aux_sym_8266.X.AuxNs3452
