module
public import Proofs.Derivation.DerivationMvpolyPoly19
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq
public import Proofs.Matrix.MatrixDetPrimeEq
public import Proofs.Derivation.DerivationMatrixPrime

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open Matrix Height aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_6479
open Fintype (card)

namespace AuxNs3379
open DerivationMvpolyNs44

theorem aux_le_lem_7588 {a a' k L : ℕ} (ha : a ≤ a') (hk : k ≤ 10) (hL : 1 ≤ L) :
    L + 2 * aux_sym_4185 a k ≤ aux_sym_4185 a' 11 * L := by
  have h1 : aux_sym_4185 a k ≤ aux_sym_4185 a' 10 := aux_le_lem_9428 ha hk
  have h2 : aux_sym_4185 a' 11 = 1000 * (a' + 1) * aux_sym_4185 a' 10 := aux_eq_lem_7540 a' 10
  have h3 : 1 ≤ aux_sym_4185 a' 10 := aux_le_lem_9288 a' 10
  have h4 : 3 * aux_sym_4185 a' 10 ≤ aux_sym_4185 a' 11 := by rw [h2]; nlinarith
  nlinarith

theorem aux_le_lem_1482 {a' L : ℕ} (hL : 1 ≤ L) : aux_sym_4185 a' 9 * (L + aux_sym_4185 a' 1) ≤ aux_sym_4185 a' 11 * L := by
  have h1 : aux_sym_4185 a' 9 * aux_sym_4185 a' 1 = aux_sym_4185 a' 10 := (aux_eq_lem_10379 a' 9 1).symm
  have h2 : aux_sym_4185 a' 11 = 1000 * (a' + 1) * aux_sym_4185 a' 10 := aux_eq_lem_7540 a' 10
  have h3 : aux_sym_4185 a' 9 ≤ aux_sym_4185 a' 10 := aux_le_lem_2441 a' (by norm_num)
  have h4 : 2 * aux_sym_4185 a' 10 ≤ aux_sym_4185 a' 11 := by rw [h2]; nlinarith [aux_le_lem_9288 a' 10]
  nlinarith

theorem aux_le_lem_7453 {a' L : ℕ} (h1 : 1 ≤ a') (h : a' ≤ L) :
    a' ^ 2 * (a' + 2) * (2 * size (L + aux_sym_4185 a' 6) + 4 * a') ≤ 2 ^ size (aux_sym_4185 a' 11 * L) := by
  set P := L + aux_sym_4185 a' 6 with h_step_45036
  have hP2 : 2 ≤ P := by have := aux_le_lem_9288 a' 6; omega
  have hPL : P + 1 ≤ aux_sym_4185 a' 11 * L := by
    have := aux_le_lem_7588 (a := a') (k := 6) le_rfl (by norm_num) (by omega : 1 ≤ L)
    have := aux_le_lem_9288 a' 6
    omega
  set Q := 2 ^ P with h_step_49587
  have h_step_53135 : 4 ≤ Q := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ P := Nat.pow_le_pow_right (by norm_num) hP2
  have hS : size P = 2 ^ Q := rfl
  have hPQ : P < Q := Nat.lt_two_pow_self
  have h_step_22712 : Q < 2 ^ Q := Nat.lt_two_pow_self
  have haS : a' ≤ 2 ^ Q := by omega
  have hbound : a' ^ 2 * (a' + 2) * (2 * size P + 4 * a') ≤ 2 ^ 5 * (2 ^ Q) ^ 4 := by
    rw [hS]
    have hS1 : 1 ≤ 2 ^ Q := Nat.one_le_two_pow
    have e1 : a' ^ 2 ≤ (2 ^ Q) ^ 2 := Nat.pow_le_pow_left haS 2
    have e2 : a' + 2 ≤ 3 * 2 ^ Q := by omega
    have aux_sym_7858 : 2 * 2 ^ Q + 4 * a' ≤ 6 * 2 ^ Q := by omega
    calc a' ^ 2 * (a' + 2) * (2 * 2 ^ Q + 4 * a') ≤ (2 ^ Q) ^ 2 * (3 * 2 ^ Q) * (6 * 2 ^ Q) :=
          Nat.mul_le_mul (Nat.mul_le_mul e1 e2) aux_sym_7858
      _ = 18 * (2 ^ Q) ^ 4 := by ring
      _ ≤ 2 ^ 5 * (2 ^ Q) ^ 4 := by norm_num; exact Nat.mul_le_mul_right _ (by norm_num)
  have aux_sym_4200 : 4 * Q + 5 ≤ 2 ^ (2 * Q) := by
    have : Q + 1 ≤ 2 ^ Q := h_step_22712
    calc 4 * Q + 5 ≤ (Q + 1) ^ 2 := by nlinarith
      _ ≤ (2 ^ Q) ^ 2 := Nat.pow_le_pow_left this 2
      _ = 2 ^ (2 * Q) := by rw [← pow_mul, mul_comm]
  have hsize : 2 ^ (2 * Q) ≤ size (aux_sym_4185 a' 11 * L) := by
    have : size (P + 1) = 2 ^ (2 * Q) := by
      simp only [size, h_step_49587, pow_succ]; ring_nf
    rw [← this]; exact aux_sym_7553 hPL
  calc a' ^ 2 * (a' + 2) * (2 * size P + 4 * a') ≤ 2 ^ 5 * (2 ^ Q) ^ 4 := hbound
    _ = 2 ^ (4 * Q + 5) := by rw [← pow_mul, ← pow_add, mul_comm Q 4, add_comm]
    _ ≤ 2 ^ 2 ^ (2 * Q) := Nat.pow_le_pow_right (by norm_num) aux_sym_4200
    _ ≤ 2 ^ size (aux_sym_4185 a' 11 * L) := Nat.pow_le_pow_right (by norm_num) hsize

theorem aux_le_lem_6220 (r a : ℕ) : 6 ≤ auxDef_4738 r a := by
  have h3 : 3 ≤ 32 ^ (r + 2) * (Nat.log 2 a + 6) :=
    (by omega : 3 ≤ Nat.log 2 a + 6).trans (Nat.le_mul_of_pos_left _ (by positivity))
  calc 6 ≤ 2 ^ 3 := by norm_num
    _ ≤ auxDef_4738 r a     := Nat.pow_le_pow_right (by norm_num) h3


variable {𝒢 : Germ ℚ}

theorem aux_ne_zero_lem_794 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {x : K} (h : z.val x ≠ 0) :
    x ≠ 0 := by
  rintro rfl
  apply h
  unfold AuxStruct13.val
  simp only [z.A.zero_mem, dite_true]
  exact map_zero z.φ

theorem sum_eq_of_derivation_lem_32 {K α : Type} [Field K] [CharZero K] (s : Finset α) (g : α → Derivation ℚ K K) (x : K) :
    (∑ b ∈ s, g b) x = ∑ b ∈ s, g b x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, Derivation.add_apply, ih]

theorem mvpoly_aeval_eq_zero_of_derivation_lem {K γ : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) (y : γ → K)
    (hy : ∀ k, D (y k) = 0) (P : MvPolynomial γ ℤ) : D (MvPolynomial.aeval y P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C z => rw [MvPolynomial.aeval_C, eq_intCast (algebraMap ℤ K) z, D.map_intCast]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p k hp => rw [map_mul, MvPolynomial.aeval_X, D.leibniz, hp, hy, smul_zero, smul_zero, add_zero]

theorem matrix_lin_indep_lem_2 (hR : derivationMvpolyLogDef) (h_step_8352 : sumDef_148) {a X L : ℕ} {ι : Type} [Fintype ι]
    (f : ι → 𝒢.K) (hX : 2 ≤ X) (h2 : 𝒢.AuxNs1374 a X L 2) (h2' : 𝒢.AuxNs1374 a X (L + aux_sym_4185 a 2) 2)
    (hf : 𝒢.AuxNs220 a X L f) (hD : LinearIndependent ℚ (𝒢.aux_sym_6674 𝒢.D f).row) :
    LinearIndependent 𝒢.K (Matrix.of fun i l => 𝒢.D i (f l)).row := by
  have hreg : ∀ i l, 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 2) ((Matrix.of fun i l => 𝒢.D i (f l)) i l) := fun i l =>
    (hR ℚ 𝒢 a X L).2.2.2.2.2.1 (f l) (𝒢.D i) h2 (hf.2 l).1 (fun j => (aux_lem_28120 hR 𝒢 hX).2 i j)
  have hrank := (h_step_8352 ℚ 𝒢 a X (L + aux_sym_4185 a 2) h2').1 (Fin 𝒢.s) ι _ hf.1 hreg
  rw [linearIndependent_iff_card_eq_finrank_span] at hD ⊢
  rw [Set.finrank] at hD ⊢
  rw [← Matrix.rank_eq_finrank_span_row] at hD ⊢
  rw [← hrank]
  exact hD

theorem lin_indep_of_derivation_lem_2 (hR : derivationMvpolyLogDef) (h_step_8352 : sumDef_148) (h_step_13557 : derivationMatrixDetDef)
    (hC : derivationMvpolyCoeffDef_2) {a X L r n : ℕ} {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
    (f : ι → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (I : Fin r → ι)
    (y : Fin n → 𝒢.K) (hX : 2 ≤ X) (h2 : 𝒢.AuxNs1374 a X L 2) (h2' : 𝒢.AuxNs1374 a X (L + aux_sym_4185 a 2) 2)
    (h3 : 𝒢.AuxNs1374 a X L 3) (hf : 𝒢.AuxNs220 a X L f) (hD : LinearIndependent ℚ (𝒢.aux_sym_6674 𝒢.D f).row)
    (hb : 𝒢.AuxNs74 X L v u) (hr : r ≤ a) (hn : n ≤ a) (h_step_4656 : aux_sym_7846 v (f ∘ I) ≠ 0)
    (hy : ∀ k, 𝒢.aux_sym_8954 X L (y k) ∧ ∀ i, v i (y k) = 0) (halg : auxDef_11208 a y (f ∘ I) f) :
    LinearIndependent ℚ (𝒢.aux_sym_6674 u y).row := by
  have ht : 𝒢.AuxNs220 a X L (f ∘ I) := ⟨by simpa using hr, fun k => hf.2 (I k)⟩
  have aux_sym_6589 : 𝒢.aux_sym_311 X L v := aux_lem_24913 hb.1 Sum.inl Sum.inl_injective
  obtain ⟨P, hP⟩ := h_step_13557 ℚ 𝒢 a X L (Fin r) (f ∘ I) v h3 ht aux_sym_6589 h_step_4656
  dsimp only at hP
  have h_step_35907 := hP.2.2.2.2.1
  have aux_sym_9449 : ∀ k, f (I k) ≠ 0 := fun k => aux_ne_zero_lem_794 _ (ht.2 k).2
  have h_step_2178 : ∀ i k, (∑ b, P i b • v b) (f (I k)) = 0 ↔ i ≠ k := by
    intro i k
    have := h_step_35907 i k
    simp only [Function.comp_apply] at this
    rw [this]
    split_ifs with h <;> simp [h, aux_sym_9449]
  have h_step_18750 : ∀ i k, (∑ b, P i b • v b) (y k) = 0 := by
    intro i k
    rw [sum_eq_of_derivation_lem_32]
    simp [(hy k).2]
  have h_step_12634 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ k, d (y k) = 0) → (∀ i, d (f (I i)) = 0) → d = 0 := by
    intro d hdy hdt
    have aux_sym_7270 : ∀ l, d (f l) = 0 := by
      intro l
      obtain ⟨G, -, hG, aux_sym_5102⟩ := halg l
      exact eq_zero_of_derivation_mvpoly_lem_4 hC y (f ∘ I) (fun i => ∑ b, P i b • v b) h_step_2178 h_step_18750 G hG (f l) aux_sym_5102 d hdy hdt
    have aux_sym_6647 := (Fintype.linearIndependent_iff.1 (matrix_lin_indep_lem_2 hR h_step_8352 f hX h2 h2' hf hD))
      (fun i => d (𝒢.T i)) (by
        funext l
        have := congrArg (fun e : Derivation ℚ 𝒢.K 𝒢.K => e (f l)) ((hR ℚ 𝒢 0 0 0).2.2.1 d)
        simp only [sum_eq_of_derivation_lem_32, Derivation.smul_apply, smul_eq_mul, aux_sym_7270 l] at this
        simp [Finset.sum_apply, Matrix.row, this])
    exact aux_eq_zero_lem_433 hR 𝒢 d aux_sym_6647
  have hN : LinearIndependent 𝒢.K (Matrix.of fun b k => u b (y k)).row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h_step_38403 : ∀ k, (∑ b, c b • u b) (y k) = 0 := by
      intro k
      have := congrFun hc k
      simpa [sum_eq_of_derivation_lem_32, Finset.sum_apply, Matrix.row] using this
    have hd := h_step_12634 ((∑ b, c b • u b) - ∑ i, ((∑ b, c b • u b) (f (I i)) / f (I i)) • ∑ b, P i b • v b)
      (fun k => by simp [h_step_38403 k, h_step_18750])
      (fun k => by
        have hk := fun i => h_step_35907 i k
        simp only [Function.comp_apply] at hk
        rw [Derivation.sub_apply, sum_eq_of_derivation_lem_32 Finset.univ
          (fun i => ((∑ b, c b • u b) (f (I i)) / f (I i)) • ∑ b, P i b • v b) (f (I k))]
        simp only [Derivation.smul_apply, smul_eq_mul, hk, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true]
        rw [div_mul_cancel₀ _ (aux_sym_9449 k), sub_self])
    have he := sub_eq_zero.1 hd
    have hA : ∑ b' : Fin r, (-∑ i : Fin r, ((∑ b, c b • u b) (f (I i)) / f (I i)) * P i b') • v b' =
        -∑ i : Fin r, ((∑ b, c b • u b) (f (I i)) / f (I i)) • ∑ b, P i b • v b := by
      simp only [neg_smul, Finset.sum_neg_distrib, Finset.sum_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
    have hsum : ∑ j, (Sum.elim (fun b' : Fin r => -∑ i : Fin r, ((∑ b, c b • u b) (f (I i)) / f (I i)) * P i b') c j) •
        Sum.elim v u j = 0 := by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [hA, neg_add_eq_zero]
      exact he.symm
    have h_step_50466 := Fintype.linearIndependent_iff.1 hb.1.1 _ hsum
    intro b
    exact h_step_50466 (Sum.inr b)
  have h_step_53665 : ∀ b k, 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 2) ((Matrix.of fun b k => u b (y k)) b k) := fun b k =>
    (hR ℚ 𝒢 a X L).2.2.2.2.2.1 (y k) (u b) h2 (hy k).1 (fun i => hb.1.2 (Sum.inr b) i)
  have hrank := (h_step_8352 ℚ 𝒢 a X (L + aux_sym_4185 a 2) h2').1 β (Fin n) _ (by simpa using hn) h_step_53665
  rw [linearIndependent_iff_card_eq_finrank_span] at hN ⊢
  rw [Set.finrank] at hN ⊢
  rw [← Matrix.rank_eq_finrank_span_row] at hN ⊢
  change _ = (Matrix.map (Matrix.of fun b k => u b (y k)) 𝒢.z.val).rank
  rw [hrank]
  exact hN

theorem le_of_log_lem_62 {J T : ℝ} {X : ℕ} (hX : 2 ≤ X) (hT : 2 ≤ T) (aux_sym_5952 : T * Real.log X ≤ J) : 1 ≤ J := by
  have h_step_19400 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have h_step_11388 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  nlinarith

theorem le_of_log_lem_63 {g a J h s : ℝ} (hh : h ≤ g * Real.log 2 + 2 * g * s) (hs : s ≤ a * J) (h_step_30175 : a ≤ g)
    (hg : 1 ≤ g) (aux_sym_5952 : 1 ≤ J) : h ≤ 3 * g ^ 2 * J := by
  have aux_sym_7560 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h1 : g * Real.log 2 ≤ g ^ 2 * J := by nlinarith
  have h2 : 2 * g * s ≤ 2 * g ^ 2 * J := by
    have e1 : 2 * g * s ≤ 2 * g * (a * J) := mul_le_mul_of_nonneg_left hs (by linarith)
    have e2 : 2 * g * (a * J) ≤ 2 * g * (g * J) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_step_30175 (by linarith)) (by linarith)
    have aux_sym_7858 : 2 * g * (g * J) = 2 * g ^ 2 * J := by ring
    linarith
  linarith

theorem aux_le_lem_1182 {N g a' J : ℝ} (hN : N ≤ 2 * g) (hg : 6 ≤ g) (h_step_28395 : g ^ 4 ≤ a') (aux_sym_5952 : 0 ≤ J) :
    N * (3 * g ^ 2 * J) ≤ a' * J := by
  have h1 : N * (3 * g ^ 2 * J) ≤ 2 * g * (3 * g ^ 2 * J) :=
    mul_le_mul_of_nonneg_right hN (by positivity)
  have h2 : 6 * g ^ 3 ≤ g ^ 4 := by
    have : 0 ≤ g ^ 3 := by positivity
    nlinarith
  have h3 : 2 * g * (3 * g ^ 2 * J) = 6 * g ^ 3 * J := by ring
  have h4 : 6 * g ^ 3 * J ≤ a' * J := mul_le_mul_of_nonneg_right (h2.trans h_step_28395) aux_sym_5952
  linarith

theorem aux_le_lem_489 {J k a' nβ S B : ℝ} (hk : 0 < k) (hka : k ≤ a') (h_step_45916 : 0 ≤ nβ) (hβ : nβ ≤ a') (hS : -B ≤ S)
    (hB : 0 ≤ B) (h_step_19785 : a' ^ 2 * B ≤ J) : J / a' ≤ 2 * J / k + nβ * S := by
  have ha' : 0 < a' := hk.trans_le hka
  have aux_sym_5952 : 0 ≤ J := le_trans (by positivity) h_step_19785
  have h1 : nβ * (-B) ≤ nβ * S := mul_le_mul_of_nonneg_left hS h_step_45916
  have h2 : -(a' * B) ≤ nβ * (-B) := by nlinarith
  have h3 : 2 * J / a' ≤ 2 * J / k := div_le_div_of_nonneg_left (by linarith) hk hka
  have h4 : a' * B ≤ J / a' := by
    rw [le_div_iff₀ ha']; nlinarith
  have h5 : 2 * J / a' = J / a' + J / a' := by ring
  linarith

theorem log_le_lem_827 {a' : ℕ} {J lx aux_sym_8803 T : ℝ} (h_step_13788 : Real.log 2 ≤ lx) (ha' : 1 ≤ (a' : ℝ))
    (hT : (a' : ℝ) ^ 2 * (a' + 2) * (2 * aux_sym_8803 + 4 * a') ≤ T) (aux_sym_5952 : T * lx ≤ J) :
    (a' : ℝ) ^ 2 * ((a' + 2) * (2 * (aux_sym_8803 * lx) + 2 * Real.log (a' + 1))) ≤ J := by
  have h_step_11388 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h_step_13038 : 0 ≤ lx := by linarith
  have h_step_46586 : Real.log (a' + 1) ≤ 2 * a' * lx := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < a' + 1)
    nlinarith
  have hB : (a' + 2) * (2 * (aux_sym_8803 * lx) + 2 * Real.log (a' + 1)) ≤ (a' + 2) * (2 * aux_sym_8803 + 4 * a') * lx := by
    have : (0 : ℝ) ≤ a' + 2 := by positivity
    nlinarith
  calc (a' : ℝ) ^ 2 * ((a' + 2) * (2 * (aux_sym_8803 * lx) + 2 * Real.log (a' + 1)))
      ≤ (a' : ℝ) ^ 2 * ((a' + 2) * (2 * aux_sym_8803 + 4 * a') * lx) := mul_le_mul_of_nonneg_left hB (by positivity)
    _ = (a' : ℝ) ^ 2 * (a' + 2) * (2 * aux_sym_8803 + 4 * a') * lx := by ring
    _ ≤ T * lx := mul_le_mul_of_nonneg_right hT h_step_13038
    _ ≤ J := aux_sym_5952

theorem aux_le_lem_10118 {M : ℕ} (hM : 1 ≤ M) (a' : ℕ) :
    0 ≤ ((a' : ℝ) + 2) * (2 * Real.log M + 2 * Real.log (a' + 1)) := by
  have h1 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have h2 : 0 ≤ Real.log ((a' : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg a' : (0 : ℝ) ≤ a')])
  positivity

end AuxNs3379

theorem aux_sym_10559 : AuxNs3379 := by
  intro hP hB hR h_step_8352 h_step_13557 hC hM h_step_14446 h_step_47514 𝒢 a a' k X L r J ι β _ _ _ f v u hk hka aux_sym_8090 h_step_47722 h_step_11986 halg h_step_9445
  obtain ⟨h_step_21305, h_step_35131, hb, -⟩ := h_step_11986
  obtain ⟨I, n, y, h_step_4656, hna, hy, hyh, h_step_42039⟩ := halg
  have h_step_48612 : 𝒢.s ≤ a' := h_step_47722.1
  have h_step_24691 : a' ≤ L := h_step_47722.2.1
  have h_step_14704 : 0 < L := h_step_47722.2.2.1
  have hX : 2 ≤ X := h_step_47722.2.2.2.1
  have h_step_19803 := (hR ℚ 𝒢 a' X L).2.2.2.2.2.2 _ J h_step_47722
  have h_step_34743 : 𝒢.s ≤ card ι := by
    have := h_step_35131.fintype_card_le_finrank
    simpa [Module.finrank_fintype_fun_eq_card] using this
  have hsa : 𝒢.s ≤ a := h_step_34743.trans h_step_21305.1.1
  have h_step_30175 : a ≤ auxDef_4738 r a := (hM.1 r r a a le_rfl le_rfl).2.2.1
  have h_step_25071 : 6 ≤ auxDef_4738 r a := AuxNs3379.aux_le_lem_6220 r a
  have hg2 : auxDef_4738 r a ^ 2 ≤ a' := (Nat.pow_le_pow_right (by omega) (by norm_num)).trans aux_sym_8090
  have h_step_48195 : auxDef_4738 r a ≤ a' := (Nat.le_self_pow (by norm_num) _).trans aux_sym_8090
  have h2g : 2 * auxDef_4738 r a ≤ a' := by
    have : 2 * auxDef_4738 r a ≤ auxDef_4738 r a ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have h_step_55599 : a ≤ a' := h_step_30175.trans h_step_48195
  have h_step_18857 : 1 ≤ a' := by omega
  have hβ : card β ≤ a' := by have := hb.2; simp only [Fintype.card_fin] at this; omega
  have hr : r ≤ a := by have := hb.2; simp only [Fintype.card_fin] at this; omega
  have h_step_2433 : 𝒢.AuxNs1374 a X L 2 := (h_step_19803.2 a L 0 hsa (h_step_55599.trans h_step_24691) h_step_14704).2.1 2
    (by have := AuxNs3379.aux_le_lem_7588 (k := 2) h_step_55599 (by norm_num) h_step_14704; omega)
  have h_step_37257 : 𝒢.AuxNs1374 a X (L + aux_sym_4185 a 2) 2 := (h_step_19803.2 a (L + aux_sym_4185 a 2) 0 hsa (by omega) (by omega)).2.1 2
    (by have := AuxNs3379.aux_le_lem_7588 (k := 2) h_step_55599 (by norm_num) h_step_14704; omega)
  have h_step_49090 : 𝒢.AuxNs1374 a X L 3 := (h_step_19803.2 a L 0 hsa (h_step_55599.trans h_step_24691) h_step_14704).2.1 3
    (by have := AuxNs3379.aux_le_lem_7588 (k := 3) h_step_55599 (by norm_num) h_step_14704; omega)
  have h_step_30505 : 𝒢.AuxNs1374 a' X L 6 := (h_step_19803.2 a' L 0 h_step_48612 h_step_24691 h_step_14704).2.1 6
    (by have := AuxNs3379.aux_le_lem_7588 (k := 6) (le_refl a') (by norm_num) h_step_14704; omega)
  have hrows := AuxNs3379.lin_indep_of_derivation_lem_2 hR h_step_8352 h_step_13557 hC f v u I y hX h_step_2433 h_step_37257 h_step_49090 h_step_21305.1 h_step_35131 hb hr hna
    h_step_4656 hy h_step_42039
  obtain ⟨N, τ, h_step_41376⟩ := h_step_14446 ℚ 𝒢 a a' X L r ι (Fin n) β f y I v u hg2 hsa h_step_30505 h_step_21305.1 hb (by simpa using hna)
    (fun k => ⟨(hy k).1, _, rfl⟩) (fun k => ⟨_, rfl⟩) (fun i k => (hy k).2 i) h_step_4656 hrows h_step_42039
  dsimp only at h_step_41376
  obtain ⟨hτ, h_step_25878, h_step_8007, hlifts⟩ := h_step_41376
  have hM1 : 1 ≤ X ^ size (L + aux_sym_4185 a' 6) := Nat.one_le_pow _ _ (by omega)
  have h_step_9308 := AuxNs3379.log_card_of_matrix_lem (𝒢.z.val ∘ f)
    (𝒢.z.val ∘ fun l => MvPolynomial.aeval y (τ l)) (𝒢.aux_sym_6674 v f) (𝒢.aux_sym_6674 u f)
    (𝒢.aux_sym_6674 u fun l => MvPolynomial.aeval y (τ l)) (2 * J / k) (AuxNs3379.auxDef_10051 a' (X ^ size (L + aux_sym_4185 a' 6)))
    (AuxNs3379.ne_zero_of_option_lem_3 a' _ hM1) (AuxNs3379.aux_lem_15094 a' _)
    (fun w c hc => AuxNs3379.exists_of_derivation_option_lem hP hB hM1 f _ v u (fun l => (h_step_21305.1.2 l).2)
      (fun l => (h_step_25878.2 l).2) hlifts w c hc) h_step_9445
  have hJ1 : 1 ≤ J := by
    refine AuxNs3379.le_of_log_lem_62 hX ?_ h_step_19803.1
    have : 2 ≤ 2 ^ size (aux_sym_4185 a' 11 * L) :=
      Nat.le_self_pow (by have := DerivationMvpolyNs44.aux_le_lem_3984 (aux_sym_4185 a' 11 * L); omega) 2
    exact_mod_cast this
  have h_step_13691 : ∑ l, logHeight₁ (𝒢.z.val (MvPolynomial.aeval y (τ l))) ≤ a' * J := by
    have hyA : ∀ k, y k ∈ 𝒢.z.A := fun k => (hy k).1.1
    have aux_sym_3753 : ∀ l, logHeight₁ (𝒢.z.val (MvPolynomial.aeval y (τ l))) ≤ 3 * (auxDef_4738 r a : ℝ) ^ 2 * J := by
      intro l
      rw [(AuxNs3379.aux_sym_10227 𝒢.z y hyA (τ l)).2]
      exact AuxNs3379.le_of_log_lem_63 (AuxNs3379.aeval_sum_le_lem (hτ l) _) hyh (by exact_mod_cast h_step_30175)
        (by exact_mod_cast (by omega : 1 ≤ auxDef_4738 r a)) hJ1
    calc ∑ l, logHeight₁ (𝒢.z.val (MvPolynomial.aeval y (τ l)))
        ≤ ∑ _l : Fin N, 3 * (auxDef_4738 r a : ℝ) ^ 2 * J := Finset.sum_le_sum fun l _ => aux_sym_3753 l
      _ = N * (3 * (auxDef_4738 r a : ℝ) ^ 2 * J) := by simp
      _ ≤ a' * J := AuxNs3379.aux_le_lem_1182 (by exact_mod_cast (by simpa using h_step_25878.1 : N ≤ 2 * auxDef_4738 r a))
          (by exact_mod_cast h_step_25071) (by exact_mod_cast aux_sym_8090) (by linarith only [hJ1])
  have hgate := h_step_47514 𝒢 a' X (L + aux_sym_4185 a' 1) J (Fin N) (Fin r) β (fun l => MvPolynomial.aeval y (τ l)) v u
    (by omega) ((h_step_19803.2 a' (L + aux_sym_4185 a' 1) _ h_step_48612 (by omega) (by omega)).1 (AuxNs3379.aux_le_lem_1482 h_step_14704))
    ⟨DerivationMvpolyNs44.aux_lem_209 (by omega) h2g le_rfl le_rfl h_step_25878, h_step_13691⟩
    ⟨DerivationMvpolyNs44.of_derivation_lem_215 (by omega) le_rfl (by omega) hb.1, hb.2⟩
    (fun i l => AuxNs3379.mvpoly_aeval_eq_zero_of_derivation_lem (v i) y (fun k => (hy k).2 i) (τ l)) h_step_8007
  apply hgate
  refine AuxNs3379.aux_lem_25807 ?_ h_step_9308
  have h_step_19785 := AuxNs3379.log_le_lem_827 (a' := a') (J := J) (lx := Real.log X) (aux_sym_8803 := size (L + aux_sym_4185 a' 6))
    (T := ((2 ^ size (aux_sym_4185 a' 11 * L) : ℕ) : ℝ)) (Real.log_le_log (by norm_num) (by exact_mod_cast hX))
    (by exact_mod_cast h_step_18857) (by exact_mod_cast AuxNs3379.aux_le_lem_7453 h_step_18857 h_step_24691) h_step_19803.1
  have h_step_14570 : Real.log ((X ^ size (L + aux_sym_4185 a' 6) : ℕ) : ℝ) = size (L + aux_sym_4185 a' 6) * Real.log X := by
    rw [Nat.cast_pow, Real.log_pow]
  rw [← h_step_14570] at h_step_19785
  have hB0 := AuxNs3379.aux_le_lem_10118 hM1 a'
  exact AuxNs3379.aux_le_lem_489 (by exact_mod_cast hk) (by exact_mod_cast hka.trans h_step_55599) (Nat.cast_nonneg _)
    (by exact_mod_cast hβ) (AuxNs3379.log_sum_le_lem_26 a' _ hM1) hB0 h_step_19785

end aux_sym_5167.V.AuxNs1303
