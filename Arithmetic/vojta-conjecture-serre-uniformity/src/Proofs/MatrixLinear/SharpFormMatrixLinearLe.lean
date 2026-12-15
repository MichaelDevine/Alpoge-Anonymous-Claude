module
public import Proofs.PolynomialRings.AbelianHeightsNs288Constants2
public import Proofs.AbelianHeights.AbelianHeightsNs288MvpolyPolyMem
public import Proofs.WittSubspace.AbelianHeightsNs288PadicNormPrime
public import Proofs.WittSubspace.AbelianHeightsNs288PrimePrimePrimeNe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open Matrix Height Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs1664
open Fintype (card)

namespace AbelianHeightsNs288
open PolynomialRingsSizedNs

theorem matrix_linear_le_lem_1768 {a a' k L : ℕ} (ha : a ≤ a') (hk : k ≤ 10) (hL : 1 ≤ L) :
    L + 2 * sumDef_256 a k ≤ sumDef_256 a' 11 * L := by
  have h1 : sumDef_256 a k ≤ sumDef_256 a' 10 := matrix_linear_le_lem_2212 ha hk
  have h2 : sumDef_256 a' 11 = 1000 * (a' + 1) * sumDef_256 a' 10 := polynomial_rings_le_lem_880 a' 10
  have h3 : 1 ≤ sumDef_256 a' 10 := polynomial_rings_le_lem_1688 a' 10
  have h4 : 3 * sumDef_256 a' 10 ≤ sumDef_256 a' 11 := by rw [h2]; nlinarith
  nlinarith

theorem matrix_linear_le_lem_360 {a' L : ℕ} (hL : 1 ≤ L) : sumDef_256 a' 9 * (L + sumDef_256 a' 1) ≤ sumDef_256 a' 11 * L := by
  have h1 : sumDef_256 a' 9 * sumDef_256 a' 1 = sumDef_256 a' 10 := (polynomial_rings_le_lem_1240 a' 9 1).symm
  have h2 : sumDef_256 a' 11 = 1000 * (a' + 1) * sumDef_256 a' 10 := polynomial_rings_le_lem_880 a' 10
  have h3 : sumDef_256 a' 9 ≤ sumDef_256 a' 10 := abelian_heights_le_lem_308 a' (by norm_num)
  have h4 : 2 * sumDef_256 a' 10 ≤ sumDef_256 a' 11 := by rw [h2]; nlinarith [polynomial_rings_le_lem_1688 a' 10]
  nlinarith

theorem matrix_linear_le_lem_1738 {a' L : ℕ} (h1 : 1 ≤ a') (h : a' ≤ L) :
    a' ^ 2 * (a' + 2) * (2 * size (L + sumDef_256 a' 6) + 4 * a') ≤ 2 ^ size (sumDef_256 a' 11 * L) := by
  set P := L + sumDef_256 a' 6 with h_step_hyp_50862
  have hP2 : 2 ≤ P := by have := polynomial_rings_le_lem_1688 a' 6; omega
  have hPL : P + 1 ≤ sumDef_256 a' 11 * L := by
    have := matrix_linear_le_lem_1768 (a := a') (k := 6) le_rfl (by norm_num) (by omega : 1 ≤ L)
    have := polynomial_rings_le_lem_1688 a' 6
    omega
  set Q := 2 ^ P with h_step_hyp_55996
  have h_le_hyp_14684 : 4 ≤ Q := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ P := Nat.pow_le_pow_right (by norm_num) hP2
  have hS : size P = 2 ^ Q := rfl
  have hPQ : P < Q := Nat.lt_two_pow_self
  have h_lt_hyp_898 : Q < 2 ^ Q := Nat.lt_two_pow_self
  have haS : a' ≤ 2 ^ Q := by omega
  have hbound : a' ^ 2 * (a' + 2) * (2 * size P + 4 * a') ≤ 2 ^ 5 * (2 ^ Q) ^ 4 := by
    rw [hS]
    have hS1 : 1 ≤ 2 ^ Q := Nat.one_le_two_pow
    have e1 : a' ^ 2 ≤ (2 ^ Q) ^ 2 := Nat.pow_le_pow_left haS 2
    have e2 : a' + 2 ≤ 3 * 2 ^ Q := by omega
    have matrix_linear_eq_lem_9940 : 2 * 2 ^ Q + 4 * a' ≤ 6 * 2 ^ Q := by omega
    calc a' ^ 2 * (a' + 2) * (2 * 2 ^ Q + 4 * a') ≤ (2 ^ Q) ^ 2 * (3 * 2 ^ Q) * (6 * 2 ^ Q) :=
          Nat.mul_le_mul (Nat.mul_le_mul e1 e2) matrix_linear_eq_lem_9940
      _ = 18 * (2 ^ Q) ^ 4 := by ring
      _ ≤ 2 ^ 5 * (2 ^ Q) ^ 4 := by norm_num; exact Nat.mul_le_mul_right _ (by norm_num)
  have matrix_linear_eq_lem_5150 : 4 * Q + 5 ≤ 2 ^ (2 * Q) := by
    have : Q + 1 ≤ 2 ^ Q := h_lt_hyp_898
    calc 4 * Q + 5 ≤ (Q + 1) ^ 2 := by nlinarith
      _ ≤ (2 ^ Q) ^ 2 := Nat.pow_le_pow_left this 2
      _ = 2 ^ (2 * Q) := by rw [← pow_mul, mul_comm]
  have hsize : 2 ^ (2 * Q) ≤ size (sumDef_256 a' 11 * L) := by
    have : size (P + 1) = 2 ^ (2 * Q) := by
      simp only [size, h_step_hyp_55996, pow_succ]; ring_nf
    rw [← this]; exact polynomial_rings_le_lem_1326 hPL
  calc a' ^ 2 * (a' + 2) * (2 * size P + 4 * a') ≤ 2 ^ 5 * (2 ^ Q) ^ 4 := hbound
    _ = 2 ^ (4 * Q + 5) := by rw [← pow_mul, ← pow_add, mul_comm Q 4, add_comm]
    _ ≤ 2 ^ 2 ^ (2 * Q) := Nat.pow_le_pow_right (by norm_num) matrix_linear_eq_lem_5150
    _ ≤ 2 ^ size (sumDef_256 a' 11 * L) := Nat.pow_le_pow_right (by norm_num) hsize

theorem matrix_linear_le_lem_1444 (r a : ℕ) : 6 ≤ polynomialRingsDef_442 r a := by
  have h3 : 3 ≤ 32 ^ (r + 2) * (Nat.log 2 a + 6) :=
    (by omega : 3 ≤ Nat.log 2 a + 6).trans (Nat.le_mul_of_pos_left _ (by positivity))
  calc 6 ≤ 2 ^ 3 := by norm_num
    _ ≤ polynomialRingsDef_442 r a     := Nat.pow_le_pow_right (by norm_num) h3


variable {𝒢 : Germ ℚ}

theorem matrix_linear_ne_zero_lem_568 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {x : K} (h : z.val x ≠ 0) :
    x ≠ 0 := by
  rintro rfl
  apply h
  unfold CoreArithmeticNs62.val
  simp only [z.A.zero_mem, dite_true]
  exact map_zero z.φ

theorem sum_mem_lem_2000 {K α : Type} [Field K] [CharZero K] (s : Finset α) (g : α → Derivation ℚ K K) (x : K) :
    (∑ b ∈ s, g b) x = ∑ b ∈ s, g b x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, Derivation.add_apply, ih]

theorem mvpoly_poly_eq_zero_lem_60 {K γ : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) (y : γ → K)
    (hy : ∀ k, D (y k) = 0) (P : MvPolynomial γ ℤ) : D (MvPolynomial.aeval y P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C z => rw [MvPolynomial.aeval_C, eq_intCast (algebraMap ℤ K) z, D.map_intCast]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p k hp => rw [map_mul, MvPolynomial.aeval_X, D.leibniz, hp, hy, smul_zero, smul_zero, add_zero]

theorem lin_indep_matrix_eq_lem_8 (hR : MvpolyPolySumStruct8) (h_step_hyp_9506 : IsWittTeichmullerMvpolyEqPred) {a X L : ℕ} {ι : Type} [Fintype ι]
    (f : ι → 𝒢.K) (hX : 2 ≤ X) (h2 : 𝒢.SchemesCurvesNs180 a X L 2) (h2' : 𝒢.SchemesCurvesNs180 a X (L + sumDef_256 a 2) 2)
    (hf : 𝒢.WittSubspaceNs36 a X L f) (hD : LinearIndependent ℚ (𝒢.polynomial_rings_eq_lem_4394 𝒢.D f).row) :
    LinearIndependent 𝒢.K (Matrix.of fun i l => 𝒢.D i (f l)).row := by
  have hreg : ∀ i l, 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 2) ((Matrix.of fun i l => 𝒢.D i (f l)) i l) := fun i l =>
    (hR ℚ 𝒢 a X L).2.2.2.2.2.1 (f l) (𝒢.D i) h2 (hf.2 l).1 (fun j => (polynomial_rings_eq_lem_6296 hR 𝒢 hX).2 i j)
  have hrank := (h_step_hyp_9506 ℚ 𝒢 a X (L + sumDef_256 a 2) h2').1 (Fin 𝒢.s) ι _ hf.1 hreg
  rw [linearIndependent_iff_card_eq_finrank_span] at hD ⊢
  rw [Set.finrank] at hD ⊢
  rw [← Matrix.rank_eq_finrank_span_row] at hD ⊢
  rw [← hrank]
  exact hD

theorem matrix_linear_prop_of_lin_indep_lem_4 (hR : MvpolyPolySumStruct8) (h_step_hyp_9506 : IsWittTeichmullerMvpolyEqPred) (h_step_hyp_15350 : MatrixStruct2)
    (hC : MvpolyPolyCoeffStruct38) {a X L r n : ℕ} {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
    (f : ι → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (I : Fin r → ι)
    (y : Fin n → 𝒢.K) (hX : 2 ≤ X) (h2 : 𝒢.SchemesCurvesNs180 a X L 2) (h2' : 𝒢.SchemesCurvesNs180 a X (L + sumDef_256 a 2) 2)
    (h3 : 𝒢.SchemesCurvesNs180 a X L 3) (hf : 𝒢.WittSubspaceNs36 a X L f) (hD : LinearIndependent ℚ (𝒢.polynomial_rings_eq_lem_4394 𝒢.D f).row)
    (hb : 𝒢.CoreArithmeticNs36 X L v u) (hr : r ≤ a) (hn : n ≤ a) (h_step_hyp_5298 : abelianHeightsDef_608 v (f ∘ I) ≠ 0)
    (hy : ∀ k, 𝒢.MatrixLinearNs2330 X L (y k) ∧ ∀ i, v i (y k) = 0) (halg : IsMvpolyPolyExistsPred264 a y (f ∘ I) f) :
    LinearIndependent ℚ (𝒢.polynomial_rings_eq_lem_4394 u y).row := by
  have ht : 𝒢.WittSubspaceNs36 a X L (f ∘ I) := ⟨by simpa using hr, fun k => hf.2 (I k)⟩
  have core_arithmetic_eq_lem_15176 : 𝒢.WittSubspaceNs64 X L v := polynomial_rings_prop_of_inj_lem_44 hb.1 Sum.inl Sum.inl_injective
  obtain ⟨P, hP⟩ := h_step_hyp_15350 ℚ 𝒢 a X L (Fin r) (f ∘ I) v h3 ht core_arithmetic_eq_lem_15176 h_step_hyp_5298
  dsimp only at hP
  have h_sum_hyp_218 := hP.2.2.2.2.1
  have matrix_linear_exists_lem_1318 : ∀ k, f (I k) ≠ 0 := fun k => matrix_linear_ne_zero_lem_568 _ (ht.2 k).2
  have h_step_hyp_2538 : ∀ i k, (∑ b, P i b • v b) (f (I k)) = 0 ↔ i ≠ k := by
    intro i k
    have := h_sum_hyp_218 i k
    simp only [Function.comp_apply] at this
    rw [this]
    split_ifs with h <;> simp [h, matrix_linear_exists_lem_1318]
  have h_step_hyp_21204 : ∀ i k, (∑ b, P i b • v b) (y k) = 0 := by
    intro i k
    rw [sum_mem_lem_2000]
    simp [(hy k).2]
  have h_step_hyp_14332 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ k, d (y k) = 0) → (∀ i, d (f (I i)) = 0) → d = 0 := by
    intro d hdy hdt
    have artin_galois_eq_lem_6832 : ∀ l, d (f l) = 0 := by
      intro l
      obtain ⟨G, -, hG, witt_subspace_prop_of_mvpoly_poly_lem_138⟩ := halg l
      exact polynomial_rings_eq_zero_of_mvpoly_poly_lem_96 hC y (f ∘ I) (fun i => ∑ b, P i b • v b) h_step_hyp_2538 h_step_hyp_21204 G hG (f l) witt_subspace_prop_of_mvpoly_poly_lem_138 d hdy hdt
    have witt_subspace_eq_zero_lem_174 := (Fintype.linearIndependent_iff.1 (lin_indep_matrix_eq_lem_8 hR h_step_hyp_9506 f hX h2 h2' hf hD))
      (fun i => d (𝒢.T i)) (by
        funext l
        have := congrArg (fun e : Derivation ℚ 𝒢.K 𝒢.K => e (f l)) ((hR ℚ 𝒢 0 0 0).2.2.1 d)
        simp only [sum_mem_lem_2000, Derivation.smul_apply, smul_eq_mul, artin_galois_eq_lem_6832 l] at this
        simp [Finset.sum_apply, Matrix.row, this])
    exact polynomial_rings_eq_zero_of_mvpoly_poly_lem_60 hR 𝒢 d witt_subspace_eq_zero_lem_174
  have hN : LinearIndependent 𝒢.K (Matrix.of fun b k => u b (y k)).row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h_step_hyp_43492 : ∀ k, (∑ b, c b • u b) (y k) = 0 := by
      intro k
      have := congrFun hc k
      simpa [sum_mem_lem_2000, Finset.sum_apply, Matrix.row] using this
    have hd := h_step_hyp_14332 ((∑ b, c b • u b) - ∑ i, ((∑ b, c b • u b) (f (I i)) / f (I i)) • ∑ b, P i b • v b)
      (fun k => by simp [h_step_hyp_43492 k, h_step_hyp_21204])
      (fun k => by
        have hk := fun i => h_sum_hyp_218 i k
        simp only [Function.comp_apply] at hk
        rw [Derivation.sub_apply, sum_mem_lem_2000 Finset.univ
          (fun i => ((∑ b, c b • u b) (f (I i)) / f (I i)) • ∑ b, P i b • v b) (f (I k))]
        simp only [Derivation.smul_apply, smul_eq_mul, hk, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true]
        rw [div_mul_cancel₀ _ (matrix_linear_exists_lem_1318 k), sub_self])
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
    have h_step_hyp_57016 := Fintype.linearIndependent_iff.1 hb.1.1 _ hsum
    intro b
    exact h_step_hyp_57016 (Sum.inr b)
  have h_step_hyp_60624 : ∀ b k, 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 2) ((Matrix.of fun b k => u b (y k)) b k) := fun b k =>
    (hR ℚ 𝒢 a X L).2.2.2.2.2.1 (y k) (u b) h2 (hy k).1 (fun i => hb.1.2 (Sum.inr b) i)
  have hrank := (h_step_hyp_9506 ℚ 𝒢 a X (L + sumDef_256 a 2) h2').1 β (Fin n) _ (by simpa using hn) h_step_hyp_60624
  rw [linearIndependent_iff_card_eq_finrank_span] at hN ⊢
  rw [Set.finrank] at hN ⊢
  rw [← Matrix.rank_eq_finrank_span_row] at hN ⊢
  change _ = (Matrix.map (Matrix.of fun b k => u b (y k)) 𝒢.z.val).rank
  rw [hrank]
  exact hN

theorem log_le_lem_1466 {J T : ℝ} {X : ℕ} (hX : 2 ≤ X) (hT : 2 ≤ T) (matrix_eq_zero_lem_168 : T * Real.log X ≤ J) : 1 ≤ J := by
  have h_log_le_hyp_386 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have h_log_eq_hyp_6 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  nlinarith

theorem matrix_linear_le_of_log_lem_10 {g a J h s : ℝ} (hh : h ≤ g * Real.log 2 + 2 * g * s) (hs : s ≤ a * J) (h_le_hyp_8424 : a ≤ g)
    (hg : 1 ≤ g) (matrix_eq_zero_lem_168 : 1 ≤ J) : h ≤ 3 * g ^ 2 * J := by
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h1 : g * Real.log 2 ≤ g ^ 2 * J := by nlinarith
  have h2 : 2 * g * s ≤ 2 * g ^ 2 * J := by
    have e1 : 2 * g * s ≤ 2 * g * (a * J) := mul_le_mul_of_nonneg_left hs (by linarith)
    have e2 : 2 * g * (a * J) ≤ 2 * g * (g * J) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_le_hyp_8424 (by linarith)) (by linarith)
    have matrix_linear_eq_lem_9940 : 2 * g * (g * J) = 2 * g ^ 2 * J := by ring
    linarith
  linarith

theorem core_arithmetic_le_lem_848 {N g a' J : ℝ} (hN : N ≤ 2 * g) (hg : 6 ≤ g) (h_le_hyp_7930 : g ^ 4 ≤ a') (matrix_eq_zero_lem_168 : 0 ≤ J) :
    N * (3 * g ^ 2 * J) ≤ a' * J := by
  have h1 : N * (3 * g ^ 2 * J) ≤ 2 * g * (3 * g ^ 2 * J) :=
    mul_le_mul_of_nonneg_right hN (by positivity)
  have h2 : 6 * g ^ 3 ≤ g ^ 4 := by
    have : 0 ≤ g ^ 3 := by positivity
    nlinarith
  have h3 : 2 * g * (3 * g ^ 2 * J) = 6 * g ^ 3 * J := by ring
  have h4 : 6 * g ^ 3 * J ≤ a' * J := mul_le_mul_of_nonneg_right (h2.trans h_le_hyp_7930) matrix_eq_zero_lem_168
  linarith

theorem matrix_linear_le_lem_118 {J k a' nβ S B : ℝ} (hk : 0 < k) (hka : k ≤ a') (h_ne_zero_hyp_1696 : 0 ≤ nβ) (hβ : nβ ≤ a') (hS : -B ≤ S)
    (hB : 0 ≤ B) (h_step_hyp_22378 : a' ^ 2 * B ≤ J) : J / a' ≤ 2 * J / k + nβ * S := by
  have ha' : 0 < a' := hk.trans_le hka
  have matrix_eq_zero_lem_168 : 0 ≤ J := le_trans (by positivity) h_step_hyp_22378
  have h1 : nβ * (-B) ≤ nβ * S := mul_le_mul_of_nonneg_left hS h_ne_zero_hyp_1696
  have h2 : -(a' * B) ≤ nβ * (-B) := by nlinarith
  have h3 : 2 * J / a' ≤ 2 * J / k := div_le_div_of_nonneg_left (by linarith) hk hka
  have h4 : a' * B ≤ J / a' := by
    rw [le_div_iff₀ ha']; nlinarith
  have h5 : 2 * J / a' = J / a' + J / a' := by ring
  linarith

theorem log_le_lem_1550 {a' : ℕ} {J lx artinGaloisDef_1286 T : ℝ} (h_step_hyp_15620 : Real.log 2 ≤ lx) (ha' : 1 ≤ (a' : ℝ))
    (hT : (a' : ℝ) ^ 2 * (a' + 2) * (2 * artinGaloisDef_1286 + 4 * a') ≤ T) (matrix_eq_zero_lem_168 : T * lx ≤ J) :
    (a' : ℝ) ^ 2 * ((a' + 2) * (2 * (artinGaloisDef_1286 * lx) + 2 * Real.log (a' + 1))) ≤ J := by
  have h_log_eq_hyp_6 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h_le_hyp_3590 : 0 ≤ lx := by linarith
  have h_log_le_hyp_1004 : Real.log (a' + 1) ≤ 2 * a' * lx := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < a' + 1)
    nlinarith
  have hB : (a' + 2) * (2 * (artinGaloisDef_1286 * lx) + 2 * Real.log (a' + 1)) ≤ (a' + 2) * (2 * artinGaloisDef_1286 + 4 * a') * lx := by
    have : (0 : ℝ) ≤ a' + 2 := by positivity
    nlinarith
  calc (a' : ℝ) ^ 2 * ((a' + 2) * (2 * (artinGaloisDef_1286 * lx) + 2 * Real.log (a' + 1)))
      ≤ (a' : ℝ) ^ 2 * ((a' + 2) * (2 * artinGaloisDef_1286 + 4 * a') * lx) := mul_le_mul_of_nonneg_left hB (by positivity)
    _ = (a' : ℝ) ^ 2 * (a' + 2) * (2 * artinGaloisDef_1286 + 4 * a') * lx := by ring
    _ ≤ T * lx := mul_le_mul_of_nonneg_right hT h_le_hyp_3590
    _ ≤ J := matrix_eq_zero_lem_168

theorem core_arithmetic_le_lem_6446 {M : ℕ} (hM : 1 ≤ M) (a' : ℕ) :
    0 ≤ ((a' : ℝ) + 2) * (2 * Real.log M + 2 * Real.log (a' + 1)) := by
  have h1 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have h2 : 0 ≤ Real.log ((a' : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg a' : (0 : ℝ) ≤ a')])
  positivity

end AbelianHeightsNs288

theorem matrix_linear_eq_lem_13450 : AbelianHeightsNs288 := by
  intro hP hB hR h_step_hyp_9506 h_step_hyp_15350 hC hM h_finrank_le_hyp_46 h_step_hyp_53688 𝒢 a a' k X L r J ι β _ _ _ f v u hk hka finrank_le_lem_260 h_le_hyp_13234 h_step_hyp_13582 halg h_eq_hyp_1620
  obtain ⟨h_step_hyp_24042, h_step_hyp_39782, hb, -⟩ := h_step_hyp_13582
  obtain ⟨I, n, y, h_step_hyp_5298, hna, hy, hyh, h_step_hyp_47550⟩ := halg
  have h_le_hyp_13482 : 𝒢.s ≤ a' := h_le_hyp_13234.1
  have h_le_hyp_6866 : a' ≤ L := h_le_hyp_13234.2.1
  have h_le_hyp_4022 : 0 < L := h_le_hyp_13234.2.2.1
  have hX : 2 ≤ X := h_le_hyp_13234.2.2.2.1
  have h_eq_hyp_3486 := (hR ℚ 𝒢 a' X L).2.2.2.2.2.2 _ J h_le_hyp_13234
  have h_le_hyp_9748 : 𝒢.s ≤ card ι := by
    have := h_step_hyp_39782.fintype_card_le_finrank
    simpa [Module.finrank_fintype_fun_eq_card] using this
  have hsa : 𝒢.s ≤ a := h_le_hyp_9748.trans h_step_hyp_24042.1.1
  have h_le_hyp_8424 : a ≤ polynomialRingsDef_442 r a := (hM.1 r r a a le_rfl le_rfl).2.2.1
  have h_le_hyp_6990 : 6 ≤ polynomialRingsDef_442 r a := AbelianHeightsNs288.matrix_linear_le_lem_1444 r a
  have hg2 : polynomialRingsDef_442 r a ^ 2 ≤ a' := (Nat.pow_le_pow_right (by omega) (by norm_num)).trans finrank_le_lem_260
  have h_le_hyp_13370 : polynomialRingsDef_442 r a ≤ a' := (Nat.le_self_pow (by norm_num) _).trans finrank_le_lem_260
  have h2g : 2 * polynomialRingsDef_442 r a ≤ a' := by
    have : 2 * polynomialRingsDef_442 r a ≤ polynomialRingsDef_442 r a ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have h_le_hyp_15296 : a ≤ a' := h_le_hyp_8424.trans h_le_hyp_13370
  have h_le_hyp_5260 : 1 ≤ a' := by omega
  have hβ : card β ≤ a' := by have := hb.2; simp only [Fintype.card_fin] at this; omega
  have hr : r ≤ a := by have := hb.2; simp only [Fintype.card_fin] at this; omega
  have h_le_hyp_668 : 𝒢.SchemesCurvesNs180 a X L 2 := (h_eq_hyp_3486.2 a L 0 hsa (h_le_hyp_15296.trans h_le_hyp_6866) h_le_hyp_4022).2.1 2
    (by have := AbelianHeightsNs288.matrix_linear_le_lem_1768 (k := 2) h_le_hyp_15296 (by norm_num) h_le_hyp_4022; omega)
  have h_step_hyp_42246 : 𝒢.SchemesCurvesNs180 a X (L + sumDef_256 a 2) 2 := (h_eq_hyp_3486.2 a (L + sumDef_256 a 2) 0 hsa (by omega) (by omega)).2.1 2
    (by have := AbelianHeightsNs288.matrix_linear_le_lem_1768 (k := 2) h_le_hyp_15296 (by norm_num) h_le_hyp_4022; omega)
  have h_le_hyp_13582 : 𝒢.SchemesCurvesNs180 a X L 3 := (h_eq_hyp_3486.2 a L 0 hsa (h_le_hyp_15296.trans h_le_hyp_6866) h_le_hyp_4022).2.1 3
    (by have := AbelianHeightsNs288.matrix_linear_le_lem_1768 (k := 3) h_le_hyp_15296 (by norm_num) h_le_hyp_4022; omega)
  have h_eq_hyp_5282 : 𝒢.SchemesCurvesNs180 a' X L 6 := (h_eq_hyp_3486.2 a' L 0 h_le_hyp_13482 h_le_hyp_6866 h_le_hyp_4022).2.1 6
    (by have := AbelianHeightsNs288.matrix_linear_le_lem_1768 (k := 6) (le_refl a') (by norm_num) h_le_hyp_4022; omega)
  have hrows := AbelianHeightsNs288.matrix_linear_prop_of_lin_indep_lem_4 hR h_step_hyp_9506 h_step_hyp_15350 hC f v u I y hX h_le_hyp_668 h_step_hyp_42246 h_le_hyp_13582 h_step_hyp_24042.1 h_step_hyp_39782 hb hr hna
    h_step_hyp_5298 hy h_step_hyp_47550
  obtain ⟨N, τ, h_mem_hyp_3192⟩ := h_finrank_le_hyp_46 ℚ 𝒢 a a' X L r ι (Fin n) β f y I v u hg2 hsa h_eq_hyp_5282 h_step_hyp_24042.1 hb (by simpa using hna)
    (fun k => ⟨(hy k).1, _, rfl⟩) (fun k => ⟨_, rfl⟩) (fun i k => (hy k).2 i) h_step_hyp_5298 hrows h_step_hyp_47550
  dsimp only at h_mem_hyp_3192
  obtain ⟨hτ, h_ideal_le_hyp_8, h_step_hyp_9108, hlifts⟩ := h_mem_hyp_3192
  have hM1 : 1 ≤ X ^ size (L + sumDef_256 a' 6) := Nat.one_le_pow _ _ (by omega)
  have h_eq_hyp_1594 := AbelianHeightsNs288.log_sum_prop_of_matrix_prime_lem (𝒢.z.val ∘ f)
    (𝒢.z.val ∘ fun l => MvPolynomial.aeval y (τ l)) (𝒢.polynomial_rings_eq_lem_4394 v f) (𝒢.polynomial_rings_eq_lem_4394 u f)
    (𝒢.polynomial_rings_eq_lem_4394 u fun l => MvPolynomial.aeval y (τ l)) (2 * J / k) (AbelianHeightsNs288.IsPrimePrimeNeZeroPred a' (X ^ size (L + sumDef_256 a' 6)))
    (AbelianHeightsNs288.abs_ne_zero_of_prime_lem a' _ hM1) (AbelianHeightsNs288.supp_eq_lem_38 a' _)
    (fun w c hc => AbelianHeightsNs288.witt_subspace_prop_of_prime_lem_42 hP hB hM1 f _ v u (fun l => (h_step_hyp_24042.1.2 l).2)
      (fun l => (h_ideal_le_hyp_8.2 l).2) hlifts w c hc) h_eq_hyp_1620
  have hJ1 : 1 ≤ J := by
    refine AbelianHeightsNs288.log_le_lem_1466 hX ?_ h_eq_hyp_3486.1
    have : 2 ≤ 2 ^ size (sumDef_256 a' 11 * L) :=
      Nat.le_self_pow (by have := PolynomialRingsSizedNs.polynomial_rings_le_lem_734 (sumDef_256 a' 11 * L); omega) 2
    exact_mod_cast this
  have h_le_hyp_3772 : ∑ l, logHeight₁ (𝒢.z.val (MvPolynomial.aeval y (τ l))) ≤ a' * J := by
    have hyA : ∀ k, y k ∈ 𝒢.z.A := fun k => (hy k).1.1
    have matrix_linear_le_lem_796 : ∀ l, logHeight₁ (𝒢.z.val (MvPolynomial.aeval y (τ l))) ≤ 3 * (polynomialRingsDef_442 r a : ℝ) ^ 2 * J := by
      intro l
      rw [(AbelianHeightsNs288.mvpoly_poly_mem_lem_304 𝒢.z y hyA (τ l)).2]
      exact AbelianHeightsNs288.matrix_linear_le_of_log_lem_10 (AbelianHeightsNs288.mvpoly_poly_log_height_le_lem_4 (hτ l) _) hyh (by exact_mod_cast h_le_hyp_8424)
        (by exact_mod_cast (by omega : 1 ≤ polynomialRingsDef_442 r a)) hJ1
    calc ∑ l, logHeight₁ (𝒢.z.val (MvPolynomial.aeval y (τ l)))
        ≤ ∑ _l : Fin N, 3 * (polynomialRingsDef_442 r a : ℝ) ^ 2 * J := Finset.sum_le_sum fun l _ => matrix_linear_le_lem_796 l
      _ = N * (3 * (polynomialRingsDef_442 r a : ℝ) ^ 2 * J) := by simp
      _ ≤ a' * J := AbelianHeightsNs288.core_arithmetic_le_lem_848 (by exact_mod_cast (by simpa using h_ideal_le_hyp_8.1 : N ≤ 2 * polynomialRingsDef_442 r a))
          (by exact_mod_cast h_le_hyp_6990) (by exact_mod_cast finrank_le_lem_260) (by linarith only [hJ1])
  have hgate := h_step_hyp_53688 𝒢 a' X (L + sumDef_256 a' 1) J (Fin N) (Fin r) β (fun l => MvPolynomial.aeval y (τ l)) v u
    (by omega) ((h_eq_hyp_3486.2 a' (L + sumDef_256 a' 1) _ h_le_hyp_13482 (by omega) (by omega)).1 (AbelianHeightsNs288.matrix_linear_le_lem_360 h_le_hyp_4022))
    ⟨PolynomialRingsSizedNs.witt_subspace_eq_lem_12 (by omega) h2g le_rfl le_rfl h_ideal_le_hyp_8, h_le_hyp_3772⟩
    ⟨PolynomialRingsSizedNs.polynomial_rings_prop_lem_1452 (by omega) le_rfl (by omega) hb.1, hb.2⟩
    (fun i l => AbelianHeightsNs288.mvpoly_poly_eq_zero_lem_60 (v i) y (fun k => (hy k).2 i) (τ l)) h_step_hyp_9108
  apply hgate
  refine AbelianHeightsNs288.matrix_linear_prop_of_matrix_lem_232 ?_ h_eq_hyp_1594
  have h_step_hyp_22378 := AbelianHeightsNs288.log_le_lem_1550 (a' := a') (J := J) (lx := Real.log X) (artinGaloisDef_1286 := size (L + sumDef_256 a' 6))
    (T := ((2 ^ size (sumDef_256 a' 11 * L) : ℕ) : ℝ)) (Real.log_le_log (by norm_num) (by exact_mod_cast hX))
    (by exact_mod_cast h_le_hyp_5260) (by exact_mod_cast AbelianHeightsNs288.matrix_linear_le_lem_1738 h_le_hyp_5260 h_le_hyp_6866) h_eq_hyp_3486.1
  have h_le_hyp_3986 : Real.log ((X ^ size (L + sumDef_256 a' 6) : ℕ) : ℝ) = size (L + sumDef_256 a' 6) * Real.log X := by
    rw [Nat.cast_pow, Real.log_pow]
  rw [← h_le_hyp_3986] at h_step_hyp_22378
  have hB0 := AbelianHeightsNs288.core_arithmetic_le_lem_6446 hM1 a'
  exact AbelianHeightsNs288.matrix_linear_le_lem_118 (by exact_mod_cast hk) (by exact_mod_cast hka.trans h_le_hyp_15296) (Nat.cast_nonneg _)
    (by exact_mod_cast hβ) (AbelianHeightsNs288.log_sum_le_lem_68 a' _ hM1) hB0 h_step_hyp_22378

end Arithmetic2.V.SharpForm
