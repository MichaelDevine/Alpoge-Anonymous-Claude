module
public import Proofs.CoreArithmetic.PlaquetteModelsAbsEq500Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs2988
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Fintype (card)
noncomputable section

lemma core_arithmetic_le_lem_5174 (w : ℕ) : 0 < matrixLinearDef_900 w := by
  unfold matrixLinearDef_900; positivity

lemma core_arithmetic_le_lem_1328 {w w' : ℕ} (e : w ≤ w') : matrixLinearDef_900 w ≤ matrixLinearDef_900 w' := by
  unfold matrixLinearDef_900; gcongr

lemma core_arithmetic_le_lem_3800 (w : ℕ) : matrixLinearDef_900 (2 * w) ≤ 8 * matrixLinearDef_900 w := by
  unfold matrixLinearDef_900
  have h : Nat.log 2 (2 * w) ≤ Nat.log 2 w + 1 := by
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · simp
    · rw [mul_comm, Nat.log_mul_base (by norm_num) hw.ne']
  calc (Nat.log 2 (2 * w) + 1) ^ 3 ≤ (2 * (Nat.log 2 w + 1)) ^ 3 := by gcongr; omega
    _ = 8 * (Nat.log 2 w + 1) ^ 3 := by ring

lemma abs_le_lem_928 {a : ℕ} (h : 0 < a) : 2 ^ Nat.clog 2 a ≤ 2 * a := by
  rcases Nat.lt_or_ge 1 a with ha | ha
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) ha
    have h2 := Nat.clog_pos (b := 2) (by norm_num) ha
    have : 2 ^ Nat.clog 2 a = 2 * 2 ^ (Nat.clog 2 a).pred := by
      rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel h2]
    omega
  · obtain rfl : a = 1 := by omega
    simp

variable [V : Val] {MatrixLinearNs718 : Frame} {T h i : ℕ} {p q : CoreArithmeticNs3738} {W N τ u W' N' τ' u' k b η m : ℕ}

lemma core_arithmetic_eq_lem_19438 (H : ArtinGaloisNs42 MatrixLinearNs718 T h i p W N τ u) (e : p.Le q) (hF : MatrixLinearNs718.Flat i (i + q.tensor_liouville_eq_lem) h) : ArtinGaloisNs42 MatrixLinearNs718 T h i q W N τ u := by
  intro Q J WittSubspaceNs754 Kv _ _ _ _ a b c d
  exact (H Q J WittSubspaceNs754 Kv a b c d).mono e hF

lemma core_arithmetic_le_lem_954 (H : IsCoreArithmeticLePred434 MatrixLinearNs718 T h i p N τ u) (e : p.Le q) (hF : MatrixLinearNs718.Flat i (i + q.tensor_liouville_eq_lem) h) : IsCoreArithmeticLePred434 MatrixLinearNs718 T h i q N τ u := by
  intro J WittSubspaceNs754 Kv _ _ _ a b c
  exact (H J WittSubspaceNs754 Kv a b c).mono e hF

lemma core_arithmetic_prop_lem_114 (H : ArtinGaloisNs42 MatrixLinearNs718 T h i p W N τ u) (a : W' ≤ W) (b : N' ≤ N) (c : τ' ≤ τ) (d : u' ≤ u) :
    ArtinGaloisNs42 MatrixLinearNs718 T h i p W' N' τ' u' := by
  intro Q J WittSubspaceNs754 Kv _ _ _ _ h1 h2 h3 h4
  exact H Q J WittSubspaceNs754 Kv (h1.trans a) (h2.trans b) (h3.trans c) (h4.trans d)

lemma core_arithmetic_prop_lem_2542 (hN : N ≤ 2 ^ k) (hb : τ + u + 2 * k + 4 ≤ b) :
    ArtinGaloisNs42 MatrixLinearNs718 T h i ⟨0, 0, W * (1002 * (N * b * (k + 1) ^ 2)), 0, 0⟩ W N τ u := by
  intro Q J WittSubspaceNs754 Kv _ _ _ _ hQ matrix_eq_zero_lem_168 h_step_hyp_13734 h_step_hyp_18030
  refine Box.convexMeasureDef_16 ?_ fun x => TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun g => TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun q => TensorLiouvilleNs178.propIndicator _
  let := Val.witt_subspace_exists_lem_2
  exact CoreArithmeticNs1730.core_arithmetic_eq_lem_236 (tensor_liouville_eq_lem_548 (card_prod_eq_lem_10 fun q => tensor_liouville_eq_lem_614 (combinatorics_graph_prop_lem_60 (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv) matrix_eq_zero_lem_168 hN (by omega)) fun p => (q, p))
    (Nat.mul_le_mul_right _ hQ))

lemma core_arithmetic_prop_lem_2138 (hN : N ≤ 2 ^ (2 * η)) (hu : (τ + η + 1) ^ 5 ≤ u) (hm : W * 2 ^ (2 * η) * u ≤ m)
    (H : ArtinGaloisNs42 MatrixLinearNs718 T h i p (W * (2 * 2 ^ η)) (3 * 2 ^ η) η u) :
    ArtinGaloisNs42 MatrixLinearNs718 T h i (p + ⟨0, 40 * m, 2 * 10 ^ 15 * m + 40 * m, 0, 0⟩) W N τ u := by
  intro Q J WittSubspaceNs754 Kv _ _ _ _ hQ matrix_eq_zero_lem_168 h_step_hyp_13734 h_step_hyp_18030
  have hτ : card WittSubspaceNs754 + η + 1 ≤ τ + η + 1 := by omega
  have h5 : (card WittSubspaceNs754 + η + 1) ^ 5 ≤ u := (Nat.pow_le_pow_left hτ 5).trans hu
  have h1 : card WittSubspaceNs754 + η + 1 ≤ u := (Nat.le_self_pow (by norm_num) _).trans h5
  have key : ∀ r ≤ u, card Q * 2 ^ (2 * η) * (card Kv + r) ≤ 2 * m := fun r hr =>
    calc card Q * 2 ^ (2 * η) * (card Kv + r) ≤ W * 2 ^ (2 * η) * (2 * u) := by gcongr; omega
      _ ≤ 2 * m := by linarith
  refine Box.use ((core_arithmetic_prop_lem_3382 T η Q J WittSubspaceNs754 Kv (matrix_eq_zero_lem_168.trans hN)).mono (s' := 2 * 10 ^ 15 * m) (a' := 40 * m) ?_ le_rfl ?_)
    (H _ _ _ _ (by simp [BitHypercube]; gcongr) (by simp [BitHypercube]) (by simp) h_step_hyp_18030)
  · nlinarith [key _ h5]
  · nlinarith [key _ h1]

lemma core_arithmetic_prop_lem_686 (hT : 10 ^ 8 ≤ T) (hN : N ≤ N') (h1 : 2 ^ (T / 2 + 1) ≤ N') (hu : (τ + T) ^ 12 ≤ u) (hm : N' * u ≤ m)
    (hm' : m ≤ 2 ^ T) (H : ArtinGaloisNs42 MatrixLinearNs718 T h i p 3 (16 * N') T u) :
    IsCoreArithmeticLePred434 MatrixLinearNs718 T h i (p + ⟨0, 200 * m, 200 * m + 200 * m, N' * (τ + T) ^ 11, 0⟩) N τ u := by
  intro J WittSubspaceNs754 Kv _ _ _ matrix_eq_zero_lem_168 h_step_hyp_13734 h_step_hyp_18030
  have tensorPower : ∀ e ≤ 12, (card WittSubspaceNs754 + T) ^ e ≤ u := fun e he =>
    (Nat.pow_le_pow_left (by omega) e).trans ((Nat.pow_le_pow_right (by omega) he).trans hu)
  have sumDef_256 : ∀ r ≤ u, 100 * N' * (card Kv + r) ≤ 200 * m := fun r hr =>
    calc 100 * N' * (card Kv + r) ≤ 100 * N' * (2 * u) := by gcongr; omega
      _ ≤ 200 * m := by linarith
  have h2 : N' * (card WittSubspaceNs754 + T) ^ 8 ≤ 2 ^ T :=
    ((Nat.mul_le_mul_left _ (tensorPower 8 (by norm_num))).trans hm).trans hm'
  have h_step_hyp_48100 : (card WittSubspaceNs754 + T) ^ 10 ≤ (τ + T) ^ 11 :=
    (Nat.pow_le_pow_left (by omega) 10).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  refine Box.use ((core_arithmetic_prop_lem_1174 T N' J WittSubspaceNs754 Kv hT (matrix_eq_zero_lem_168.trans hN) h1 h2).mono (s' := 200 * m) (α' := N' * (τ + T) ^ 11)
    (a' := 200 * m) (sumDef_256 _ (tensorPower 12 le_rfl)) (Nat.mul_le_mul_left _ h_step_hyp_48100) ?_) (H _ _ _ _ (by simp) (by simp) (by simp) h_step_hyp_18030)
  have := sumDef_256 _ (by simpa using tensorPower 1 (by norm_num))
  linarith

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs2988
