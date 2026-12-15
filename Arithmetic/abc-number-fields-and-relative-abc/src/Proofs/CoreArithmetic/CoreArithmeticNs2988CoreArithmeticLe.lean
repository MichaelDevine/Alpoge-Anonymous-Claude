module

public import Proofs.CoreArithmetic.PlaquetteModelsAbsEq500

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs2988
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Fintype (card)
noncomputable section

lemma core_arithmetic_le_lem_5174 (w : ℕ) : 0 < matrixLinearDef_900 w := pow_pos (Nat.succ_pos _) 3

lemma core_arithmetic_le_lem_1328 {w w' : ℕ} (e : w ≤ w') : matrixLinearDef_900 w ≤ matrixLinearDef_900 w' :=
  Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right e)) 3

lemma core_arithmetic_le_lem_3800 (w : ℕ) : matrixLinearDef_900 (2 * w) ≤ 8 * matrixLinearDef_900 w := by
  have : Nat.log 2 (2 * w) ≤ Nat.log 2 w + 1 := by
    rcases w.eq_zero_or_pos with rfl | hw
    · simp
    · rw [mul_comm, Nat.log_mul_base one_lt_two hw.ne']
  calc matrixLinearDef_900 (2 * w) ≤ (2 * (Nat.log 2 w + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ = 8 * matrixLinearDef_900 w := by rw [mul_pow, matrixLinearDef_900]; norm_num

lemma abs_le_lem_928 {a : ℕ} (h : 0 < a) : 2 ^ Nat.clog 2 a ≤ 2 * a := by
  rcases Nat.eq_or_lt_of_le h with e | e
  · simp [← e]
  · have := Nat.pow_pred_clog_lt_self one_lt_two e
    rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two e), pow_succ]; omega

variable [V : Val] {MatrixLinearNs718 : Frame} {T h i : ℕ} {p q : CoreArithmeticNs3738} {W N τ u W' N' τ' u' k b η m : ℕ}

lemma core_arithmetic_eq_lem_19438 (H : ArtinGaloisNs42 MatrixLinearNs718 T h i p W N τ u) (e : p.Le q) (hF : MatrixLinearNs718.Flat i (i + q.tensor_liouville_eq_lem) h) : ArtinGaloisNs42 MatrixLinearNs718 T h i q W N τ u :=
  fun Q J WittSubspaceNs754 Kv _ _ _ _ a b c d => (H Q J WittSubspaceNs754 Kv a b c d).mono e hF

lemma core_arithmetic_le_lem_954 (H : IsCoreArithmeticLePred434 MatrixLinearNs718 T h i p N τ u) (e : p.Le q) (hF : MatrixLinearNs718.Flat i (i + q.tensor_liouville_eq_lem) h) : IsCoreArithmeticLePred434 MatrixLinearNs718 T h i q N τ u :=
  fun J WittSubspaceNs754 Kv _ _ _ b c d => (H J WittSubspaceNs754 Kv b c d).mono e hF

lemma core_arithmetic_prop_lem_114 (H : ArtinGaloisNs42 MatrixLinearNs718 T h i p W N τ u) (a : W' ≤ W) (b : N' ≤ N) (c : τ' ≤ τ) (d : u' ≤ u) :
    ArtinGaloisNs42 MatrixLinearNs718 T h i p W' N' τ' u' :=
  fun Q J WittSubspaceNs754 Kv _ _ _ _ a' b' c' d' => H Q J WittSubspaceNs754 Kv (a'.trans a) (b'.trans b) (c'.trans c) (d'.trans d)

lemma core_arithmetic_prop_lem_2542 (hN : N ≤ 2 ^ k) (hb : τ + u + 2 * k + 4 ≤ b) :
    ArtinGaloisNs42 MatrixLinearNs718 T h i ⟨0, 0, W * (1002 * (N * b * (k + 1) ^ 2)), 0, 0⟩ W N τ u := by
  intro Q J WittSubspaceNs754 Kv _ _ _ _ hQ matrix_eq_zero_lem_168 hτ hu
  refine Box.convexMeasureDef_16 ?_ fun x => TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun g => TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun q => TensorLiouvilleNs178.propIndicator _
  let := Val.witt_subspace_exists_lem_2
  have one : TensorLiouvilleNs122 (1002 * (N * b * (k + 1) ^ 2)) (CoreArithmeticInjNs2 (J := J) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv)) := combinatorics_graph_prop_lem_60 matrix_eq_zero_lem_168 hN (by omega)
  exact CoreArithmeticNs1730.core_arithmetic_eq_lem_236 (tensor_liouville_eq_lem_548 (card_prod_eq_lem_10 fun q : Q => tensor_liouville_eq_lem_614 one (q, ·)) (Nat.mul_le_mul_right _ hQ))

lemma core_arithmetic_prop_lem_2138 (hN : N ≤ 2 ^ (2 * η)) (hu : (τ + η + 1) ^ 5 ≤ u) (hm : W * 2 ^ (2 * η) * u ≤ m)
    (H : ArtinGaloisNs42 MatrixLinearNs718 T h i p (W * (2 * 2 ^ η)) (3 * 2 ^ η) η u) :
    ArtinGaloisNs42 MatrixLinearNs718 T h i (p + ⟨0, 40 * m, 2 * 10 ^ 15 * m + 40 * m, 0, 0⟩) W N τ u := by
  intro Q J WittSubspaceNs754 Kv _ _ _ _ hQ matrix_eq_zero_lem_168 hτ core_arithmetic_eq_lem_15176
  have h5 : (card WittSubspaceNs754 + η + 1) ^ 5 ≤ u := (Nat.pow_le_pow_left (by omega) 5).trans hu
  have h1 : card WittSubspaceNs754 + η + 1 ≤ u := (Nat.le_self_pow (by norm_num) _).trans h5
  have h_eq_hyp_5318 : card Q * 2 ^ (2 * η) * u ≤ m := le_trans (by gcongr) hm
  refine Box.use ((core_arithmetic_prop_lem_3382 T η Q J WittSubspaceNs754 Kv (matrix_eq_zero_lem_168.trans hN)).mono ?_ le_rfl ?_) (H _ _ _ _ ?_ ?_ ?_ core_arithmetic_eq_lem_15176)
  · calc 10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card WittSubspaceNs754 + η + 1) ^ 5)
        ≤ 10 ^ 15 * card Q * 2 ^ (2 * η) * (2 * u) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * 10 ^ 15 * (card Q * 2 ^ (2 * η) * u) := by ring
      _ ≤ 2 * 10 ^ 15 * m := Nat.mul_le_mul_left _ h_eq_hyp_5318
  · calc 20 * card Q * 2 ^ (2 * η) * (card Kv + card WittSubspaceNs754 + η + 1)
        ≤ 20 * card Q * 2 ^ (2 * η) * (2 * u) := Nat.mul_le_mul_left _ (by omega)
      _ = 40 * (card Q * 2 ^ (2 * η) * u) := by ring
      _ ≤ 40 * m := Nat.mul_le_mul_left _ h_eq_hyp_5318
  · simpa [BitHypercube] using hQ
  · simp [BitHypercube]
  · simp

lemma core_arithmetic_prop_lem_686 (hT : 10 ^ 8 ≤ T) (hN : N ≤ N') (h1 : 2 ^ (T / 2 + 1) ≤ N') (hu : (τ + T) ^ 12 ≤ u) (hm : N' * u ≤ m)
    (hm' : m ≤ 2 ^ T) (H : ArtinGaloisNs42 MatrixLinearNs718 T h i p 3 (16 * N') T u) :
    IsCoreArithmeticLePred434 MatrixLinearNs718 T h i (p + ⟨0, 200 * m, 200 * m + 200 * m, N' * (τ + T) ^ 11, 0⟩) N τ u := by
  intro J WittSubspaceNs754 Kv _ _ _ matrix_eq_zero_lem_168 hτ core_arithmetic_eq_lem_15176
  have tensorPower : ∀ e ≤ 12, (card WittSubspaceNs754 + T) ^ e ≤ u := fun e he =>
    (Nat.pow_le_pow_right (by omega) he).trans ((Nat.pow_le_pow_left (by omega) 12).trans hu)
  have sumDef_256 : ∀ r ≤ u, 100 * N' * (card Kv + r) ≤ 200 * m := fun r hr =>
    calc 100 * N' * (card Kv + r) ≤ 100 * N' * (2 * u) := Nat.mul_le_mul_left _ (by omega)
      _ = 200 * (N' * u) := by ring
      _ ≤ 200 * m := Nat.mul_le_mul_left _ hm
  refine Box.use ((core_arithmetic_prop_lem_1174 T N' J WittSubspaceNs754 Kv hT (matrix_eq_zero_lem_168.trans hN) h1 ?_).mono (sumDef_256 _ (tensorPower 12 le_rfl)) ?_ ?_)
    (H _ _ _ _ (by simp) (by simp) (by simp) core_arithmetic_eq_lem_15176)
  · exact (Nat.mul_le_mul_left _ (tensorPower 8 (by norm_num))).trans (hm.trans hm')
  · exact Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (by omega) 10).trans (Nat.pow_le_pow_right (by omega) (by norm_num)))
  · rw [add_assoc]; exact sumDef_256 _ (by simpa using tensorPower 1 (by norm_num))

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs2988
