module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmetic2342Part2
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmetic152Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CoreArithmeticNs796

def matrixLinearDef_962 (K E Y : ℕ) : CoreArithmeticNs3738 := ⟨E, K * Y, K * Y, 0, Y⟩

section core_arithmetic_eq_lem_10632
variable (p q : CoreArithmeticNs3738)
@[simp] lemma core_arithmetic_eq_lem_6138 : (p + q).tensor_liouville_eq_lem = p.tensor_liouville_eq_lem + q.tensor_liouville_eq_lem := rfl
@[simp] lemma core_arithmetic_eq_lem_11680 : (p + q).cm = p.cm + q.cm := rfl
@[simp] lemma core_arithmetic_eq_lem_15422 : (p + q).s = p.s + q.s := rfl
@[simp] lemma core_arithmetic_eq_lem_19692 : (p + q).α = p.α + q.α := rfl
@[simp] lemma core_arithmetic_le_lem_5968 : (p + q).S = p.S + q.S := rfl
end core_arithmetic_eq_lem_10632

lemma core_arithmetic_prop_lem_3280 {MatrixLinearNs718 : Frame} {i₀ i₁ i e h : ℕ} (H : MatrixLinearNs718.Flat i₀ i₁ h) (a : i₀ ≤ i) (b : i + e ≤ i₁) :
    MatrixLinearNs718.Flat i (i + e) h := H.core_arithmetic_prop_lem_12 a ((Nat.le_add_right i e).trans b) b

lemma core_arithmetic_le_lem_1328 {a b : ℕ} (h : a ≤ b) : matrixLinearDef_900 a ≤ matrixLinearDef_900 b :=
  Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right h)) 3

lemma tensor_liouville_le_lem_110 (a : ℕ) : 1 ≤ matrixLinearDef_900 a := Nat.one_le_pow _ _ (Nat.succ_pos _)

variable [V : Val] {MatrixLinearNs718 : Frame} {T h i W W' N N' τ τ' v v' b b' k : ℕ} {p q : CoreArithmeticNs3738}

lemma ArtinGaloisNs42.mono (H : ArtinGaloisNs42 MatrixLinearNs718 T h i p W N τ v) (e : p.Le q) (hF : MatrixLinearNs718.Flat i (i + q.tensor_liouville_eq_lem) h) (h1 : W' ≤ W) (h2 : N' ≤ N)
    (h3 : τ' ≤ τ) (h4 : v' ≤ v) : ArtinGaloisNs42 MatrixLinearNs718 T h i q W' N' τ' v' := fun Q J WittSubspaceNs754 Kv _ _ _ _ a b c d =>
  (H Q J WittSubspaceNs754 Kv (a.trans h1) (b.trans h2) (c.trans h3) (d.trans h4)).mono e hF

lemma CoreArithmeticNs2008.mono (H : CoreArithmeticNs2008 MatrixLinearNs718 T h i p W N b) (e : p.Le q) (hF : MatrixLinearNs718.Flat i (i + q.tensor_liouville_eq_lem) h) (h1 : W' ≤ W) (h2 : N' ≤ N)
    (h3 : b' ≤ b) : CoreArithmeticNs2008 MatrixLinearNs718 T h i q W' N' b' := fun Q J WittSubspaceNs754 Kv _ _ _ _ a b c =>
  (H Q J WittSubspaceNs754 Kv (a.trans h1) (b.trans h2) (c.trans h3)).mono e hF

lemma CoreArithmeticNs2008.polynomialRingsDef_20 (hN : N ≤ 2 ^ k) : CoreArithmeticNs2008 MatrixLinearNs718 T h i ⟨0, 0, W * (1000 * N * (b + 1) * (k + 1) ^ 2), 0, 0⟩ W N b := by
  intro Q J WittSubspaceNs754 Kv _ _ _ _ hQ matrix_eq_zero_lem_168 hb
  have hp : IsTensorLiouvilleEqPred58 (W * (1000 * N * (b + 1) * (k + 1) ^ 2)) fun x : Q × J × (WittSubspaceNs754 ⊕ Kv) → F =>
      ∏ q, Deduction fun p => x (q, p) := by
    let := Val.witt_subspace_exists_lem_2
    refine tensor_liouville_eq_lem_548 (card_prod_eq_lem_10 fun q => tensor_liouville_eq_lem_614 (combinatorics_graph_prop_lem_1394 (matrix_eq_zero_lem_168.trans hN)) fun p => (q, p)) ?_
    gcongr
  exact Box.convexMeasureDef_16 (@CoreArithmeticNs1730.core_arithmetic_eq_lem_236 Val.witt_subspace_exists_lem_2 _ _ _ _ _ hp) fun x => TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun g => TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun q => TensorLiouvilleNs178.propIndicator _

lemma CoreArithmeticNs2008.polynomialRingsDef_2 (H : CoreArithmeticNs2008 MatrixLinearNs718 T h i p W N b) (hN : N ≤ 2 ^ k) (hb : τ + v + 2 * k + 3 ≤ b) :
    ArtinGaloisNs42 MatrixLinearNs718 T h i (p + ⟨0, W * N * b, W * N * b + W * N * b, 0, 0⟩) W N τ v := by
  intro Q J WittSubspaceNs754 Kv _ _ _ _ hQ matrix_eq_zero_lem_168 ht core_arithmetic_eq_lem_15176
  refine Box.use ((core_arithmetic_prop_lem_152 T k Q J WittSubspaceNs754 Kv (matrix_eq_zero_lem_168.trans hN)).mono ?_ le_rfl ?_) (H _ _ _ _ hQ matrix_eq_zero_lem_168 ?_)
  · gcongr; omega
  · gcongr; omega
  · simp; omega

lemma core_arithmetic_prop_lem_830 {G β L B n d τ₁ τ₂ s a : ℕ} (MatrixLinearNs1222 : 0 < G) (h_ne_zero_hyp_1158 : 0 < β) (constantZero : 0 < B) (hN : N ≤ G * B * β)
    (core_arithmetic_eq_lem_15176 : b' + 1 ≤ L * d) (hb : L * d + b' + 1 ≤ b) (hn : B + L * 2 ^ d ≤ n) (h1 : n * β ≤ 2 ^ τ₁)
    (h2 : G * n ≤ 2 ^ τ₂) (hs : 10 ^ 8 * (L + 1) * W * (G * n * β) * (b + τ₁ + τ₂) ≤ s)
    (ha : 10 * L * W * (G * n * β) * (b + τ₁ + τ₂) ≤ a)
    (H : ArtinGaloisNs42 MatrixLinearNs718 T h i p (W * (L * G)) (2 * (n * β)) τ₁ b)
    (H' : ArtinGaloisNs42 MatrixLinearNs718 T h (i + p.tensor_liouville_eq_lem) q (W * L) (2 * (G * n)) τ₂ (β * b)) (hF : MatrixLinearNs718.Flat i (i + (p.tensor_liouville_eq_lem + q.tensor_liouville_eq_lem)) h) :
    CoreArithmeticNs2008 MatrixLinearNs718 T h i (p + q + ⟨0, a, s + a, 0, 0⟩) W N b' := by
  intro Q J WittSubspaceNs754 Kv _ _ _ _ hQ matrix_eq_zero_lem_168 ht
  have R := core_arithmetic_prop_lem_3368 (T := T) (b := b) Q J WittSubspaceNs754 Kv MatrixLinearNs1222 h_ne_zero_hyp_1158 constantZero (matrix_eq_zero_lem_168.trans hN) (le_trans (by omega) core_arithmetic_eq_lem_15176)
    (le_trans (by omega) hb) hn h1 h2
  refine Box.use (R.mono (le_trans (by gcongr) hs) le_rfl (le_trans (by gcongr) ha)) (Box.both (H _ _ _ _ ?_ ?_ ?_ ?_)
    (H' _ _ _ _ ?_ ?_ ?_ ?_) (fun x => TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun g => TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun q => TensorLiouvilleNs178.propIndicator _)
    (fun x => TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun g => TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun q => TensorLiouvilleNs178.propIndicator _) hF)
  all_goals simp only [Fintype.card_prod, Fintype.card_fin, le_refl]
  all_goals gcongr

end CoreArithmeticNs796
end
end PlacedTensorLiouville.PlaquetteModels
