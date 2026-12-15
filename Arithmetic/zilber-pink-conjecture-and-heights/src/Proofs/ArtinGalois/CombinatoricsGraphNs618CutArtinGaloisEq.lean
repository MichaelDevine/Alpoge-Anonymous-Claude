module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLt
public import Proofs.CoreArithmetic.FieldIntegersMatrixLinear726
public import Proofs.MatrixLinear.PlacedTensorLiouvilleGraphCoreArithmeticMatrix
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCombinatoricsGraphLePart2
public import Proofs.WittSubspace.PlacedTensorLiouvilleCastMatrixLt2Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart5
public import Proofs.MatrixLinear.CoreArithmeticNs3200MatrixSumIffPart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LatticeMatrixLinearNe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixEq2920

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

section Cut
variable {R O : Type} [CommRing R] [CommRing O] [Module R O] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D R O) (κ κ' : Type) [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem artin_galois_eq_lem_948 : matrixDef_8 b ((matrixDef_212 κ κ').map (Int.castRingHom O)) =
    ((matrixDef_212 (κ × D) (κ' × D)).map (Int.castRingHom R)).submatrix id (Equiv.sumProdDistrib κ κ' D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rcases j with j | j
  · by_cases hk : j = k <;> by_cases hc : c = a <;> simp [matrixDef_8, matrixDef_212, hk, hc, Finsupp.single_apply]
  · simp [matrixDef_8, matrixDef_212]

theorem artin_galois_eq_lem_6748 : matrixDef_8 b ((matrixDef_212 κ κ').map (Int.castRingHom O)) =
    (matrixDef_212 (κ × D) (κ' × D)).map (Int.castRingHom R) * matrixDef_274 R (Equiv.sumProdDistrib κ κ' D) := by
  rw [artin_galois_eq_lem_948]
  ext x y
  simp [Matrix.mul_apply, matrixDef_274]

theorem artin_galois_eq_lem_1590 : matrixDef_8 b ((matrixDef_774 κ κ').map (Int.castRingHom O)) =
    matrixDef_274 R (Equiv.sumProdDistrib κ κ' D).symm * (matrixDef_774 (κ × D) (κ' × D)).map (Int.castRingHom R) := by
  ext ⟨j, a⟩ ⟨k, c⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inr (k, c))]
  · rcases j with j | j
    · simp [matrixDef_8, matrixDef_774, matrixDef_274]
    · by_cases hk : j = k <;> by_cases hc : c = a <;>
        simp [matrixDef_8, matrixDef_774, matrixDef_274, hk, hc, Finsupp.single_apply, @eq_comm _ k]
  · intro m _ hm
    simp [matrixDef_774, hm]
  · simp

end Cut

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem card_lt_lem_60 : (0 : ℝ) < Fintype.card h.D := by
  haveI : Nonempty h.D := h.b.index_nonempty
  exact_mod_cast Fintype.card_pos

theorem log_card_eq_lem_26 (n : ℕ) :
    coreArithmeticDef_2634 (n * Fintype.card h.D) = Fintype.card h.D * (coreArithmeticDef_2634 n + n * Real.log (Fintype.card h.D)) := by
  have hd := h.card_lt_lem_60
  unfold coreArithmeticDef_2634
  push_cast
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp [hn]
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [show (2 : ℝ) * (n * Fintype.card h.D) = (2 * n) * Fintype.card h.D by ring,
      Real.log_mul (by positivity) hd.ne']
    ring

theorem artin_galois_eq_of_matrix_lem_24 {m n : Type} (t : Matrix m n (𝓞 L)) : matrixDef_8 h.b (toF t) = matrixMatrixDef_262 ℚ (matrixDef_8 h.ω t) :=
  sum_eq_of_matrix_lem_196 h.ω h.b h.b_eq t

theorem artin_galois_eq_lem_2636 (U : h.A.M.Sub κ) (hU : h.A.ConvexMeasureNs104 U) : h.sumDef_304 (h.ext κ U) = h.deg.deg U := by
  have hd := h.card_lt_lem_60
  unfold sumDef_304
  rw [h.matrix_linear_eq_lem_2918, h.deg.sum_eq_lem_538 (fun _ => hU), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem artin_galois_eq_zero_lem_414 : h.sumDef_304 (⊤ : h.W.M.Sub κ) = 0 := by
  unfold sumDef_304
  rw [map_top, h.deg.matrix_log_prime_eq_zero_lem, zero_div]

theorem sum_eq_zero_lem_260 : h.sumDef_304 (⊥ : h.W.M.Sub κ) = 0 := by
  unfold sumDef_304
  rw [map_bot, h.deg.matrix_linear_eq_zero_lem_1686, zero_div]

theorem sum_eq_lem_1308 (U : κ → h.W.M.Sub Unit) (hU : ∀ j, h.W.ConvexMeasureNs104 (U j)) :
    h.sumDef_304 (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) = ∑ j, h.sumDef_304 (U j) :=
  ArtinGaloisLatticeNs2.sum_eq_lem_1308 h U hU

theorem log_card_le_lem_242 (S : h.W.M.Sub (κ ⊕ κ')) (hS : h.W.ConvexMeasureNs104 S) :
    h.sumDef_304 S + h.A.tau_2 (matrixDef_8 h.ω (toCoreArithmeticNs16 (matrixDef_212 κ κ'))) (h.e (κ ⊕ κ') S) / Fintype.card h.D -
        Fintype.card (κ ⊕ κ') * Real.log 2 ≤
      h.sumDef_304 (S.tensorLiouvilleDef_10 ((matrixDef_774 κ κ').map (Int.castRingHom L))) +
        h.sumDef_304 (S.map ((matrixDef_212 κ κ').map (Int.castRingHom L))) := by
  have hd := h.card_lt_lem_60
  have hw := h.finrank_prop_lem_20 S hS
  have hpq : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (f : α ≃ β),
      matrixDef_274 ℚ f * matrixDef_274 ℚ f.symm = 1 := by
    intro α β _ _ _ _ f
    ext k k'
    simp only [Matrix.mul_apply, matrixDef_274, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (f.symm k')]
    · simp [eq_comm]
    · intro i _ hi
      have : f.symm k' ≠ i := fun e => hi e.symm
      simp [Equiv.symm_apply_eq, this, show ¬ k' = f i from fun e => hi (by rw [e]; simp)]
    · simp
  set σ := Equiv.sumProdDistrib κ κ' h.D
  set T : h.A.M.Sub (κ × h.D ⊕ κ' × h.D) := MatrixLinearNs110.combinatoricsGraphDef_24 σ (h.e (κ ⊕ κ') S) with h_step_hyp_60652
  have hT : h.A.ConvexMeasureNs104 T := MatrixLinearNs110.matrix_eq_lem_2464 _ hw
  have key := h.deg.cut T hT
  have e1 : h.deg.deg T = h.deg.deg (h.e (κ ⊕ κ') S) := h.deg.reindex σ _ hw
  have h_mem_hyp_1064 : T = (h.e (κ ⊕ κ') S).tensorLiouvilleDef_10 (matrixDef_274 ℚ σ.symm) :=
    CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 (hpq σ) (by simpa using hpq σ.symm) _
  have e2 : h.A.tau_2 (matrixDef_212 (κ × h.D) (κ' × h.D)) T = h.A.tau_2 (matrixDef_8 h.ω (toCoreArithmeticNs16 (matrixDef_212 κ κ'))) (h.e (κ ⊕ κ') S) := by
    rw [artin_galois_eq_lem_948 h.ω κ κ', ← CoreArithmeticNs3200.matrix_linear_eq_of_matrix_lem_284 σ (Equiv.refl _)]
    congr 1
    ext x y
    simp [Matrix.submatrix_apply, σ]
  have matrix_linear_eq_lem_9940 : h.e κ' (S.tensorLiouvilleDef_10 ((matrixDef_774 κ κ').map (Int.castRingHom L))) = MatrixLinearNs110.flat T := by
    rw [h.matrix_fld_14, artin_galois_eq_lem_1590 h.b κ κ', h_mem_hyp_1064]
    show _ = CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (matrixDef_774 (κ × h.D) (κ' × h.D))) (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixDef_274 ℚ σ.symm) _)
    rw [CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem]
    rfl
  have matrix_linear_eq_lem_662 : h.e κ (S.map ((matrixDef_212 κ κ').map (Int.castRingHom L))) = MatrixLinearNs110.core_arithmetic_eq_lem_20108 T := by
    rw [h.e_map, artin_galois_eq_lem_6748 h.b κ κ', h_step_hyp_60652]
    show _ = CoreArithmeticNs170.Sub.map (matrixMatrixDef_262 ℚ (matrixDef_212 (κ × h.D) (κ' × h.D))) (CoreArithmeticNs170.Sub.map (matrixDef_274 ℚ σ) _)
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46]
    rfl
  rw [e1, e2] at key
  simp only [Fintype.card_sum, Fintype.card_prod] at key ⊢
  unfold sumDef_304
  rw [matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662]
  rw [show ((Fintype.card κ + Fintype.card κ' : ℕ) : ℝ) * Real.log 2 =
    ((Fintype.card κ * Fintype.card h.D + Fintype.card κ' * Fintype.card h.D : ℕ) : ℝ) * Real.log 2 /
      Fintype.card h.D by push_cast; field_simp]
  rw [← add_div, ← sub_div, ← add_div, div_le_div_iff_of_pos_right hd]
  exact key

theorem log_card_le_of_matrix_lem (S : h.W.M.Sub κ) (hS : h.W.ConvexMeasureNs104 S) (t : Matrix κ' κ (𝓞 L)) {N : ℝ} (hN : 0 < N)
    (ht : IsAbsMatrixLePred (matrixDef_8 h.b (toF t)) N) :
    h.sumDef_304 S - h.sumDef_304 (S ⊓ (⊥ : h.W.M.Sub κ').tensorLiouvilleDef_10 (toF t)) - h.sumDef_304 (S.map (toF t)) +
        h.A.tau_2 (matrixDef_8 h.ω t) (h.e κ S) / Fintype.card h.D ≤
      ConvexMeasureNs826.matrixLinearDef_900 (S.map (toF t)) * Real.log N + 2 * coreArithmeticDef_2634 (Fintype.card κ + Fintype.card κ') +
        2 * (Fintype.card κ + Fintype.card κ') * Real.log (Fintype.card h.D) := by
  have hd := h.card_lt_lem_60
  have hw := h.finrank_prop_lem_20 S hS
  have e1 : h.e κ (S ⊓ (⊥ : h.W.M.Sub κ').tensorLiouvilleDef_10 (toF t)) =
      h.e κ S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (matrixDef_8 h.ω t)) ⊥ := by
    rw [map_inf, h.matrix_fld_14, map_bot, h.artin_galois_eq_of_matrix_lem_24]
  have e2 : h.e κ' (S.map (toF t)) = CoreArithmeticNs170.Sub.map (matrixMatrixDef_262 ℚ (matrixDef_8 h.ω t)) (h.e κ S) := by
    rw [h.e_map, h.artin_galois_eq_of_matrix_lem_24]
  have key := h.deg.matrix_linear_le_of_matrix_lem_64 hw hN ht
  rw [h.artin_galois_eq_of_matrix_lem_24 t, h.deg.matrix_linear_eq_of_matrix_lem_1194 hw] at key
  unfold ConvexMeasureNs62.convex_measure_eq_lem_7024 at key
  simp only [MatrixLinearNs110.IsAbsExistsPred156, MatrixLinearNs110.card_eq_lem_12] at key
  rw [← e1, ← e2, h.card_eq_fld, Fintype.card_prod, Fintype.card_prod, ← add_mul, h.log_card_eq_lem_26] at key
  unfold sumDef_304
  rw [div_sub_div_same, div_sub_div_same, ← add_div, div_le_iff₀ hd]
  refine key.trans (le_of_eq (by push_cast; ring))

theorem log_prime_card_le_lem_4 (S S' : h.W.M.Sub κ) (hS : h.W.ConvexMeasureNs104 S) (hS' : h.W.ConvexMeasureNs104 S') :
    h.sumDef_304 S + h.sumDef_304 S' +
        (∑' ℓ : Nat.Primes, Real.log ℓ * h.A.matrixPrimeDef_8 ℓ (h.e κ S) (h.e κ S')) / Fintype.card h.D -
        4 * Fintype.card κ ≤
      h.sumDef_304 (S ⊔ S') + h.sumDef_304 (S ⊓ S') := by
  have hd := h.card_lt_lem_60
  have key := h.deg.matrix_card_le_lem_2 (h.finrank_prop_lem_20 S hS) (h.finrank_prop_lem_20 S' hS')
  rw [← map_sup, ← map_inf, Fintype.card_prod] at key
  push_cast at key
  unfold sumDef_304
  have artin_galois_eq_lem_4406 := div_le_div_of_nonneg_right key hd.le
  calc _ = (h.deg.deg (h.e κ S) + h.deg.deg (h.e κ S') +
        ∑' ℓ : Nat.Primes, Real.log ℓ * h.A.matrixPrimeDef_8 ℓ (h.e κ S) (h.e κ S') -
          4 * (Fintype.card κ * Fintype.card h.D)) / Fintype.card h.D := by
        rw [eq_div_iff hd.ne']
        simp only [sub_mul, add_mul, div_mul_cancel₀ _ hd.ne']
        ring
    _ ≤ _ := artin_galois_eq_lem_4406
    _ = _ := by rw [add_div]

theorem log_card_le_of_matrix_lem_2 (MatrixLinearNs2444 : h.W.M.Sub κ') (h_le_hyp_5712 : h.W.ConvexMeasureNs104 MatrixLinearNs2444) (t : Matrix κ' κ (𝓞 L)) {N : ℝ} (hN : 1 ≤ N)
    (ht : IsAbsMatrixLePred (matrixDef_8 h.b (toF t)) N) :
    h.sumDef_304 MatrixLinearNs2444 - (Fintype.card κ' * Real.log N + 3 * coreArithmeticDef_2634 (Fintype.card κ + 2 * Fintype.card κ') +
        3 * (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D)) ≤
      h.sumDef_304 (MatrixLinearNs2444.tensorLiouvilleDef_10 (toF t)) := by
  have hd := h.card_lt_lem_60
  have hw := h.finrank_prop_lem_20 MatrixLinearNs2444 h_le_hyp_5712
  have ht' : IsAbsMatrixLePred (matrixMatrixDef_262 ℚ (matrixDef_8 h.ω t)) N := by rw [← h.artin_galois_eq_of_matrix_lem_24]; exact ht
  have hc : h.e κ (MatrixLinearNs2444.tensorLiouvilleDef_10 (toF t)) = (h.e κ' MatrixLinearNs2444).tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (matrixDef_8 h.ω t)) := by
    rw [h.matrix_fld_14, h.artin_galois_eq_of_matrix_lem_24]
  have h_step_hyp_6472 := h.deg.nonpos _ (MatrixLinearNs110.matrix_eq_lem_2464 (matrixMatrixDef_262 ℚ (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem (matrixDef_8 h.ω t)))
    (MatrixLinearNs110.convex_measure_eq_lem_7706 (MatrixLinearNs110.convex_measure_eq_lem_3958 (A := h.A) (ι := κ × h.D)) hw))
  have hm : coreArithmeticDef_2634 (Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D)) =
      Fintype.card h.D * (coreArithmeticDef_2634 (Fintype.card κ + 2 * Fintype.card κ') +
        (Fintype.card κ + 2 * Fintype.card κ' : ℕ) * Real.log (Fintype.card h.D)) := by
    rw [show Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D) =
      (Fintype.card κ + 2 * Fintype.card κ') * Fintype.card h.D by ring, h.log_card_eq_lem_26]
  have key := CoreArithmeticFieldNs48.log_card_le_of_prime_disjoint_lem (t := matrixDef_8 h.ω t) (d := h.deg) (ν := MatrixLinearNs110.ConvexMeasureNs.triv h.A) hw hN ht' ∅
    (Finset.disjoint_empty_left _)
  simp only [h.deg.convex_measure_eq_lem_5944, CoreArithmeticFieldNs48.matrix_linear_le_lem_536, Finset.sum_empty, MatrixLinearNs110.IsAbsExistsPred156, MatrixLinearNs110.matrix_linear_prop_lem_1388,
    Fintype.card_prod] at key h_step_hyp_6472
  rw [hm] at key
  push_cast at key
  unfold sumDef_304
  rw [hc, le_div_iff₀ hd, sub_mul, div_mul_cancel₀ _ hd.ne']
  nlinarith [key, h_step_hyp_6472]

theorem log_card_le_of_matrix_prime_lem_2 (MatrixLinearNs2444 : h.W.M.Sub κ') (h_le_hyp_5712 : h.W.ConvexMeasureNs104 MatrixLinearNs2444) (t : Matrix κ' κ (𝓞 L)) {N : ℝ}
    (hN : 1 ≤ N) (ht : IsAbsMatrixLePred (matrixDef_8 h.b (toF t)) N) (s : Finset Nat.Primes) :
    (∑ ℓ ∈ s, Real.log ℓ * h.A.matrixMatrixPrimeDef_2 ℓ (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem (matrixDef_8 h.ω t)) (CoreArithmeticNs170.Sub.convex_measure_eq_lem_4092 ⊤ (h.e κ' MatrixLinearNs2444))) /
        Fintype.card h.D ≤
      -h.sumDef_304 MatrixLinearNs2444 + (Fintype.card κ' * Real.log N + 3 * coreArithmeticDef_2634 (Fintype.card κ + 2 * Fintype.card κ') +
        3 * (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D)) := by
  have hd := h.card_lt_lem_60
  have hw := h.finrank_prop_lem_20 MatrixLinearNs2444 h_le_hyp_5712
  have ht' : IsAbsMatrixLePred (matrixMatrixDef_262 ℚ (matrixDef_8 h.ω t)) N := by rw [← h.artin_galois_eq_of_matrix_lem_24]; exact ht
  have hc : h.e κ (MatrixLinearNs2444.tensorLiouvilleDef_10 (toF t)) = (h.e κ' MatrixLinearNs2444).tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (matrixDef_8 h.ω t)) := by
    rw [h.matrix_fld_14, h.artin_galois_eq_of_matrix_lem_24]
  have h_step_hyp_6472 := h.deg.nonpos _ (MatrixLinearNs110.matrix_eq_lem_2464 (matrixMatrixDef_262 ℚ (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem (matrixDef_8 h.ω t)))
    (MatrixLinearNs110.convex_measure_eq_lem_7706 (MatrixLinearNs110.convex_measure_eq_lem_3958 (A := h.A) (ι := κ × h.D)) hw))
  have hm : coreArithmeticDef_2634 (Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D)) =
      Fintype.card h.D * (coreArithmeticDef_2634 (Fintype.card κ + 2 * Fintype.card κ') +
        (Fintype.card κ + 2 * Fintype.card κ' : ℕ) * Real.log (Fintype.card h.D)) := by
    rw [show Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D) =
      (Fintype.card κ + 2 * Fintype.card κ') * Fintype.card h.D by ring, h.log_card_eq_lem_26]
  have h_step_hyp_22396 := h.deg.nonpos _ (MatrixLinearNs110.matrix_eq_lem_860 (matrixMatrixDef_262 ℚ (matrixDef_8 h.ω t)) hw)
  have key := CoreArithmeticFieldNs48.log_card_le_of_prime_disjoint_lem (t := matrixDef_8 h.ω t) (d := h.deg) (ν := MatrixLinearNs110.ConvexMeasureNs.triv h.A) hw hN ht' s
    (Finset.disjoint_empty_right _)
  simp only [h.deg.convex_measure_eq_lem_5944, CoreArithmeticFieldNs48.matrix_linear_le_lem_536, MatrixLinearNs110.IsAbsExistsPred156, MatrixLinearNs110.matrix_linear_prop_lem_1388, Fintype.card_prod] at key h_step_hyp_6472
  rw [hm] at key
  push_cast at key
  unfold sumDef_304
  rw [div_le_iff₀ hd, add_mul, neg_mul, div_mul_cancel₀ _ hd.ne']
  nlinarith [key, h_step_hyp_6472, h_step_hyp_22396]

end Ext

namespace ConvexMeasureReductionNs
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L) {κ : Type} [Fintype κ]
  [DecidableEq κ]

theorem card_sum_le_lem_8 (S S' : h.W.M.Sub κ) (hS : h.W.ConvexMeasureNs104 S) (hS' : h.W.ConvexMeasureNs104 S') (s : Finset (CoreArithmeticNs226 L)) :
    h.sumDef_304 S + h.sumDef_304 S' + ∑ p ∈ s, h.galoisLogCardDef p * ((h.core_arithmetic_eq_lem_17920 p).matrixPrimeDef_8 S S').toReal - 4 * Fintype.card κ ≤
      h.sumDef_304 (S ⊔ S') + h.sumDef_304 (S ⊓ S') := by
  have linear_recurrence_eq_lem_486 := h.toExt.log_prime_card_le_lem_4 S S' hS hS'
  have linear_recurrence_eq_lem_500 := ArtinGaloisNs2054.log_prime_card_le_lem_14 h S S' hS hS' s
  linarith

end ConvexMeasureReductionNs

end AnalyticZeroFree.Field
