module
public import Proofs.CoreArithmetic.FieldCoreArithmeticEqPart14

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

namespace CoreArithmeticNs2216
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} {ι : O →+* PrimeZmodPrimeStruct P} {R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)}
  (Z : CoreArithmeticNs2216 B ι R)

theorem core_arithmetic_eq_lem_1500 (Z : CoreArithmeticNs2216 B ι R) : R.mass_2 = M.mass_2 := by
  have h := Z.convex_measure_eq_lem_6836 (⊤ : M.Sub Unit)
  rw [Z.witt_subspace_eq_lem_2762] at h
  exact h

theorem core_arithmetic_eq_lem_10138 (e : ℕ) : Z.red (⊤ : M.Sub (Fin e)) = ⊤ := by
  refine eq_of_le_of_not_lt le_top fun hlt => ?_
  have h := ConvexMeasureNs826.tendsto_mono_exists_lem_2 hlt
  rw [Z.convex_measure_eq_lem_6836, ConvexMeasureNs826.card_eq_lem_38, ConvexMeasureNs826.card_eq_lem_38, core_arithmetic_eq_lem_1500 Z] at h
  exact lt_irrefl _ h

theorem core_arithmetic_eq_lem_16056 (e : ℕ) : Z.red (⊥ : M.Sub (Fin e)) = ⊥ := by
  refine (eq_of_le_of_not_lt bot_le fun hlt => ?_).symm
  have h := ConvexMeasureNs826.tendsto_mono_exists_lem_2 hlt
  rw [Z.convex_measure_eq_lem_6836, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, ConvexMeasureNs826.convex_measure_eq_zero_lem_754] at h
  exact lt_irrefl _ h

theorem core_arithmetic_eq_lem_11954 (𝔟 : MatrixLinearNs1896 M) (x : OnePoint (PrimeZmodPrimeStruct P)) (q : ℕ) :
    (Z.zmodZmodDef_112 𝔟 x (q + 1)).map (trunc (PrimeZmodPrimeStruct P) q (q + 1)) = Z.zmodZmodDef_112 𝔟 x q := by
  have h_ne_hyp_304 : ∀ e, trunc (PrimeZmodPrimeStruct P) q (q + 1) * trunc (PrimeZmodPrimeStruct P) (q + 1) e = trunc (PrimeZmodPrimeStruct P) q e := by
    intro e
    ext i j
    simp only [Matrix.mul_apply, trunc]
    by_cases hij : (i : ℕ) = j
    · have hn : (i : ℕ) < q + 1 := by omega
      rw [Finset.sum_eq_single ⟨i, hn⟩]
      · simp [hij]
      · intro k _ hk
        have : (i : ℕ) ≠ k := fun h' => hk (Fin.ext h'.symm)
        simp [this]
      · simp
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : (i : ℕ) = k
      · have : (k : ℕ) ≠ j := fun h' => hij (hk.trans h')
        simp [this]
      · simp [hk]
  unfold zmodZmodDef_112
  rw [ConvexMeasureNs826.matrix_linear_eq_of_matrix_lem_12]
  refine iSup_congr fun e => ?_
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46]
  unfold matrixMatrixDef_86
  rw [← Matrix.mul_assoc, h_ne_hyp_304]

theorem val_eq_zero_lem_16 {𝔟 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) (x : OnePoint (PrimeZmodPrimeStruct P)) (q : ℕ) : 0 ≤ Z.nat_deg_exists_lem 𝔟 x q := by
  have hg : (matrixDef_26 x).det ≠ 0 := by rw [det_ne_zero_lem_108]; exact one_ne_zero
  have h1 := ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (Z.convex_measure_le_of_zmod_lem_164 h x q)
  rw [(Z.coreArithmeticDef_2102 𝔟).convex_measure_eq_lem_3672 hg q, (Z.core_arithmetic_le_lem_3686 h).2.1] at h1
  unfold nat_deg_exists_lem
  linarith

theorem det_mono_ne_zero_lem {𝔟 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) (x : OnePoint (PrimeZmodPrimeStruct P)) : Monotone fun q => Z.nat_deg_exists_lem 𝔟 x q := by
  have hg : (matrixDef_26 x).det ≠ 0 := by rw [det_ne_zero_lem_108]; exact one_ne_zero
  refine monotone_nat_of_le_succ fun q => ?_
  have hsplit := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (trunc (PrimeZmodPrimeStruct P) q (q + 1)) (Z.zmodZmodDef_112 𝔟 x (q + 1))
  rw [Z.core_arithmetic_eq_lem_11954] at hsplit
  have matrix_eq_zero_lem_168 := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (trunc (PrimeZmodPrimeStruct P) q (q + 1)) ((Z.coreArithmeticDef_2102 𝔟).mvpoly_poly_ideal_eq_zero_lem_10 (matrixDef_26 x) (q + 1))
  rw [(Z.coreArithmeticDef_2102 𝔟).convex_measure_eq_lem_1282 hg (Nat.le_succ q), (Z.coreArithmeticDef_2102 𝔟).convex_measure_eq_lem_3672 hg, (Z.coreArithmeticDef_2102 𝔟).convex_measure_eq_lem_3672 hg,
    (Z.core_arithmetic_le_lem_3686 h).2.1] at matrix_eq_zero_lem_168
  have hk := ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone
    (inf_le_inf_right (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (trunc (PrimeZmodPrimeStruct P) q (q + 1)) ⊥) (Z.convex_measure_le_of_zmod_lem_164 h x (q + 1)))
  push_cast at matrix_eq_zero_lem_168
  show Z.nat_deg_exists_lem 𝔟 x q ≤ Z.nat_deg_exists_lem 𝔟 x (q + 1)
  unfold nat_deg_exists_lem
  push_cast
  linarith

theorem core_arithmetic_eq_zero_lem_884 (x : OnePoint (PrimeZmodPrimeStruct P)) (q : ℕ) : Z.nat_deg_exists_lem (MatrixLinearNs1896.const (⊤ : M.Sub Unit)) x q = 0 := by
  have hu := isUnit_iff_ne_zero.2
    (det_ne_zero_of_matrix_lem_50 (by rw [det_ne_zero_lem_108]; exact one_ne_zero : (matrixDef_26 x).det ≠ 0) q)
  have hF : Z.coreArithmeticDef_2066 (MatrixLinearNs1896.const (⊤ : M.Sub Unit)) q = ⊤ := by
    simp only [coreArithmeticDef_2066, MatrixLinearNs1896.convex_measure_eq_lem_7372, core_arithmetic_eq_lem_10138]
  have primeSpectrumIdealPrimeDef : trunc (PrimeZmodPrimeStruct P) q q = 1 := by
    ext i j
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have matrix_eq_zero_lem_168 : Z.zmodZmodDef_112 (MatrixLinearNs1896.const (⊤ : M.Sub Unit)) x q = ⊤ := by
    refine top_unique (le_iSup_of_le q ?_)
    rw [hF]
    unfold matrixMatrixDef_86
    rw [← CoreArithmeticNs170.Sub.matrix_eq_lem_46, CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu),
      CoreArithmeticNs170.Sub.matrix_mem_lem, primeSpectrumIdealPrimeDef, CoreArithmeticNs170.Sub.matrix_eq_lem]
  unfold nat_deg_exists_lem
  rw [matrix_eq_zero_lem_168, ConvexMeasureNs826.card_eq_lem_38, MatrixLinearNs1896.convex_measure_eq_zero_lem_842, ConvexMeasureNs826.card_eq_lem_38, core_arithmetic_eq_lem_1500 Z]
  simp

theorem core_arithmetic_eq_zero_lem_308 (x : OnePoint (PrimeZmodPrimeStruct P)) (q : ℕ) : Z.nat_deg_exists_lem (MatrixLinearNs1896.const (⊥ : M.Sub Unit)) x q = 0 := by
  have matrix_eq_zero_lem_168 : Z.zmodZmodDef_112 (MatrixLinearNs1896.const (⊥ : M.Sub Unit)) x q = ⊥ :=
    iSup_eq_bot.2 fun e => by simp only [coreArithmeticDef_2066, MatrixLinearNs1896.convex_measure_eq_lem_694, core_arithmetic_eq_lem_16056, CoreArithmeticNs170.Sub.matrix_eq_lem_58]
  unfold nat_deg_exists_lem
  rw [matrix_eq_zero_lem_168, MatrixLinearNs1896.convex_measure_eq_zero_lem_842]
  simp [ConvexMeasureNs826.convex_measure_eq_zero_lem_754]

end CoreArithmeticNs2216

end AnalyticZeroFree.Field
