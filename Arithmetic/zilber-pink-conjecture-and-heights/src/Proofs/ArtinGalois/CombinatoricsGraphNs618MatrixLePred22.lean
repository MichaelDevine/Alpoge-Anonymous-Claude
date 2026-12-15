module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.CoreArithmetic.FieldIntegersMatrixLinear726
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCombinatoricsGraphLePart2
public import Proofs.WittSubspace.PlacedTensorLiouvilleWittSubspaceEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart5
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEqCoprimePart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleRingPolynomialRingsEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville
namespace ArtinGaloisNs558

def IsMatrixLePred22 (Q : ℚ) (i j : ℕ) : ℚ := if j ≤ i then -(Q⁻¹) ^ (i - j + 1) else 0

def matrixDef_902 (Q : ℚ) (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) ℚ := fun i j => IsMatrixLePred22 Q i j

theorem artin_galois_eq_lem_9364 {Q : ℚ} (hQ : Q ≠ 0) (e : ℕ) :
    matrixDef_902 Q e * ConvexMeasureNs2026.matrixDef_328 (1 : ℚ) (-Q) e = 1 := by
  have hq : Q⁻¹ * Q = 1 := inv_mul_cancel₀ hQ
  ext i k
  have hk : (k : ℕ) < e := k.isLt
  rw [Matrix.mul_apply]
  simp only [matrixDef_902, ConvexMeasureNs2026.matrixDef_328]
  rw [Fin.sum_univ_eq_sum_range (fun j => IsMatrixLePred22 Q i j *
    ((if j = (k : ℕ) + 1 then (1 : ℚ) else 0) + if j = (k : ℕ) then -Q else 0)) (e + 1)]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_range]
  rw [if_pos (by omega), if_pos (by omega), Matrix.one_apply]
  unfold IsMatrixLePred22
  rcases lt_trichotomy (i : ℕ) k with h | h | h
  · have a : ¬ ((k : ℕ) + 1 ≤ i) := by omega
    have b : ¬ ((k : ℕ) ≤ i) := by omega
    have c : i ≠ k := fun hh => by rw [hh] at h; exact lt_irrefl _ h
    rw [if_neg a, if_neg b, if_neg c]
    ring
  · have c : i = k := Fin.ext h
    have a : ¬ ((k : ℕ) + 1 ≤ i) := by omega
    have b : (k : ℕ) ≤ i := by omega
    rw [if_neg a, if_pos b, if_pos c, show (i : ℕ) - k + 1 = 1 by omega]
    linear_combination hq
  · have a : (k : ℕ) + 1 ≤ i := by omega
    have b : (k : ℕ) ≤ i := by omega
    have c : i ≠ k := fun hh => by rw [hh] at h; exact lt_irrefl _ h
    rw [if_pos a, if_pos b, if_neg c]
    obtain ⟨n, hn⟩ : ∃ n, (i : ℕ) - (k + 1) + 1 = n + 1 := ⟨(i : ℕ) - (k + 1), rfl⟩
    rw [hn, show (i : ℕ) - k + 1 = n + 2 by omega]
    linear_combination (Q⁻¹) ^ (n + 1) * hq

theorem abs_le_lem_1708 {Q : ℕ} (hQ : 1 ≤ Q) (e : ℕ) (i : Fin e) (j : Fin (e + 1)) :
    |((matrixDef_902 (Q : ℚ) e i j : ℚ) : ℝ)| ≤ 1 / (Q : ℝ) := by
  have h_eq_hyp_6570 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h0 : (0 : ℝ) ≤ (Q : ℝ)⁻¹ := inv_nonneg.2 (by linarith)
  have h1 : (Q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h_eq_hyp_6570
  simp only [matrixDef_902, IsMatrixLePred22]
  split_ifs
  · push_cast
    rw [abs_neg, abs_of_nonneg (pow_nonneg h0 _), one_div]
    exact pow_le_of_le_one h0 h1 (by omega)
  · simp only [Rat.cast_zero, abs_zero]
    positivity

theorem log_le_lem_596 (d e : ℕ) (hd : 1 ≤ d) :
    2 * coreArithmeticDef_2634 ((e + 1) * d + e * d) ≤ d * (4 * ((e : ℝ) + 1) * Real.log (4 * d * ((e : ℝ) + 1))) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  unfold coreArithmeticDef_2634
  have hc : (((e + 1) * d + e * d : ℕ) : ℝ) = ((e : ℝ) + 1) * d + e * d := by push_cast; ring
  rw [hc]
  have h1 : ((e : ℝ) + 1) * d + e * d ≤ 2 * ((e : ℝ) + 1) * d := by nlinarith
  have h2 : (1 : ℝ) ≤ 2 * (((e : ℝ) + 1) * d + e * d) := by nlinarith
  have h_ne_zero_hyp_608 : 0 ≤ Real.log (2 * (((e : ℝ) + 1) * d + e * d)) := Real.log_nonneg h2
  have hl : Real.log (2 * (((e : ℝ) + 1) * d + e * d)) ≤ Real.log (4 * d * ((e : ℝ) + 1)) :=
    Real.log_le_log (by linarith) (by nlinarith)
  calc 2 * ((((e : ℝ) + 1) * d + e * d) * Real.log (2 * (((e : ℝ) + 1) * d + e * d)))
      ≤ 2 * ((2 * ((e : ℝ) + 1) * d) * Real.log (2 * (((e : ℝ) + 1) * d + e * d))) := by gcongr
    _ ≤ 2 * ((2 * ((e : ℝ) + 1) * d) * Real.log (4 * d * ((e : ℝ) + 1))) := by gcongr
    _ = d * (4 * ((e : ℝ) + 1) * Real.log (4 * d * ((e : ℝ) + 1))) := by ring

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem log_card_le_lem_136 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {e : ℕ} (S : h.W.M.Sub (Fin e)), h.W.ConvexMeasureNs104 S → ∀ {Q : ℕ}, 1 ≤ Q →
    h.sumDef_304 (S.map (ConvexMeasureNs2026.matrixDef_328 (1 : L) (-(Q : L)) e)) ≤
      h.sumDef_304 S - ConvexMeasureNs826.matrixLinearDef_900 S * Real.log Q +
        c * ((e : ℝ) + 1) * Real.log (4 * Fintype.card h.D * ((e : ℝ) + 1)) := by
  refine ⟨4, by norm_num, ?_⟩
  intro e S hS Q hQ
  have h_card_le_hyp_280 : 1 ≤ Fintype.card h.D := by
    haveI : Nonempty h.D := h.b.index_nonempty
    exact Fintype.card_pos
  have hd : (0 : ℝ) < Fintype.card h.D := by exact_mod_cast h_card_le_hyp_280
  have h_ne_zero_hyp_604 : (Q : ℚ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
  have h_lt_hyp_742 : (0 : ℝ) < 1 / (Q : ℝ) := div_pos one_pos (by exact_mod_cast (show 0 < Q by omega))
  set m : Matrix (Fin (e + 1)) (Fin e) L := ConvexMeasureNs2026.matrixDef_328 (1 : L) (-(Q : L)) e with hm
  have h_le_hyp_11174 : m = (ConvexMeasureNs2026.matrixDef_328 (1 : ℚ) (-(Q : ℚ)) e).map (algebraMap ℚ L) := by
    rw [ConvexMeasureNs2026.matrix_linear_eq_lem_4606]; simp [hm]
  set h_mem_hyp_4180 : Matrix (Fin (e + 1)) (Fin e) (𝓞 L) := ConvexMeasureNs2026.matrixDef_328 (1 : 𝓞 L) (-(Q : 𝓞 L)) e with h_le_hyp_3340
  have polynomial_rings_exists_lem_126 : m = toF h_mem_hyp_4180 := by
    simp only [toF, h_le_hyp_3340]; rw [ConvexMeasureNs2026.matrix_linear_eq_lem_4606]; simp [hm]
  have h_mem_hyp_2948 : h_mem_hyp_4180 = (ConvexMeasureNs2026.matrixDef_328 (1 : ℤ) (-(Q : ℤ)) e).map (Int.castRingHom (𝓞 L)) := by
    rw [ConvexMeasureNs2026.matrix_linear_eq_lem_4606]; simp [h_le_hyp_3340]
  obtain ⟨sZ, h_ne_zero_hyp_1822⟩ := WittSubspaceNs838.matrix_eq_of_coprime_lem (isCoprime_one_left : IsCoprime (1 : ℤ) (-(Q : ℤ))) e
  set PolynomialRingsNs1530 := matrixDef_8 h.ω h_mem_hyp_4180 with h_le_hyp_7514
  have hsplit : matrixDef_8 h.ω (sZ.map (Int.castRingHom (𝓞 L))) * PolynomialRingsNs1530 = 1 := by
    rw [h_le_hyp_7514, ← matrix_linear_prop_lem_2382, h_mem_hyp_2948, ← Matrix.map_mul, h_ne_zero_hyp_1822, Matrix.map_one _ (map_zero _) (map_one _), polynomial_rings_le_lem_974]
  set M := matrixDef_8 h.b m with hM
  have h_ne_zero_hyp_806 : M = matrixMatrixDef_262 ℚ PolynomialRingsNs1530 := by rw [hM, polynomial_rings_exists_lem_126]; exact sum_eq_of_matrix_lem_196 h.ω h.b h.b_eq h_mem_hyp_4180
  set T := matrixDef_8 h.b ((matrixDef_902 (Q : ℚ) e).map (algebraMap ℚ L)) with hT
  have h_step_hyp_10942 : T * M = 1 := by
    rw [hT, hM, ← matrix_linear_prop_lem_2382, h_le_hyp_11174, ← Matrix.map_mul, artin_galois_eq_lem_9364 h_ne_zero_hyp_604,
      Matrix.map_one _ (map_zero _) (map_one _), polynomial_rings_le_lem_974]
  have h_eq_hyp_5220 : IsAbsMatrixLePred T (1 / (Q : ℝ)) := by
    intro p q
    have zmodDef_48 : T p q = matrixDef_902 (Q : ℚ) e p.1 q.1 * Finsupp.single q.2 (1 : ℚ) p.2 := by
      rw [hT]
      show h.b.repr (algebraMap ℚ L (matrixDef_902 (Q : ℚ) e p.1 q.1) * h.b q.2) p.2 = _
      rw [← Algebra.smul_def, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul]
    have h1 := abs_le_lem_1708 hQ e p.1 q.1
    have h2 : |((Finsupp.single q.2 (1 : ℚ) p.2 : ℚ) : ℝ)| ≤ 1 := by
      rw [Finsupp.single_apply]; split_ifs <;> simp
    rw [zmodDef_48, Rat.cast_mul, abs_mul]
    calc _ ≤ (1 / (Q : ℝ)) * 1 := mul_le_mul h1 h2 (abs_nonneg _) h_lt_hyp_742.le
      _ = _ := mul_one _
  have hw1 := h.finrank_prop_lem_20 S hS
  have core_arithmetic_exists_lem_718 : h.A.ConvexMeasureNs104 ((h.e (Fin e) S).map M) := MatrixLinearNs110.matrix_eq_lem_2464 M hw1
  have hS2 : h.e (Fin (e + 1)) (S.map m) = (h.e (Fin e) S).map M := h.e_map m S
  have hmul := h.deg.matrix_linear_eq_of_matrix_lem_1330 hw1 T M
  rw [h_step_hyp_10942, CoreArithmeticNs170.Sub.matrix_eq_lem_2506, inf_bot_eq, h.deg.matrix_eq_zero_lem_36 hw1,
    h.deg.matrix_linear_eq_zero_of_matrix_lem_46 MatrixLinearNs110.convex_measure_eq_lem_6724 (CoreArithmeticNs170.Sub.matrix_eq_lem_58 M)] at hmul
  have core_arithmetic_eq_lem_15176 : h.deg.matrixDef_868 (h.e (Fin e) S) M =
      h.deg.deg (h.e (Fin e) S) - h.deg.deg ((h.e (Fin e) S).map M) := by
    have det_exists_lem_30 : h.e (Fin e) S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 M ⊥ = ⊥ := by
      refine eq_bot_iff.2 (inf_le_right.trans ?_)
      calc CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 M (⊥ : h.A.M.Sub (Fin (e + 1) × h.D))
          ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 M (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 T ⊥) := CoreArithmeticNs170.Sub.matrix_le_lem_8 M bot_le
        _ = ⊥ := by rw [CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, h_step_hyp_10942, CoreArithmeticNs170.Sub.matrix_eq_lem_2506]
    rw [h_ne_zero_hyp_806, h.deg.matrix_linear_eq_of_matrix_lem_1194 hw1]
    unfold ConvexMeasureNs62.convex_measure_eq_lem_7024
    simp only [MatrixLinearNs110.IsAbsExistsPred156, MatrixLinearNs110.card_eq_lem_12]
    rw [← h_ne_zero_hyp_806, det_exists_lem_30, h.deg.matrix_linear_eq_zero_lem_1686, CombinatoricsGraphNs838.prime_eq_zero_of_matrix_lem hsplit]
    ring
  have hle := h.deg.matrix_linear_le_of_matrix_lem_64 core_arithmetic_exists_lem_718 h_lt_hyp_742 h_eq_hyp_5220
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, h_step_hyp_10942, CoreArithmeticNs170.Sub.matrix_eq_lem, h.card_eq_fld] at hle
  simp only [Fintype.card_prod, Fintype.card_fin] at hle
  rw [one_div, Real.log_inv] at hle
  have hb := log_le_lem_596 (Fintype.card h.D) e h_card_le_hyp_280
  unfold Ext.sumDef_304
  rw [hS2, div_le_iff₀ hd, add_mul, sub_mul, div_mul_cancel₀ _ hd.ne']
  have hfin : h.deg.deg ((h.e (Fin e) S).map M) =
      h.deg.deg (h.e (Fin e) S) + h.deg.matrixDef_868 ((h.e (Fin e) S).map M) T := by linarith
  rw [hfin]
  nlinarith [hle, hb]

end ArtinGaloisNs558
end AnalyticZeroFree.Field
