import Proofs.MatrixLinear.WittSubspaceNs2MatrixLinearPred22

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open Module CoreArithmeticNs3662 NumberField DynamicalSetting Polynomial Val
open scoped NNReal Classical

private theorem matrix_linear_lt_lem_464 {K : Type} [Field K] [Algebra ArtinGaloisStruct462 K] {β : Valuation ArtinGaloisStruct462 ℝ≥0} {μ : Valuation K ℝ≥0}
    (h : ∀ a, μ (algebraMap ArtinGaloisStruct462 K a) = β a) {A : Set K} {y : ℝ≥0} (hy : y ≠ 0) (z : K) (hA : ∀ a ∈ A, μ (z * a) < y)
    {φ : K} (hφ : φ ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 β) A) : μ (z * φ) < y := by
  obtain ⟨n, c, q, h1, rfl⟩ := hφ
  rw [Finset.mul_sum]
  refine μ.map_sum_lt hy fun i _ => ?_
  rw [mul_smul_comm, Algebra.smul_def, map_mul, h]
  exact (mul_le_of_le_one_left' (mod_cast (h1 i).2)).trans_lt (hA _ (h1 i).1)

theorem matrix_linear_lt_lem_384 : IsMatrixLinearEqPred358 := by
  rintro T hF K _ _ _ X s b hb β g ν n₀ _ G q hn ⟨m, rfl⟩ hq hG η ⟨h1, h2⟩
  have cs : ∀ {c ρ μ}, 0 < ρ → ArtinGaloisNs88 β X.x c ρ μ → ∀ a, μ (algebraMap ArtinGaloisStruct462 K a) = β a := fun {c ρ μ} hρ hμ a => by
    have := hμ (C a)
    rw [aeval_C, (T.poly ArtinGaloisStruct462 β c ρ hρ).const] at this
    exact_mod_cast this
  have abelianHeightsDef_260 : 2 * n₀ + (2 * m + 1) - 1 = 2 * (n₀ + m) := by omega
  have complexAnalyticDef_38 : 2 * n₀ + (2 * m + 1) - 1 ∈ convex_measure_le_of_zmod_lem n₀ (2 * m + 1) := by
    simp only [convex_measure_le_of_zmod_lem, Finset.mem_insert, true_or, or_true]
  have r2 : η ∈ X.R 2 0 := by
    obtain ⟨n, c, e, h, rfl⟩ := h1
    exact (hG.sum_ne_zero_of_abs_lem 2 (by simp [convex_measure_le_of_zmod_lem])).1.le (sum_mem fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (h i).1))
  have lo : ∀ c, ∀ ρ > 0, ∀ μ, ArtinGaloisNs88 β X.x c ρ μ → μ η * ρ ^ 2 ≤ 1 := fun c ρ hρ μ hμ => by
    lift ρ to ℝ≥0 using hρ.le
    have p : 0 < ρ ^ 2 := pow_pos hρ 2
    have : μ η ≤ 1 / ρ ^ 2 := le_of_forall_gt fun y hy => one_mul η ▸ matrix_linear_lt_lem_464 (cs hρ hμ) (zero_le.trans_lt hy).ne' 1 (by
      rintro _ ⟨j, rfl⟩
      rw [one_mul]
      exact lt_of_le_of_lt ((le_div_iff₀ p).mpr (mod_cast hG.low 2 (by simp [convex_measure_le_of_zmod_lem]) j c ρ hρ μ hμ)) hy) h1
    exact_mod_cast (le_div_iff₀ p).mp this
  have matrix_linear_le_lem_238 : η ^ (n₀ + m) ∈ X.R (2 * n₀ + (2 * m + 1) - 1 : ℕ) 0 := abelianHeightsDef_260 ▸ (hF K X).2.1 2 _ η r2
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := hG.sum_ne_zero_of_abs_lem _ complexAnalyticDef_38
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ArtinGaloisStruct462).mp (n1.ge matrix_linear_le_lem_238)
  have t1 : mkPlacedTensor (matrix_linear_le_lem_4 β) X b (2 * n₀ + (2 * m + 1) - 1) (η ^ (n₀ + m)) ≤ 1 := Real.iSup_le (fun π => by
    rcases (β (b π.1 - b π.2)).coe_nonneg.eq_or_lt with h | h
    · rw [subsetLogPrice, show matrix_linear_le_lem_4 β (b π.1 - b π.2) = 0 from h.symm, zero_div, zero_pow (by omega), mul_zero]
      exact zero_le_one
    · obtain ⟨μ, m1, log_sum_prod_exists_lem⟩ := T.val_fld_988 ArtinGaloisStruct462 K X s b hb β _ _ matrix_linear_le_lem_238 (b π.1) _ h
      refine log_sum_prod_exists_lem.trans ?_
      rw [abelianHeightsDef_260, map_pow, NNReal.coe_pow, pow_mul, ← mul_pow]
      exact pow_le_one₀ (by positivity) (lo _ _ h μ m1)) zero_le_one
  have c1 : η ^ (n₀ + m) ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 β) (.range (G (2 * n₀ + (2 * m + 1) - 1))) := ⟨_, a, _, fun i => ⟨⟨i, rfl⟩, by
    have := (le_ciSup (Finite.bddAbove_range fun i => matrix_linear_le_lem_4 β (a i)) i).trans (polynomial_rings_not_lem_24 a).1
    rw [ha, Real.exp_zero, one_mul] at this
    exact this.trans t1⟩, ha.symm⟩
  refine ⟨r2, fun i => ?_⟩
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := hG.thin i
  refine Z.finite_toSet.subset fun ρ ⟨hρ, h⟩ => by_contra fun hz => h.not_gt ?_
  obtain ⟨μ, m1, log_sum_prod_exists_lem⟩ := T.val_fld_988 ArtinGaloisStruct462 K X s b hb β 2 η r2 (b i) ρ hρ
  obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := IsConvexMeasureExistsPred82 ρ hρ hz μ m1
  have l1 := fun w hw j => hG.low w hw j _ ρ hρ μ m1
  lift ρ to ℝ≥0 using hρ.le
  have p : 0 < ρ ^ (2 * (n₀ + m + 1)) := pow_pos hρ _
  have sumDef_200 := (one_div_pos.mpr p).ne'
  have k := matrix_linear_lt_lem_464 (cs hρ m1) sumDef_200 η (by
    rintro _ ⟨j, rfl⟩
    refine one_mul (η * _) ▸ matrix_linear_lt_lem_464 (cs hρ m1) sumDef_200 1 ?_ (h2 j)
    rintro _ ((⟨i, i', l, rfl⟩ | ⟨i, l, hi, rfl⟩) | ⟨i, rfl⟩) <;>
      simp only [one_mul, lt_div_iff₀ p, Algebra.smul_def, map_mul, cs hρ m1, ← NNReal.coe_lt_coe] <;> push_cast
    · exact lt_of_eq_of_lt (by ring) (mul_lt_one_of_nonneg_of_lt_one_left (by positivity)
        (matrix_linear_mem_lem_1776 n₀ (by simp [convex_measure_le_of_zmod_lem]) i i') (l1 (2 * m + 1) (by simp [convex_measure_le_of_zmod_lem]) l))
    · refine lt_of_eq_of_lt ?_ (mul_lt_one_of_nonneg_of_lt_one_left (by positivity) (matrix_linear_ne_zero_lem_38 i hi)
        (l1 _ complexAnalyticDef_38 l))
      rw [show (ρ : ℝ) ^ (2 * n₀ + (2 * m + 1) - 1) = ρ ^ (2 * (n₀ + m)) by rw [abelianHeightsDef_260]]
      ring
    · exact lt_of_eq_of_lt (by ring) (mul_lt_one_of_nonneg_of_lt_one_left (β q).coe_nonneg hq
        (l1 (2 * n₀ + (2 * m + 1) + 1) (by simp [convex_measure_le_of_zmod_lem]) i))) c1
  rw [lt_div_iff₀ p, ← pow_succ', map_pow, pow_mul, ← mul_pow, pow_lt_one_iff (by omega)] at k
  exact log_sum_prod_exists_lem.trans_lt (mod_cast k)

end Arithmetic2.Parshin.WittSubspaceNs2
