import Proofs.MatrixLinear.MatrixLinearNs86MatrixLinearIff
import Proofs.CoreArithmetic.CoreArithmeticNs3662ValuesLogIff4

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open Module
open scoped Classical NNReal

theorem MatrixLinearNs2752.ncard_supp_eq_zero_of_lin_indep_lem {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}
    {r : ℕ} {q : Fin r → V} (h : MatrixLinearNs1310 b ν q) : LinearIndependent Ω q := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have h0 := h 0
  have h1 := h a
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, map_zero] at h0
  rw [ha, h0] at h1
  have h2 : b (a i) ≤ Finset.univ.sup fun _ : Fin r => (0 : ℝ≥0) :=
    h1 ▸ Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
  simpa using h2.trans (Finset.sup_le fun _ _ => le_rfl)

theorem MatrixLinearNs2752.change {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}
    {W : Submodule Ω V} (h : AbelianHeightsNs22 b ν W) {r : ℕ} {e : Fin r → V} (he : IsSubmodulePropPred Ω e W) : ∃ (q : Fin r → V)
    (g : Matrix (Fin r) (Fin r) Ω), Submodule.span Ω (Set.range q) = W ∧ MatrixLinearNs1310 b ν q ∧ g.det ≠ 0 ∧
      e = fun i => ∑ j, g i j • q j := by
  obtain ⟨r₁, q, hq, hon⟩ := h
  obtain rfl : r₁ = r := by
    have h1 := finrank_span_eq_card (MatrixLinearNs2752.ncard_supp_eq_zero_of_lin_indep_lem hon)
    have h2 := finrank_span_eq_card he.1
    rw [hq] at h1
    rw [he.2, h1] at h2
    simpa using h2
  have : ∀ i, ∃ c : Fin r₁ → Ω, ∑ j, c j • q j = e i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun Ω).1 (by rw [hq, ← he.2]; exact Submodule.subset_span ⟨i, rfl⟩)
  choose g hg using this
  refine ⟨q, Matrix.of g, hq, hon, ?_, funext fun i => (hg i).symm⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit]
  refine LinearIndependent.of_comp (Fintype.linearCombination Ω q) ?_
  convert he.1 using 1
  funext i
  exact hg i

theorem polynomialRingsDef_1170 : IsMatrixLinearEqPred518 := by
  intro cl ad artin_galois_le_lem_818 bu la lo core_arithmetic_eq_lem_17194 cp IsCoreArithmeticEqPred2272 lt al L Ω F _ _ _ _ _ _ t ht hg C n hn r r' e e' he matrix_linear_eq_zero_lem_1192
  have := ht.char
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  obtain ⟨d, h_finrank_le_hyp_120, hd⟩ := al L Ω t ht
  obtain ⟨a₀, ⟨ha₀, -⟩, -⟩ := (la Ω F C.X).1 d 0
  obtain ⟨D₀, N₀, hp₀⟩ := (lo Ω F C.X d a₀ ha₀).1
  have ex : ∀ n ≥ (2 : ℤ), ∀ (r : ℕ) (e : Fin r → F), IsSubmodulePropPred Ω e (C.X.R n 0) →
      ∃ τ, ConvexMeasureNs74 C.X n a₀ D₀ (fun P => P.polynomial_rings_exists_lem_18) N₀ e τ := fun n hn r e he => by
    choose p hp using fun P : Place Ω F => (core_arithmetic_eq_lem_17194 Ω F C.X n).1 hg hn P _ (P.matrix_linear_exists_lem_1188 cl.val_fld_3306)
    obtain ⟨τ, hτ⟩ := (core_arithmetic_eq_lem_17194 Ω F C.X n).2 d a₀ D₀ _ N₀ p r e ha₀ hp₀ (fun P _ => hp P) he.2
    exact ⟨τ, p, fun P _ => hp P, hτ⟩
  obtain ⟨τ, hτ⟩ := ex n hn r e he
  obtain ⟨τ', hτ'⟩ := ex 2 le_rfl r' e' matrix_linear_eq_zero_lem_1192
  refine ⟨13 * τ - matrixLinearDef_210 n * τ', fun b S M hM hB => ?_⟩
  obtain ⟨u, diff_on_diff_exists_lem_8, log_height_finrank_le_lem_62, hres⟩ := hd b
  have wd : ∀ β, ∃ ρ : ℚ, β ∈ S.convexMeasureDef_14 → M.mvpolyPolySuppDef β = ρ ∧ ∃ c, IsCoreArithmeticEqPred2454 M β c ∧ MatrixLinearExpansionNs b.1 ((u • d) c / c) (ρ : L) := by
    intro β
    by_cases hβ : β ∈ S.convexMeasureDef_14
    · obtain ⟨c, c0, -, hc⟩ := (hM.par β).2.2 hβ
      obtain ⟨ρ, h1, h2⟩ := log_height_finrank_le_lem_62 c c0
      refine ⟨ρ, fun _ => ⟨?_, c, hc, by simpa [MatrixLinearExpansionNs] using h2⟩⟩
      have h3 := (artin_galois_le_lem_818.coord L Ω F t ht C.X b S M hM.pre (S.matrix_linear_eq_lem_3368 β)).2.2.1
      rw [← h1, ← hM.ext (S.matrix_linear_eq_lem_3368 β).1, ← hc, map_mul, h3, mul_one, ComplexAnalyticNs64.mvpolyPolySuppDef]
    · exact ⟨0, fun h => absurd h hβ⟩
  choose ρ hρ using wd
  obtain ⟨a, D, N, σ, ha, coeff_ne_zero_of_val_lem, hdis, hp, hl⟩ := lt L Ω F t ht hg C.X b S M hM hB (u • d) D₀ (fun β => ρ β) diff_on_diff_exists_lem_8
    (fun c => by simp [h_finrank_le_hyp_120]) fun β hβ => (hρ β hβ).2
  obtain ⟨σ', hσ⟩ := cp Ω F C.X d u a₀ a D₀ D _ _ N₀ N ha₀ ha hp₀ hp hdis coeff_ne_zero_of_val_lem
  have small : ∀ (m : ℚ) (x : Ω), b.1 x < 1 → b.1 (m * x) < 1 := fun m x hx => by
    have := b.artin_galois_exists_lem_4 (m : L)
    rw [map_ratCast] at this
    rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right this (by simp) hx
  have key : ∀ n ≥ (2 : ℤ), ∀ (r : ℕ) (e : Fin r → F) τ, IsSubmodulePropPred Ω e (C.X.R n 0) →
      ConvexMeasureNs74 C.X n a₀ D₀ (fun P => P.polynomial_rings_exists_lem_18) N₀ e τ → ∃ κ : ℚ, matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (C.ν n b) e) = κ ∧
        b.1 (4 * (u * τ - κ) + matrixLinearDef_210 n * (4 * σ' - algebraMap L Ω σ) - n * (n - 1) * (∑ β ∈ S.convexMeasureDef_14, ρ β : ℚ)) < 1 := by
    intro n hn r e τ he hτ
    obtain ⟨q, g, hq, hon, hg0, rfl⟩ := MatrixLinearNs2752.change ((bu L Ω F t ht hg C n hn).1.1 b) he
    obtain ⟨τ₁, h1, h2⟩ := hl n hn r q hq hon
    have h3 := hσ n (by omega) r _ _ _ he hτ (IsCoreArithmeticEqPred2272 Ω F C.X (u • d) a D _ N n r q g τ₁ ha (fun P hP => (hp.1 P hP).1)
      (fun i => hq ▸ Submodule.subset_span ⟨i, rfl⟩) hg0 h1)
    obtain ⟨κ, h4, h5⟩ := log_height_finrank_le_lem_62 _ hg0
    refine ⟨κ, by rw [(ad.norm Ω F F b.1).matrix_prod_eq_lem_10 _ _ _ _ hon, h4], ?_⟩
    convert b.1.map_add_lt h2 (small 4 _ h5) using 2
    simp only [Derivation.smul_apply, smul_eq_mul] at h3
    simp only [map_add, map_mul, map_sum, map_intCast, map_ratCast]
    push_cast
    linear_combination -4 * h3
  obtain ⟨κ, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := key n hn r e τ he hτ
  obtain ⟨κ', k1', matrix_linear_eq_lem_1882⟩ := key 2 le_rfl r' e' τ' matrix_linear_eq_zero_lem_1192 hτ'
  refine ⟨13 * κ - matrixLinearDef_210 n * κ' + (13 * (n * (n - 1) / 2) - matrixLinearDef_210 n) * ((∑ β ∈ S.convexMeasureDef_14, ρ β) / 2), hres _ _ ?_, ?_⟩
  · convert b.1.map_sub_lt (small (13 / 4) _ linear_recurrence_eq_lem_500) (small (matrixLinearDef_210 n / 4) _ matrix_linear_eq_lem_1882) using 2
    have : matrixLinearDef_210 2 = 13 := by decide
    rw [this]
    push_cast
    ring
  · rw [linear_recurrence_eq_lem_486, k1', ComplexAnalyticNs64.matrix_linear_eq_lem_60, Finset.sum_congr rfl fun β hβ => (hρ β hβ).1]
    push_cast
    ring

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
