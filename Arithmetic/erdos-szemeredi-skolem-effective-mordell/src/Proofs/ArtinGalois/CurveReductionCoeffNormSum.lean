module
public import Proofs.ArtinGalois.CurveReductionPoints2
public import Proofs.ArtinGalois.CurveReductionCardCoeffNorm

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

namespace Frame

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {η : Frame F K}
  {v : InfinitePlace F} {B : ℕ}

private theorem coeff_norm_sum_le_lem_4 {D n : ℕ} {u : K} (hu : η.MatrixLinearNs102 D u) (hn : η.degree_2 ≤ n) :
    ∃ (z : Fin η.degree_2 → ℂ) (a₀ : Fin η.degree_2), η.matrixMatrixDef_2 v B u = ‖z a₀‖ ∧ (∀ a, ‖z a‖ ≤ ‖z a₀‖) ∧
      ∀ j, j < η.degree_2 → ∀ M : ℝ, (∀ i, v ((η.artinGaloisDef_116 (u ^ (j + 1))).coeff i) ≤ M) →
        ‖∑ a, z a ^ (j + 1)‖ ≤ (n * D + 1) * M := by
  obtain ⟨φ₀, hφ₀, hsup⟩ := η.norm_exists_lem_154 (v := v) (B := B) u
  have hmem := hφ₀
  simp only [points_2, Set.mem_iUnion, Set.mem_Iic, exists_prop] at hmem
  obtain ⟨j₀, prop_fld_236, h_step_hyp_60532⟩ := hmem
  obtain ⟨φ, hrange, hφ⟩ := sum_prod_eq_lem_102 η v.embedding (artin_galois_eq_lem_1296 j₀)
  obtain ⟨a₀, ha₀⟩ : φ₀ ∈ Set.range φ := hrange ▸ h_step_hyp_60532
  have h_mem_hyp_2430 : ∀ a, φ a ∈ η.points_2 v B := fun a =>
    Set.mem_biUnion (Set.mem_Iic.2 prop_fld_236) (hrange ▸ Set.mem_range_self a)
  refine ⟨fun a => φ a u, a₀, by simp only [hsup, ha₀], fun a => ?_, fun j hj M hM => ?_⟩
  · simp only [ha₀, ← hsup]
    exact norm_le_lem_92 (h_mem_hyp_2430 a) u
  have hb := hu.pow (j + 1)
  have hsum : ∑ a, φ a u ^ (j + 1) = ((η.artinGaloisDef_116 (u ^ (j + 1))).map v.embedding).eval (coreArithmeticDef_22 j₀) := by
    rw [eval_map, (hφ _ hb.1).1]
    simp only [map_pow]
  rw [hsum]
  have IsPolyCoeffNatDegLePred6 : (j + 1) * D ≤ n * D := Nat.mul_le_mul_right _ (by omega)
  push_cast [← Nat.cast_mul]
  refine norm_le_of_coeff_nat_deg_lem_4 ((natDegree_map_le).trans (hb.nat_deg_le_lem_94.trans IsPolyCoeffNatDegLePred6)) (fun i => ?_) j₀
  rw [coeff_map, InfinitePlace.norm_embedding_eq]
  exact hM i

theorem artin_galois_le_of_coeff_lem_16 {D n : ℕ} {u : K} (hu : η.MatrixLinearNs102 D u) (hn : η.degree_2 ≤ n) {A : ℝ}
    (h : ∀ j, j < η.degree_2 → ∀ i, v ((η.artinGaloisDef_116 (u ^ (j + 1))).coeff i) ≤ A) :
    η.matrixMatrixDef_2 v B u ≤ max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * A)) := by
  obtain ⟨z, a₀, hsup, -, hp⟩ := coeff_norm_sum_le_lem_4 (v := v) (B := B) hu hn
  have hA : 0 ≤ A := (AbsoluteValue.nonneg _ _).trans (h 0 η.finrank_lt_lem 0)
  rw [hsup]
  refine (card_norm_le_lem_20 z (A := (n * D + 1) * A) (fun j hj => ?_) a₀).trans ?_
  · exact hp j (by simpa using hj) A (h j (by simpa using hj))
  rw [Fintype.card_fin]
  gcongr
  norm_num

theorem artin_galois_le_of_coeff_lem {D n : ℕ} {u : K} (hu : η.MatrixLinearNs102 D u) (hn : η.degree_2 ≤ n) {δ : ℝ}
    (h : ∀ j, j < η.degree_2 → ∀ i, v ((η.artinGaloisDef_116 (u ^ (j + 1))).coeff i) ≤ δ * η.matrixMatrixDef_2 v B u ^ j) :
    η.matrixMatrixDef_2 v B u ≤ (n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * δ) := by
  obtain ⟨z, a₀, hsup, hmax, hp⟩ := coeff_norm_sum_le_lem_4 (v := v) (B := B) hu hn
  have hδ : 0 ≤ δ := (AbsoluteValue.nonneg _ _).trans ((h 0 η.finrank_lt_lem 0).trans (by simp))
  rw [hsup]
  refine (card_norm_le_lem_30 z a₀ hmax (δ := (n * D + 1) * δ) (fun j hj => ?_)).trans ?_
  · have hj' : j < η.degree_2 := by simpa using hj
    refine (hp j hj' _ (h j hj')).trans (le_of_eq ?_)
    rw [← hsup]; ring
  rw [Fintype.card_fin]
  gcongr
  norm_num

end Frame

end Arithmetic2.CurveReduction
