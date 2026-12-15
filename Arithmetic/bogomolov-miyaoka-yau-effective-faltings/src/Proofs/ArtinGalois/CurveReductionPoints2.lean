module
public import Proofs.ArtinGalois.CurveReductionAbsLe6
public import Proofs.ArtinGalois.CurveReductionCoreArithmetic22

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

namespace Frame

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {η : Frame F K}
  {v : InfinitePlace F} {B : ℕ}

variable (η v B) in
def points_2 : Set (K →+* ℂ) := ⋃ j ∈ Set.Iic B, η.abs_le_lem_6 v.embedding (coreArithmeticDef_22 j)

variable (η v B) in
def matrixMatrixDef_2 (u : K) : ℝ := ⨆ φ : η.points_2 v B, ‖φ.1 u‖

omit [NumberField F] in
private theorem artin_galois_exists_lem_522 {φ : K →+* ℂ} (hφ : φ ∈ η.points_2 v B) :
    φ.comp (algebraMap F K) = v.embedding ∧ ∃ j ≤ B, φ η.T = coreArithmeticDef_22 j := by
  obtain ⟨j, hj, h⟩ := Set.mem_iUnion₂.mp hφ
  exact ⟨h.1, j, hj, h.2⟩

omit [NumberField F] in
private theorem inf_place_norm_le_lem {φ : K →+* ℂ} (hφ : φ ∈ η.points_2 v B) (c : F) : ‖φ (algebraMap F K c)‖ = v c := by
  rw [← RingHom.comp_apply, (artin_galois_exists_lem_522 hφ).1, InfinitePlace.norm_embedding_eq]

omit [NumberField F] in
private theorem artin_galois_subset_lem {j : ℕ} (hj : j ≤ B) : η.abs_le_lem_6 v.embedding (coreArithmeticDef_22 j) ⊆ η.points_2 v B :=
  fun _ h ↦ Set.mem_iUnion₂.mpr ⟨j, Set.mem_Iic.mpr hj, h⟩

omit [NumberField F] in
private theorem deriv_eq_lem_254 {φ : K →+* ℂ} (hφ : φ.comp (algebraMap F K) = v.embedding) {τ : ℂ} (hT : φ η.T = τ)
    (Q : F[X]) : φ (aeval η.T Q) = (Q.map v.embedding).eval τ := by
  rw [aeval_def, hom_eval₂, hφ, hT, eval_map]

omit [NumberField F] in
private theorem inf_place_coeff_norm_eq_lem (Q : F[X]) (i : ℕ) : ‖(Q.map v.embedding).coeff i‖ = v (Q.coeff i) := by
  rw [coeff_map, InfinitePlace.norm_embedding_eq]

theorem mvpoly_poly_abs_exists_lem_2 : (η.points_2 v B).Finite := by
  refine (Set.finite_Iic B).biUnion fun j _ ↦ ?_
  obtain ⟨φ, hφ, -⟩ := sum_prod_eq_lem_102 η v.embedding (artin_galois_eq_lem_1296 j)
  exact hφ ▸ Set.finite_range φ

theorem artin_galois_eq_lem_7044 : (η.points_2 v B).Nonempty := by
  obtain ⟨φ, hφ, -⟩ := sum_prod_eq_lem_102 η v.embedding (artin_galois_eq_lem_1296 0)
  have : Nonempty (Fin η.degree_2) := ⟨⟨0, η.finrank_lt_lem⟩⟩
  exact ((Set.range_nonempty φ).mono hφ.le).mono (artin_galois_subset_lem (Nat.zero_le B))

theorem norm_le_lem_92 {φ : K →+* ℂ} (hφ : φ ∈ η.points_2 v B) (u : K) : ‖φ u‖ ≤ η.matrixMatrixDef_2 v B u := by
  have := (mvpoly_poly_abs_exists_lem_2 (η := η) (v := v) (B := B)).to_subtype
  exact le_ciSup (f := fun φ : η.points_2 v B ↦ ‖φ.1 u‖) (Finite.bddAbove_range _) ⟨φ, hφ⟩

theorem norm_exists_lem_154 (u : K) : ∃ φ ∈ η.points_2 v B, η.matrixMatrixDef_2 v B u = ‖φ u‖ := by
  have := (mvpoly_poly_abs_exists_lem_2 (η := η) (v := v) (B := B)).to_subtype
  have := (artin_galois_eq_lem_7044 (η := η) (v := v) (B := B)).to_subtype
  obtain ⟨φ, hφ⟩ := exists_eq_ciSup_of_finite (f := fun φ : η.points_2 v B ↦ ‖φ.1 u‖)
  exact ⟨φ.1, φ.2, hφ.symm⟩

theorem artin_galois_le_lem_22 (u : K) : 0 ≤ η.matrixMatrixDef_2 v B u := by
  obtain ⟨φ, -, h⟩ := η.norm_exists_lem_154 (v := v) (B := B) u
  exact h ▸ norm_nonneg _

theorem artin_galois_le_lem_3000 (u w : K) : η.matrixMatrixDef_2 v B (u + w) ≤ η.matrixMatrixDef_2 v B u + η.matrixMatrixDef_2 v B w := by
  obtain ⟨φ, hφ, h⟩ := η.norm_exists_lem_154 (v := v) (B := B) (u + w)
  rw [h, map_add]
  exact (norm_add_le _ _).trans (add_le_add (norm_le_lem_92 hφ u) (norm_le_lem_92 hφ w))

omit [NumberField F] in
theorem norm_eq_lem_98 (c : F) (u : K) : η.matrixMatrixDef_2 v B (c • u) = v c * η.matrixMatrixDef_2 v B u := by
  have h : ∀ φ : η.points_2 v B, ‖φ.1 (c • u)‖ = v c * ‖φ.1 u‖ := fun φ ↦ by
    rw [Algebra.smul_def, map_mul, norm_mul, inf_place_norm_le_lem φ.2]
  simp only [matrixMatrixDef_2, h]
  exact (Real.mul_iSup_of_nonneg (apply_nonneg v c) _).symm

theorem artin_galois_le_lem_2718 (u w : K) : η.matrixMatrixDef_2 v B (u * w) ≤ η.matrixMatrixDef_2 v B u * η.matrixMatrixDef_2 v B w := by
  obtain ⟨φ, hφ, h⟩ := η.norm_exists_lem_154 (v := v) (B := B) (u * w)
  rw [h, map_mul, norm_mul]
  exact mul_le_mul (norm_le_lem_92 hφ u) (norm_le_lem_92 hφ w) (norm_nonneg _) (artin_galois_le_lem_22 u)

theorem prod_le_lem_48 {ι : Type*} (s : Finset ι) (u : ι → K) :
    η.matrixMatrixDef_2 v B (∏ i ∈ s, u i) ≤ ∏ i ∈ s, η.matrixMatrixDef_2 v B (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨φ, -, h⟩ := η.norm_exists_lem_154 (v := v) (B := B) 1
    simp [h]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (artin_galois_le_lem_2718 _ _).trans (mul_le_mul_of_nonneg_left ih (artin_galois_le_lem_22 _))

theorem artin_galois_eq_lem_4876 (u : K) (j : ℕ) : η.matrixMatrixDef_2 v B (u ^ j) = η.matrixMatrixDef_2 v B u ^ j := by
  refine le_antisymm ?_ ?_
  · obtain ⟨φ, hφ, h⟩ := η.norm_exists_lem_154 (v := v) (B := B) (u ^ j)
    rw [h, map_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_lem_92 hφ u) j
  · obtain ⟨φ, hφ, h⟩ := η.norm_exists_lem_154 (v := v) (B := B) u
    rw [h, ← norm_pow, ← map_pow]
    exact norm_le_lem_92 hφ _

theorem artin_galois_le_of_coeff_nat_deg_lem_4 {D : ℕ} {Q : F[X]} (hQ : Q.natDegree ≤ D) {M : ℝ} (h : ∀ i, v (Q.coeff i) ≤ M) :
    η.matrixMatrixDef_2 v B (aeval η.T Q) ≤ (D + 1) * M := by
  obtain ⟨φ, hφ, he⟩ := η.norm_exists_lem_154 (v := v) (B := B) (aeval η.T Q)
  obtain ⟨hσ, j, -, hT⟩ := artin_galois_exists_lem_522 hφ
  rw [he, deriv_eq_lem_254 hσ hT]
  exact norm_le_of_coeff_nat_deg_lem_4 ((natDegree_map_le).trans hQ) (fun i ↦ (inf_place_coeff_norm_eq_lem Q i).trans_le (h i)) j

theorem MatrixLinearNs102.coeff_le_lem_98 {u : K} (hu : η.MatrixLinearNs102 B u) (i : ℕ) :
    v ((η.artinGaloisDef_116 u).coeff i) ≤ IsCoeffNormSumLePred B * η.degree_2 * η.matrixMatrixDef_2 v B u := by
  rw [mul_assoc, ← inf_place_coeff_norm_eq_lem]
  refine coeff_norm_le_of_nat_deg_lem_4 ((natDegree_map_le).trans hu.nat_deg_le_lem_94) (fun j hj ↦ ?_) i
  obtain ⟨φ, hφ, he⟩ := sum_prod_eq_lem_102 η v.embedding (artin_galois_eq_lem_1296 j)
  rw [eval_map, (he u hu.1).1]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a, ‖φ a u‖ ≤ ∑ _a : Fin η.degree_2, η.matrixMatrixDef_2 v B u :=
        Finset.sum_le_sum fun a _ ↦ norm_le_lem_92 (artin_galois_subset_lem hj (hφ ▸ Set.mem_range_self a)) u
    _ = η.degree_2 * η.matrixMatrixDef_2 v B u := by simp

theorem MatrixLinearNs102.coeff_le_lem_100 {D : ℕ} {u : K} (hu : η.MatrixLinearNs102 D u) (hD : η.degree_2 * D ≤ B) (i j : ℕ) :
    v (((η.coeffSumDef u).coeff j).coeff i) ≤
      IsCoeffNormSumLePred B * 2 ^ η.degree_2 * max 1 (η.matrixMatrixDef_2 v B u) ^ η.degree_2 := by
  rw [mul_assoc, ← inf_place_coeff_norm_eq_lem]
  have IsPolyCoeffNatDegLePred6 : (((η.coeffSumDef u).coeff j).map v.embedding).natDegree ≤ B :=
    (natDegree_map_le).trans ((hu.coeff_nat_deg_le_lem_50 j).trans
      ((Nat.mul_le_mul_right D (Nat.sub_le _ _)).trans hD))
  refine coeff_norm_le_of_nat_deg_lem_4 IsPolyCoeffNatDegLePred6 (fun k hk ↦ ?_) i
  obtain ⟨φ, hφ, he⟩ := sum_prod_eq_lem_102 η v.embedding (artin_galois_eq_lem_1296 k)
  have hc := congrArg (fun P ↦ P.coeff j) (he u hu.1).2
  simp only [coeff_map, coe_eval₂RingHom] at hc
  rw [eval_map, hc]
  have hM : ∀ a, ‖φ a u‖ ≤ max 1 (η.matrixMatrixDef_2 v B u) := fun a ↦
    (norm_le_lem_92 (artin_galois_subset_lem hk (hφ ▸ Set.mem_range_self a)) u).trans (le_max_right _ _)
  refine (card_coeff_norm_le_lem_2 _ (zero_le_one.trans (le_max_left _ _)) hM j).trans ?_
  rw [Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left _ _) (Nat.sub_le _ _)) (by positivity)

end Frame

end Arithmetic2.CurveReduction
