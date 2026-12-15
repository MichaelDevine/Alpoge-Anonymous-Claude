module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleExtPart2

@[expose] public section

open Matrix
noncomputable section
namespace PlacedTensorLiouville
universe u
variable {K : Type} [Field K] {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

private lemma matrix_linear_eq_of_matrix_lem_1080 {m n : Type} [Fintype n] {A B : Matrix m n K}
    (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B := by
  classical
  exact Matrix.ext_of_mulVec_single fun i => h _

theorem matrix_eq_lem_276 (t : Matrix μ κ K) : ∃ b : Matrix κ μ K, t * b * t = t := by
  classical
  set f := Matrix.mulVecLin t
  obtain ⟨g₁, hg₁⟩ :=
    f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g₂, hg₂⟩ :=
    f.range.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  refine ⟨LinearMap.toMatrix' (g₁ ∘ₗ g₂), matrix_linear_eq_of_matrix_lem_1080 fun x => ?_⟩
  have e : g₂ (f x) = f.rangeRestrict x := LinearMap.congr_fun hg₂ (f.rangeRestrict x)
  simp [← Matrix.mulVec_mulVec]
  exact e ▸ congrArg Subtype.val (LinearMap.congr_fun hg₁ _)

theorem supp_abs_exists_lem [DecidableEq κ] {s : Matrix κ ι K} {t : Matrix μ κ K}
    (h : ∀ x, t *ᵥ x = 0 → ∃ y, s *ᵥ y = x) :
    ∃ (a : Matrix ι κ K) (b : Matrix κ μ K), s * a + b * t = 1 := by
  obtain ⟨a, ha⟩ := matrix_eq_lem_276 s
  obtain ⟨b, hb⟩ := matrix_eq_lem_276 t
  refine ⟨a * (1 - b * t), b, eq_sub_iff_add_eq.mp (matrix_linear_eq_of_matrix_lem_1080 fun x => ?_)⟩
  obtain ⟨y, hy⟩ := h ((1 - b * t) *ᵥ x) (by
    simp [Matrix.mulVec_mulVec, Matrix.mul_sub, ← Matrix.mul_assoc, hb])
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hy]
  simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ha]

namespace CoreArithmeticNs170.Sub
variable {M : CoreArithmeticNs170.{u} K}

theorem core_arithmetic_eq_of_matrix_lem_742 {s : Matrix κ ι K} {t : Matrix μ κ K} (h₀ : t * s = 0)
    (h : ∀ x, t *ᵥ x = 0 → ∃ y, s *ᵥ y = x) : tensorLiouvilleDef_10 t (⊥ : M.Sub μ) = map s ⊤ := by
  classical
  obtain ⟨a, b, hab⟩ := supp_abs_exists_lem h
  ext x
  simp
  refine ⟨fun hx => ⟨arithmeticAction M.W a x, ?_⟩, by rintro ⟨y, rfl⟩; rw [core_arithmetic_eq_lem_6568, h₀, matrix_eq_zero_lem_84]⟩
  rw [core_arithmetic_eq_lem_6568, eq_sub_of_add_eq hab, matrix_eq_lem_788, core_arithmetic_eq_lem_248, core_arithmetic_eq_lem_24950, hx, map_zero, sub_zero]

theorem core_arithmetic_eq_of_matrix_lem_2 {t : Matrix μ κ K} (h : ∀ x, t *ᵥ x = 0 → x = 0) :
    tensorLiouvilleDef_10 t (⊥ : M.Sub μ) = ⊥ := by
  rw [core_arithmetic_eq_of_matrix_lem_742 (s := (0 : Matrix κ κ K)) (Matrix.mul_zero t)
    fun x hx => ⟨0, by rw [h x hx, Matrix.zero_mulVec]⟩, matrix_abs_lt_lem_54]

theorem core_arithmetic_eq_of_matrix_surj_lem {s : Matrix κ ι K} (h : Function.Surjective s.mulVec) :
    map s (⊤ : M.Sub ι) = ⊤ := by
  rw [← core_arithmetic_eq_of_matrix_lem_742 (t := (0 : Matrix κ κ K)) (Matrix.zero_mul s) fun x _ => h x,
    matrix_abs_lt_lem]

end CoreArithmeticNs170.Sub
end PlacedTensorLiouville
