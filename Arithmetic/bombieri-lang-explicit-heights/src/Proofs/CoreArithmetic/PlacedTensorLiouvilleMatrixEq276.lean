module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleExt

@[expose] public section

open Matrix
noncomputable section
namespace PlacedTensorLiouville
universe u
variable {K : Type} [Field K] {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem matrix_eq_lem_276 (t : Matrix μ κ K) : ∃ b : Matrix κ μ K, t * b * t = t := by
  classical
  obtain ⟨g, hg⟩ := t.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨g', hg'⟩ := g.exists_extend
  refine ⟨LinearMap.toMatrix' g', Matrix.toLin'.injective (LinearMap.ext fun x => ?_)⟩
  have h₁ := congrArg Subtype.val (LinearMap.congr_fun hg (t.mulVecLin.rangeRestrict x))
  have h₂ := LinearMap.congr_fun hg' (t.mulVecLin.rangeRestrict x)
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  exact (congrArg t.mulVecLin h₂).trans h₁

theorem supp_abs_exists_lem [DecidableEq κ] {s : Matrix κ ι K} {t : Matrix μ κ K}
    (h : ∀ x, t *ᵥ x = 0 → ∃ y, s *ᵥ y = x) : ∃ (a : Matrix ι κ K) (b : Matrix κ μ K), s * a + b * t = 1 := by
  obtain ⟨b, hb⟩ := matrix_eq_lem_276 t
  have h₀ : t * (1 - b * t) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hb, sub_self]
  choose a ha using fun j => h (fun i => (1 - b * t : Matrix κ κ K) i j) (funext fun m => congrFun₂ h₀ m j)
  refine ⟨Matrix.of fun i j => a j i, b, eq_sub_iff_add_eq.1 ?_⟩
  ext i j
  exact congrFun (ha j) i

namespace CoreArithmeticNs170.Sub
variable {M : CoreArithmeticNs170.{u} K}

theorem core_arithmetic_eq_of_matrix_lem_742 {s : Matrix κ ι K} {t : Matrix μ κ K} (h₀ : t * s = 0)
    (h : ∀ x, t *ᵥ x = 0 → ∃ y, s *ᵥ y = x) : tensorLiouvilleDef_10 t (⊥ : M.Sub μ) = map s ⊤ := by
  classical
  obtain ⟨a, b, hab⟩ := supp_abs_exists_lem h
  refine le_antisymm (fun x hx => ?_) ?_
  · have hx' : arithmeticAction M.W t x = 0 := hx
    have := core_arithmetic_eq_lem_248 (R := K) x
    rw [← hab, matrix_eq_zero_lem_80, core_arithmetic_eq_lem_24950, core_arithmetic_eq_lem_24950, hx', map_zero, add_zero] at this
    exact ⟨_, trivial, this⟩
  · rintro _ ⟨y, -, rfl⟩
    change arithmeticAction M.W t (arithmeticAction M.W s y) = 0
    rw [core_arithmetic_eq_lem_6568, h₀, matrix_eq_zero_lem_84]

theorem core_arithmetic_eq_of_matrix_lem_2 {t : Matrix μ κ K} (h : ∀ x, t *ᵥ x = 0 → x = 0) : tensorLiouvilleDef_10 t (⊥ : M.Sub μ) = ⊥ := by
  rw [core_arithmetic_eq_of_matrix_lem_742 (s := (0 : Matrix κ Unit K)) (Matrix.mul_zero t) fun x hx => ⟨0, by simp [h x hx]⟩,
    matrix_abs_lt_lem_54]

theorem core_arithmetic_eq_of_matrix_surj_lem {s : Matrix κ ι K} (h : Function.Surjective s.mulVec) : map s (⊤ : M.Sub ι) = ⊤ := by
  rw [← core_arithmetic_eq_of_matrix_lem_742 (t := (0 : Matrix Unit κ K)) (Matrix.zero_mul s) fun x _ => h x, matrix_abs_lt_lem]

end CoreArithmeticNs170.Sub
end PlacedTensorLiouville
