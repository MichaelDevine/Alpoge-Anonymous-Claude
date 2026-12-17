module

public import Proofs.Measure.MeasureMatrixSubmoduleIff

@[expose] public section

open Matrix
noncomputable section
namespace aux_sym_4249
universe u
variable {K : Type} [Field K] {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem matrix_eq_lem_40 (t : Matrix μ κ K) : ∃ b : Matrix κ μ K, t * b * t = t := by
  classical
  obtain ⟨g, hg⟩ := t.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨g', hg'⟩ := g.exists_extend
  refine ⟨LinearMap.toMatrix' g', Matrix.toLin'.injective (LinearMap.ext fun x => ?_)⟩
  have h₁ := congrArg Subtype.val (LinearMap.congr_fun hg (t.mulVecLin.rangeRestrict x))
  have h₂ := LinearMap.congr_fun hg' (t.mulVecLin.rangeRestrict x)
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  exact (congrArg t.mulVecLin h₂).trans h₁

theorem aux_lem_18055 [DecidableEq κ] {s : Matrix κ ι K} {t : Matrix μ κ K}
    (h : ∀ x, t *ᵥ x = 0 → ∃ y, s *ᵥ y = x) : ∃ (a : Matrix ι κ K) (b : Matrix κ μ K), s * a + b * t = 1 := by
  obtain ⟨b, hb⟩ := matrix_eq_lem_40 t
  have h₀ : t * (1 - b * t) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hb, sub_self]
  choose a ha using fun j => h (fun i => (1 - b * t : Matrix κ κ K) i j) (funext fun m => congrFun₂ h₀ m j)
  refine ⟨Matrix.of fun i j => a j i, b, eq_sub_iff_add_eq.1 ?_⟩
  ext i j
  exact congrFun (ha j) i

namespace AuxStruct26.Sub
variable {M : AuxStruct26.{u} K}

theorem eq_of_matrix_lem_789 {s : Matrix κ ι K} {t : Matrix μ κ K} (h₀ : t * s = 0)
    (h : ∀ x, t *ᵥ x = 0 → ∃ y, s *ᵥ y = x) : aux_sym_254 t (⊥ : M.Sub μ) = map s ⊤ := by
  classical
  obtain ⟨a, b, hab⟩ := aux_lem_18055 h
  refine le_antisymm (fun x hx => ?_) ?_
  · have hx' : aux_sym_47 M.W t x = 0 := hx
    have := aux_sym_324 (R := K) x
    rw [← hab, aux_eq_lem_4112, aux_sym_10662, aux_sym_10662, hx', map_zero, add_zero] at this
    exact ⟨_, trivial, this⟩
  · rintro _ ⟨y, -, rfl⟩
    change aux_sym_47 M.W t (aux_sym_47 M.W s y) = 0
    rw [aux_sym_2966, h₀, aux_sym_2933]

theorem eq_of_matrix_lem_5 {t : Matrix μ κ K} (h : ∀ x, t *ᵥ x = 0 → x = 0) : aux_sym_254 t (⊥ : M.Sub μ) = ⊥ := by
  rw [eq_of_matrix_lem_789 (s := (0 : Matrix κ Unit K)) (Matrix.mul_zero t) fun x hx => ⟨0, by simp [h x hx]⟩,
    matrix_eq_lem_244]

theorem eq_of_matrix_lem {s : Matrix κ ι K} (h : Function.Surjective s.mulVec) : map s (⊤ : M.Sub ι) = ⊤ := by
  rw [← eq_of_matrix_lem_789 (t := (0 : Matrix Unit κ K)) (Matrix.zero_mul s) fun x _ => h x, matrix_eq_lem]

end AuxStruct26.Sub
end aux_sym_4249
