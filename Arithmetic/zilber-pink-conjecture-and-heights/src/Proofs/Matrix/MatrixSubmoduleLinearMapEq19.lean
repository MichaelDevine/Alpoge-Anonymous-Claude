module

public import Proofs.Measure.MeasureMatrixSubmoduleIff2

@[expose] public section

open Matrix
noncomputable section
namespace aux_sym_4249
universe u
variable {K : Type} [Field K] {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

private lemma eq_of_matrix_lem_697 {m n : Type} [Fintype n] {A B : Matrix m n K}
    (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B := by
  classical
  exact Matrix.ext_of_mulVec_single fun i => h _

theorem matrix_eq_lem_40 (t : Matrix μ κ K) : ∃ b : Matrix κ μ K, t * b * t = t := by
  classical
  set f := Matrix.mulVecLin t
  obtain ⟨g₁, hg₁⟩ :=
    f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g₂, hg₂⟩ :=
    f.range.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  refine ⟨LinearMap.toMatrix' (g₁ ∘ₗ g₂), eq_of_matrix_lem_697 fun x => ?_⟩
  have e : g₂ (f x) = f.rangeRestrict x := LinearMap.congr_fun hg₂ (f.rangeRestrict x)
  simp [← Matrix.mulVec_mulVec]
  exact e ▸ congrArg Subtype.val (LinearMap.congr_fun hg₁ _)

theorem aux_lem_18055 [DecidableEq κ] {s : Matrix κ ι K} {t : Matrix μ κ K}
    (h : ∀ x, t *ᵥ x = 0 → ∃ y, s *ᵥ y = x) :
    ∃ (a : Matrix ι κ K) (b : Matrix κ μ K), s * a + b * t = 1 := by
  obtain ⟨a, ha⟩ := matrix_eq_lem_40 s
  obtain ⟨b, hb⟩ := matrix_eq_lem_40 t
  refine ⟨a * (1 - b * t), b, eq_sub_iff_add_eq.mp (eq_of_matrix_lem_697 fun x => ?_)⟩
  obtain ⟨y, hy⟩ := h ((1 - b * t) *ᵥ x) (by
    simp [Matrix.mulVec_mulVec, Matrix.mul_sub, ← Matrix.mul_assoc, hb])
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hy]
  simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ha]

namespace AuxStruct26.Sub
variable {M : AuxStruct26.{u} K}

theorem eq_of_matrix_lem_789 {s : Matrix κ ι K} {t : Matrix μ κ K} (h₀ : t * s = 0)
    (h : ∀ x, t *ᵥ x = 0 → ∃ y, s *ᵥ y = x) : aux_sym_254 t (⊥ : M.Sub μ) = map s ⊤ := by
  classical
  obtain ⟨a, b, hab⟩ := aux_lem_18055 h
  ext x
  simp
  refine ⟨fun hx => ⟨aux_sym_47 M.W a x, ?_⟩, by rintro ⟨y, rfl⟩; rw [aux_sym_2966, h₀, aux_sym_2933]⟩
  rw [aux_sym_2966, eq_sub_of_add_eq hab, eq_of_matrix_lem_242, aux_sym_324, aux_sym_10662, hx, map_zero, sub_zero]

theorem eq_of_matrix_lem_5 {t : Matrix μ κ K} (h : ∀ x, t *ᵥ x = 0 → x = 0) :
    aux_sym_254 t (⊥ : M.Sub μ) = ⊥ := by
  rw [eq_of_matrix_lem_789 (s := (0 : Matrix κ κ K)) (Matrix.mul_zero t)
    fun x hx => ⟨0, by rw [h x hx, Matrix.zero_mulVec]⟩, matrix_eq_lem_244]

theorem eq_of_matrix_lem {s : Matrix κ ι K} (h : Function.Surjective s.mulVec) :
    map s (⊤ : M.Sub ι) = ⊤ := by
  rw [← eq_of_matrix_lem_789 (t := (0 : Matrix κ κ K)) (Matrix.zero_mul s) fun x _ => h x,
    matrix_eq_lem]

end AuxStruct26.Sub
end aux_sym_4249
