import Mathlib

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.SchemesCurvesNs826
open Matrix

variable {ι κ C D : Type} [Group C] [Group D] {n : ℕ+}

theorem core_arithmetic_eq_lem_25064 {φ : C → D}
    (hφ : ∀ P Q : C, P ^ (n : ℕ) = 1 → Q ^ (n : ℕ) = 1 → φ (P * Q) = φ P * φ Q) : φ 1 = 1 :=
  mul_left_cancel ((hφ 1 1 (one_pow _) (one_pow _)).symm.trans (by rw [one_mul, mul_one]))

theorem abs_zmod_eq_lem_8 {φ : C → D}
    (hφ : ∀ P Q : C, P ^ (n : ℕ) = 1 → Q ^ (n : ℕ) = 1 → φ (P * Q) = φ P * φ Q)
    {P : C} (hP : P ^ (n : ℕ) = 1) : ∀ k : ℕ, φ (P ^ k) = φ P ^ k
  | 0 => by rw [pow_zero, pow_zero, core_arithmetic_eq_lem_25064 hφ]
  | k + 1 => by
    rw [pow_succ, pow_succ, hφ _ _ (by rw [← pow_mul, mul_comm, pow_mul, hP, one_pow]) hP, abs_zmod_eq_lem_8 hφ hP k]

theorem matrix_zmod_eq_of_inj_lem [Fintype ι] [DecidableEq ι] [Fintype κ]
    (t : Multiplicative (ι → ZMod n) →* C) (t' : Multiplicative (κ → ZMod n) →* D)
    (ht : ∀ P, P ∈ t.range ↔ P ^ (n : ℕ) = 1)
    (ht' : Function.Injective t') (h_iff_hyp_12 : ∀ P, P ∈ t'.range ↔ P ^ (n : ℕ) = 1) {φ : C → D}
    (hφ : ∀ P Q : C, P ^ (n : ℕ) = 1 → Q ^ (n : ℕ) = 1 → φ (P * Q) = φ P * φ Q) :
    ∃ M : Matrix κ ι (ZMod n), ∀ p,
      φ (t (Multiplicative.ofAdd p)) = t' (Multiplicative.ofAdd (M *ᵥ p)) := by
  have h_step_hyp_50694 : ∀ p, t (Multiplicative.ofAdd p) ^ (n : ℕ) = 1 :=
    fun p => (ht _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩)
  have hex : ∀ p : ι → ZMod n, ∃ q : κ → ZMod n,
      t' (Multiplicative.ofAdd q) = φ (t (Multiplicative.ofAdd p)) := by
    intro p
    obtain ⟨y, hy⟩ := MonoidHom.mem_range.1 ((h_iff_hyp_12 _).2
      ((abs_zmod_eq_lem_8 hφ (h_step_hyp_50694 p) n).symm.trans (by rw [h_step_hyp_50694 p, core_arithmetic_eq_lem_25064 hφ])))
    exact ⟨Multiplicative.toAdd y, hy⟩
  choose g hg using hex
  have matrix_linear_le_lem_250 : ∀ p q, g (p + q) = g p + g q := by
    intro p q
    have h : t' (Multiplicative.ofAdd (g (p + q))) = t' (Multiplicative.ofAdd (g p + g q)) := by
      rw [hg, ofAdd_add, map_mul, hφ _ _ (h_step_hyp_50694 p) (h_step_hyp_50694 q), ofAdd_add, map_mul, hg, hg]
    exact Multiplicative.ofAdd.injective (ht' h)
  refine ⟨LinearMap.toMatrix' (AddMonoidHom.toZModLinearMap (n : ℕ) (AddMonoidHom.mk' g matrix_linear_le_lem_250)),
    fun p => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact (hg p).symm

theorem core_arithmetic_eq_of_matrix_inj_lem {μ : Type} [Fintype μ] (t' : Multiplicative (κ → ZMod n) →* D)
    (ht' : Function.Injective t') {M M' : Matrix κ μ (ZMod n)}
    (h : ∀ p, t' (Multiplicative.ofAdd (M *ᵥ p)) = t' (Multiplicative.ofAdd (M' *ᵥ p))) : M = M' :=
  Matrix.ext_iff_mulVec.2 fun v => Multiplicative.ofAdd.injective (ht' (h v))

end TorsionPoints.P.SchemesCurvesNs826
