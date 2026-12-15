import Proofs.PolynomialRings.AMatrixLinear134
import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54

noncomputable section
namespace Arithmetic2.A
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70

namespace WittSubspaceGenNs2

section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem supp_sum_mem_lem_24 (ω : ι → ℝ) (a : CombinatoricsGraphNs4 dep) :
    deg_ne_lem p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * val_iff_lem_160 p v) := by
  simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

end gen

section witt_subspace_mem_lem_504
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem witt_subspace_mem_lem_504 {Q : CoreArithmeticNs16 K (matrixLinearDef_134 r m)} (ω : ArtinGaloisFramesNs r → ℝ) (hω : ∀ x, 0 ≤ ω x) {A B : ℝ}
    (h1 : Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K (wittSubspaceDef_564 {ArtinGaloisFramesNs.absDef_20}) A)
    (h2 : Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K (wittSubspaceDef_564 {ArtinGaloisFramesNs.matrix_linear_eq_lem_4104}) A)
    (h3 : Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K (wittSubspaceDef_564 {ArtinGaloisFramesNs.polynomial_rings_exists_lem_10}) B)
    (h4 : Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K (wittSubspaceDef_564 {ArtinGaloisFramesNs.artinGaloisDef_44}) B)
    (h5 : Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K (wittSubspaceDef_564 ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104, ArtinGaloisFramesNs.polynomial_rings_exists_lem_10, ArtinGaloisFramesNs.artinGaloisDef_44}ᶜ)) 0) :
    Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K ω (ω ArtinGaloisFramesNs.absDef_20 * A + ω ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 * A + ω ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 * B + ω ArtinGaloisFramesNs.artinGaloisDef_44 * B) := by
  classical
  have hS : 0 ≤ ∑ y, ω y := Finset.sum_nonneg fun y _ => hω y
  have hle : ∀ x, ω x ≤ ω ArtinGaloisFramesNs.absDef_20 * wittSubspaceDef_564 {ArtinGaloisFramesNs.absDef_20} x + ω ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 * wittSubspaceDef_564 {ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} x + ω ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 * wittSubspaceDef_564
      {ArtinGaloisFramesNs.polynomial_rings_exists_lem_10} x +
      ω ArtinGaloisFramesNs.artinGaloisDef_44 * wittSubspaceDef_564 {ArtinGaloisFramesNs.artinGaloisDef_44} x + (∑ y, ω y) * wittSubspaceDef_564 ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104, ArtinGaloisFramesNs.polynomial_rings_exists_lem_10, ArtinGaloisFramesNs.artinGaloisDef_44}ᶜ) x := by
    intro x
    have n1 := mul_nonneg (hω ArtinGaloisFramesNs.absDef_20) (WittSubspaceNs372.core_arithmetic_ne_zero_lem_34 {ArtinGaloisFramesNs.absDef_20} x)
    have polynomial_rings_not_lem_24 := mul_nonneg (hω ArtinGaloisFramesNs.matrix_linear_eq_lem_4104) (WittSubspaceNs372.core_arithmetic_ne_zero_lem_34 {ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} x)
    have convexMeasureDef_106 := mul_nonneg (hω ArtinGaloisFramesNs.polynomial_rings_exists_lem_10) (WittSubspaceNs372.core_arithmetic_ne_zero_lem_34 {ArtinGaloisFramesNs.polynomial_rings_exists_lem_10} x)
    have polynomial_rings_le_lem_1608 := mul_nonneg (hω ArtinGaloisFramesNs.artinGaloisDef_44) (WittSubspaceNs372.core_arithmetic_ne_zero_lem_34 {ArtinGaloisFramesNs.artinGaloisDef_44} x)
    have polynomial_rings_le_lem_1756 := mul_nonneg hS (WittSubspaceNs372.core_arithmetic_ne_zero_lem_34 ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104, ArtinGaloisFramesNs.polynomial_rings_exists_lem_10, ArtinGaloisFramesNs.artinGaloisDef_44}ᶜ) x)
    by_cases hx : x ∈ ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104, ArtinGaloisFramesNs.polynomial_rings_exists_lem_10, ArtinGaloisFramesNs.artinGaloisDef_44} : Finset (ArtinGaloisFramesNs r))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · have : wittSubspaceDef_564 {ArtinGaloisFramesNs.absDef_20} (ArtinGaloisFramesNs.absDef_20 : ArtinGaloisFramesNs r) = 1 := by simp [wittSubspaceDef_564]
        rw [this] at n1 ⊢; linarith
      · have : wittSubspaceDef_564 {ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} (ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 : ArtinGaloisFramesNs r) = 1 := by simp [wittSubspaceDef_564]
        rw [this] at polynomial_rings_not_lem_24 ⊢; linarith
      · have : wittSubspaceDef_564 {ArtinGaloisFramesNs.polynomial_rings_exists_lem_10} (ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 : ArtinGaloisFramesNs r) = 1 := by simp [wittSubspaceDef_564]
        rw [this] at convexMeasureDef_106 ⊢; linarith
      · have : wittSubspaceDef_564 {ArtinGaloisFramesNs.artinGaloisDef_44} (ArtinGaloisFramesNs.artinGaloisDef_44 : ArtinGaloisFramesNs r) = 1 := by simp [wittSubspaceDef_564]
        rw [this] at polynomial_rings_le_lem_1608 ⊢; linarith
    · have : wittSubspaceDef_564 ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104, ArtinGaloisFramesNs.polynomial_rings_exists_lem_10, ArtinGaloisFramesNs.artinGaloisDef_44}ᶜ) x = 1 := by
        show (if x ∈ ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104, ArtinGaloisFramesNs.polynomial_rings_exists_lem_10, ArtinGaloisFramesNs.artinGaloisDef_44}ᶜ : Finset (ArtinGaloisFramesNs r)) then (1 : ℝ) else 0) = 1
        exact if_pos (Finset.mem_compl.2 hx)
      rw [this] at polynomial_rings_le_lem_1756 ⊢
      have := Finset.single_le_sum (fun y _ => hω y) (Finset.mem_univ x)
      linarith
  refine supp_iff_lem_50.2 fun a ha => ?_
  have e : deg_ne_lem p (fun x => ω ArtinGaloisFramesNs.absDef_20 * wittSubspaceDef_564 {ArtinGaloisFramesNs.absDef_20} x + ω ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 * wittSubspaceDef_564 {ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} x + ω ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 * wittSubspaceDef_564
      {ArtinGaloisFramesNs.polynomial_rings_exists_lem_10} x +
      ω ArtinGaloisFramesNs.artinGaloisDef_44 * wittSubspaceDef_564 {ArtinGaloisFramesNs.artinGaloisDef_44} x + (∑ y, ω y) * wittSubspaceDef_564 ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104, ArtinGaloisFramesNs.polynomial_rings_exists_lem_10, ArtinGaloisFramesNs.artinGaloisDef_44}ᶜ) x) a =
      ω ArtinGaloisFramesNs.absDef_20 * deg_ne_lem p (wittSubspaceDef_564 {ArtinGaloisFramesNs.absDef_20}) a + ω ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 * deg_ne_lem p (wittSubspaceDef_564 {ArtinGaloisFramesNs.matrix_linear_eq_lem_4104}) a + ω ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 * deg_ne_lem p
          (wittSubspaceDef_564 {ArtinGaloisFramesNs.polynomial_rings_exists_lem_10}) a +
      ω ArtinGaloisFramesNs.artinGaloisDef_44 * deg_ne_lem p (wittSubspaceDef_564 {ArtinGaloisFramesNs.artinGaloisDef_44}) a + (∑ y, ω y) * deg_ne_lem p
          (wittSubspaceDef_564 ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104, ArtinGaloisFramesNs.polynomial_rings_exists_lem_10, ArtinGaloisFramesNs.artinGaloisDef_44}ᶜ)) a := by
    simp only [supp_sum_mem_lem_24, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have linear_recurrence_eq_lem_486 := mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 h1 a ha) (hω ArtinGaloisFramesNs.absDef_20)
  have linear_recurrence_eq_lem_500 := mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 h2 a ha) (hω ArtinGaloisFramesNs.matrix_linear_eq_lem_4104)
  have linear_recurrence_eq_lem_320 := mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 h3 a ha) (hω ArtinGaloisFramesNs.polynomial_rings_exists_lem_10)
  have linear_recurrence_eq_lem_844 := mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 h4 a ha) (hω ArtinGaloisFramesNs.artinGaloisDef_44)
  have linear_recurrence_eq_lem_372 := mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 h5 a ha) hS
  have := sum_le_lem_1482 (p := p) hle a
  rw [e] at this
  linarith

end witt_subspace_mem_lem_504

end WittSubspaceGenNs2

end Arithmetic2.A
