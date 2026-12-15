import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372ToC
import Proofs.MatrixLinear.MatrixLinearNs2372TensorLiouville4
import Proofs.MatrixLinear.MatrixLinearNs2372WittSubspace798
import Proofs.CoreArithmetic.CoreArithmeticNs3592MatrixEq460

noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1542
open Matrix Complex MatrixLinearNs2372.CoreArithmeticNs3592
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem submodule_abs_eq_lem_20 {𝔩 : Lie g} (h : IsMatrixMatrixEqZeroPred2 𝔩) {Y : AbelianHeightsNs14 g ℝ} (hY : Y ∈ matrixLinearDef_666 𝔩) : PolynomialRingsNs660 Y := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have matrix_eq_zero_lem_168 : (J (Fin g) ℚ).map (Rat.cast : ℚ → ℝ) = J (Fin g) ℝ := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, one_apply, apply_ite]
    have h0 : (Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A).map (Rat.castHom ℝ) = 0 := by
      rw [h A hA]; simp
    rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map] at h0
    unfold PolynomialRingsNs660
    simpa [matrix_eq_zero_lem_168, toR] using h0
  | zero => simp [PolynomialRingsNs660]
  | add x y _ _ hx hy =>
    unfold PolynomialRingsNs660 at *
    rw [transpose_add, add_mul, mul_add]
    calc xᵀ * J (Fin g) ℝ + yᵀ * J (Fin g) ℝ + (J (Fin g) ℝ * x + J (Fin g) ℝ * y)
        = (xᵀ * J (Fin g) ℝ + J (Fin g) ℝ * x) + (yᵀ * J (Fin g) ℝ + J (Fin g) ℝ * y) := by abel
      _ = 0 := by rw [hx, hy, add_zero]
  | smul c x _ hx =>
    unfold PolynomialRingsNs660 at *
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, hx, smul_zero]

theorem matrix_linear_mem_lem_948 {𝔩 : Lie g} {τ : ArtinGaloisNs1088 g} (h : ArtinGaloisNs1668 𝔩 τ) {Y : AbelianHeightsNs14 g ℝ} (hY : Y ∈ matrixLinearDef_666 𝔩) :
    artinGaloisDef_132 τ * Y - Y * artinGaloisDef_132 τ ∈ matrixLinearDef_666 𝔩 := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact h.2.2 A hA
  | zero => simp
  | add x y _ _ hx hy =>
    have : artinGaloisDef_132 τ * (x + y) - (x + y) * artinGaloisDef_132 τ = (artinGaloisDef_132 τ * x - x * artinGaloisDef_132 τ) + (artinGaloisDef_132 τ * y - y * artinGaloisDef_132 τ) := by
      rw [mul_add, add_mul]; abel
    rw [this]; exact add_mem hx hy
  | smul c x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]; exact Submodule.smul_mem _ c hx

theorem matrix_linear_eq_lem_1138 (c : ℝ) (A : AbelianHeightsNs14 g ℝ) : toC (c • A) = (c : ℂ) • toC A := by
  ext i j; simp [toC]

theorem matrix_linear_eq_lem_11798 (A : AbelianHeightsNs14 g ℝ) (M : AbelianHeightsNs14 g ℂ) :
    (toC A * M).map (starRingEnd ℂ) = toC A * M.map (starRingEnd ℂ) := by
  rw [Matrix.map_mul, core_arithmetic_eq_lem_7464]

theorem matrix_linear_eq_lem_1790 (A : AbelianHeightsNs14 g ℝ) (M : AbelianHeightsNs14 g ℂ) :
    (M * toC A).map (starRingEnd ℂ) = M.map (starRingEnd ℂ) * toC A := by
  rw [Matrix.map_mul, core_arithmetic_eq_lem_7464]

theorem core_arithmetic_eq_of_matrix_lem_710 (c : ℂ) (M : AbelianHeightsNs14 g ℂ) :
    (c • M).map (starRingEnd ℂ) = (starRingEnd ℂ c) • M.map (starRingEnd ℂ) := by
  ext i j; simp

theorem core_arithmetic_eq_zero_lem_156 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) (s : ArtinGaloisNs1088 g) : matrixLinearDef_416 τ s ∈ norm_sum_le_lem τ := by
  have e1 := matrix_mem_lem_240 h s
  have e2 := matrix_eq_lem_1914 h s
  have matrix_linear_eq_lem_9940 := congrArg (fun M : AbelianHeightsNs14 g ℂ => M.map (starRingEnd ℂ)) e1
  have matrix_linear_eq_lem_662 := congrArg (fun M : AbelianHeightsNs14 g ℂ => M.map (starRingEnd ℂ)) e2
  simp only [matrix_linear_eq_lem_11798, matrix_linear_eq_lem_1790, core_arithmetic_eq_of_matrix_lem_710, map_neg, conj_I, neg_neg] at matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662
  simp only [norm_sum_le_lem, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply]
  apply matrix_inj_eq_lem_20
  rw [core_arithmetic_eq_lem_2430, matrix_eq_lem_460, matrix_eq_lem_460, core_arithmetic_eq_lem_12742, mul_add, add_mul, e1, matrix_linear_eq_lem_9940, e2, matrix_linear_eq_lem_662]
  have : (toC (0 : AbelianHeightsNs14 g ℝ)) = 0 := by ext i j; simp [toC]
  rw [this]
  module

theorem abelian_heights_eq_lem_1064 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) (s : ArtinGaloisNs1088 g) :
    IsMvpolyPolyMvpolyLePred2 τ s = toC ((1 / 2 : ℝ) • matrixLinearDef_416 τ s) + I • toC ((1 / 2 : ℝ) • (artinGaloisDef_132 τ * matrixLinearDef_416 τ s)) := by
  have e1 := matrix_mem_lem_240 h s
  have matrix_linear_eq_lem_9940 := congrArg (fun M : AbelianHeightsNs14 g ℂ => M.map (starRingEnd ℂ)) e1
  simp only [matrix_linear_eq_lem_11798, core_arithmetic_eq_of_matrix_lem_710, map_neg, conj_I, neg_neg] at matrix_linear_eq_lem_9940
  rw [matrix_linear_eq_lem_1138, matrix_linear_eq_lem_1138, matrix_eq_lem_460, core_arithmetic_eq_lem_12742, mul_add, e1, matrix_linear_eq_lem_9940]
  push_cast
  match_scalars <;> ring_nf <;> simp only [I_sq] <;> ring


theorem matrix_linear_mem_lem_344 {𝔩 : Lie g} {τ : ArtinGaloisNs1088 g} (h : ArtinGaloisNs1668 𝔩 τ) {Y : AbelianHeightsNs14 g ℝ} (hY : Y ∈ matrixLinearDef_666 𝔩)
    (hA : Y ∈ norm_sum_le_lem τ) : artinGaloisDef_132 τ * Y ∈ matrixLinearDef_666 𝔩 := by
  have hz : artinGaloisDef_132 τ * Y + Y * artinGaloisDef_132 τ = 0 := by
    simpa [norm_sum_le_lem, LinearMap.mem_ker] using hA
  have e : artinGaloisDef_132 τ * Y = (1 / 2 : ℝ) • (artinGaloisDef_132 τ * Y - Y * artinGaloisDef_132 τ) := by
    rw [eq_neg_of_add_eq_zero_right hz]; module
  rw [e]; exact Submodule.smul_mem _ _ (matrix_linear_mem_lem_948 h hY)

theorem matrix_linear_iff_lem_1274 {𝔩 : Lie g} {τ : ArtinGaloisNs1088 g} (h : ArtinGaloisNs1668 𝔩 τ) (s : ArtinGaloisNs1088 g) :
    IsMvpolyPolyMvpolyLePred2 τ s ∈ core_arithmetic_le_lem 𝔩 ↔ matrixLinearDef_416 τ s ∈ matrixLinearDef_666 𝔩 := by
  rw [abelian_heights_eq_lem_1064 h.1 s, ((artin_galois_eq_lem_5302 g).2.2 𝔩).1]
  constructor
  · rintro ⟨h1, -⟩
    have h2 := Submodule.smul_mem (matrixLinearDef_666 𝔩) (2 : ℝ) h1
    rwa [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] at h2
  · intro hY
    exact ⟨Submodule.smul_mem _ _ hY,
      Submodule.smul_mem _ _ (matrix_linear_mem_lem_344 h hY (core_arithmetic_eq_zero_lem_156 h.1 s))⟩

def submoduleDef_164 (𝔩 : Lie g) (τ : ArtinGaloisNs1088 g) : Submodule ℂ (ArtinGaloisNs1088 g) where
  carrier := {s | s.IsSymm ∧ IsMvpolyPolyMvpolyLePred2 τ s ∈ core_arithmetic_le_lem 𝔩}
  add_mem' := by
    rintro s t ⟨hs, hs'⟩ ⟨ht, ht'⟩
    exact ⟨hs.add ht, by rw [matrix_eq_lem_66]; exact add_mem hs' ht'⟩
  zero_mem' := ⟨isSymm_zero, by simp [IsMvpolyPolyMvpolyLePred2]⟩
  smul_mem' := by
    rintro c s ⟨hs, hs'⟩
    exact ⟨hs.smul c, by rw [matrix_eq_lem_1138]; exact Submodule.smul_mem _ c hs'⟩

theorem submodule_eq_lem_334 (𝔩 : Lie g) (τ : ArtinGaloisNs1088 g) : slice 𝔩 τ = submoduleDef_164 𝔩 τ :=
  Submodule.span_eq (submoduleDef_164 𝔩 τ)

theorem matrix_linear_eq_lem_6628 (τ s : ArtinGaloisNs1088 g) (c : ℝ) : matrixLinearDef_416 τ ((c : ℂ) • s) = c • matrixLinearDef_416 τ s := by
  unfold matrixLinearDef_416
  rw [matrix_eq_lem_1138]
  ext i j
  simp
  ring

theorem matrix_linear_mem_lem_2260 (τ s t : ArtinGaloisNs1088 g) : matrixLinearDef_416 τ (s + t) = matrixLinearDef_416 τ s + matrixLinearDef_416 τ t := by
  ext i j
  simp [matrixLinearDef_416, matrix_eq_lem_66]
  ring

theorem matrix_linear_eq_lem_2612 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) {s t : ArtinGaloisNs1088 g} (hst : matrixLinearDef_416 τ s = matrixLinearDef_416 τ t) :
    s = t := by
  have e := supp_sum_mem_lem_38 τ s
  rw [hst, supp_sum_mem_lem_38 τ t] at e
  have hy : IsUnit ((τ.map im).map ofReal) := by
    exact h.2.isUnit.map
      (Complex.ofRealHom.mapMatrix : Matrix (Fin g) (Fin g) ℝ →+* Matrix (Fin g) (Fin g) ℂ)
  have e2 := smul_right_injective (ArtinGaloisNs1088 g) (by norm_num : (4 : ℂ) ≠ 0) e
  exact (hy.mul_left_cancel (hy.mul_right_cancel e2)).symm

theorem finrank_eq_lem_138 {𝔩 : Lie g} {τ : ArtinGaloisNs1088 g} (h : ArtinGaloisNs1668 𝔩 τ)
    (hex : ∀ Y ∈ norm_sum_le_lem τ, PolynomialRingsNs660 Y → ∃ s : ArtinGaloisNs1088 g, s.IsSymm ∧ matrixLinearDef_416 τ s = Y) :
    Module.finrank ℝ ↥(matrixLinearDef_666 𝔩 ⊓ norm_sum_le_lem τ) = 2 * Module.finrank ℂ ↥(submoduleDef_164 𝔩 τ) := by
  rw [← finrank_real_of_complex]
  let f : ↥(submoduleDef_164 𝔩 τ) →ₗ[ℝ] ↥(matrixLinearDef_666 𝔩 ⊓ norm_sum_le_lem τ) :=
    { toFun := fun s => ⟨matrixLinearDef_416 τ s.1, (matrix_linear_iff_lem_1274 h s.1).1 s.2.2, core_arithmetic_eq_zero_lem_156 h.1 s.1⟩
      map_add' := fun s t => Subtype.ext (matrix_linear_mem_lem_2260 τ s.1 t.1)
      map_smul' := fun c s => Subtype.ext (matrix_linear_eq_lem_6628 τ s.1 c) }
  have hf : Function.Bijective f := by
    refine ⟨fun s t hst => Subtype.ext (matrix_linear_eq_lem_2612 h.1 (congrArg Subtype.val hst)), ?_⟩
    rintro ⟨Y, h_le_hyp_11368, h_mem_hyp_2592⟩
    obtain ⟨s, hs, rfl⟩ := hex Y h_mem_hyp_2592 (submodule_abs_eq_lem_20 h.2.1 h_le_hyp_11368)
    exact ⟨⟨s, hs, (matrix_linear_iff_lem_1274 h s).2 h_le_hyp_11368⟩, rfl⟩
  exact (LinearEquiv.ofBijective f hf).finrank_eq.symm

theorem finrank_iff_lem_14 {τ₀ : ArtinGaloisNs1088 g} (𝔩 : Lie g) (h : ArtinGaloisNs1668 𝔩 τ₀)
    (hex : ∀ Y ∈ norm_sum_le_lem τ₀, PolynomialRingsNs660 Y → ∃ s : ArtinGaloisNs1088 g, s.IsSymm ∧ matrixLinearDef_416 τ₀ s = Y) :
    (∀ s, s ∈ slice 𝔩 τ₀ ↔ s.IsSymm ∧ matrixLinearDef_416 τ₀ s ∈ matrixLinearDef_666 𝔩) ∧
    (∀ s, s ∈ slice 𝔩 τ₀ ↔ s.IsSymm ∧ IsMvpolyPolyMvpolyLePred2 τ₀ s ∈ core_arithmetic_le_lem 𝔩) ∧
    Module.finrank ℂ (slice 𝔩 τ₀) = finrankDef_12 𝔩 τ₀ ∧
      Module.finrank ℝ ↥(matrixLinearDef_666 𝔩 ⊓ norm_sum_le_lem τ₀) = 2 * finrankDef_12 𝔩 τ₀ := by
  have hr := finrank_eq_lem_138 h hex
  refine ⟨fun s => ?_, fun s => ?_, ?_, ?_⟩
  · rw [submodule_eq_lem_334]; exact and_congr_right fun _ => matrix_linear_iff_lem_1274 h s
  · rw [submodule_eq_lem_334]; exact Iff.rfl
  · rw [submodule_eq_lem_334]; unfold finrankDef_12; omega
  · unfold finrankDef_12; omega

end MatrixLinearNs2372.MatrixLinearNs1542
