import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372ToC
import Proofs.MatrixLinear.MatrixLinearNs2372TensorLiouville4
import Proofs.MatrixLinear.MatrixLinearNs2372WittSubspace798
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearIff
import Proofs.MatrixLinear.MatrixLinearNs2372AlgebraMatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs2372SubmoduleAbsEq
set_option autoImplicit false

namespace MatrixLinearNs2372

open Matrix Complex Polynomial

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma matrix_linear_mem_lem_2136 {𝔩 : Lie g} {τ : ArtinGaloisNs1088 g} (h : ArtinGaloisNs1668 𝔩 τ) {Y : AbelianHeightsNs14 g ℝ}
    (hY : Y ∈ matrixLinearDef_666 𝔩) : artinGaloisDef_132 τ * Y - Y * artinGaloisDef_132 τ ∈ matrixLinearDef_666 𝔩 := by
  unfold matrixLinearDef_666 submoduleDef_216 at hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact h.2.2 A hA
  | zero => simp
  | add x y _ _ hx hy =>
    convert add_mem hx hy using 1
    noncomm_ring
  | smul c x _ hx =>
    convert Submodule.smul_mem _ c hx using 1
    rw [smul_sub, mul_smul_comm, smul_mul_assoc]

private lemma submodule_abs_eq_lem_12 {𝔩 : Lie g} (h : IsMatrixMatrixEqZeroPred2 𝔩) {Y : AbelianHeightsNs14 g ℝ} (hY : Y ∈ matrixLinearDef_666 𝔩) : PolynomialRingsNs660 Y := by
  unfold matrixLinearDef_666 submoduleDef_216 at hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have hA' := congrArg (Rat.castHom ℝ).mapMatrix (h A hA)
    rw [map_add, map_mul, map_mul, map_zero] at hA'
    have matrix_eq_zero_lem_168 : (J (Fin g) ℚ).map (Rat.cast : ℚ → ℝ) = J (Fin g) ℝ := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, one_apply, apply_ite]
    unfold PolynomialRingsNs660
    simpa [RingHom.mapMatrix_apply, Matrix.transpose_map, matrix_eq_zero_lem_168] using hA'
  | zero => simp [PolynomialRingsNs660]
  | add x y _ _ hx hy =>
    unfold PolynomialRingsNs660 at *
    rw [transpose_add, add_mul, mul_add]
    calc _ = (xᵀ * J (Fin g) ℝ + J (Fin g) ℝ * x) + (yᵀ * J (Fin g) ℝ + J (Fin g) ℝ * y) := by abel
      _ = 0 := by rw [hx, hy, add_zero]
  | smul c x _ hx =>
    unfold PolynomialRingsNs660 at *
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, hx, smul_zero]

private lemma matrix_eq_lem_2634 {S : Matrix (Fin g) (Fin g) ℝ} (h : PolynomialRingsNs660 (witt_subspace_exists_lem_2 S)) : S.IsSymm := by
  unfold PolynomialRingsNs660 witt_subspace_exists_lem_2 at h
  simp only [Matrix.J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add] at h
  have h' := congrArg Matrix.toBlocks₂₂ h
  have h0 : toBlocks₂₂ (0 : AbelianHeightsNs14 g ℝ) = 0 := by ext; simp [toBlocks₂₂]
  simp [h0] at h'
  exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg, add_comm] using h')).symm

private lemma matrix_eq_zero_lem_180 (S : Matrix (Fin g) (Fin g) ℝ) : witt_subspace_exists_lem_2 S * witt_subspace_exists_lem_2 S = 0 := by
  simp [witt_subspace_exists_lem_2, fromBlocks_multiply]

private lemma matrix_linear_eq_of_matrix_lem_582 (τ : ArtinGaloisNs1088 g) (S : Matrix (Fin g) (Fin g) ℝ) (a : ℝ) :
    artinGaloisDef_132 (τ + (a : ℂ) • S.map ofReal) =
      artinGaloisDef_132 τ + a • (witt_subspace_exists_lem_2 S * artinGaloisDef_132 τ - artinGaloisDef_132 τ * witt_subspace_exists_lem_2 S) - a ^ 2 • (witt_subspace_exists_lem_2 S * artinGaloisDef_132 τ * witt_subspace_exists_lem_2 S) := by
  have core_arithmetic_eq_of_has_deriv_lem_2 : (τ + (a : ℂ) • S.map ofReal).map re = τ.map re + a • S := by ext i j; simp
  have core_arithmetic_eq_of_has_deriv_lem : (τ + (a : ℂ) • S.map ofReal).map im = τ.map im := by ext i j; simp
  simp only [artinGaloisDef_132, witt_subspace_exists_lem_2, core_arithmetic_eq_of_has_deriv_lem_2, core_arithmetic_eq_of_has_deriv_lem, fromBlocks_multiply, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  generalize τ.map re = x
  generalize (τ.map im)⁻¹ = w
  generalize τ.map im = y
  rw [fromBlocks_inj]
  simp only [zero_mul, mul_zero, zero_add, add_zero, neg_zero, smul_zero, neg_add_rev,
    add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_neg, smul_add, smul_neg, smul_smul, mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | module

private lemma det_mem_of_submodule_lem {W : Submodule ℂ (ArtinGaloisNs1088 g)} (w S c : ArtinGaloisNs1088 g)
    (h : ∀ a : ℝ, (w + (a : ℂ) • S).adjugate - (w + (a : ℂ) • S).det • c ∈ W) (z : ℂ) :
    (w + z • S).adjugate - (w + z • S).det • c ∈ W := by
  let M : Matrix (Fin g) (Fin g) ℂ[X] := w.map C + (X : ℂ[X]) • S.map C
  let F : Matrix (Fin g) (Fin g) ℂ[X] := M.adjugate - M.det • c.map C
  have hF : ∀ t : ℂ, F.map (eval t) = (w + t • S).adjugate - (w + t • S).det • c := by
    intro t
    have hM : (evalRingHom t).mapMatrix M = w + t • S := by ext i j; simp [M]; ring
    have h1 := (evalRingHom t).map_adjugate M
    have h2 := (evalRingHom t).map_det M
    rw [hM] at h1 h2
    ext i j
    have h3 := congrFun (congrFun h1 i) j
    simp only [RingHom.mapMatrix_apply, map_apply, coe_evalRingHom] at h3 h2
    simp [F, h3, h2]
  rw [← hF, ← Submodule.Quotient.mk_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  let ψ : ArtinGaloisNs1088 g →ₗ[ℂ] ℂ := φ ∘ₗ W.mkQ
  have hψ : ∀ N : ArtinGaloisNs1088 g, ψ N = ∑ i, ∑ j, N i j * ψ (single i j 1) := by
    intro N
    conv_lhs => rw [matrix_eq_sum_single N]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
  let p : ℂ[X] := ∑ i, ∑ j, F i j * C (ψ (single i j 1))
  have hp : ∀ t, eval t p = ψ (F.map (eval t)) := by
    intro t
    rw [hψ]
    simp only [p, eval_finsetSum, eval_mul, eval_C, map_apply]
  have hp0 : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective ofReal_injective)
    rintro _ ⟨a, rfl⟩
    change eval (a : ℂ) p = 0
    rw [hp, hF]
    simp only [ψ, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero W).mpr (h a), map_zero]
  have hz := hp z
  rw [hp0, eval_zero] at hz
  exact hz.symm

theorem matrix_linear_mem_lem_2286 : ArtinGaloisNs1378 := by
  intro g 𝔩 τ S hN hn z hz
  have hτ : τ ∈ absDef_314 g := hN.1
  have hS : S.IsSymm := matrix_eq_lem_2634 (submodule_abs_eq_lem_12 hN.2.1 hn)
  have h1 : witt_subspace_exists_lem_2 S * artinGaloisDef_132 τ - artinGaloisDef_132 τ * witt_subspace_exists_lem_2 S ∈ matrixLinearDef_666 𝔩 := by
    have h := neg_mem (matrix_linear_mem_lem_2136 hN hn)
    rwa [neg_sub] at h
  have h2 : witt_subspace_exists_lem_2 S * artinGaloisDef_132 τ * witt_subspace_exists_lem_2 S ∈ matrixLinearDef_666 𝔩 := by
    have h3 := ((artin_galois_eq_lem_5302 g).2.2 𝔩).2.2.1 _ hn _ h1
    have hnn := matrix_eq_zero_lem_180 S
    have e : artinGaloisDef_132 τ * witt_subspace_exists_lem_2 S * witt_subspace_exists_lem_2 S = 0 := by rw [mul_assoc, hnn, mul_zero]
    have h4 : witt_subspace_exists_lem_2 S * artinGaloisDef_132 τ * witt_subspace_exists_lem_2 S = (-(1 / 2 : ℝ)) • (witt_subspace_exists_lem_2 S * (witt_subspace_exists_lem_2 S * artinGaloisDef_132 τ - artinGaloisDef_132 τ * witt_subspace_exists_lem_2 S) -
        (witt_subspace_exists_lem_2 S * artinGaloisDef_132 τ - artinGaloisDef_132 τ * witt_subspace_exists_lem_2 S) * witt_subspace_exists_lem_2 S) := by
      simp only [mul_sub, sub_mul, ← mul_assoc, hnn, zero_mul, e]
      module
    rw [h4]
    exact Submodule.smul_mem _ _ h3
  have h_eq_hyp_6764 : ∀ a : ℝ, τ + (a : ℂ) • S.map ofReal ∈ submoduleAbsDef 𝔩 τ := by
    intro a
    have core_arithmetic_eq_of_has_deriv_lem : (τ + (a : ℂ) • S.map ofReal).map im = τ.map im := by ext i j; simp
    refine ⟨⟨hτ.1.add ((hS.map _).smul _), core_arithmetic_eq_of_has_deriv_lem ▸ hτ.2⟩, ?_⟩
    rw [matrix_linear_eq_of_matrix_lem_582]
    have e : artinGaloisDef_132 τ + a • (witt_subspace_exists_lem_2 S * artinGaloisDef_132 τ - artinGaloisDef_132 τ * witt_subspace_exists_lem_2 S) - a ^ 2 • (witt_subspace_exists_lem_2 S * artinGaloisDef_132 τ * witt_subspace_exists_lem_2 S) - artinGaloisDef_132 τ =
        a • (witt_subspace_exists_lem_2 S * artinGaloisDef_132 τ - artinGaloisDef_132 τ * witt_subspace_exists_lem_2 S) - a ^ 2 • (witt_subspace_exists_lem_2 S * artinGaloisDef_132 τ * witt_subspace_exists_lem_2 S) := by abel
    rw [e]
    exact sub_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)
  set w := τ - IsPolynomialRingsExistsPred102 τ with hw
  have matrix_linear_eq_lem_10524 : ∀ u : ℂ, co τ (τ + u • S.map ofReal) = (w + u • S.map ofReal)⁻¹ - w⁻¹ := by
    intro u
    rw [co, hw]
    congr 2
    abel
  have diff_det_eq_of_matrix_lem_6 : ∀ u : ℂ, τ + u • S.map ofReal ∈ absDef_314 g → (w + u • S.map ofReal).det ≠ 0 := by
    intro u hu h0
    have h := ((matrix_linear_eq_lem_1422 g τ hτ).2.1 _ ((matrix_linear_eq_lem_1422 g τ hτ).1 _ hu).1).2.2
    rw [matrix_linear_eq_lem_10524, ← hw, show w⁻¹ + ((w + u • S.map ofReal)⁻¹ - w⁻¹) = (w + u • S.map ofReal)⁻¹ by abel,
      det_nonsing_inv, h0, Ring.inverse_zero] at h
    exact h rfl
  have h_eq_hyp_322 : ∀ a : ℝ, (w + (a : ℂ) • S.map ofReal).adjugate -
      (w + (a : ℂ) • S.map ofReal).det • w⁻¹ ∈ slice 𝔩 τ := by
    intro a
    have hs := (matrix_linear_mem_lem_936 g 𝔩 τ hN _ (h_eq_hyp_6764 a).1).1 (h_eq_hyp_6764 a)
    have hd := diff_det_eq_of_matrix_lem_6 a (h_eq_hyp_6764 a).1
    rw [matrix_linear_eq_lem_10524] at hs
    convert Submodule.smul_mem _ (w + (a : ℂ) • S.map ofReal).det hs using 1
    rw [Matrix.inv_def (w + (a : ℂ) • S.map ofReal), smul_sub, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ hd,
      one_smul]
  have hd := diff_det_eq_of_matrix_lem_6 z hz
  rw [matrix_linear_mem_lem_936 g 𝔩 τ hN _ hz, matrix_linear_eq_lem_10524]
  convert Submodule.smul_mem (slice 𝔩 τ) ((w + z • S.map ofReal).det)⁻¹
    (det_mem_of_submodule_lem w (S.map ofReal) w⁻¹ h_eq_hyp_322 z) using 1
  rw [smul_sub, smul_smul, inv_mul_cancel₀ hd, one_smul, Matrix.inv_def (w + z • S.map ofReal),
    Ring.inverse_eq_inv']

end MatrixLinearNs2372
