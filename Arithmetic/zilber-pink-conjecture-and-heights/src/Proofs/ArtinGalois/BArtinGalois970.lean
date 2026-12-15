import Mathlib
import Proofs.ArtinGalois.ArtinGaloisNs1714PolynomialRingsNs756
import Proofs.ArtinGalois.BMvpolyPolyIff
import Proofs.PolynomialRings.PolynomialRingsNs2280ArtinGaloisEq
import Proofs.ComplexAnalytic.ComplexAnalyticNs184ComplexAnalyticIff
import Proofs.MatrixLinear.MatrixLinearNs1378CoreArithmeticNs180

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs1714.B

open Filter Topology MvPolynomial
open TensorLiouvilleNs66.Z (CombinatoricsGraphNs1064 ArtinGaloisStruct74)

noncomputable section

def artinGaloisDef_970 (f : CombinatoricsGraphNs1064) (s : ArtinGaloisStruct74) : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (f : ArtinGaloisStruct74 → ℂ) s / 12

def CoreArithmeticNs2938 {n : ℕ} (z : Fin n → CombinatoricsGraphNs1064) (o : Option (Fin n)) (s : ArtinGaloisStruct74) : ℂ :=
  o.elim ((s : ℝ) : ℂ) fun b => artinGaloisDef_970 (z b) s

theorem artin_galois_ne_zero_of_matrix_det_lem {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : 0 < M.det) {w : ℂ} (hw : 0 < w.im) :
    (M 1 0 : ℂ) * w + M 1 1 ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  simp at h1
  rcases h1 with h1 | h1
  · rw [h1] at h
    simp at h
    rw [Matrix.det_fin_two, h, h1] at hM
    simp at hM
  · exact hw.ne' h1

theorem matrix_prop_lem_10 {N : ℕ} {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im)
    (h : PolynomialRingsNs360.IsPolynomialRingsExistsPred266 N (TensorLiouvilleNs66.artinGaloisDef_834 a) (TensorLiouvilleNs66.artinGaloisDef_834 b)) : ∃ M : Matrix (Fin 2) (Fin 2) ℤ, PolynomialRingsNs360.IsDetMatrixLtPred M b a := by
  have hN := PolynomialRingsNs360.J.MatrixLinearNs1378.abs_lt_lem_402 h
  obtain ⟨τ, τ', hτ', h1, h2⟩ := h
  obtain ⟨α, hα⟩ := PolynomialRingsNs360.J.matrix_linear_eq_lem_12044 τ ⟨a, ha⟩ (h1.symm.trans (dif_pos ha))
  obtain ⟨β, hβ⟩ := PolynomialRingsNs360.J.matrix_linear_eq_lem_12044 τ' ⟨b, hb⟩ (h2.symm.trans (dif_pos hb))
  have m1 : PolynomialRingsNs360.IsDetMatrixLtPred ((β⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) b τ' := by
    have := PolynomialRingsNs360.J.MatrixLinearNs1378.matrix_linear_eq_lem_6910 β τ'
    rwa [← hβ] at this
  have log_sum_prod_exists_lem : PolynomialRingsNs360.IsDetMatrixLtPred (TensorLiouvilleNs66.Z.PolynomialRingsNs2280.polynomialRingsDef_1150 (PolynomialRingsNs360.J.matrix_linear_le_lem_12 N)) τ' τ :=
    TensorLiouvilleNs66.Z.PolynomialRingsNs2280.det_eq_lem_42 (by rw [hτ']; exact PolynomialRingsNs360.J.MatrixLinearNs1378.matrix_linear_mem_lem_1174 N hN τ)
  have abelian_heights_eq_lem_2914 : PolynomialRingsNs360.IsDetMatrixLtPred (α : Matrix (Fin 2) (Fin 2) ℤ) τ a := by
    have := PolynomialRingsNs360.J.MatrixLinearNs1378.matrix_linear_ne_zero_lem_184 α τ
    rwa [← hα] at this
  exact ⟨_, PolynomialRingsNs360.J.MatrixLinearNs1378.matrix_det_eq_lem_106 (PolynomialRingsNs360.J.MatrixLinearNs1378.matrix_det_eq_lem_106 m1 log_sum_prod_exists_lem) abelian_heights_eq_lem_2914⟩

theorem matrix_prop_lem_50 {N : ℕ} (z w : CombinatoricsGraphNs1064) (hz : ∀ s, 0 < ((z : ArtinGaloisStruct74 → ℂ) s).im) (hw : ∀ s, 0 < ((w : ArtinGaloisStruct74 → ℂ) s).im)
    (h : ∀ s, PolynomialRingsNs360.IsPolynomialRingsExistsPred266 N (TensorLiouvilleNs66.artinGaloisDef_834 ((z : ArtinGaloisStruct74 → ℂ) s)) (TensorLiouvilleNs66.artinGaloisDef_834 ((w : ArtinGaloisStruct74 → ℂ) s))) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ, ∀ s, PolynomialRingsNs360.IsDetMatrixLtPred M ((w : ArtinGaloisStruct74 → ℂ) s) ((z : ArtinGaloisStruct74 → ℂ) s) := by
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  obtain ⟨M, -, hM⟩ := TensorLiouvilleNs66.Z.PolynomialRingsNs2280.norm_abs_exists_of_card_lem TensorLiouvilleNs66.Z.PolynomialRingsNs2280.polynomial_rings_eq_lem_2810
    (Set.countable_univ (α := Matrix (Fin 2) (Fin 2) ℤ))
    (fun M => {s | PolynomialRingsNs360.IsDetMatrixLtPred M ((w : ArtinGaloisStruct74 → ℂ) s) ((z : ArtinGaloisStruct74 → ℂ) s)}) (fun s _ => by
      obtain ⟨M, hM⟩ := matrix_prop_lem_10 (hz s) (hw s) (h s)
      exact Set.mem_biUnion (Set.mem_univ M) hM)
  exact ⟨M, TensorLiouvilleNs66.Z.PolynomialRingsNs2280.polynomial_rings_prop_lem_1948 TensorLiouvilleNs66.Z.ComplexAnalyticNs184.complex_analytic_eq_lem_348 w.2 z.2 M _ hM fun s hs => hs⟩

theorem artin_galois_iff_of_mvpoly_poly_lem_70 (hΦ : IsMvpolyPolyIffPred12) {n : ℕ} (k : IntermediateField ℚ ℂ) (i a : Fin n) (N : ℕ) (hN : 0 < N) :
    ∃ G : MvPolynomial (Fin n) k, ∀ y : Fin n → ℂ, aeval y G = 0 ↔ PolynomialRingsNs360.IsPolynomialRingsExistsPred266 N (y i) (y a) := by
  obtain ⟨Φ, -, h_step_hyp_48670⟩ := hΦ N hN
  refine ⟨rename ![i, a] (Φ.map (algebraMap ℚ k)), fun y => ?_⟩
  have e : y ∘ ![i, a] = ![y i, y a] := by funext j; fin_cases j <;> rfl
  rw [aeval_rename, MvPolynomial.aeval_map_algebraMap, e, h_step_hyp_48670]

theorem mvpoly_poly_iff_lem_100 (hΦ : IsMvpolyPolyIffPred12) {n : ℕ} (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n))
    (hP : MatrixLinearProductsNs k x J T1 I) :
    ∃ z : Fin n → CombinatoricsGraphNs1064, (∀ i s, 0 < ((z i : ArtinGaloisStruct74 → ℂ) s).im) ∧
      (∀ i, (fun s => TensorLiouvilleNs66.artinGaloisDef_834 ((z i : ArtinGaloisStruct74 → ℂ) s)) ∈ CombinatoricsGraphNs1064) ∧
      (∀ G : MvPolynomial (Fin n) k,
        (∀ s, aeval (fun i => TensorLiouvilleNs66.artinGaloisDef_834 ((z i : ArtinGaloisStruct74 → ℂ) s)) G = 0) ↔ aeval x G = 0) ∧
      (∀ i, (∃ c, ∀ s, (z i : ArtinGaloisStruct74 → ℂ) s = c) ↔ i ∈ J) ∧
      ∀ i, i ∉ J → ∃ (o : Option (Fin n)) (c0 c1 c2 matrix_linear_eq_lem_12938 : ℂ), (∀ b, o = some b → b ∈ T1 \ I) ∧
        ∀ s, c2 * CoreArithmeticNs2938 z o s + matrix_linear_eq_lem_12938 ≠ 0 ∧ artinGaloisDef_970 (z i) s * (c2 * CoreArithmeticNs2938 z o s + matrix_linear_eq_lem_12938) = c0 * CoreArithmeticNs2938 z o s + c1 := by
  obtain ⟨z, core_arithmetic_eq_of_has_deriv_lem, hj, hrel, h_step_hyp_45892, hcst⟩ := mvpoly_poly_iff_lem_152 k x J T1 I hP
  refine ⟨z, core_arithmetic_eq_of_has_deriv_lem, hj, hrel, hcst, fun i hi => ?_⟩
  obtain ⟨a, h_step_hyp_25766, N, hN⟩ := hP.core_arithmetic_eq_lem_14846 i hi
  obtain ⟨G, hG⟩ := artin_galois_iff_of_mvpoly_poly_lem_70 hΦ k i a N (PolynomialRingsNs360.J.MatrixLinearNs1378.abs_lt_lem_402 hN)
  obtain ⟨M, hM⟩ := matrix_prop_lem_50 (z i) (z a) (core_arithmetic_eq_of_has_deriv_lem i) (core_arithmetic_eq_of_has_deriv_lem a) fun s => (hG _).1 ((hrel G).2 ((hG x).2 hN) s)
  have hd : ∀ s, (M 1 0 : ℂ) * (z a : ArtinGaloisStruct74 → ℂ) s + M 1 1 ≠ 0 := fun s => artin_galois_ne_zero_of_matrix_det_lem (hM s).1 (core_arithmetic_eq_of_has_deriv_lem a s)
  by_cases haI : a ∈ I
  · obtain ⟨u, v, huv⟩ := h_step_hyp_45892 a haI
    refine ⟨none, 2 * Real.pi * Complex.I / 12 * M 0 0 * v, 2 * Real.pi * Complex.I / 12 * (M 0 0 * u + M 0 1),
      M 1 0 * v, M 1 0 * u + M 1 1, fun b hb => absurd hb (by simp), fun s => ?_⟩
    have e : (M 1 0 : ℂ) * v * CoreArithmeticNs2938 z none s + (M 1 0 * u + M 1 1) = M 1 0 * (z a : ArtinGaloisStruct74 → ℂ) s + M 1 1 := by
      rw [huv]; simp only [CoreArithmeticNs2938, Option.elim_none]; ring
    refine ⟨by rw [e]; exact hd s, ?_⟩
    rw [e]
    have h2 := (hM s).2
    simp only [CoreArithmeticNs2938, Option.elim_none, artinGaloisDef_970]
    rw [huv] at h2 ⊢
    linear_combination (-(2 * (Real.pi : ℂ) * Complex.I / 12)) * h2
  · have hκ : (2 * (Real.pi : ℂ) * Complex.I / 12) ≠ 0 := by simp [Real.pi_ne_zero]
    refine ⟨some a, M 0 0, 2 * Real.pi * Complex.I / 12 * M 0 1, M 1 0 / (2 * Real.pi * Complex.I / 12), M 1 1,
      fun b hb => by cases hb; exact Finset.mem_sdiff.2 ⟨h_step_hyp_25766, haI⟩, fun s => ?_⟩
    have e : (M 1 0 : ℂ) / (2 * Real.pi * Complex.I / 12) * CoreArithmeticNs2938 z (some a) s + M 1 1 =
        M 1 0 * (z a : ArtinGaloisStruct74 → ℂ) s + M 1 1 := by
      simp only [CoreArithmeticNs2938, Option.elim_some, artinGaloisDef_970]
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (z a : ArtinGaloisStruct74 → ℂ) s / 12 =
        2 * Real.pi * Complex.I / 12 * (z a : ArtinGaloisStruct74 → ℂ) s by ring, ← mul_assoc, div_mul_cancel₀ _ hκ]
    refine ⟨by rw [e]; exact hd s, ?_⟩
    rw [e]
    have h2 := (hM s).2
    simp only [CoreArithmeticNs2938, Option.elim_some, artinGaloisDef_970]
    linear_combination (-(2 * (Real.pi : ℂ) * Complex.I / 12)) * h2

end

end ArtinGaloisNs1714.B
