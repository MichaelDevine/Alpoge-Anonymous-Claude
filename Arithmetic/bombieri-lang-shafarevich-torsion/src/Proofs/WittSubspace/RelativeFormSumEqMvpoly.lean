import Proofs.WittSubspace.RelativeFormCoreArithmeticModel

noncomputable section
namespace Arithmetic2.RelativeForm
open NumberField Module Arithmetic2.One

namespace WittSubspaceNs346

private lemma sum_eq_of_mvpoly_poly_lem_60 {k : Type} [Field k] [NumberField k] {d s : ℕ} (t : Fin d → k) (c : Fin s → k)
    (v : Matrix (Fin s) (Fin d) k) (f : MvPolynomial (Fin d) ℚ) :
    polynomialRingsDef_630 t (fun l => ∑ b, c b * v b l) f = ∑ b, c b * polynomialRingsDef_630 t (v b) f := by
  simp only [polynomialRingsDef_630, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring

private lemma witt_subspace_le_of_inf_place_matrix_lem_4 {k F L ι : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] [Field L]
    [NumberField L] [Algebra k L] {d s e : ℕ} {x₀ : F} {v : Matrix (Fin s) (Fin d) k} {x : ι → k}
    {V : Matrix (Fin s) ι k} (ψ : Fin s → F →ₐ[k] L) (W : InfinitePlace L) (C : Matrix (Fin s) (Fin s) k)
    (hSB : ArtinGaloisNs2506) (hG : IsMatrixPropPred36 k d s e x₀ v x V)
    (hW : ∀ a l, W (algebraMap k L ((C * V) a l / x l)) ≤ 1) (b a : Fin s) :
    W (ψ a (MatrixLinearNs108 x₀ ((C * v) b))) ≤ (4 * d * 4 ^ d) ^ d * min (W (ψ a x₀)) (W (1 - ψ a x₀)) := by
  obtain ⟨hd, h0, h1, -, h_step_hyp_40584, h_step_hyp_22306⟩ := hG
  have artin_galois_le_lem_3434 : (C * v) b = fun l => ∑ b', C b b' * v b' l := by
    ext l
    simp [Matrix.mul_apply]
  obtain ⟨γ, hγ⟩ := h_step_hyp_40584 (C b)
  rw [← artin_galois_le_lem_3434] at hγ
  let w : AbsoluteValue F ℝ := W.1.comp (ψ a).toRingHom.injective
  have hw : ∀ z, w z = W (ψ a z) := fun z => rfl
  let τ : F →+* ℂ := W.embedding.comp (ψ a).toRingHom
  have hτ : ∀ z, w z = ‖τ z‖ := fun z => by
    rw [hw]
    exact (InfinitePlace.norm_embedding_eq W (ψ a z)).symm
  have diff_on_diff_exists_lem_8 : ∀ f ∈ linearRecurrenceDef_122 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      w (algebraMap k F (polynomialRingsDef_630 (coeffDef_90 k d x₀) ((C * v) b) f)) ≤ 1 := by
    intro f hf
    by_cases hz : MvPolynomial.aeval (coeffDef_90 k d x₀) f = 0
    · simp [polynomialRingsDef_630, hz]
    obtain ⟨l, -, hV⟩ := h_step_hyp_22306 f hf hz
    have hsum : polynomialRingsDef_630 (coeffDef_90 k d x₀) ((C * v) b) f = (C * V) b l / x l := by
      rw [artin_galois_le_lem_3434, sum_eq_of_mvpoly_poly_lem_60]
      simp only [← hV, Matrix.mul_apply, Finset.sum_div, mul_div_assoc]
    rw [hsum, hw, AlgHom.commutes]
    exact hW b l
  have hfac : max 1 (w (d.factorial : F))⁻¹ = 1 := by
    rw [hτ, map_natCast, Complex.norm_natCast]
    exact max_eq_left (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 (Nat.factorial_pos d)))
  have key := (hSB k F w d x₀ ((C * v) b) γ hd h0 h1 hγ (Or.inr ⟨τ, hτ⟩) diff_on_diff_exists_lem_8).1
  rw [hfac, mul_one, hw, hw, hw, map_sub, map_one] at key
  exact key

end WittSubspaceNs346

open WittSubspaceNs346 in
theorem witt_subspace_le_lem_844 : WittSubspaceNs346 := by
  intro hSB h_step_hyp_27950 k F L ι _ _ _ _ _ _ _ _ d s e x₀ v x V ψ W C hG hW
  have hK : (0 : ℝ) ≤ (4 * d * 4 ^ d) ^ d := by positivity
  have diff_det_eq_of_matrix_lem_6 := h_step_hyp_27950 s ((W.embedding).mapMatrix (Matrix.of fun b a => ψ a (MatrixLinearNs108 x₀ ((C * v) b))))
    ((4 * d * 4 ^ d) ^ d) (fun a => min (W (ψ a x₀)) (W (1 - ψ a x₀))) hK fun b a => by
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, InfinitePlace.norm_embedding_eq]
      exact witt_subspace_le_of_inf_place_matrix_lem_4 ψ W C hSB hG hW b a
  rw [← RingHom.map_det, InfinitePlace.norm_embedding_eq, ← pow_mul] at diff_det_eq_of_matrix_lem_6
  exact diff_det_eq_of_matrix_lem_6

end Arithmetic2.RelativeForm
