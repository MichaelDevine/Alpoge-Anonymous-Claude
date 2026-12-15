import Proofs.AbelianHeights.CoreArithmeticNs750AbelianHeightsStruct220

noncomputable section
namespace Arithmetic2.V.SharpForm.CoreArithmeticNs1890.CoreArithmeticNs750
open MvPolynomial NumberField Module Matrix Height Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.V.SharpForm
open Fintype (card)

private theorem abelian_heights_le_lem_452 (a β : ℕ) : a ^ 2 ≤ wittSubspaceDef_326 a β := by
  unfold wittSubspaceDef_326
  have h₁ : a ^ 2 ≤ (a + 11) ^ 163 * (β + 1) :=
    calc a ^ 2 ≤ (a + 11) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (a + 11) ^ 163 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ (a + 11) ^ 163 * (β + 1) := Nat.le_mul_of_pos_right _ (by omega)
  exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) h₁)

private theorem matrix_linear_le_lem_2092 (a β : ℕ) : polynomialRingsDef_442 0 (wittSubspaceDef_326 a β) ^ 2 ≤ absDef_278 a β := by
  unfold absDef_278
  have h : 1 ≤ polynomialRingsDef_442 0 (wittSubspaceDef_326 a β) := Nat.one_le_two_pow
  exact Nat.pow_le_pow_right h (by norm_num)

private theorem matrix_linear_ne_zero_lem_696 (K : Type) [Field K] [CharZero K] (x : Fin 0 → K) :
    abelianHeightsDef_608 (Fin.elim0 : Fin 0 → Derivation ℚ K K) x ≠ 0 := by
  unfold abelianHeightsDef_608
  simp [Matrix.det_isEmpty]

theorem matrix_linear_le_lem_240 : IsFinrankSurjLePred := by
  intro hlift h_le_hyp_4028 hreg schemes_curves_eq_lem_3492 hrows hbasis F σ _ _ _ a β X L r 𝒢 𝒢' ε c ξ hX hs hσ hR hT hc he hU halg
  have hcard : 𝒢'.s ≤ 𝒢.s := by
    simpa using Fintype.card_le_of_surjective _ he
  have hy : ∀ k, 𝒢'.MatrixLinearNs2330 X (L + sumDef_256 (absDef_278 a β) 1) ((ε.j ∘ c) k) ∧
      ∃ q : ℚ, 𝒢'.z.val ((ε.j ∘ c) k) = q := by
    intro k
    refine ⟨(hreg F 𝒢' 0 X L).1 _ _ _ (by omega) le_rfl (Nat.le_add_right _ _)
      (schemes_curves_eq_lem_3492.1 ℚ F 𝒢 𝒢' ε X L _ (hc k)), 𝒢.z.val (c k), ?_⟩
    rw [Function.comp_apply, (ε.val _ (hc k).1).2, eq_ratCast]
  have artin_galois_le_lem_3434 : LinearIndependent F (𝒢'.polynomial_rings_eq_lem_4394 (𝒢'.D ∘ ε.e) (ε.j ∘ c)).row := by
    refine hrows F 𝒢' (Fin 𝒢.s) _ ε.e (ε.j ∘ c) ε.e.injective fun k => ?_
    obtain ⟨m, hm⟩ := hT k
    exact ⟨m, by simp [hm, ε.coord]⟩
  have h_step_hyp_4280 : IsMvpolyPolyExistsPred264 (wittSubspaceDef_326 a β) (ε.j ∘ c) (ξ ∘ (Fin.elim0 : Fin 0 → σ ⊕ Fin r)) ξ := by
    have h : ξ ∘ (Fin.elim0 : Fin 0 → σ ⊕ Fin r) = Fin.elim0 := funext fun i => i.elim0
    rw [h]
    exact halg
  exact hlift F 𝒢' (wittSubspaceDef_326 a β) (absDef_278 a β) X (L + sumDef_256 (absDef_278 a β) 1) 0 (σ ⊕ Fin r)
    (σ × Fin (finrank ℚ F)) (Fin 𝒢.s) ξ (ε.j ∘ c) Fin.elim0 Fin.elim0 (𝒢'.D ∘ ε.e)
    (matrix_linear_le_lem_2092 a β) (hcard.trans (hs.trans (abelian_heights_le_lem_452 a β)))
    (h_le_hyp_4028 F 𝒢 𝒢' ε _ X _ 6 he hR) hU (hbasis hreg ℚ F 𝒢 𝒢' ε X _ he hX)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact hσ.trans (abelian_heights_le_lem_452 a β)) hy
    (fun k => k.elim0) (fun i => i.elim0) (matrix_linear_ne_zero_lem_696 _ _) artin_galois_le_lem_3434 h_step_hyp_4280

end Arithmetic2.V.SharpForm.CoreArithmeticNs1890.CoreArithmeticNs750
