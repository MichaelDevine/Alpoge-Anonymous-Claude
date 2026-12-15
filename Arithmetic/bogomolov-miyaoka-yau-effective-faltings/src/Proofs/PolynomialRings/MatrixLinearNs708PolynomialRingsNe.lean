module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs54
public import Proofs.CombinatoricsGraph.EffectiveFormNormMvpolyPolySupp

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.MatrixLinearNs708
open MvPolynomial Arithmetic2.V.EffectiveForm

variable (S : MatrixLinearNs708)

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_86 {σ : Type} [Finite σ] {A : MvPolynomial σ ℤ} (hA : A ≠ 0) {N : ℕ}
    (hN : A.totalDegree ≤ N) : ∃ c : σ → ℕ, (∀ i, c i ≤ N) ∧ eval (fun i => (c i : ℤ)) A ≠ 0 := by
  classical
  by_contra h
  push_neg at h
  refine hA (eq_zero_of_eval_zero_at_prod_finset A (fun _ => (Finset.range (N + 1)).image (Nat.cast : ℕ → ℤ))
    (fun i => ?_) fun x hx => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree A i).trans hN)
  · choose c hc hcx using fun i => Finset.mem_image.1 (hx i)
    have hx' : x = fun i => (c i : ℤ) := funext fun i => (hcx i).symm
    subst hx'
    exact h c fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (hc i))

theorem PolynomialRingsNs1844.polynomial_rings_exists_lem_82 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (h_step_hyp_31558 : PolynomialRingsNs1250 G) {g : ℕ} {θ : S.k} {Ω C : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
    [Algebra C Ω] [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] {P : S.G.CoreArithmeticNs62 Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω}
    (Γ : S.PolynomialRingsNs1844 g θ P o ξ C) :
    ∃ (Q : S.G.CoreArithmeticNs62 C) (η : Fin (S.r + 1) → C), S.ω.IsAbelianHeightsEqZeroPred8 o η ∧ Q.ConvexMeasureNs74 η ∧
      (∀ l, AlgOfSize (G (G (2 * g))) Γ.u (η l)) ∧ PolynomialRingsNs808 C ξ η := by
  classical
  have hcard : Fintype.card (Fin Γ.a) + Fintype.card Γ.T + Fintype.card (Fin (S.r + 1)) ≤ 2 * g := by
    have h0 := Γ.card
    have h1 : Γ.T.card ≤ S.r + 1 := by simpa using Finset.card_le_univ Γ.T
    simp only [Fintype.card_fin, Fintype.card_coe]
    omega
  obtain ⟨A, h_ne_zero_hyp_1368, h_mem_hyp_2284, hA⟩ := h_step_hyp_31558 (2 * g) Ω C (Fin Γ.a) Γ.T (Fin (S.r + 1)) Γ.u (fun t : Γ.T => ξ t) ξ hcard
    Γ.basis.1 Γ.closure fun l => (Γ.size l).mono (by omega)
  obtain ⟨c, hc, h_step_hyp_61688⟩ := polynomial_rings_ne_zero_of_mvpoly_poly_lem_86 h_ne_zero_hyp_1368 h_mem_hyp_2284
  obtain ⟨η, h_step_hyp_56530, mvpoly_poly_submodule_exists_lem_6⟩ := hA _ c (hG.core_arithmetic_le_lem_36 _).le hc h_step_hyp_61688
  have hspec : PolynomialRingsNs808 C ξ η := fun q hq => by
    simpa [aeval_rename] using mvpoly_poly_submodule_exists_lem_6 (rename Sum.inr q) (by simpa [aeval_rename] using hq)
  obtain ⟨hΛ, h_step_hyp_59752, hρ⟩ := Γ.mvpolyPolyCardDef_18
  have h_step_hyp_5700 : η o = 1 := by
    have h := hspec (X o - 1) (by simp [h_step_hyp_59752])
    rw [map_sub, aeval_X, map_one] at h
    exact sub_eq_zero.1 h
  have h_step_hyp_2368 : ∀ i, aeval η (S.ρ i) = 0 := fun i => by
    have := hspec (map (algebraMap S.k C) (S.ρ i)) (by rw [aeval_map_algebraMap]; exact hρ i)
    rwa [aeval_map_algebraMap] at this
  obtain ⟨Q, hQ⟩ : ∃ Q : S.G.CoreArithmeticNs62 C, Q.ConvexMeasureNs74 η :=
    PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := S.ω) S.homogeneous h_step_hyp_2368 ⟨o, hΛ, by rw [h_step_hyp_5700]; exact one_ne_zero⟩
  exact ⟨Q, η, ⟨hΛ, h_step_hyp_5700, h_step_hyp_2368⟩, hQ, h_step_hyp_56530, hspec⟩

end Corollaries.LogCotangent.MatrixLinearNs708
