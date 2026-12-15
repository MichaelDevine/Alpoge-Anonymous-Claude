import Proofs.PolynomialRings.MilnorWoodComp

noncomputable section

open Set Filter Topology

namespace Arithmetic2.MilnorWood.Core

section MatrixLinearNs760

variable {X Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] {n : ℕ}
  {U : MatrixLinearNs626 X n} {π' : Y → X} {π : Y' → X} {s : Y' → Y}

private lemma matrix_linear_prop_of_cont_lem (hs : Continuous s) (h_val_hyp_226 : ∀ w, π' (s w) = π w) {f : Y → ℂ}
    (hf : (U.pull π').ComplexAnalyticNs154 f) : (U.pull π).ComplexAnalyticNs154 (f ∘ s) := by
  intro O σ hσ
  have h_exists_hyp_148 : (U.pull π').IsDiffOnDiffMemPred O (s ∘ σ) := by
    refine ⟨hσ.1, hs.comp_continuousOn hσ.2.1, fun ξ hξ => ?_⟩
    obtain ⟨h₁, h₂⟩ := hσ.2.2 ξ hξ
    refine ⟨?_, ?_⟩
    · show π' (s (σ ξ)) ∈ U.Ω
      rw [h_val_hyp_226]
      exact h₁
    · show U.p (π' (s (σ ξ))) = ξ
      rw [h_val_hyp_226]
      exact h₂
  exact hf O (s ∘ σ) h_exists_hyp_148

private lemma matrix_linear_mem_of_cont_lem_4 (hs : Continuous s) (h_val_hyp_226 : ∀ w, π' (s w) = π w) {c : ℕ} {f : Y → ℂ}
    (hf : f ∈ (U.pull π').core_arithmetic_eq_lem_244 ((c : ℝ) • (U.pull π').α)) :
    f ∘ s ∈ (U.pull π).core_arithmetic_eq_lem_244 ((c : ℝ) • (U.pull π).α) := by
  obtain ⟨h_step_hyp_59684, witt_subspace_eq_zero_lem_174, C, hC⟩ := hf
  refine ⟨matrix_linear_prop_of_cont_lem hs h_val_hyp_226 h_step_hyp_59684, fun w hw => witt_subspace_eq_zero_lem_174 _ ?_, C, fun w hw => ?_⟩
  · show π' (s w) ∉ U.Ω
    rw [h_val_hyp_226]
    exact hw
  · have hα : (U.pull π).α w = (U.pull π').α (s w) := by
      show Real.log (1 + Hyperbolic.matrixNormSumDef (U.p (π w))) = Real.log (1 + Hyperbolic.matrixNormSumDef (U.p (π' (s w))))
      rw [h_val_hyp_226]
    have hb := hC (s w) (show π' (s w) ∈ U.Ω by rw [h_val_hyp_226]; exact hw)
    show ‖f (s w)‖ ^ 2 ≤ C * Real.exp ((c : ℝ) * (U.pull π).α w)
    rw [hα]
    exact hb

private lemma matrix_linear_prop_of_cont_lem_4 (hs : Continuous s) (h_val_hyp_226 : ∀ w, π' (s w) = π w) {f : Y → ℂ}
    {y : Y'} {μ : ℕ} (hf : (U.pull π').VanishesAt f (s y) μ) : (U.pull π).VanishesAt (f ∘ s) y μ := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, ?_⟩
  have ht : Tendsto s (𝓝[(U.pull π).Ω] y) (𝓝[(U.pull π').Ω] (s y)) :=
    hs.continuousWithinAt.tendsto_nhdsWithin fun w hw => show π' (s w) ∈ U.Ω by rw [h_val_hyp_226]; exact hw
  have hp : ∀ w, (U.pull π).p w = (U.pull π').p (s w) := fun w => by
    show U.p (π w) = U.p (π' (s w))
    rw [h_val_hyp_226]
  filter_upwards [ht.eventually hC] with w hw
  rw [Function.comp_apply, hp, hp]
  exact hw

end MatrixLinearNs760

private lemma mvpoly_poly_ideal_iff_lem_24 {n : ℕ} {S : Set (Fin n → ℂ)} {Q : MvPolynomial (Fin n) ℂ} :
    Q ∈ MvPolynomial.vanishingIdeal ℂ S ↔ ∀ ξ ∈ S, MvPolynomial.eval ξ Q = 0 :=
  Iff.rfl

theorem matrix_linear_exists_lem_480 : IsAbelianHeightsEqPred540 := by
  intro hl core_arithmetic_eq_lem_15176 h_lt_hyp_1852 hnorm hunc n c μ X _ A U z hU hno hsep hz
  by_contra hfin
  obtain ⟨S, hS⟩ : ∃ S : ℕ → Set (Fin n → ℂ), ∀ j,
      S j = (U.pull (A.proj j)).p '' (U.pull (A.proj j)).ArtinGaloisStruct12 c (Quotient.mk'' z) μ := ⟨_, fun _ => rfl⟩
  have hx : ∀ j, (Quotient.mk'' z : A.CoreArithmeticNs172 j) ∈ (U.pull (A.proj j)).Ω := fun _ => hz
  have h_eq_hyp_6454 : ∀ j, (U.pull (A.proj j)).IsMvpolyPolyAbsNeZeroPred2 := fun j =>
    (hl.cover n X (A.CoreArithmeticNs172 j) U (A.proj j) _ hU ((core_arithmetic_eq_lem_15176 X A j).2.1 n U)).1
  have absDef_164 : ∀ j f, f ∈ (U.pull (A.proj j)).core_arithmetic_eq_lem_244 ((c : ℝ) • (U.pull (A.proj j)).α) →
      (U.pull (A.proj j)).MatrixLinearNs1264 f := by
    intro j f hf
    have h_supp_mem_hyp_54 := (hl.matrix_linear_prop_of_norm_lem_16 n _ _ (h_eq_hyp_6454 j)).2.2.2.2.2.2.1
    have h_eq_hyp_1204 : (U.pull (A.proj j)).ConvexMeasureAlgebraNs ((c : ℝ) • (U.pull (A.proj j)).α) :=
      Submodule.smul_mem _ _ (Submodule.subset_span h_supp_mem_hyp_54)
    exact ((hl.val_fld_2340 n _ _ (h_eq_hyp_6454 j)).2 _ h_eq_hyp_1204).2.2.1 f (Or.inr hf)
  have h_le_hyp_11266 : ∀ j, ∀ ξ ∈ S j, MvPolynomial.eval ξ U.Δ ≠ 0 := by
    intro j ξ hξ
    rw [hS] at hξ
    obtain ⟨w, hw, rfl⟩ := hξ
    exact (h_eq_hyp_6454 j).2.1 w hw.1
  have hmono : ∀ i j, i ≤ j → S j ⊆ S i := by
    intro i j hij
    rw [hS i, hS j]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hcomm, hcov, -⟩ := (core_arithmetic_eq_lem_15176 X A j).2.2.2.2.2 i hij
    have h_val_hyp_226 : ∀ w, A.proj i (A.matrix_linear_eq_lem_192 hij w) = A.proj j w := fun w => congrFun hcomm w
    refine ⟨A.matrix_linear_eq_lem_192 hij w, ⟨?_, fun f hf h_mem_hyp_1406 => hw.2 (f ∘ A.matrix_linear_eq_lem_192 hij)
      (matrix_linear_mem_of_cont_lem_4 hcov.continuous h_val_hyp_226 hf)
      (matrix_linear_prop_of_cont_lem_4 (y := Quotient.mk'' z) hcov.continuous h_val_hyp_226 h_mem_hyp_1406)⟩, ?_⟩
    · show A.proj i (A.matrix_linear_eq_lem_192 hij w) ∈ U.Ω
      rw [h_val_hyp_226]
      exact hw.1
    · show U.p (A.proj i (A.matrix_linear_eq_lem_192 hij w)) = U.p (A.proj j w)
      rw [h_val_hyp_226]
  have hclosed : ∀ j ξ, MvPolynomial.eval ξ U.Δ ≠ 0 →
      (∀ Q ∈ MvPolynomial.vanishingIdeal ℂ (S j), MvPolynomial.eval ξ Q = 0) → ξ ∈ S j := by
    intro j ξ hΔ hQ
    obtain ⟨-, r, g, hg, hbase⟩ :=
      h_lt_hyp_1852 n c μ (A.CoreArithmeticNs172 j) (U.pull (A.proj j)) (h_eq_hyp_6454 j) (hsep j) _ (hx j)
    obtain ⟨I, hI, -⟩ := hnorm n r (A.CoreArithmeticNs172 j) (U.pull (A.proj j)) g (h_eq_hyp_6454 j) fun i => absDef_164 j _ (hg i).1
    have h_le_hyp_4488 : S j = {ξ | MvPolynomial.eval ξ U.Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.eval ξ Q = 0} := by
      rw [hS j, hbase]
      exact hI
    rw [h_le_hyp_4488]
    refine ⟨hΔ, fun Q h_lt_hyp_1592 => hQ Q (mvpoly_poly_ideal_iff_lem_24.2 fun val_fld_48 h_step_hyp_30254 => ?_)⟩
    rw [h_le_hyp_4488] at h_step_hyp_30254
    exact h_step_hyp_30254.2 Q h_lt_hyp_1592
  obtain ⟨j₀, prop_fld_236⟩ := (monotone_stabilizes_iff_noetherian (R := MvPolynomial (Fin n) ℂ)).mpr inferInstance
    ⟨fun j => MvPolynomial.vanishingIdeal ℂ (S j), fun i j hij => MvPolynomial.vanishingIdeal_anti_mono (hmono i j hij)⟩
  have hstab : ∀ j, j₀ ≤ j →
      MvPolynomial.vanishingIdeal ℂ (S j₀) = MvPolynomial.vanishingIdeal ℂ (S j) := prop_fld_236
  have hinf : (S j₀).Infinite := by
    intro h_le_hyp_2076
    refine hfin ⟨j₀, (h_le_hyp_2076.biUnion fun ξ _ => (h_eq_hyp_6454 j₀).2.2.2 ξ).subset fun w hw => ?_⟩
    refine mem_biUnion (x := (U.pull (A.proj j₀)).p w) ?_ ⟨hw.1, rfl⟩
    rw [hS]
    exact ⟨w, hw, rfl⟩
  have h_step_hyp_57044 : {ξ : Fin n → ℂ | MvPolynomial.eval ξ U.Δ ≠ 0 ∧
      ∀ Q ∈ MvPolynomial.vanishingIdeal ℂ (S j₀), MvPolynomial.eval ξ Q = 0}.Infinite :=
    hinf.mono fun ξ hξ => ⟨h_le_hyp_11266 j₀ ξ hξ, fun Q hQ => mvpoly_poly_ideal_iff_lem_24.1 hQ ξ hξ⟩
  obtain ⟨j, h_eq_hyp_1326, h_step_hyp_38906⟩ := ((hunc n ((μ + n - 1).choose n) X A U
    (MvPolynomial.vanishingIdeal ℂ (S j₀)) hU hno h_step_hyp_57044).and (eventually_ge_atTop j₀)).exists
  obtain ⟨h_card_hyp_132, r, g, hg, hbase⟩ :=
    h_lt_hyp_1852 n c μ (A.CoreArithmeticNs172 j) (U.pull (A.proj j)) (h_eq_hyp_6454 j) (hsep j) _ (hx j)
  obtain ⟨ξ, hΔ, hQ, hnone⟩ := h_eq_hyp_1326 r g (fun i => absDef_164 j _ (hg i).1) fun ξ => by
    have h_closed_hyp_32 : {w ∈ (U.pull (A.proj j)).abs_le_lem_6 ξ | ∀ i, g i w = 0} =
        (U.pull (A.proj j)).ArtinGaloisStruct12 c (Quotient.mk'' z) μ ∩ (U.pull (A.proj j)).abs_le_lem_6 ξ := by
      rw [hbase]
      ext w
      exact ⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨⟨h₁, h₃⟩, h₁, h₂⟩, fun ⟨⟨h₁, h₃⟩, _, h₂⟩ => ⟨⟨h₁, h₂⟩, h₃⟩⟩
    rw [h_closed_hyp_32]
    exact h_card_hyp_132 ξ
  have hξ : ξ ∈ S j := hclosed j ξ hΔ (by rw [← hstab j h_step_hyp_38906]; exact hQ)
  rw [hS, hbase] at hξ
  obtain ⟨w, hw, rfl⟩ := hξ
  obtain ⟨i, hi⟩ := hnone w ⟨hw.1, rfl⟩
  exact hi (hw.2 i)

end Arithmetic2.MilnorWood.Core
