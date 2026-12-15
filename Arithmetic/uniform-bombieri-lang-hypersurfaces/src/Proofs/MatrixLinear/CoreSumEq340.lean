import Proofs.PolynomialRings.MilnorWoodComp

noncomputable section

open Set Filter

namespace Arithmetic2.MilnorWood.Core

private lemma sum_eq_lem_340 {X : Type} {B : Fin 3 → X → ℝ} {α ψ κ : X → ℝ} {c m : ℝ} (h₀ : B 0 = α)
    (h₁ : B 1 = m • ψ + c • α) (h₂ : B 2 = κ + c • α) (z : Fin 3 → ℝ) :
    ∑ i, z i • B i = (z 0 + c * z 1 + c * z 2) • α + (m * z 1) • ψ + z 2 • κ := by
  rw [Fin.sum_univ_three, h₀, h₁, h₂]
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma sum_eq_lem_1972 {X ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → X → ℝ) (z : ι → ℝ) (i : ι)
    (t : ℝ) : ∑ j, (z + Pi.single i t : ι → ℝ) j • B j = ∑ j, z j • B j + t • B i := by
  simp [Pi.single_apply, add_smul, Finset.sum_add_distrib]

theorem matrix_linear_eq_lem_12636 : IsPolynomialRingsEqPred1128 := by
  intro l e between val_fld_4762 n m X _ A U ψ κ θ h_step_hyp_17138 ε hε
  have h_step_hyp_20834 := h_step_hyp_17138.core_arithmetic_prop_lem_162
  have h_eq_hyp_6454 := h_step_hyp_20834.1
  have hm : (0 : ℝ) < m := by exact_mod_cast h_step_hyp_17138.pos
  have hm0 : (m : ℝ) ≠ 0 := hm.ne'
  obtain ⟨c₁, h_mem_hyp_1904, h_step_hyp_33618⟩ := h_step_hyp_17138.free
  have hfα : U.MatrixLinearNs220 U.α := (l.matrix_linear_prop_of_norm_lem_16 _ X U h_eq_hyp_6454).2.2.2.2.2.2.1
  have h_eq_hyp_1204 : ∀ φ, U.MatrixLinearNs220 φ → U.ConvexMeasureAlgebraNs φ := fun φ h => Submodule.subset_span h
  have h_step_hyp_51656 : U.ConvexMeasureAlgebraNs ((c₁ : ℝ) • U.α) := by
    have := h_eq_hyp_1204 _ hfα
    unfold MatrixLinearNs626.ConvexMeasureAlgebraNs at *
    exact Submodule.smul_mem _ _ this
  have h_step_hyp_8058 : U.ConvexMeasureAlgebraNs κ := by
    have h : κ = (κ + (c₁ : ℝ) • U.α) - (c₁ : ℝ) • U.α := by simp
    have h1 := h_eq_hyp_1204 _ h_mem_hyp_1904
    unfold MatrixLinearNs626.ConvexMeasureAlgebraNs at *
    rw [h]
    exact sub_mem h1 h_step_hyp_51656
  have h_step_hyp_56020 : U.ConvexMeasureAlgebraNs ψ := by
    have h : ψ = (m : ℝ)⁻¹ • (((m : ℝ) • ψ + (c₁ : ℝ) • U.α) - (c₁ : ℝ) • U.α) := by
      simp [smul_smul, inv_mul_cancel₀ hm0]
    have h1 := h_eq_hyp_1204 _ h_step_hyp_33618
    unfold MatrixLinearNs626.ConvexMeasureAlgebraNs at *
    rw [h]
    exact Submodule.smul_mem _ _ (sub_mem h1 h_step_hyp_51656)
  have h_step_hyp_38670 : ∀ a b c : ℝ, U.ConvexMeasureAlgebraNs (a • U.α + b • ψ + c • κ) := by
    intro a b c
    have h1 := h_eq_hyp_1204 _ hfα
    unfold MatrixLinearNs626.ConvexMeasureAlgebraNs at *
    exact add_mem (add_mem (Submodule.smul_mem _ a h1) (Submodule.smul_mem _ b h_step_hyp_56020)) (Submodule.smul_mem _ c h_step_hyp_8058)
  have h_step_hyp_16344 : ∀ u : ℤ × ℤ × ℤ,
      U.coreArithmeticDef_1216 ((m : ℝ) • ψ) κ u = (u.1 : ℝ) • U.α + ((m : ℝ) * u.2.1) • ψ + (u.2.2 : ℝ) • κ := by
    intro u; funext x; simp only [MatrixLinearNs626.coreArithmeticDef_1216, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  obtain ⟨B, hB⟩ : ∃ B : Fin 3 → X → ℝ, B = ![U.α, (m : ℝ) • ψ + (c₁ : ℝ) • U.α, κ + (c₁ : ℝ) • U.α] := ⟨_, rfl⟩
  have hB₀ : B 0 = U.α := by simp [hB]
  have hB₁ : B 1 = (m : ℝ) • ψ + (c₁ : ℝ) • U.α := by simp [hB]
  have hB₂ : B 2 = κ + (c₁ : ℝ) • U.α := by simp [hB]
  have h_step_hyp_23438 : ∀ i, U.MatrixLinearNs220 (B i) := by
    intro i
    fin_cases i
    · simpa [hB₀] using hfα
    · simpa [hB₁] using h_step_hyp_33618
    · simpa [hB₂] using h_mem_hyp_1904
  have hsum := sum_eq_lem_340 hB₀ hB₁ hB₂
  have h_step_hyp_59814 : ∀ z : Fin 3 → ℝ, U.ConvexMeasureAlgebraNs (∑ i, z i • B i) := fun z => by rw [hsum]; exact h_step_hyp_38670 _ _ _
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v : (Fin 3 → ℝ) → ℝ, v = fun z => U.convex_measure_eq_lem_7024 (∑ i, z i • B i) := ⟨_, rfl⟩
  have h_finrank_le_hyp_46 : LocallyLipschitz v := core_arithmetic_eq_lem_15176 ▸ (e.val_fld_2430 n X (Fin 3) U B h_step_hyp_20834 fun i => h_eq_hyp_1204 _ (h_step_hyp_23438 i)).1
  have sum_le_lem_332 : ∀ z, 0 ≤ v z := fun z => by rw [core_arithmetic_eq_lem_15176]; exact (e.val_fld_806 n X U _ h_step_hyp_20834 (h_step_hyp_59814 z)).1
  have hhom : ∀ s > (0 : ℝ), ∀ z, v (s • z) = s ^ (n + 1) * v z := by
    intro s hs z
    have h : ∑ i, (s • z) i • B i = s • ∑ i, z i • B i := by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
    simp only [core_arithmetic_eq_lem_15176, h]
    exact (e.val_fld_806 n X U _ h_step_hyp_20834 (h_step_hyp_59814 z)).2.1 s hs
  obtain ⟨c, hc⟩ := h_step_hyp_17138.exact
  have hderiv : ∀ x, 0 < v x → DifferentiableAt ℝ v x →
      0 ≤ fderiv ℝ v x (![-(c₁ : ℝ), 0, 1] - (2 : ℝ) • ![-(c₁ : ℝ) / (2 * m), 1 / (2 * m), 0]) := by
    intro x hx hdx
    refine e.limit n (c + 1) v x ![-(c₁ : ℝ), 0, 1] ![-(c₁ : ℝ) / (2 * m), 1 / (2 * m), 0] (2 * n + 4)
      h_finrank_le_hyp_46.continuous hx hdx hhom ?_
    intro w ε' hε' hpos
    rw [core_arithmetic_eq_lem_15176] at hpos
    obtain ⟨V', l', hl', h_step_hyp_12830, h_step_hyp_19796⟩ := e.val_fld_6080 n X U _ h_step_hyp_20834 (h_step_hyp_59814 _) hpos ε' hε'
    obtain ⟨polynomial_rings_eq_lem_2610, h_eq_hyp_9068⟩ : ∃ polynomial_rings_eq_lem_2610 : ℤ × ℤ × ℤ, polynomial_rings_eq_lem_2610 = (w 0 + c₁ * w 1 + c₁ * w 2, w 1, w 2) := ⟨_, rfl⟩
    obtain ⟨polynomialRingsDef_562, hvc⟩ : ∃ polynomialRingsDef_562 : ℤ × ℤ × ℤ, polynomialRingsDef_562 = polynomial_rings_eq_lem_2610 + (((c + 1 : ℕ) : ℤ), 0, 0) := ⟨_, rfl⟩
    have e₀ : ∑ i, ((fun i => (w i : ℝ)) - Pi.single 0 ε' : Fin 3 → ℝ) i • B i + ε' • U.α =
        U.coreArithmeticDef_1216 ((m : ℝ) • ψ) κ polynomial_rings_eq_lem_2610 := by
      rw [hsum, h_step_hyp_16344]; funext x; simp [h_eq_hyp_9068]; ring
    have primeSpectrumIdealPrimeSpectrumDef_10 : ∑ i, (fun i => (w i : ℝ)) i • B i = U.coreArithmeticDef_1216 ((m : ℝ) • ψ) κ polynomial_rings_eq_lem_2610 := by
      rw [hsum, h_step_hyp_16344]; funext x; simp [h_eq_hyp_9068]
    have h_sum_hyp_60 : ∑ i, ((fun i => (w i : ℝ)) + Pi.single 0 ((c + 1 : ℕ) : ℝ) : Fin 3 → ℝ) i • B i =
        U.coreArithmeticDef_1216 ((m : ℝ) • ψ) κ polynomialRingsDef_562 := by
      rw [hsum, h_step_hyp_16344]; funext x; simp [hvc, h_eq_hyp_9068]; ring_nf; simp
    rw [e₀] at h_step_hyp_12830
    have h_lt_hyp_846 : (0 : ℝ) < l' := by exact_mod_cast hl'
    have h_step_hyp_13198 : U.ConvexMeasureAlgebraNs (U.coreArithmeticDef_1216 ((m : ℝ) • ψ) κ polynomial_rings_eq_lem_2610) := by rw [h_step_hyp_16344]; exact h_step_hyp_38670 _ _ _
    obtain ⟨V, h_step_hyp_62066, h_step_hyp_44284⟩ := val_fld_4762 n c l' X U V' _ h_step_hyp_20834 h_step_hyp_13198 (hc polynomial_rings_eq_lem_2610) hl' h_step_hyp_12830
    have h_cont_hyp_170 : U.coreArithmeticDef_1216 ((m : ℝ) • ψ) κ polynomial_rings_eq_lem_2610 + ((c : ℝ) + 1) • U.α = U.coreArithmeticDef_1216 ((m : ℝ) • ψ) κ polynomialRingsDef_562 := by
      rw [h_step_hyp_16344, h_step_hyp_16344]; funext x; simp [hvc, h_eq_hyp_9068]; ring
    rw [h_cont_hyp_170] at h_step_hyp_62066
    obtain ⟨⟨J, matrix_eq_zero_lem_168⟩, -⟩ := id h_step_hyp_62066
    have h_step_hyp_7674 := (l.change _ X U V J h_step_hyp_20834 matrix_eq_zero_lem_168).2.2.1
    have hH := (e.val_fld_5310 n X V matrix_eq_zero_lem_168.1).1
    have abs_eq_lem_1206 : (![-(c₁ : ℝ), 0, 1] ⬝ᵥ fun i => (n + 1 : ℝ) * V.IsAbsEventuallyPred14 (B i)) / (n + 1) = V.IsAbsEventuallyPred14 κ := by
      have polynomial_rings_eq_of_mvpoly_poly_lem_560 := (hH U.α (h_step_hyp_7674 _ (h_eq_hyp_1204 _ hfα))).2.1 c₁
      have matrix_linear_le_lem_250 := (hH κ (h_step_hyp_7674 _ h_step_hyp_8058)).2.2 _ (h_step_hyp_7674 _ h_step_hyp_51656)
      simp only [dotProduct, Fin.sum_univ_three, hB₀, hB₂, matrix_linear_le_lem_250, polynomial_rings_eq_of_mvpoly_poly_lem_560]
      simp
      field_simp
      ring
    refine ⟨V.deg_ne_lem, V'.deg_ne_lem / l' ^ (n + 1), (n + 1) * V'.IsAbsEventuallyPred14 U.α / l' ^ n,
      fun i => (n + 1 : ℝ) * V.IsAbsEventuallyPred14 (B i), ?_, fun t => ?_, ?_, fun i t => ?_, ?_⟩
    · rw [core_arithmetic_eq_lem_15176, le_div_iff₀ (by positivity), mul_comm]
      exact h_step_hyp_19796
    · refine (e.val_fld_4920 n X U V' (U.coreArithmeticDef_1216 ((m : ℝ) • ψ) κ polynomial_rings_eq_lem_2610) U.α l' t h_step_hyp_20834 h_step_hyp_13198 hfα h_lt_hyp_846 h_step_hyp_12830).trans_eq ?_
      rw [core_arithmetic_eq_lem_15176]; dsimp only; rw [sum_eq_lem_1972, primeSpectrumIdealPrimeSpectrumDef_10, hB₀]
    · push_cast; exact h_step_hyp_44284
    · have h := e.val_fld_4920 n X U V (U.coreArithmeticDef_1216 ((m : ℝ) • ψ) κ polynomialRingsDef_562) (B i) 1 t h_step_hyp_20834 (by rw [h_step_hyp_16344]; exact h_step_hyp_38670 _ _ _)
        (h_step_hyp_23438 i) one_pos (by rwa [one_smul])
      simp only [one_pow, div_one] at h
      refine h.trans_eq ?_
      rw [core_arithmetic_eq_lem_15176]; dsimp only; rw [sum_eq_lem_1972, h_sum_hyp_60]
    · intro M η hη
      obtain ⟨R, ha, hb', hcc⟩ := between n m M X A U V ψ κ θ polynomialRingsDef_562 h_step_hyp_17138 h_step_hyp_62066 η hη
      refine ⟨R, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
      · rw [abs_eq_lem_1206]; exact ha k hk
      · simpa only [hB₀] using hb' k hk
      · refine (hcc k hk).trans_eq ?_
        rw [core_arithmetic_eq_lem_15176]; dsimp only; congr 2
        rw [hsum, h_step_hyp_16344]
        funext x
        simp [hvc, h_eq_hyp_9068, Matrix.vecHead, Matrix.vecTail]
        field_simp
        ring
  obtain ⟨IsPolyCoeffNatDegLePred6, h_step_hyp_38262, -⟩ := e.abelian_heights_ne_zero_lem_372 n X U h_step_hyp_20834
  have h_deriv_eq_hyp_22 := e.val_fld_3442 (Fin 3) v _ h_finrank_le_hyp_46 sum_le_lem_332 hderiv (Pi.single 0 1)
  have hpos : ∀ t > (0 : ℝ), 0 < U.convex_measure_eq_lem_7024 (U.α + t • (κ - ψ)) := by
    intro t ht
    have h := h_deriv_eq_hyp_22 t ht.le
    have e₁ : v (Pi.single 0 1) = U.convex_measure_eq_lem_7024 U.α := by
      rw [core_arithmetic_eq_lem_15176]; dsimp only; rw [hsum]; congr 1; funext x; simp
    have e₂ : v (Pi.single 0 1 + t • (![-(c₁ : ℝ), 0, 1] - (2 : ℝ) • ![-(c₁ : ℝ) / (2 * m), 1 / (2 * m), 0])) =
        U.convex_measure_eq_lem_7024 (U.α + t • (κ - ψ)) := by
      rw [core_arithmetic_eq_lem_15176]; dsimp only; rw [hsum]; congr 1; funext x; simp; field_simp; ring
    rw [e₁, e₂, h_step_hyp_38262] at h
    exact lt_of_lt_of_le (by exact_mod_cast IsPolyCoeffNatDegLePred6) h
  have h_step_hyp_60990 : U.ConvexMeasureAlgebraNs (κ - ψ) := by
    convert h_step_hyp_38670 0 (-1) 1 using 1
    funext x; simp; ring
  exact e.dual n X U (κ - ψ) h_step_hyp_20834 h_step_hyp_60990 (Or.inl hpos) ε hε

end Arithmetic2.MilnorWood.Core
