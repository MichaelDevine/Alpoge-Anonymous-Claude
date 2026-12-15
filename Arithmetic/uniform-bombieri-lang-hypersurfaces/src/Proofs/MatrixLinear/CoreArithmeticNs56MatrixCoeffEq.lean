import Proofs.MatrixLinear.MilnorWoodAbsEventuallyPred14

noncomputable section

open Set Filter

namespace Arithmetic2.MilnorWood.CoreArithmeticNs56
open Hyperbolic (Space2)

private lemma matrix_coeff_eq_of_nat_deg_sum_lem {X : Type} {B : Fin 3 → X → ℝ} {α ψ κ : X → ℝ} {c : ℝ} (h₀ : B 0 = α) (h₁ : B 1 = ψ)
    (h₂ : B 2 = κ + c • α) (z : Fin 3 → ℝ) :
    ∑ i, z i • B i = (z 0 + c * z 2) • α + z 1 • ψ + z 2 • κ := by
  rw [Fin.sum_univ_three, h₀, h₁, h₂]
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma sum_eq_lem_1972 {X ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → X → ℝ) (z : ι → ℝ) (i : ι)
    (t : ℝ) : ∑ j, (z + Pi.single i t : ι → ℝ) j • B j = ∑ j, z j • B j + t • B i := by
  simp [Pi.single_apply, add_smul, Finset.sum_add_distrib]

theorem matrix_linear_eq_lem_2818 : PolynomialRingsNs1430 := by
  intro l val_fld_806 val_fld_5310 abelian_heights_ne_zero_lem_372 val_fld_4920 val_fld_6080 val_fld_3442 val_fld_2430 dual val_fld_768 core val_fld_4762 limit n
    d X _ U y κ b h_step_hyp_20834 hopen h_step_hyp_41566 hind hcan ε hε
  have h_eq_hyp_6454 := h_step_hyp_20834.1
  obtain ⟨c₁, hc₁⟩ := hcan.free
  have hfα : U.MatrixLinearNs220 U.α := (l.matrix_linear_prop_of_norm_lem_16 _ X U h_eq_hyp_6454).2.2.2.2.2.2.1
  have h_step_hyp_33618 : U.MatrixLinearNs220 (IsSuppAbsLePred y) := (val_fld_768 _ _ X U y h_eq_hyp_6454 h_step_hyp_41566).1
  have h_eq_hyp_1204 : ∀ φ, U.MatrixLinearNs220 φ → U.ConvexMeasureAlgebraNs φ := fun φ h => Submodule.subset_span h
  have h_step_hyp_8058 : U.ConvexMeasureAlgebraNs κ := by
    have h : κ = (κ + (c₁ : ℝ) • U.α) - (c₁ : ℝ) • U.α := by simp
    unfold MatrixLinearNs626.ConvexMeasureAlgebraNs at *
    rw [h]
    exact sub_mem (h_eq_hyp_1204 _ hc₁) (Submodule.smul_mem _ _ (h_eq_hyp_1204 _ hfα))
  have h_step_hyp_38670 : ∀ a b c : ℝ, U.ConvexMeasureAlgebraNs (a • U.α + b • IsSuppAbsLePred y + c • κ) := by
    intro a b c
    have h1 := h_eq_hyp_1204 _ hfα
    have h2 := h_eq_hyp_1204 _ h_step_hyp_33618
    unfold MatrixLinearNs626.ConvexMeasureAlgebraNs at *
    exact add_mem (add_mem (Submodule.smul_mem _ a h1) (Submodule.smul_mem _ b h2)) (Submodule.smul_mem _ c h_step_hyp_8058)
  have hF : ∀ a b c a' b' c' : ℝ, a = a' → b = b' → c = c' →
      a • U.α + b • IsSuppAbsLePred y + c • κ = a' • U.α + b' • IsSuppAbsLePred y + c' • κ := by
    rintro a b c _ _ _ rfl rfl rfl; rfl
  obtain ⟨B, hB⟩ : ∃ B : Fin 3 → X → ℝ, B = ![U.α, IsSuppAbsLePred y, κ + (c₁ : ℝ) • U.α] := ⟨_, rfl⟩
  have hB₀ : B 0 = U.α := by simp [hB]
  have hB₁ : B 1 = IsSuppAbsLePred y := by simp [hB]
  have hB₂ : B 2 = κ + (c₁ : ℝ) • U.α := by simp [hB]
  have h_step_hyp_23438 : ∀ i, U.MatrixLinearNs220 (B i) := by
    intro i
    fin_cases i
    · simpa [hB₀] using hfα
    · simpa [hB₁] using h_step_hyp_33618
    · simpa [hB₂] using hc₁
  have hsum := matrix_coeff_eq_of_nat_deg_sum_lem hB₀ hB₁ hB₂
  have h_step_hyp_59814 : ∀ z : Fin 3 → ℝ, U.ConvexMeasureAlgebraNs (∑ i, z i • B i) := fun z => by rw [hsum]; exact h_step_hyp_38670 _ _ _
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v : (Fin 3 → ℝ) → ℝ, v = fun z => U.convex_measure_eq_lem_7024 (∑ i, z i • B i) := ⟨_, rfl⟩
  have h_finrank_le_hyp_46 : LocallyLipschitz v := core_arithmetic_eq_lem_15176 ▸ (val_fld_2430 n X (Fin 3) U B h_step_hyp_20834 fun i => h_eq_hyp_1204 _ (h_step_hyp_23438 i)).1
  have sum_le_lem_332 : ∀ z, 0 ≤ v z := fun z => by rw [core_arithmetic_eq_lem_15176]; exact (val_fld_806 n X U _ h_step_hyp_20834 (h_step_hyp_59814 z)).1
  have hhom : ∀ s > (0 : ℝ), ∀ z, v (s • z) = s ^ (n + 1) * v z := by
    intro s hs z
    have h : ∑ i, (s • z) i • B i = s • ∑ i, z i • B i := by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
    simp only [core_arithmetic_eq_lem_15176, h]
    exact (val_fld_806 n X U _ h_step_hyp_20834 (h_step_hyp_59814 z)).2.1 s hs
  have h_step_hyp_17138 : IsMatrixLinearExistsPred468 U y κ := by
    unfold IsMatrixLinearExistsPred468
    exact ⟨h_step_hyp_20834, hopen, h_step_hyp_41566, ⟨b, hind⟩, hcan⟩
  obtain ⟨c, hc⟩ := val_fld_4762 n d X U y κ h_step_hyp_17138
  have hderiv : ∀ x, 0 < v x → DifferentiableAt ℝ v x →
      0 ≤ fderiv ℝ v x (![-(c₁ : ℝ), 0, 1] - (2 : ℝ) • ![0, 1 / 2, 0]) := by
    intro x hx hdx
    refine limit n c v x ![-(c₁ : ℝ), 0, 1] ![0, 1 / 2, 0] (2 * n + 4) h_finrank_le_hyp_46.continuous hx hdx hhom ?_
    intro w ε' hε' hpos
    rw [core_arithmetic_eq_lem_15176] at hpos
    obtain ⟨V', l', hl', h_step_hyp_12830, h_step_hyp_19796⟩ := val_fld_6080 n X U _ h_step_hyp_20834 (h_step_hyp_59814 _) hpos ε' hε'
    obtain ⟨polynomial_rings_eq_lem_2610, h_eq_hyp_9068⟩ : ∃ polynomial_rings_eq_lem_2610 : ℤ × ℤ × ℤ, polynomial_rings_eq_lem_2610 = (w 0 + c₁ * w 2, w 1, w 2) := ⟨_, rfl⟩
    obtain ⟨polynomialRingsDef_562, hvc⟩ : ∃ polynomialRingsDef_562 : ℤ × ℤ × ℤ, polynomialRingsDef_562 = polynomial_rings_eq_lem_2610 + ((c : ℤ), 0, 0) := ⟨_, rfl⟩
    have h_step_hyp_57016 : ∀ u : ℤ × ℤ × ℤ,
        U.polynomial_rings_mem_lem_2 y κ u = (u.1 : ℝ) • U.α + (u.2.1 : ℝ) • IsSuppAbsLePred y + (u.2.2 : ℝ) • κ := fun u => rfl
    have e₀ : ∑ i, ((fun i => (w i : ℝ)) - Pi.single 0 ε' : Fin 3 → ℝ) i • B i + ε' • U.α = U.polynomial_rings_mem_lem_2 y κ polynomial_rings_eq_lem_2610 := by
      rw [hsum, h_step_hyp_57016]; funext x; simp [h_eq_hyp_9068]; ring
    have primeSpectrumIdealPrimeSpectrumDef_10 : ∑ i, (fun i => (w i : ℝ)) i • B i = U.polynomial_rings_mem_lem_2 y κ polynomial_rings_eq_lem_2610 := by
      rw [hsum, h_step_hyp_57016]; funext x; simp [h_eq_hyp_9068]
    have h_sum_hyp_60 : ∑ i, ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ) : Fin 3 → ℝ) i • B i = U.polynomial_rings_mem_lem_2 y κ polynomialRingsDef_562 := by
      rw [hsum, h_step_hyp_57016]
      refine hF _ _ _ _ _ _ ?_ ?_ ?_ <;> simp [hvc, h_eq_hyp_9068]
      ring
    rw [e₀] at h_step_hyp_12830
    have h_lt_hyp_846 : (0 : ℝ) < l' := by exact_mod_cast hl'
    obtain ⟨V, h_step_hyp_62066, h_step_hyp_44284⟩ := hc polynomial_rings_eq_lem_2610 V' l' hl' h_step_hyp_12830
    rw [← hvc] at h_step_hyp_62066
    obtain ⟨⟨J, matrix_eq_zero_lem_168⟩, -⟩ := id h_step_hyp_62066
    have h_step_hyp_7674 := (l.change _ X U V J h_step_hyp_20834 matrix_eq_zero_lem_168).2.2.1
    have hH := (val_fld_5310 n X V matrix_eq_zero_lem_168.1).1
    have h_step_hyp_51656 : U.ConvexMeasureAlgebraNs ((c₁ : ℝ) • U.α) := by
      have := h_eq_hyp_1204 _ hfα
      unfold MatrixLinearNs626.ConvexMeasureAlgebraNs at *
      exact Submodule.smul_mem _ _ this
    have abs_eq_lem_1206 : (![-(c₁ : ℝ), 0, 1] ⬝ᵥ fun i => (n + 1 : ℝ) * V.IsAbsEventuallyPred14 (B i)) / (n + 1) = V.IsAbsEventuallyPred14 κ := by
      have polynomial_rings_eq_of_mvpoly_poly_lem_560 := (hH U.α (h_step_hyp_7674 _ (h_eq_hyp_1204 _ hfα))).2.1 c₁
      have matrix_linear_le_lem_250 := (hH κ (h_step_hyp_7674 _ h_step_hyp_8058)).2.2 _ (h_step_hyp_7674 _ h_step_hyp_51656)
      simp only [dotProduct, Fin.sum_univ_three, hB₀, hB₂, matrix_linear_le_lem_250, polynomial_rings_eq_of_mvpoly_poly_lem_560]
      simp
      field_simp
      ring
    refine ⟨V.deg_ne_lem, V'.deg_ne_lem / l' ^ (n + 1), (n + 1) * V'.IsAbsEventuallyPred14 U.α / l' ^ n,
      fun i => (n + 1 : ℝ) * V.IsAbsEventuallyPred14 (B i), ?_, fun t => ?_, h_step_hyp_44284, fun i t => ?_, ?_⟩
    · rw [core_arithmetic_eq_lem_15176, le_div_iff₀ (by positivity), mul_comm]
      exact h_step_hyp_19796
    · refine (val_fld_4920 n X U V' (U.polynomial_rings_mem_lem_2 y κ polynomial_rings_eq_lem_2610) U.α l' t h_step_hyp_20834 (h_step_hyp_38670 _ _ _) hfα h_lt_hyp_846 h_step_hyp_12830).trans_eq ?_
      rw [core_arithmetic_eq_lem_15176]; dsimp only; rw [sum_eq_lem_1972, primeSpectrumIdealPrimeSpectrumDef_10, hB₀]
    · have h := val_fld_4920 n X U V (U.polynomial_rings_mem_lem_2 y κ polynomialRingsDef_562) (B i) 1 t h_step_hyp_20834 (h_step_hyp_38670 _ _ _) (h_step_hyp_23438 i) one_pos
        (by rwa [one_smul])
      simp only [one_pow, div_one] at h
      refine h.trans_eq ?_
      rw [core_arithmetic_eq_lem_15176]; dsimp only; rw [sum_eq_lem_1972, h_sum_hyp_60]
    · intro M η hη
      obtain ⟨R, ha, hb', hcc⟩ := core n d M X U V y κ polynomialRingsDef_562 h_step_hyp_17138 h_step_hyp_62066 η hη
      refine ⟨R, fun m hm => ?_, fun m hm => ?_, fun m hm => ?_⟩
      · rw [abs_eq_lem_1206]; exact ha m hm
      · simpa only [hB₀] using hb' m hm
      · refine (hcc m hm).trans_eq ?_
        rw [core_arithmetic_eq_lem_15176]; dsimp only; congr 2
        rw [hsum, h_step_hyp_57016]
        refine Eq.trans (b := ((m : ℝ) * polynomialRingsDef_562.1) • U.α + ((m : ℝ) * polynomialRingsDef_562.2.1 - 1 / 2) • IsSuppAbsLePred y +
          (1 + (m : ℝ) * polynomialRingsDef_562.2.2) • κ) ?_ (hF _ _ _ _ _ _ ?_ ?_ ?_)
        · funext x; simp; ring
        all_goals simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        all_goals simp [hvc, h_eq_hyp_9068]
        ring
  obtain ⟨IsPolyCoeffNatDegLePred6, h_step_hyp_38262, -⟩ := abelian_heights_ne_zero_lem_372 n X U h_step_hyp_20834
  have h_deriv_eq_hyp_22 := val_fld_3442 (Fin 3) v _ h_finrank_le_hyp_46 sum_le_lem_332 hderiv (Pi.single 0 1)
  have hpos : ∀ t > (0 : ℝ), 0 < U.convex_measure_eq_lem_7024 (U.α + t • (κ - IsSuppAbsLePred y)) := by
    intro t ht
    have h := h_deriv_eq_hyp_22 t ht.le
    have e₁ : v (Pi.single 0 1) = U.convex_measure_eq_lem_7024 U.α := by
      rw [core_arithmetic_eq_lem_15176]; dsimp only; rw [hsum]; congr 1; funext x; simp
    have e₂ : v (Pi.single 0 1 + t • (![-(c₁ : ℝ), 0, 1] - (2 : ℝ) • ![0, 1 / 2, 0])) =
        U.convex_measure_eq_lem_7024 (U.α + t • (κ - IsSuppAbsLePred y)) := by
      rw [core_arithmetic_eq_lem_15176]; dsimp only; rw [hsum]; congr 1; funext x; simp; ring
    rw [e₁, e₂, h_step_hyp_38262] at h
    exact lt_of_lt_of_le (by exact_mod_cast IsPolyCoeffNatDegLePred6) h
  have h_step_hyp_60990 : U.ConvexMeasureAlgebraNs (κ - IsSuppAbsLePred y) := by
    convert h_step_hyp_38670 0 (-1) 1 using 1
    funext x; simp; ring
  exact dual n X U (κ - IsSuppAbsLePred y) h_step_hyp_20834 h_step_hyp_60990 (Or.inl hpos) ε hε

end Arithmetic2.MilnorWood.CoreArithmeticNs56
