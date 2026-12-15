module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart24
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart21
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart39
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticExistsPart2

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine

private lemma core_arithmetic_eq_of_matrix_lem_582 (hF : IsAbelianHeightsExistsPred152) {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : IsAbelianHeightsEqPred336 W L) (z w : ℂ) :
    matrixMatrixDef_236 W L (z - w) = matrixMatrixDef_236 W L z - matrixMatrixDef_236 W L w :=
  map_sub (abelianHeightsDef_606 hF hL) z w

private lemma deriv_iff_lem_16 (τ : ℂ ≃+* ℂ) {W : WeierstrassCurve ℂ}
    (hτ : W.map (τ : ℂ →+* ℂ) = W) (L : PeriodPair) (u v : ℂ) :
    abelianHeightsDef_220 W L u = τ (abelianHeightsDef_220 W L v) ∧ derivDef_62 W L u = τ (derivDef_62 W L v) ↔
      L.weierstrassP u = τ (L.weierstrassP v) ∧
        L.derivWeierstrassP u = τ (L.derivWeierstrassP v) := by
  have hb₂ : τ W.b₂ = W.b₂ := by
    have h := congrArg WeierstrassCurve.b₂ hτ
    rwa [WeierstrassCurve.map_b₂] at h
  have ha₁ : τ W.a₁ = W.a₁ := congrArg WeierstrassCurve.a₁ hτ
  have ha₃ : τ W.a₃ = W.a₃ := congrArg WeierstrassCurve.a₃ hτ
  simp only [derivDef_62, abelianHeightsDef_220, map_sub, map_div₀, map_mul, map_ofNat, hb₂, ha₁, ha₃]
  constructor
  · rintro ⟨hx, hy⟩
    have hP : L.weierstrassP u = τ (L.weierstrassP v) := by linear_combination hx
    exact ⟨hP, by linear_combination 2 * hy + W.a₁ * hP⟩
  · rintro ⟨hP, hD⟩
    rw [hP, hD]
    exact ⟨rfl, rfl⟩

private lemma deriv_eq_lem_524 (hF : IsAbelianHeightsExistsPred152) (τ : ℂ ≃+* ℂ)
    {W : WeierstrassCurve ℂ} (hτ : W.map (τ : ℂ →+* ℂ) = W) {L : PeriodPair}
    (hL : IsAbelianHeightsEqPred336 W L) {u v : ℂ} (core_arithmetic_eq_lem_15176 : v ∉ L.lattice)
    (h : matrixMatrixDef_236 W L u = IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) hτ (matrixMatrixDef_236 W L v)) :
    u ∉ L.lattice ∧ L.weierstrassP u = τ (L.weierstrassP v) ∧
      L.derivWeierstrassP u = τ (L.derivWeierstrassP v) := by
  obtain ⟨h₁, e₁⟩ := abelian_heights_eq_lem_882 hF hL core_arithmetic_eq_lem_15176
  obtain ⟨h₁', e₁'⟩ := abelian_heights_eq_lem_148 (τ : ℂ →+* ℂ) hτ h₁
  rw [e₁, e₁'] at h
  have hu : u ∉ L.lattice := fun hu ↦ by
    rw [(abelian_heights_iff_lem_158 hF hL u).2 hu] at h
    exact Point.some_ne_zero _ h.symm
  obtain ⟨h₂, e₂⟩ := abelian_heights_eq_lem_882 hF hL hu
  rw [e₂, Point.some.injEq] at h
  exact ⟨hu, (deriv_iff_lem_16 τ hτ L u v).1 h⟩

private lemma abelian_heights_eq_of_deriv_lem_18 (hF : IsAbelianHeightsExistsPred152) (τ : ℂ ≃+* ℂ)
    {W : WeierstrassCurve ℂ} (hτ : W.map (τ : ℂ →+* ℂ) = W) {L : PeriodPair}
    (hL : IsAbelianHeightsEqPred336 W L) {u v : ℂ} (hu : u ∉ L.lattice) (core_arithmetic_eq_lem_15176 : v ∉ L.lattice)
    (hP : L.weierstrassP u = τ (L.weierstrassP v))
    (hD : L.derivWeierstrassP u = τ (L.derivWeierstrassP v)) :
    matrixMatrixDef_236 W L u = IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) hτ (matrixMatrixDef_236 W L v) := by
  obtain ⟨h₁, e₁⟩ := abelian_heights_eq_lem_882 hF hL core_arithmetic_eq_lem_15176
  obtain ⟨h₁', e₁'⟩ := abelian_heights_eq_lem_148 (τ : ℂ →+* ℂ) hτ h₁
  obtain ⟨h₂, e₂⟩ := abelian_heights_eq_lem_882 hF hL hu
  rw [e₁, e₁', e₂, Point.some.injEq]
  exact (deriv_iff_lem_16 τ hτ L u v).2 ⟨hP, hD⟩

theorem abelian_heights_prop_lem_600 (hF : IsAbelianHeightsExistsPred152) {W₁ W₂ : WeierstrassCurve ℂ}
    (τ : ℂ ≃+* ℂ) (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁) (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂)
    {L₁ L₂ : PeriodPair} (hL₁ : IsAbelianHeightsEqPred336 W₁ L₁) (hL₂ : IsAbelianHeightsEqPred336 W₂ L₂) {β : ℂ}
    (hβ : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice) {Ψ h_step_hyp_19362 : W₁.toAffine.Point →+ W₂.toAffine.Point}
    (hΨ : ∀ z, Ψ (matrixMatrixDef_236 W₁ L₁ z) = matrixMatrixDef_236 W₂ L₂ (β * z))
    (h_le_hyp_12496 : ∀ z, h_step_hyp_19362 (matrixMatrixDef_236 W₁ L₁ z) = matrixMatrixDef_236 W₂ L₂ (τ β * z))
    (P : W₁.toAffine.Point) :
    IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) hτ₂ (Ψ P) = h_step_hyp_19362 (IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) hτ₁ P) := by
  have h0 : ∀ {W : WeierstrassCurve ℂ} {L : PeriodPair}, IsAbelianHeightsEqPred336 W L →
      ∀ w ∈ L.lattice, matrixMatrixDef_236 W L w = 0 := fun hL w hw ↦
    (abelian_heights_iff_lem_158 hF hL w).2 hw
  obtain ⟨z, rfl⟩ := surj_prop_lem_78 hF hL₁ P
  obtain ⟨z', h_step_hyp_37254⟩ := surj_prop_lem_78 hF hL₁
    (IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) hτ₁ (matrixMatrixDef_236 W₁ L₁ z))
  rw [← h_step_hyp_37254, hΨ, h_le_hyp_12496]
  rcases eq_or_ne β 0 with rfl | h_ne_zero_hyp_1696
  · rw [map_zero, zero_mul, zero_mul, h0 hL₂ 0 (zero_mem _), map_zero]
  obtain ⟨L', hL', -⟩ := deriv_iff_lem_18 L₂ h_ne_zero_hyp_1696
  obtain ⟨s, hs⟩ := core_arithmetic_prop_lem_1794 (L := L₁) (L' := L') fun ω hω ↦ (hL' ω).mpr (hβ ω hω)
  obtain ⟨L'', s'', h_step_hyp_24320, hs'', e, he⟩ := abelian_heights_eq_lem_1214 τ hF hτ₁ hτ₂ hL₁ hL₂ h_ne_zero_hyp_1696 hL' hs
  have hinj := inj_eq_lem_336 (τ : ℂ →+* ℂ) hτ₁
  have hsub : ∀ t : s, matrixMatrixDef_236 W₁ L₁ (z' - e t) =
      IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) hτ₁ (matrixMatrixDef_236 W₁ L₁ (z - t)) := fun t ↦ by
    rw [core_arithmetic_eq_of_matrix_lem_582 hF hL₁, core_arithmetic_eq_of_matrix_lem_582 hF hL₁, map_sub, h_step_hyp_37254, he]
  have det_exists_lem_30 : z ∈ L'.lattice ↔ z' ∈ L''.lattice := by
    constructor
    · intro hz
      rcases hs.2.2.2 z hz with matrix_linear_eq_lem_13028 | ⟨t, ht, hzt⟩
      · have h1 : matrixMatrixDef_236 W₁ L₁ z' = 0 := by rw [h_step_hyp_37254, h0 hL₁ z matrix_linear_eq_lem_13028, map_zero]
        exact hs''.1 ((abelian_heights_iff_lem_158 hF             hL₁ z').1 h1)
      · have h1 : matrixMatrixDef_236 W₁ L₁ (z' - e ⟨t, ht⟩) = 0 := by
          rw [hsub, h0 hL₁ _ hzt, map_zero]
        have h2 := hs''.1 ((abelian_heights_iff_lem_158 hF hL₁ _).1 h1)
        simpa using add_mem h2 (hs''.2.1 _ (e ⟨t, ht⟩).2).1
    · intro hz
      rcases hs''.2.2.2 z' hz with matrix_linear_eq_lem_13028 | ⟨t'', ht'', hzt⟩
      · have h1 : matrixMatrixDef_236 W₁ L₁ z = 0 := hinj (by rw [← h_step_hyp_37254, h0 hL₁ _ matrix_linear_eq_lem_13028, map_zero])
        exact hs.1 ((abelian_heights_iff_lem_158 hF hL₁ z).1 h1)
      · obtain ⟨t, ht⟩ : ∃ t : s, e t = ⟨t'', ht''⟩ := e.surjective _
        have h1 : matrixMatrixDef_236 W₁ L₁ (z - t) = 0 := by
          apply hinj
          rw [← hsub, map_zero, ht]
          exact h0 hL₁ _ hzt
        have h2 := hs.1 ((abelian_heights_iff_lem_158 hF hL₁ _).1 h1)
        simpa using add_mem h2 (hs.2.1 _ t.2).1
  by_cases hz : z ∈ L'.lattice
  · rw [h0 hL₂ _ ((hL' z).1 hz), h0 hL₂ _ ((h_step_hyp_24320 z').1 (det_exists_lem_30.1 hz)), map_zero]
  have matrix_linear_eq_lem_13028 : z ∉ L₁.lattice := fun h ↦ hz (hs.1 h)
  have hzt : ∀ t : s, z - t ∉ L₁.lattice := fun t h ↦
    hz (by simpa using add_mem (hs.1 h) (hs.2.1 _ t.2).1)
  obtain ⟨-, hP0, hD0⟩ := deriv_eq_lem_524 hF τ hτ₁ hL₁ matrix_linear_eq_lem_13028 h_step_hyp_37254
  have h_step_hyp_29500 : ∀ t : s, L₁.weierstrassP (z' - e t) = τ (L₁.weierstrassP (z - t)) := fun t ↦
    (deriv_eq_lem_524 hF τ hτ₁ hL₁ (hzt t) (hsub t)).2.1
  have h_step_hyp_24056 : ∀ t : s, L₁.derivWeierstrassP (z' - e t) = τ (L₁.derivWeierstrassP (z - t)) :=
    fun t ↦ (deriv_eq_lem_524 hF τ hτ₁ hL₁ (hzt t) (hsub t)).2.2
  have hPe : ∀ t : s, L₁.weierstrassP (e t) = τ (L₁.weierstrassP t) := fun t ↦
    (deriv_eq_lem_524 hF τ hτ₁ hL₁ (hs.2.1 _ t.2).2 (he t)).2.1
  obtain ⟨A₁, A₂⟩ := deriv_sum_mem_lem_2 h_ne_zero_hyp_1696 hL' hs z
  obtain ⟨B₁, B₂⟩ := deriv_sum_mem_lem_2 ((map_ne_zero τ).2 h_ne_zero_hyp_1696) h_step_hyp_24320 hs'' z'
  refine (abelian_heights_eq_of_deriv_lem_18 hF τ hτ₂ hL₂ (fun h ↦ det_exists_lem_30.not.mp hz
    ((h_step_hyp_24320 z').2 h)) (fun h ↦ hz ((hL' z).2 h)) ?_ ?_).symm
  · rw [B₁, A₁, ← Finset.sum_coe_sort s'', ← e.sum_comp, ← Finset.sum_coe_sort s]
    simp only [map_mul, map_pow, map_inv₀, map_add, map_sum, map_sub, hP0, h_step_hyp_29500, hPe]
  · rw [B₂, A₂, ← Finset.sum_coe_sort s'', ← e.sum_comp, ← Finset.sum_coe_sort s]
    simp only [map_mul, map_pow, map_inv₀, map_add, map_sum, hD0, h_step_hyp_24056]

end Corollaries
