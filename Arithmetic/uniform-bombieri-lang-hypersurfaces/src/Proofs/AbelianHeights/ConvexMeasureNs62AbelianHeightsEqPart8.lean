module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart13
public import Proofs.AbelianHeights.CorollariesAbelianHeights64
public import Proofs.AbelianHeights.CorollariesAbelianHeights346
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart21
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticExistsPart2
public import Proofs.AbelianHeights.CorollariesAbelianHeightsExistsPart3
public import Proofs.AbelianHeights.CorollariesAbelianHeightsNe

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open WeierstrassCurve WeierstrassCurve.Affine

private lemma abelian_heights_eq_lem_2148 {P Q : PeriodPair} (h : P.lattice = Q.lattice) (n : ℕ) :
    P.G n = Q.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (LinearEquiv.ofEq _ _ h).toEquiv.tsum_eq]
  rfl

private lemma abelian_heights_eq_lem_2652 {τ : ℂ →+* ℂ} {W : WeierstrassCurve ℂ} {L M : PeriodPair}
    (hL : IsAbelianHeightsEqPred336 W L) (hM : IsAbelianHeightsEqPred336 (W.map τ) M) :
    M.g₂ = τ L.g₂ ∧ M.g₃ = τ L.g₃ := by
  rw [hM.1, hM.2, hL.1, hL.2, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, map_div₀, map_div₀,
    map_ofNat, map_ofNat]
  exact ⟨rfl, rfl⟩

private lemma abelian_heights_eq_lem_3158 (τ : ℂ →+* ℂ) {L L' M M' : PeriodPair}
    {s s'' : Finset ℂ} (hs : IsAbelianHeightsExistsPred136 L L' s) (hs'' : IsAbelianHeightsExistsPred136 M M' s'') (e : s ≃ s'')
    (he : ∀ t : s, M.weierstrassP (e t) = τ (L.weierstrassP t)) (h₂ : M.g₂ = τ L.g₂)
    (h₃ : M.g₃ = τ L.g₃) : M'.g₂ = τ L'.g₂ ∧ M'.g₃ = τ L'.g₃ := by
  constructor
  · rw [sum_mem_lem_284 hs'', sum_mem_lem_284 hs, ← Finset.sum_coe_sort s'',
      ← e.sum_comp, ← Finset.sum_coe_sort s, map_add, map_sum]
    simp only [he, h₂, map_sub, map_mul, map_pow, map_ofNat]
  · rw [sum_mem_lem_354 hs'', sum_mem_lem_354 hs, ← Finset.sum_coe_sort s'',
      ← e.sum_comp, ← Finset.sum_coe_sort s, map_add, map_sum]
    simp only [he, h₂, h₃, map_sub, map_mul, map_pow, map_ofNat]

private lemma abelian_heights_iff_lem_164 (hF : IsAbelianHeightsExistsPred152) (τ : ℂ ≃+* ℂ)
    {W₁ W₂ : WeierstrassCurve ℂ} {L₁ L₂ M₁ M₂ L' : PeriodPair} (hL₁ : IsAbelianHeightsEqPred336 W₁ L₁)
    (hL₂ : IsAbelianHeightsEqPred336 W₂ L₂) (hM₁ : IsAbelianHeightsEqPred336 (W₁.map (τ : ℂ →+* ℂ)) M₁)
    (hM₂ : IsAbelianHeightsEqPred336 (W₂.map (τ : ℂ →+* ℂ)) M₂) {β : ℂ} (hβ : β ≠ 0)
    (hL' : ∀ z, z ∈ L'.lattice ↔ β * z ∈ L₂.lattice) {s : Finset ℂ} (hs : IsAbelianHeightsExistsPred136 L₁ L' s) :
    ∃ (L'' : PeriodPair) (s'' : Finset ℂ), (∀ z, z ∈ L''.lattice ↔ τ β * z ∈ M₂.lattice) ∧
      IsAbelianHeightsExistsPred136 M₁ L'' s'' ∧ ∃ e : s ≃ s'', ∀ t : s,
        M₁.weierstrassP (e t) = τ (L₁.weierstrassP t) ∧
          matrixMatrixDef_236 (W₁.map (τ : ℂ →+* ℂ)) M₁ (e t) =
            schemesCurvesDef_512 (τ : ℂ →+* ℂ) (matrixMatrixDef_236 W₁ L₁ t) := by
  obtain ⟨L'', s'', hs'', e, he⟩ := abelian_heights_eq_lem_2564 hF (τ : ℂ →+* ℂ) hL₁ hM₁ hs
  obtain ⟨hg₂, hg₃⟩ := abelian_heights_eq_lem_2652 hL₁ hM₁
  obtain ⟨hm₂, h_le_hyp_13718⟩ := abelian_heights_eq_lem_2652 hL₂ hM₂
  obtain ⟨h₂, h₃⟩ := abelian_heights_eq_lem_3158 (τ : ℂ →+* ℂ) hs hs'' e (fun t ↦ (he t).1) hg₂ hg₃
  obtain ⟨L₀, h_lt_hyp_1648, h_step_hyp_33702, h_step_hyp_60216, -⟩ := deriv_iff_lem_18 L₂ hβ
  have h_step_hyp_7594 : L'.lattice = L₀.lattice := by
    ext z
    rw [hL', h_lt_hyp_1648]
  have h_step_hyp_38728 : τ β ≠ 0 := (map_ne_zero τ).mpr hβ
  obtain ⟨L₃, h_step_hyp_4766, h_le_hyp_5618, h_step_hyp_24026, -⟩ := deriv_iff_lem_18 M₂ h_step_hyp_38728
  have h_step_hyp_59322 : L''.lattice = L₃.lattice := by
    have h_le_hyp_14190 : L'.g₂ = L₀.g₂ := by rw [PeriodPair.g₂, PeriodPair.g₂, abelian_heights_eq_lem_2148 h_step_hyp_7594]
    have h_step_hyp_49966 : L'.g₃ = L₀.g₃ := by rw [PeriodPair.g₃, PeriodPair.g₃, abelian_heights_eq_lem_2148 h_step_hyp_7594]
    refine abelian_heights_eq_lem_48 ?_ ?_
    · rw [h₂, h_le_hyp_14190, h_step_hyp_33702, h_le_hyp_5618, hm₂, map_mul, map_pow]
      rfl
    · rw [h₃, h_step_hyp_49966, h_step_hyp_60216, h_step_hyp_24026, h_le_hyp_13718, map_mul, map_pow]
      rfl
  exact ⟨L'', s'', fun z ↦ by rw [h_step_hyp_59322, h_step_hyp_4766], hs'', e, he⟩

private lemma deriv_iff_lem_2 (τ : ℂ →+* ℂ) (W : WeierstrassCurve ℂ) (L M : PeriodPair)
    (u v : ℂ) :
    abelianHeightsDef_220 (W.map τ) M u = τ (abelianHeightsDef_220 W L v) ∧ derivDef_62 (W.map τ) M u = τ (derivDef_62 W L v) ↔
      M.weierstrassP u = τ (L.weierstrassP v) ∧
        M.derivWeierstrassP u = τ (L.derivWeierstrassP v) := by
  simp only [derivDef_62, abelianHeightsDef_220, map_sub, map_div₀, map_mul, map_ofNat, WeierstrassCurve.map_b₂,
    WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃]
  constructor
  · rintro ⟨hx, hy⟩
    have hP : M.weierstrassP u = τ (L.weierstrassP v) := by linear_combination hx
    exact ⟨hP, by linear_combination 2 * hy + τ W.a₁ * hP⟩
  · rintro ⟨hP, hD⟩
    rw [hP, hD]
    exact ⟨rfl, rfl⟩

private lemma deriv_eq_lem_772 (hF : IsAbelianHeightsExistsPred152) (τ : ℂ →+* ℂ)
    {W : WeierstrassCurve ℂ} {L M : PeriodPair} (hL : IsAbelianHeightsEqPred336 W L)
    (hM : IsAbelianHeightsEqPred336 (W.map τ) M) {u v : ℂ} (core_arithmetic_eq_lem_15176 : v ∉ L.lattice)
    (h : matrixMatrixDef_236 (W.map τ) M u = schemesCurvesDef_512 τ (matrixMatrixDef_236 W L v)) :
    u ∉ M.lattice ∧ M.weierstrassP u = τ (L.weierstrassP v) ∧
      M.derivWeierstrassP u = τ (L.derivWeierstrassP v) := by
  obtain ⟨h₁, e₁⟩ := abelian_heights_eq_lem_882 hF hL core_arithmetic_eq_lem_15176
  rw [e₁] at h
  simp only [schemesCurvesDef_512] at h
  have hu : u ∉ M.lattice := fun hu ↦ by
    rw [(abelian_heights_iff_lem_158 hF hM u).2 hu] at h
    exact Point.some_ne_zero _ h.symm
  obtain ⟨h₂, e₂⟩ := abelian_heights_eq_lem_882 hF hM hu
  rw [e₂, Point.some.injEq] at h
  exact ⟨hu, (deriv_iff_lem_2 τ W L M u v).1 h⟩

private lemma abelian_heights_eq_of_deriv_lem (hF : IsAbelianHeightsExistsPred152) (τ : ℂ →+* ℂ)
    {W : WeierstrassCurve ℂ} {L M : PeriodPair} (hL : IsAbelianHeightsEqPred336 W L)
    (hM : IsAbelianHeightsEqPred336 (W.map τ) M) {u v : ℂ} (hu : u ∉ M.lattice) (core_arithmetic_eq_lem_15176 : v ∉ L.lattice)
    (hP : M.weierstrassP u = τ (L.weierstrassP v))
    (hD : M.derivWeierstrassP u = τ (L.derivWeierstrassP v)) :
    matrixMatrixDef_236 (W.map τ) M u = schemesCurvesDef_512 τ (matrixMatrixDef_236 W L v) := by
  obtain ⟨h₁, e₁⟩ := abelian_heights_eq_lem_882 hF hL core_arithmetic_eq_lem_15176
  obtain ⟨h₂, e₂⟩ := abelian_heights_eq_lem_882 hF hM hu
  rw [e₁, e₂]
  simp only [schemesCurvesDef_512, Point.some.injEq]
  exact (deriv_iff_lem_2 τ W L M u v).2 ⟨hP, hD⟩

theorem abelian_heights_mem_lem_148 (hF : IsAbelianHeightsExistsPred152) (τ : ℂ ≃+* ℂ)
    {W₁ W₂ W₁' W₂' : WeierstrassCurve ℂ} (h₁ : W₁.map (τ : ℂ →+* ℂ) = W₁')
    (h₂ : W₂.map (τ : ℂ →+* ℂ) = W₂') {L₁ L₂ M₁ M₂ : PeriodPair} (hL₁ : IsAbelianHeightsEqPred336 W₁ L₁)
    (hL₂ : IsAbelianHeightsEqPred336 W₂ L₂) (hM₁ : IsAbelianHeightsEqPred336 W₁' M₁) (hM₂ : IsAbelianHeightsEqPred336 W₂' M₂)
    {β : ℂ} (h_ne_zero_hyp_1696 : β ≠ 0) (hβ : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice) :
    (∀ ω ∈ M₁.lattice, τ β * ω ∈ M₂.lattice) ∧
      ∀ (Ψ : W₁.toAffine.Point →+ W₂.toAffine.Point) (h_step_hyp_19362 : W₁'.toAffine.Point →+ W₂'.toAffine.Point),
        (∀ z, Ψ (matrixMatrixDef_236 W₁ L₁ z) = matrixMatrixDef_236 W₂ L₂ (β * z)) →
        (∀ z, h_step_hyp_19362 (matrixMatrixDef_236 W₁' M₁ z) = matrixMatrixDef_236 W₂' M₂ (τ β * z)) →
        ∀ P, IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) h₂ (Ψ P) = h_step_hyp_19362 (IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) h₁ P) := by
  subst h₁ h₂
  obtain ⟨L', hL', -⟩ := deriv_iff_lem_18 L₂ h_ne_zero_hyp_1696
  obtain ⟨s, hs⟩ := core_arithmetic_prop_lem_1794 (L := L₁) (L' := L') fun ω hω ↦ (hL' ω).mpr (hβ ω hω)
  obtain ⟨L'', s'', h_step_hyp_24320, hs'', e, he⟩ :=
    abelian_heights_iff_lem_164 hF τ hL₁ hL₂ hM₁ hM₂ h_ne_zero_hyp_1696 hL' hs
  refine ⟨fun ω hω ↦ (h_step_hyp_24320 ω).mp (hs''.1 hω), fun Ψ h_step_hyp_19362 hΨ h_le_hyp_12496 P ↦ ?_⟩
  change schemesCurvesDef_512 (τ : ℂ →+* ℂ) (Ψ P) = h_step_hyp_19362 (schemesCurvesDef_512 (τ : ℂ →+* ℂ) P)
  have h_step_hyp_38728 : τ β ≠ 0 := (map_ne_zero τ).2 h_ne_zero_hyp_1696
  have h0 : ∀ {W : WeierstrassCurve ℂ} {L : PeriodPair}, IsAbelianHeightsEqPred336 W L →
      ∀ w ∈ L.lattice, matrixMatrixDef_236 W L w = 0 := fun hL w hw ↦
    (abelian_heights_iff_lem_158 hF hL w).2 hw
  have hsub : ∀ {W : WeierstrassCurve ℂ} {L : PeriodPair}, IsAbelianHeightsEqPred336 W L → ∀ z w,
      matrixMatrixDef_236 W L (z - w) = matrixMatrixDef_236 W L z - matrixMatrixDef_236 W L w := fun hL z w ↦
    map_sub (abelianHeightsDef_606 hF hL) z w
  have h_le_hyp_2074 : ∀ {W : WeierstrassCurve ℂ},
      schemesCurvesDef_512 (τ : ℂ →+* ℂ) (0 : W.toAffine.Point) = 0 := fun {_} ↦ rfl
  have mvpoly_poly_coeff_eq_lem_106 : ∀ P Q : W₁.toAffine.Point, schemesCurvesDef_512 (τ : ℂ →+* ℂ) (P - Q) =
      schemesCurvesDef_512 (τ : ℂ →+* ℂ) P - schemesCurvesDef_512 (τ : ℂ →+* ℂ) Q :=
    map_sub (abelianHeightsDef_570 (τ : ℂ →+* ℂ))
  have hinj := inj_abs_eq_lem_24 (τ : ℂ →+* ℂ) (W := W₁)
  obtain ⟨z, rfl⟩ := surj_prop_lem_78 hF hL₁ P
  obtain ⟨z', h_step_hyp_37254⟩ := surj_prop_lem_78 hF hM₁
    (schemesCurvesDef_512 (τ : ℂ →+* ℂ) (matrixMatrixDef_236 W₁ L₁ z))
  rw [← h_step_hyp_37254, hΨ, h_le_hyp_12496]
  have h_step_hyp_7400 : ∀ t : s, matrixMatrixDef_236 (W₁.map (τ : ℂ →+* ℂ)) M₁ (z' - e t) =
      schemesCurvesDef_512 (τ : ℂ →+* ℂ) (matrixMatrixDef_236 W₁ L₁ (z - t)) := fun t ↦ by
    rw [hsub hM₁, hsub hL₁, mvpoly_poly_coeff_eq_lem_106, h_step_hyp_37254, (he t).2]
  have det_exists_lem_30 : z ∈ L'.lattice ↔ z' ∈ L''.lattice := by
    constructor
    · intro hz
      rcases hs.2.2.2 z hz with matrix_linear_eq_lem_13028 | ⟨t, ht, hzt⟩
      · have h1 : matrixMatrixDef_236 (W₁.map (τ : ℂ →+* ℂ)) M₁ z' = 0 := by
          rw [h_step_hyp_37254, h0 hL₁ z matrix_linear_eq_lem_13028, h_le_hyp_2074]
        exact hs''.1 ((abelian_heights_iff_lem_158 hF hM₁ z').1 h1)
      · have h1 : matrixMatrixDef_236 (W₁.map (τ : ℂ →+* ℂ)) M₁ (z' - e ⟨t, ht⟩) = 0 := by
          rw [h_step_hyp_7400, h0 hL₁ _ hzt, h_le_hyp_2074]
        have h2 := hs''.1 ((abelian_heights_iff_lem_158 hF hM₁ _).1 h1)
        simpa using add_mem h2 (hs''.2.1 _ (e ⟨t, ht⟩).2).1
    · intro hz
      rcases hs''.2.2.2 z' hz with matrix_linear_eq_lem_13028 | ⟨t'', ht'', hzt⟩
      · have h1 : matrixMatrixDef_236 W₁ L₁ z = 0 := hinj (by rw [← h_step_hyp_37254, h0 hM₁ _ matrix_linear_eq_lem_13028, h_le_hyp_2074])
        exact hs.1 ((abelian_heights_iff_lem_158 hF hL₁ z).1 h1)
      · obtain ⟨t, ht⟩ : ∃ t : s, e t = ⟨t'', ht''⟩ := e.surjective _
        have h1 : matrixMatrixDef_236 W₁ L₁ (z - t) = 0 := by
          apply hinj
          rw [← h_step_hyp_7400, ht, h_le_hyp_2074]
          exact h0 hM₁ _ hzt
        have h2 := hs.1 ((abelian_heights_iff_lem_158 hF hL₁ _).1 h1)
        simpa using add_mem h2 (hs.2.1 _ t.2).1
  by_cases hz : z ∈ L'.lattice
  · rw [h0 hL₂ _ ((hL' z).1 hz), h0 hM₂ _ ((h_step_hyp_24320 z').1 (det_exists_lem_30.1 hz)), h_le_hyp_2074]
  have matrix_linear_eq_lem_13028 : z ∉ L₁.lattice := fun h ↦ hz (hs.1 h)
  have hzt : ∀ t : s, z - t ∉ L₁.lattice := fun t h ↦
    hz (by simpa using add_mem (hs.1 h) (hs.2.1 _ t.2).1)
  obtain ⟨-, hP0, hD0⟩ := deriv_eq_lem_772 hF _ hL₁ hM₁ matrix_linear_eq_lem_13028 h_step_hyp_37254
  have h_step_hyp_29500 : ∀ t : s, M₁.weierstrassP (z' - e t) = τ (L₁.weierstrassP (z - t)) := fun t ↦
    (deriv_eq_lem_772 hF _ hL₁ hM₁ (hzt t) (h_step_hyp_7400 t)).2.1
  have h_step_hyp_24056 : ∀ t : s, M₁.derivWeierstrassP (z' - e t) = τ (L₁.derivWeierstrassP (z - t)) :=
    fun t ↦ (deriv_eq_lem_772 hF _ hL₁ hM₁ (hzt t) (h_step_hyp_7400 t)).2.2
  have hPe : ∀ t : s, M₁.weierstrassP (e t) = τ (L₁.weierstrassP t) := fun t ↦ (he t).1
  obtain ⟨A₁, A₂⟩ := deriv_sum_mem_lem_2 h_ne_zero_hyp_1696 hL' hs z
  obtain ⟨B₁, B₂⟩ := deriv_sum_mem_lem_2 h_step_hyp_38728 h_step_hyp_24320 hs'' z'
  refine (abelian_heights_eq_of_deriv_lem hF _ hL₂ hM₂ (fun h ↦ det_exists_lem_30.not.mp hz
    ((h_step_hyp_24320 z').2 h)) (fun h ↦ hz ((hL' z).2 h)) ?_ ?_).symm
  · rw [B₁, A₁, ← Finset.sum_coe_sort s'', ← e.sum_comp, ← Finset.sum_coe_sort s]
    simp only [RingHom.coe_coe, map_mul, map_pow, map_inv₀, map_add, map_sum, map_sub, hP0, h_step_hyp_29500,
      hPe]
  · rw [B₂, A₂, ← Finset.sum_coe_sort s'', ← e.sum_comp, ← Finset.sum_coe_sort s]
    simp only [RingHom.coe_coe, map_mul, map_pow, map_inv₀, map_add, map_sum, hD0, h_step_hyp_24056]

end Corollaries.ConvexMeasureNs62
