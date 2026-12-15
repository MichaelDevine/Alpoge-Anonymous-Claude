module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart21
public import Proofs.AbelianHeights.CorollariesAbelianHeightsExistsPart3
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart39
public import Proofs.PolynomialRings.CorollariesStablePolynomialRings750
public import Proofs.CoreArithmetic.CorollariesArtinGaloisMem
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticExistsPart2
public import Proofs.MatrixLinear.CorollariesMatrixLinearIffPart2

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine

section Range

variable {K : Type} [Field K] (ι : K →+* ℂ) {W : WeierstrassCurve K} {V : WeierstrassCurve ℂ}

open Classical in
private lemma abelian_heights_mem_lem_130 (h : W.map ι = V) {x y : ℂ}
    (hxy : V.toAffine.Nonsingular x y) (hx : x ∈ ι.fieldRange) (hy : y ∈ ι.fieldRange) :
    Point.some x y hxy ∈ (IsAbelianHeightsExistsPred162 ι h).range := by
  obtain ⟨a, rfl⟩ := RingHom.mem_fieldRange.1 hx
  obtain ⟨b, rfl⟩ := RingHom.mem_fieldRange.1 hy
  subst h
  have hab : W.toAffine.Nonsingular a b := (W.toAffine.map_nonsingular ι.injective a b).1 hxy
  obtain ⟨_, e⟩ := abelian_heights_eq_lem_148 ι rfl hab
  exact ⟨_, e⟩

open Classical in
private lemma abelian_heights_mem_lem_38 (h : W.map ι = V) {x y : ℂ}
    (hxy : V.toAffine.Nonsingular x y) (hP : Point.some x y hxy ∈ (IsAbelianHeightsExistsPred162 ι h).range) :
    x ∈ ι.fieldRange ∧ y ∈ ι.fieldRange := by
  obtain ⟨P, hP⟩ := hP
  subst h
  cases P with
  | zero =>
    have h0 : IsAbelianHeightsExistsPred162 ι rfl (0 : W.toAffine.Point) = 0 := map_zero _
    exact (Point.some_ne_zero _ (hP.symm.trans h0)).elim
  | some a b hab =>
    obtain ⟨_, e⟩ := abelian_heights_eq_lem_148 ι rfl hab
    obtain ⟨rfl, rfl⟩ := Point.some.inj (e.symm.trans hP)
    exact ⟨RingHom.mem_fieldRange_self ι a, RingHom.mem_fieldRange_self ι b⟩

private lemma abelian_heights_mem_lem_24 (h : W.map ι = V) :
    V.a₁ ∈ ι.fieldRange ∧ V.a₃ ∈ ι.fieldRange ∧ V.b₂ ∈ ι.fieldRange := by
  subst h
  exact ⟨RingHom.mem_fieldRange_self ι _, RingHom.mem_fieldRange_self ι _,
    (map_b₂ W ι).symm ▸ RingHom.mem_fieldRange_self ι _⟩

private lemma abelian_heights_mem_of_deriv_lem_4 (h : W.map ι = V) {L : PeriodPair} {w : ℂ}
    (hp : L.weierstrassP w ∈ ι.fieldRange) (hd : L.derivWeierstrassP w ∈ ι.fieldRange) :
    abelianHeightsDef_220 V L w ∈ ι.fieldRange ∧ derivDef_62 V L w ∈ ι.fieldRange := by
  obtain ⟨h₁, h₃, h₂⟩ := abelian_heights_mem_lem_24 ι h
  have hX : abelianHeightsDef_220 V L w ∈ ι.fieldRange := sub_mem hp (div_mem h₂ (ofNat_mem _ 12))
  exact ⟨hX, div_mem (sub_mem (sub_mem hd (mul_mem h₁ hX)) h₃) (ofNat_mem _ 2)⟩

open Classical in
private lemma deriv_mem_lem_30 (hF : IsAbelianHeightsExistsPred152) (h : W.map ι = V)
    {L : PeriodPair} (hL : IsAbelianHeightsEqPred336 V L) {w : ℂ} (hw : w ∉ L.lattice)
    (hP : matrixMatrixDef_236 V L w ∈ (IsAbelianHeightsExistsPred162 ι h).range) :
    L.weierstrassP w ∈ ι.fieldRange ∧ L.derivWeierstrassP w ∈ ι.fieldRange := by
  obtain ⟨hns, e⟩ := abelian_heights_eq_lem_882 hF hL hw
  rw [e] at hP
  obtain ⟨hx, hy⟩ := abelian_heights_mem_lem_38 ι h hns hP
  obtain ⟨h₁, h₃, h₂⟩ := abelian_heights_mem_lem_24 ι h
  have coreArithmeticDef_660 : L.weierstrassP w = abelianHeightsDef_220 V L w + V.b₂ / 12 := by
    rw [abelianHeightsDef_220, sub_add_cancel]
  have coreArithmeticDef_430 : L.derivWeierstrassP w = 2 * derivDef_62 V L w + V.a₁ * abelianHeightsDef_220 V L w + V.a₃ := by
    rw [derivDef_62]
    ring
  refine ⟨coreArithmeticDef_660 ▸ add_mem hx (div_mem h₂ (ofNat_mem _ 12)), coreArithmeticDef_430 ▸ ?_⟩
  exact add_mem (add_mem (mul_mem (ofNat_mem _ 2) hy) (mul_mem h₁ hx)) h₃

end Range

open Classical in
private lemma abelian_heights_mem_lem_10 (hU : IsAbelianHeightsExistsPred252) (hF : IsAbelianHeightsExistsPred152)
    {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (h : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ)
    {L : PeriodPair} (hL : IsAbelianHeightsEqPred336 (W.map σ) L) {n : ℕ} (hn : 0 < n) {t : ℂ}
    (ht : (n : ℂ) * t ∈ L.lattice) : matrixMatrixDef_236 _ L t ∈ (IsAbelianHeightsExistsPred162 ι h).range := by
  by_cases h_step_hyp_16722 : t ∈ L.lattice
  · rw [(abelian_heights_iff_lem_158 hF hL t).2 h_step_hyp_16722]
    exact zero_mem _
  obtain ⟨hns, e⟩ := abelian_heights_eq_lem_882 hF hL h_step_hyp_16722
  rw [← nsmul_eq_mul] at ht
  have h_le_hyp_10786 : n • matrixMatrixDef_236 (W.map σ) L t = 0 :=
    (map_nsmul (abelianHeightsDef_606 hF hL) n t).symm.trans
      ((abelian_heights_iff_lem_158 hF hL _).2 ht)
  rw [e] at h_le_hyp_10786 ⊢
  obtain ⟨hx, hy⟩ := polynomial_rings_prop_lem_482 hU hF W σ hΔ hn hns h_le_hyp_10786
  obtain ⟨a, ha⟩ := RingHom.mem_range.1 (artin_galois_mem_of_ideal_lem_2 ι hx)
  obtain ⟨b, hb⟩ := RingHom.mem_range.1 (artin_galois_mem_of_ideal_lem_2 ι hy)
  exact abelian_heights_mem_lem_130 ι h hns (ha ▸ RingHom.mem_fieldRange_self ι a)
    (hb ▸ RingHom.mem_fieldRange_self ι b)

open Classical in
theorem abelian_heights_prop_lem_322 (hU : IsAbelianHeightsExistsPred252) (hF : IsAbelianHeightsExistsPred152) {F : Type}
    [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (hΔ₁ : W₁.Δ ≠ 0)
    (σ : F →+* ℂ) (ι : AlgebraicClosure F →+* ℂ)
    (h₁ : (W₁.baseChange (AlgebraicClosure F)).map ι = W₁.map σ)
    (h₂ : (W₂.baseChange (AlgebraicClosure F)).map ι = W₂.map σ) {L₁ L₂ : PeriodPair}
    (hL₁ : IsAbelianHeightsEqPred336 (W₁.map σ) L₁) (hL₂ : IsAbelianHeightsEqPred336 (W₂.map σ) L₂) {β : ℂ}
    (hβ : IsAlgebraic ℚ β) (hmul : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice)
    {Ψ : (W₁.map σ).toAffine.Point →+ (W₂.map σ).toAffine.Point}
    (hΨ : ∀ z, Ψ (matrixMatrixDef_236 _ L₁ z) = matrixMatrixDef_236 _ L₂ (β * z)) (P : SchemesCurvesStruct92 W₁) :
    Ψ (IsAbelianHeightsExistsPred162 ι h₁ P) ∈ (IsAbelianHeightsExistsPred162 ι h₂).range := by
  obtain ⟨z, hz⟩ := surj_prop_lem_78 hF hL₁ (IsAbelianHeightsExistsPred162 ι h₁ P)
  rw [← hz, hΨ]
  by_cases h_step_hyp_26708 : β * z ∈ L₂.lattice
  · rw [(abelian_heights_iff_lem_158 hF hL₂ _).2 h_step_hyp_26708]
    exact zero_mem _
  have h_ne_zero_hyp_1696 : β ≠ 0 := by
    rintro rfl
    exact h_step_hyp_26708 (by simp)
  obtain ⟨L', hL', -, -, -⟩ := deriv_iff_lem_18 L₂ h_ne_zero_hyp_1696
  have hle : L₁.lattice ≤ L'.lattice := fun ω hω ↦ (hL' ω).2 (hmul ω hω)
  obtain ⟨s, hs⟩ := core_arithmetic_prop_lem_1794 hle
  obtain ⟨n, hn, h_step_hyp_16⟩ := matrix_linear_lt_lem_300 hle
  have h_step_hyp_50928 : z ∉ L'.lattice := fun h ↦ h_step_hyp_26708 ((hL' z).1 h)
  obtain ⟨coreArithmeticDef_660, coreArithmeticDef_430⟩ := deriv_sum_mem_lem_2 h_ne_zero_hyp_1696 hL' hs z
  have hPz : matrixMatrixDef_236 _ L₁ z ∈ (IsAbelianHeightsExistsPred162 ι h₁).range := hz ▸ ⟨P, rfl⟩
  have h_step_hyp_29500 : ∀ t ∈ s, matrixMatrixDef_236 _ L₁ t ∈ (IsAbelianHeightsExistsPred162 ι h₁).range := fun t ht ↦
    abelian_heights_mem_lem_10 hU hF W₁ hΔ₁ σ ι h₁ hL₁ hn (h_step_hyp_16 t (hs.2.1 t ht).1)
  have h_mem_hyp_3894 : ∀ t ∈ s, matrixMatrixDef_236 _ L₁ (z - t) ∈ (IsAbelianHeightsExistsPred162 ι h₁).range := by
    intro t ht
    have e := core_arithmetic_eq_of_matrix_lem_88 hF hL₁ (z - t) t
    rw [sub_add_cancel] at e
    rw [eq_sub_of_add_eq e.symm]
    exact sub_mem hPz (h_step_hyp_29500 t ht)
  have hz₁ : z ∉ L₁.lattice := fun h ↦ h_step_hyp_50928 (hle h)
  have hzt : ∀ t ∈ s, z - t ∉ L₁.lattice := fun t ht h ↦
    h_step_hyp_50928 (by simpa using add_mem (hle h) (hs.2.1 t ht).1)
  have hR := fun w hw hP ↦ deriv_mem_lem_30 ι hF h₁ hL₁ (w := w) hw hP
  have h_prod_mem_hyp_30 : β ∈ ι.fieldRange := by
    obtain ⟨b, hb⟩ := RingHom.mem_range.1 (artin_galois_mem_of_ideal_lem_2 ι hβ)
    exact hb ▸ RingHom.mem_fieldRange_self ι b
  have hp : L₂.weierstrassP (β * z) ∈ ι.fieldRange := by
    rw [coreArithmeticDef_660]
    refine mul_mem (pow_mem (inv_mem h_prod_mem_hyp_30) 2) (add_mem (hR z hz₁ hPz).1 (sum_mem fun t ht ↦ ?_))
    exact sub_mem (hR _ (hzt t ht) (h_mem_hyp_3894 t ht)).1 (hR t (hs.2.1 t ht).2 (h_step_hyp_29500 t ht)).1
  have hd : L₂.derivWeierstrassP (β * z) ∈ ι.fieldRange := by
    rw [coreArithmeticDef_430]
    refine mul_mem (pow_mem (inv_mem h_prod_mem_hyp_30) 3) (add_mem (hR z hz₁ hPz).2 (sum_mem fun t ht ↦ ?_))
    exact (hR _ (hzt t ht) (h_mem_hyp_3894 t ht)).2
  obtain ⟨hns, e⟩ := abelian_heights_eq_lem_882 hF hL₂ h_step_hyp_26708
  obtain ⟨hX, hY⟩ := abelian_heights_mem_of_deriv_lem_4 ι h₂ hp hd
  rw [e]
  exact abelian_heights_mem_lem_130 ι h₂ hns hX hY

end Corollaries
