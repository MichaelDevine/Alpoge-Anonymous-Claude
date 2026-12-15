module
public import Proofs.AbelianHeights.CorollariesCoreArithmeticEq
public import Proofs.AbelianHeights.CorollariesRangeAbelianHeightsMem
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart4
public import Proofs.AbelianHeights.CorollariesMatrixLinear1008
public import Proofs.AbelianHeights.CorollariesAbelianHeightsMem

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine

private lemma abelian_heights_eq_of_inj_lem_18 {A B C : Type} [AddGroup A] [AddGroup B] [AddGroup C]
    (f : A →+ C) (g : B →+ C) (hg : Function.Injective g) (h : ∀ a, f a ∈ g.range) :
    ∃ φ : A →+ B, ∀ a, g (φ a) = f a := by
  choose φ hφ using fun a ↦ AddMonoidHom.mem_range.1 (h a)
  refine ⟨{ toFun := φ, map_zero' := hg ?_, map_add' := fun a b ↦ hg ?_ }, hφ⟩
  · rw [hφ, map_zero, map_zero]
  · rw [hφ, map_add f, map_add g, hφ, hφ]

open Classical in
private lemma abelian_heights_exists_lem_24 {K : Type} [Field K] (f : K →+* ℂ)
    {W : WeierstrassCurve K} {V : WeierstrassCurve ℂ} (h : W.map f = V) {x y : ℂ}
    (hxy : V.toAffine.Nonsingular x y) (hx : x ∈ f.range) (hy : y ∈ f.range) :
    ∃ T, IsAbelianHeightsExistsPred162 f h T = .some x y hxy := by
  obtain ⟨a, rfl⟩ := RingHom.mem_range.1 hx
  obtain ⟨b, rfl⟩ := RingHom.mem_range.1 hy
  subst h
  obtain ⟨_, e⟩ := abelian_heights_eq_lem_148 f rfl ((W.toAffine.map_nonsingular f.injective a b).1 hxy)
  exact ⟨_, e⟩

open Classical in
private lemma abelian_heights_eq_lem_1676 {K : Type} [Field K] (f : K →+* ℂ)
    {W : WeierstrassCurve K} {V : WeierstrassCurve ℂ} (h : W.map f = V)
    (hF : IsAbelianHeightsExistsPred152) {L : PeriodPair} (hL : IsAbelianHeightsEqPred336 V L) {Q : W.toAffine.Point}
    {w : ℂ} (hw : w ∉ L.lattice) (hQ : IsAbelianHeightsExistsPred162 f h Q = matrixMatrixDef_236 V L w) :
    f (matrixLinearDef_1008 Q) = abelianHeightsDef_220 V L w := by
  obtain ⟨hns, e⟩ := abelian_heights_eq_lem_882 hF hL hw
  rw [e] at hQ
  cases Q with
  | zero =>
    have h0 : IsAbelianHeightsExistsPred162 f h (0 : W.toAffine.Point) = 0 := map_zero _
    exact (Point.some_ne_zero _ (hQ.symm.trans h0)).elim
  | some x y hxy =>
    obtain ⟨_, e'⟩ := abelian_heights_eq_lem_148 f h hxy
    exact (Point.some.inj (e'.symm.trans hQ)).1

open Classical in
private lemma abelian_heights_exists_lem_18 (hU : IsAbelianHeightsExistsPred252) (hF : IsAbelianHeightsExistsPred152)
    {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (h : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ)
    {L : PeriodPair} (hL : IsAbelianHeightsEqPred336 (W.map σ) L) {n : ℕ} (hn : 0 < n) {t : ℂ}
    (ht : (n : ℂ) * t ∈ L.lattice) : ∃ T, IsAbelianHeightsExistsPred162 ι h T = matrixMatrixDef_236 _ L t := by
  by_cases h_step_hyp_16722 : t ∈ L.lattice
  · exact ⟨0, (map_zero _).trans ((abelian_heights_iff_lem_158 hF hL t).2 h_step_hyp_16722).symm⟩
  obtain ⟨hns, e⟩ := abelian_heights_eq_lem_882 hF hL h_step_hyp_16722
  rw [← nsmul_eq_mul] at ht
  have h_le_hyp_10786 : n • matrixMatrixDef_236 (W.map σ) L t = 0 :=
    (map_nsmul (abelianHeightsDef_606 hF hL) n t).symm.trans ((abelian_heights_iff_lem_158 hF hL _).2 ht)
  rw [e] at h_le_hyp_10786 ⊢
  obtain ⟨hx, hy⟩ := polynomial_rings_prop_lem_482 hU hF W σ hΔ hn hns h_le_hyp_10786
  exact abelian_heights_exists_lem_24 ι h hns (artin_galois_mem_of_ideal_lem_2 ι hx)
    (artin_galois_mem_of_ideal_lem_2 ι hy)

open Classical in
private lemma abelian_heights_eq_lem_1804 {F : Type} [Field F] (W : WeierstrassCurve F)
    (σ : F →+* ℂ) (ι : AlgebraicClosure F →+* ℂ)
    (h : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ) (τ : ℂ ≃+* ℂ)
    (hτ : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ) (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (hg : ∀ x, τ (ι x) = ι (g x)) (P : SchemesCurvesStruct92 W) :
    IsAbelianHeightsExistsPred162 ι h (schemesCurvesDef_452 W g P) = IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) hτ (IsAbelianHeightsExistsPred162 ι h P) := by
  cases P with
  | zero =>
    change IsAbelianHeightsExistsPred162 ι h (schemesCurvesDef_452 W g 0) = IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) hτ (IsAbelianHeightsExistsPred162 ι h 0)
    simp only [map_zero]
  | some x y hxy =>
    obtain ⟨hQ, coreArithmeticDef_482⟩ : ∃ hQ, schemesCurvesDef_452 W g (.some x y hxy) = .some (g x) (g y) hQ :=
      ⟨_, Point.map_some _ hxy⟩
    obtain ⟨h₁, e₁⟩ := abelian_heights_eq_lem_148 ι h hxy
    obtain ⟨h₂, e₂⟩ := abelian_heights_eq_lem_148 (τ : ℂ →+* ℂ) hτ h₁
    obtain ⟨h₃, e₃⟩ := abelian_heights_eq_lem_148 ι h hQ
    rw [coreArithmeticDef_482, e₁, e₂, e₃]
    simp only [RingEquiv.coe_toRingHom, hg]

open Classical in
theorem abelian_heights_iff_lem_86 (hU : IsAbelianHeightsExistsPred252) (hF : IsAbelianHeightsExistsPred152) {F : Type}
    [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (hΔ₁ : W₁.Δ ≠ 0)
    (σ : F →+* ℂ) {L₁ L₂ : PeriodPair} (hL₁ : IsAbelianHeightsEqPred336 (W₁.map σ) L₁)
    (hL₂ : IsAbelianHeightsEqPred336 (W₂.map σ) L₂) {α : F} (hα : α ≠ 0)
    (hmul : ∀ ω ∈ L₁.lattice, σ α * ω ∈ L₂.lattice) :
    ∃ (φ : SchemesCurvesStruct92 W₁ →+ SchemesCurvesStruct92 W₂) (S : Finset (SchemesCurvesStruct92 W₁)),
      (∀ T, T ∈ S ↔ T ≠ 0 ∧ φ T = 0) ∧
      (∀ g P, φ (schemesCurvesDef_452 W₁ g P) = schemesCurvesDef_452 W₂ g (φ P)) ∧
      ∀ P, φ P ≠ 0 → (∀ T ∈ S, matrixLinearDef_1008 P ≠ matrixLinearDef_1008 T) ∧
        matrixLinearDef_1008 (φ P) = (algebraMap F (AlgebraicClosure F) α)⁻¹ ^ 2 *
          (matrixLinearDef_1008 P + algebraMap F (AlgebraicClosure F) W₁.b₂ / 12 +
            ∑ T ∈ S, (matrixLinearDef_1008 (P + T) - matrixLinearDef_1008 T)) -
          algebraMap F (AlgebraicClosure F) W₂.b₂ / 12 := by
  obtain ⟨ι, hι⟩ : ∃ ι : AlgebraicClosure F →+* ℂ, ι.comp (algebraMap F _) = σ := by
    let : Algebra F ℂ := σ.toAlgebra
    exact ⟨_, (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).comp_algebraMap⟩
  have h_le_hyp_6602 : ∀ a, ι (algebraMap F _ a) = σ a := fun a ↦ RingHom.congr_fun hι a
  have hW : ∀ W : WeierstrassCurve F, (W.baseChange (AlgebraicClosure F)).map ι = W.map σ :=
    fun W ↦ by rw [WeierstrassCurve.baseChange, map_map, hι]
  have h₁ := hW W₁
  have h₂ := hW W₂
  have h_inj_hyp_18 := inj_eq_lem_336 ι h₁
  have h_inj_hyp_12 := inj_eq_lem_336 ι h₂
  obtain ⟨Ψ, hΨ⟩ := abelian_heights_eq_lem_2616 hF hL₁ hL₂ hmul
  have hβ : IsAlgebraic ℚ (σ α) := (Algebra.IsAlgebraic.isAlgebraic α).algHom σ.toRatAlgHom
  obtain ⟨φ, hφ⟩ := abelian_heights_eq_of_inj_lem_18 (Ψ.comp (IsAbelianHeightsExistsPred162 ι h₁)) (IsAbelianHeightsExistsPred162 ι h₂) h_inj_hyp_12
    (abelian_heights_prop_lem_322 hU hF W₁ W₂ hΔ₁ σ ι h₁ h₂ hL₁ hL₂ hβ hmul hΨ)
  simp only [AddMonoidHom.comp_apply] at hφ
  have h_ne_zero_hyp_1696 : σ α ≠ 0 := (map_ne_zero σ).2 hα
  obtain ⟨L', hL', -, -, -⟩ := deriv_iff_lem_18 L₂ h_ne_zero_hyp_1696
  have hle : L₁.lattice ≤ L'.lattice := fun ω hω ↦ (hL' ω).2 (hmul ω hω)
  obtain ⟨s, hs⟩ := core_arithmetic_prop_lem_1794 hle
  obtain ⟨n, hn, h_step_hyp_16⟩ := matrix_linear_lt_lem_300 hle
  have det_exists_lem_30 : ∀ P z, IsAbelianHeightsExistsPred162 ι h₁ P = matrixMatrixDef_236 _ L₁ z → (φ P = 0 ↔ z ∈ L'.lattice) := by
    intro P z hz
    rw [← map_eq_zero_iff _ h_inj_hyp_12, hφ, hz, hΨ, abelian_heights_iff_lem_158 hF hL₂, hL']
  have h_integral_hyp_50 : ∀ z t, z - t ∈ L₁.lattice →
      matrixMatrixDef_236 (W₁.map σ) L₁ z = matrixMatrixDef_236 _ L₁ t := by
    intro z t h
    have e := core_arithmetic_eq_of_matrix_lem_88 hF hL₁ (z - t) t
    rwa [sub_add_cancel, (abelian_heights_iff_lem_158 hF hL₁ _).2 h, zero_add] at e
  have : Nonempty (SchemesCurvesStruct92 W₁) := ⟨0⟩
  choose! T hT using fun t (ht : t ∈ s) ↦
    abelian_heights_exists_lem_18 hU hF W₁ hΔ₁ σ ι h₁ hL₁ hn (h_step_hyp_16 t (hs.2.1 t ht).1)
  have h_inj_hyp_76 : Set.InjOn T s := by
    intro t ht t' ht' e
    apply hs.2.2.1 t ht t' ht'
    have e₂ : matrixMatrixDef_236 (W₁.map σ) L₁ t = matrixMatrixDef_236 _ L₁ t' := by
      rw [← hT t ht, ← hT t' ht', e]
    rw [← abelian_heights_iff_lem_158 hF hL₁]
    have e₃ := core_arithmetic_eq_of_matrix_lem_88 hF hL₁ (t - t') t'
    rw [sub_add_cancel, e₂] at e₃
    exact add_right_cancel (e₃.symm.trans (zero_add _).symm)
  have hS : ∀ Q, Q ∈ s.image T ↔ Q ≠ 0 ∧ φ Q = 0 := by
    intro Q
    constructor
    · intro hQ
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hQ
      refine ⟨fun h0 ↦ (hs.2.1 t ht).2 ?_, (det_exists_lem_30 _ t (hT t ht)).2 (hs.2.1 t ht).1⟩
      rw [← abelian_heights_iff_lem_158 hF hL₁, ← hT t ht, h0, map_zero]
    · rintro ⟨h0, h_ne_zero_hyp_34⟩
      obtain ⟨z, hz⟩ := surj_prop_lem_78 hF hL₁ (IsAbelianHeightsExistsPred162 ι h₁ Q)
      have h_step_hyp_50928 := (det_exists_lem_30 Q z hz.symm).1 h_ne_zero_hyp_34
      rcases hs.2.2.2 z h_step_hyp_50928 with hz₁ | ⟨t, ht, hzt⟩
      · exact absurd (h_inj_hyp_18 (by rw [← hz, (abelian_heights_iff_lem_158 hF hL₁ z).2 hz₁, map_zero]))
          h0
      · exact Finset.mem_image.2 ⟨t, ht, h_inj_hyp_18 (by rw [hT t ht, ← hz, h_integral_hyp_50 z t hzt])⟩
  have h_lt_hyp_1166 : ∀ Q ∈ s.image T, -Q ∈ s.image T := by
    intro Q hQ
    rw [hS] at hQ ⊢
    exact ⟨neg_ne_zero.2 hQ.1, by rw [map_neg, hQ.2, neg_zero]⟩
  refine ⟨φ, s.image T, hS, ?_, ?_⟩
  ·
    intro g P
    have : CharZero (AlgebraicClosure F) := ι.charZero
    have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
    obtain ⟨τ, hτ⟩ := polynomial_rings_eq_lem_702 ι (ι.comp (g : AlgebraicClosure F →+* _))
    have h_step_hyp_54162 : ∀ a, τ (σ a) = σ a := fun a ↦ by
      rw [← h_le_hyp_6602, hτ, RingHom.comp_apply]
      exact congrArg ι (g.commutes a)
    have prop_fld_1744 : ∀ W : WeierstrassCurve F, (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := fun W ↦ by
      rw [map_map]
      congr 1
      ext a
      simp [h_step_hyp_54162]
    have h_le_hyp_12496 : ∀ z, Ψ (matrixMatrixDef_236 _ L₁ z) = matrixMatrixDef_236 _ L₂ (τ (σ α) * z) := by
      rw [h_step_hyp_54162]
      exact hΨ
    have key := abelian_heights_prop_lem_600 hF τ (prop_fld_1744 W₁) (prop_fld_1744 W₂) hL₁ hL₂ hmul hΨ h_le_hyp_12496
    have hg : ∀ x, τ (ι x) = ι (g x) := fun x ↦ hτ x
    apply h_inj_hyp_12
    rw [hφ, abelian_heights_eq_lem_1804 W₁ σ ι h₁ τ (prop_fld_1744 W₁) g hg, ← key, ← hφ,
      abelian_heights_eq_lem_1804 W₂ σ ι h₂ τ (prop_fld_1744 W₂) g hg]
  ·
    intro P hP
    obtain ⟨z, hz⟩ := surj_prop_lem_78 hF hL₁ (IsAbelianHeightsExistsPred162 ι h₁ P)
    have h_step_hyp_50928 : z ∉ L'.lattice := fun h ↦ hP ((det_exists_lem_30 P z hz.symm).2 h)
    have hz₁ : z ∉ L₁.lattice := fun h ↦ h_step_hyp_50928 (hle h)
    have hxP := abelian_heights_eq_lem_1676 ι h₁ hF hL₁ hz₁ hz.symm
    have h_step_hyp_16180 : ∀ t ∈ s, ι (matrixLinearDef_1008 (T t)) = abelianHeightsDef_220 (W₁.map σ) L₁ t := fun t ht ↦
      abelian_heights_eq_lem_1676 ι h₁ hF hL₁ (hs.2.1 t ht).2 (hT t ht)
    have hzt : ∀ t ∈ s, z - t ∉ L₁.lattice := fun t ht h ↦
      h_step_hyp_50928 (by simpa using add_mem (hle h) (hs.2.1 t ht).1)
    have h_mem_hyp_1062 : ∀ t ∈ s, ι (matrixLinearDef_1008 (P - T t)) = abelianHeightsDef_220 (W₁.map σ) L₁ (z - t) := by
      intro t ht
      refine abelian_heights_eq_lem_1676 ι h₁ hF hL₁ (hzt t ht) ?_
      rw [map_sub, hT t ht, ← hz, sub_eq_iff_eq_add, ← core_arithmetic_eq_of_matrix_lem_88 hF hL₁, sub_add_cancel]
    refine ⟨fun Q hQ hx ↦ ?_, ?_⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hQ
      have e : L₁.weierstrassP z = L₁.weierstrassP t := by
        have e' := congrArg ι hx
        rw [hxP, h_step_hyp_16180 t ht, abelianHeightsDef_220, abelianHeightsDef_220] at e'
        exact sub_left_injective e'
      rcases (hF L₁).2 z hz₁ t (hs.2.1 t ht).2 e with h | h
      · exact h_step_hyp_50928 (by simpa using add_mem (hle h) (hs.2.1 t ht).1)
      · exact h_step_hyp_50928 (by simpa using sub_mem (hle h) (hs.2.1 t ht).1)
    · apply ι.injective
      have h_step_hyp_26708 : σ α * z ∉ L₂.lattice := fun h ↦ h_step_hyp_50928 ((hL' z).2 h)
      have hx₂ : ι (matrixLinearDef_1008 (φ P)) = abelianHeightsDef_220 (W₂.map σ) L₂ (σ α * z) :=
        abelian_heights_eq_lem_1676 ι h₂ hF hL₂ h_step_hyp_26708 (by rw [hφ, ← hz, hΨ])
      have hsym : ∑ Q ∈ s.image T, matrixLinearDef_1008 (P + Q) = ∑ Q ∈ s.image T, matrixLinearDef_1008 (P - Q) :=
        Finset.sum_nbij' (fun Q ↦ -Q) (fun Q ↦ -Q) h_lt_hyp_1166 h_lt_hyp_1166 (fun Q _ ↦ neg_neg Q)
          (fun Q _ ↦ neg_neg Q) (fun Q _ ↦ by rw [sub_neg_eq_add])
      have hsum : ∑ t ∈ s, (ι (matrixLinearDef_1008 (P - T t)) - ι (matrixLinearDef_1008 (T t))) =
          ∑ t ∈ s, (L₁.weierstrassP (z - t) - L₁.weierstrassP t) :=
        Finset.sum_congr rfl fun t ht ↦ by rw [h_mem_hyp_1062 t ht, h_step_hyp_16180 t ht, abelianHeightsDef_220, abelianHeightsDef_220]; ring
      rw [Finset.sum_sub_distrib, hsym, ← Finset.sum_sub_distrib, Finset.sum_image h_inj_hyp_76, hx₂]
      simp only [map_sub, map_mul, map_pow, map_inv₀, map_add, map_div₀, map_sum, map_ofNat, h_le_hyp_6602,
        hxP, hsum]
      obtain ⟨coreArithmeticDef_660, -⟩ := deriv_sum_mem_lem_2 h_ne_zero_hyp_1696 hL' hs z
      rw [abelianHeightsDef_220, abelianHeightsDef_220, coreArithmeticDef_660, map_b₂, map_b₂]
      ring

end Corollaries
