module
public import Proofs.Weierstrass.WeierstrassLinearMapComplexEq2
public import Proofs.Weierstrass.WeierstrassRingHom
public import Proofs.Weierstrass.WeierstrassComplexEq5
public import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField15
public import Proofs.Polynomial.PolyRingHomAlgHomMem3
public import Proofs.Complex.ComplexFinset
public import Proofs.Matrix.MatrixFinrankSubmoduleIff2

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve WeierstrassCurve.Affine

section Range

variable {K : Type} [Field K] (ι : K →+* ℂ) {W : WeierstrassCurve K} {V : WeierstrassCurve ℂ}

open Classical in
private lemma mem_of_complex_lem_173 (h : W.map ι = V) {x y : ℂ}
    (hxy : V.toAffine.Nonsingular x y) (hx : x ∈ ι.fieldRange) (hy : y ∈ ι.fieldRange) :
    Point.some x y hxy ∈ (auxDef_8265 ι h).range := by
  obtain ⟨a, rfl⟩ := RingHom.mem_fieldRange.1 hx
  obtain ⟨b, rfl⟩ := RingHom.mem_fieldRange.1 hy
  subst h
  have hab : W.toAffine.Nonsingular a b := (W.toAffine.map_nonsingular ι.injective a b).1 hxy
  obtain ⟨_, e⟩ := aux_eq_lem_948 ι rfl hab
  exact ⟨_, e⟩

open Classical in
private lemma mem_of_complex_lem_44 (h : W.map ι = V) {x y : ℂ}
    (hxy : V.toAffine.Nonsingular x y) (hP : Point.some x y hxy ∈ (auxDef_8265 ι h).range) :
    x ∈ ι.fieldRange ∧ y ∈ ι.fieldRange := by
  obtain ⟨P, hP⟩ := hP
  subst h
  cases P with
  | zero =>
    have h0 : auxDef_8265 ι rfl (0 : W.toAffine.Point) = 0 := map_zero _
    exact (Point.some_ne_zero _ (hP.symm.trans h0)).elim
  | some a b hab =>
    obtain ⟨_, e⟩ := aux_eq_lem_948 ι rfl hab
    obtain ⟨rfl, rfl⟩ := Point.some.inj (e.symm.trans hP)
    exact ⟨RingHom.mem_fieldRange_self ι a, RingHom.mem_fieldRange_self ι b⟩

private lemma aux_mem_lem_369 (h : W.map ι = V) :
    V.a₁ ∈ ι.fieldRange ∧ V.a₃ ∈ ι.fieldRange ∧ V.b₂ ∈ ι.fieldRange := by
  subst h
  exact ⟨RingHom.mem_fieldRange_self ι _, RingHom.mem_fieldRange_self ι _,
    (map_b₂ W ι).symm ▸ RingHom.mem_fieldRange_self ι _⟩

private lemma mem_of_weierstrass_complex_lem_4 (h : W.map ι = V) {L : PeriodPair} {w : ℂ}
    (hp : L.weierstrassP w ∈ ι.fieldRange) (hd : L.derivWeierstrassP w ∈ ι.fieldRange) :
    aux_sym_2585 V L w ∈ ι.fieldRange ∧ weierstrassComplexDef_13 V L w ∈ ι.fieldRange := by
  obtain ⟨h₁, h₃, h₂⟩ := aux_mem_lem_369 ι h
  have hX : aux_sym_2585 V L w ∈ ι.fieldRange := sub_mem hp (div_mem h₂ (ofNat_mem _ 12))
  exact ⟨hX, div_mem (sub_mem (sub_mem hd (mul_mem h₁ hX)) h₃) (ofNat_mem _ 2)⟩

open Classical in
private lemma aux_sym_6216 (hF : weierstrassComplexDef_18) (h : W.map ι = V)
    {L : PeriodPair} (hL : weierstrassComplexDef_10 V L) {w : ℂ} (hw : w ∉ L.lattice)
    (hP : aux_sym_8733 V L w ∈ (auxDef_8265 ι h).range) :
    L.weierstrassP w ∈ ι.fieldRange ∧ L.derivWeierstrassP w ∈ ι.fieldRange := by
  obtain ⟨hns, e⟩ := eq_of_complex_lem_283 hF hL hw
  rw [e] at hP
  obtain ⟨hx, hy⟩ := mem_of_complex_lem_44 ι h hns hP
  obtain ⟨h₁, h₃, h₂⟩ := aux_mem_lem_369 ι h
  have aux_sym_2418 : L.weierstrassP w = aux_sym_2585 V L w + V.b₂ / 12 := by
    rw [aux_sym_2585, sub_add_cancel]
  have aux_sym_1682 : L.derivWeierstrassP w = 2 * weierstrassComplexDef_13 V L w + V.a₁ * aux_sym_2585 V L w + V.a₃ := by
    rw [weierstrassComplexDef_13]
    ring
  refine ⟨aux_sym_2418 ▸ add_mem hx (div_mem h₂ (ofNat_mem _ 12)), aux_sym_1682 ▸ ?_⟩
  exact add_mem (add_mem (mul_mem (ofNat_mem _ 2) hy) (mul_mem h₁ hx)) h₃

end Range

open Classical in
private lemma mem_of_weierstrass_number_field_lem (hU : weierstrassComplexDef_31) (hF : weierstrassComplexDef_18)
    {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (h : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ)
    {L : PeriodPair} (hL : weierstrassComplexDef_10 (W.map σ) L) {n : ℕ} (hn : 0 < n) {t : ℂ}
    (ht : (n : ℂ) * t ∈ L.lattice) : aux_sym_8733 _ L t ∈ (auxDef_8265 ι h).range := by
  by_cases h_step_14728 : t ∈ L.lattice
  · rw [(iff_of_complex_lem_109 hF hL t).2 h_step_14728]
    exact zero_mem _
  obtain ⟨hns, e⟩ := eq_of_complex_lem_283 hF hL h_step_14728
  rw [← nsmul_eq_mul] at ht
  have h_step_38524 : n • aux_sym_8733 (W.map σ) L t = 0 :=
    (map_nsmul (complexDef_458 hF hL) n t).symm.trans
      ((iff_of_complex_lem_109 hF hL _).2 ht)
  rw [e] at h_step_38524 ⊢
  obtain ⟨hx, hy⟩ := aux_lem_7691 hU hF W σ hΔ hn hns h_step_38524
  obtain ⟨a, ha⟩ := RingHom.mem_range.1 (aux_lem_1235 ι hx)
  obtain ⟨b, hb⟩ := RingHom.mem_range.1 (aux_lem_1235 ι hy)
  exact mem_of_complex_lem_173 ι h hns (ha ▸ RingHom.mem_fieldRange_self ι a)
    (hb ▸ RingHom.mem_fieldRange_self ι b)

open Classical in
theorem mem_of_weierstrass_number_field_lem_2 (hU : weierstrassComplexDef_31) (hF : weierstrassComplexDef_18) {F : Type}
    [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (hΔ₁ : W₁.Δ ≠ 0)
    (σ : F →+* ℂ) (ι : AlgebraicClosure F →+* ℂ)
    (h₁ : (W₁.baseChange (AlgebraicClosure F)).map ι = W₁.map σ)
    (h₂ : (W₂.baseChange (AlgebraicClosure F)).map ι = W₂.map σ) {L₁ L₂ : PeriodPair}
    (hL₁ : weierstrassComplexDef_10 (W₁.map σ) L₁) (hL₂ : weierstrassComplexDef_10 (W₂.map σ) L₂) {β : ℂ}
    (hβ : IsAlgebraic ℚ β) (hmul : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice)
    {Ψ : (W₁.map σ).toAffine.Point →+ (W₂.map σ).toAffine.Point}
    (hΨ : ∀ z, Ψ (aux_sym_8733 _ L₁ z) = aux_sym_8733 _ L₂ (β * z)) (P : auxDef_4766 W₁) :
    Ψ (auxDef_8265 ι h₁ P) ∈ (auxDef_8265 ι h₂).range := by
  obtain ⟨z, hz⟩ := aux_surjective_lem_66 hF hL₁ (auxDef_8265 ι h₁ P)
  rw [← hz, hΨ]
  by_cases h_step_23628 : β * z ∈ L₂.lattice
  · rw [(iff_of_complex_lem_109 hF hL₂ _).2 h_step_23628]
    exact zero_mem _
  have h_step_45916 : β ≠ 0 := by
    rintro rfl
    exact h_step_23628 (by simp)
  obtain ⟨L', hL', -, -, -⟩ := weierstrass_iff_of_complex_lem_2 L₂ h_step_45916
  have hle : L₁.lattice ≤ L'.lattice := fun ω hω ↦ (hL' ω).2 (hmul ω hω)
  obtain ⟨s, hs⟩ := complex_finset_exists_lem hle
  obtain ⟨n, hn, h_step_15⟩ := complex_lt_lem_19 hle
  have h_step_45087 : z ∉ L'.lattice := fun h ↦ h_step_23628 ((hL' z).1 h)
  obtain ⟨aux_sym_2418, aux_sym_1682⟩ := weierstrass_sum_eq_of_complex_lem h_step_45916 hL' hs z
  have hPz : aux_sym_8733 _ L₁ z ∈ (auxDef_8265 ι h₁).range := hz ▸ ⟨P, rfl⟩
  have h_step_26073 : ∀ t ∈ s, aux_sym_8733 _ L₁ t ∈ (auxDef_8265 ι h₁).range := fun t ht ↦
    mem_of_weierstrass_number_field_lem hU hF W₁ hΔ₁ σ ι h₁ hL₁ hn (h_step_15 t (hs.2.1 t ht).1)
  have h_step_50134 : ∀ t ∈ s, aux_sym_8733 _ L₁ (z - t) ∈ (auxDef_8265 ι h₁).range := by
    intro t ht
    have e := eq_of_complex_lem_104 hF hL₁ (z - t) t
    rw [sub_add_cancel] at e
    rw [eq_sub_of_add_eq e.symm]
    exact sub_mem hPz (h_step_26073 t ht)
  have hz₁ : z ∉ L₁.lattice := fun h ↦ h_step_45087 (hle h)
  have hzt : ∀ t ∈ s, z - t ∉ L₁.lattice := fun t ht h ↦
    h_step_45087 (by simpa using add_mem (hle h) (hs.2.1 t ht).1)
  have hR := fun w hw hP ↦ aux_sym_6216 ι hF h₁ hL₁ (w := w) hw hP
  have h_step_37646 : β ∈ ι.fieldRange := by
    obtain ⟨b, hb⟩ := RingHom.mem_range.1 (aux_lem_1235 ι hβ)
    exact hb ▸ RingHom.mem_fieldRange_self ι b
  have hp : L₂.weierstrassP (β * z) ∈ ι.fieldRange := by
    rw [aux_sym_2418]
    refine mul_mem (pow_mem (inv_mem h_step_37646) 2) (add_mem (hR z hz₁ hPz).1 (sum_mem fun t ht ↦ ?_))
    exact sub_mem (hR _ (hzt t ht) (h_step_50134 t ht)).1 (hR t (hs.2.1 t ht).2 (h_step_26073 t ht)).1
  have hd : L₂.derivWeierstrassP (β * z) ∈ ι.fieldRange := by
    rw [aux_sym_1682]
    refine mul_mem (pow_mem (inv_mem h_step_37646) 3) (add_mem (hR z hz₁ hPz).2 (sum_mem fun t ht ↦ ?_))
    exact (hR _ (hzt t ht) (h_step_50134 t ht)).2
  obtain ⟨hns, e⟩ := eq_of_complex_lem_283 hF hL₂ h_step_23628
  obtain ⟨hX, hY⟩ := mem_of_weierstrass_complex_lem_4 ι h₂ hp hd
  rw [e]
  exact mem_of_complex_lem_173 ι h₂ hns hX hY

end AuxNs3019
