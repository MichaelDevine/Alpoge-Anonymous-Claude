module
public import Proofs.Weierstrass.WeierstrassRingHomComplexEq
public import Proofs.Weierstrass.WeierstrassNumberFieldRingHomMem2
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq33
public import Proofs.Weierstrass.WeierstrassPolyRingHom2
public import Proofs.Weierstrass.WeierstrassNumberFieldRingHomMem

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve WeierstrassCurve.Affine

private lemma aux_eq_lem_12885 {A B C : Type} [AddGroup A] [AddGroup B] [AddGroup C]
    (f : A →+ C) (g : B →+ C) (hg : Function.Injective g) (h : ∀ a, f a ∈ g.range) :
    ∃ φ : A →+ B, ∀ a, g (φ a) = f a := by
  choose φ hφ using fun a ↦ AddMonoidHom.mem_range.1 (h a)
  refine ⟨{ toFun := φ, map_zero' := hg ?_, map_add' := fun a b ↦ hg ?_ }, hφ⟩
  · rw [hφ, map_zero, map_zero]
  · rw [hφ, map_add f, map_add g, hφ, hφ]

open Classical in
private lemma eq_of_weierstrass_ring_hom_lem_5 {K : Type} [Field K] (f : K →+* ℂ)
    {W : WeierstrassCurve K} {V : WeierstrassCurve ℂ} (h : W.map f = V) {x y : ℂ}
    (hxy : V.toAffine.Nonsingular x y) (hx : x ∈ f.range) (hy : y ∈ f.range) :
    ∃ T, auxDef_8265 f h T = .some x y hxy := by
  obtain ⟨a, rfl⟩ := RingHom.mem_range.1 hx
  obtain ⟨b, rfl⟩ := RingHom.mem_range.1 hy
  subst h
  obtain ⟨_, e⟩ := aux_eq_lem_948 f rfl ((W.toAffine.map_nonsingular f.injective a b).1 hxy)
  exact ⟨_, e⟩

open Classical in
private lemma eq_of_weierstrass_ring_hom_lem_16 {K : Type} [Field K] (f : K →+* ℂ)
    {W : WeierstrassCurve K} {V : WeierstrassCurve ℂ} (h : W.map f = V)
    (hF : weierstrassComplexDef_18) {L : PeriodPair} (hL : weierstrassComplexDef_10 V L) {Q : W.toAffine.Point}
    {w : ℂ} (hw : w ∉ L.lattice) (hQ : auxDef_8265 f h Q = aux_sym_8733 V L w) :
    f (aux_sym_6969 Q) = aux_sym_2585 V L w := by
  obtain ⟨hns, e⟩ := eq_of_complex_lem_283 hF hL hw
  rw [e] at hQ
  cases Q with
  | zero =>
    have h0 : auxDef_8265 f h (0 : W.toAffine.Point) = 0 := map_zero _
    exact (Point.some_ne_zero _ (hQ.symm.trans h0)).elim
  | some x y hxy =>
    obtain ⟨_, e'⟩ := aux_eq_lem_948 f h hxy
    exact (Point.some.inj (e'.symm.trans hQ)).1

open Classical in
private lemma eq_of_weierstrass_number_field_lem (hU : weierstrassComplexDef_31) (hF : weierstrassComplexDef_18)
    {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (h : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ)
    {L : PeriodPair} (hL : weierstrassComplexDef_10 (W.map σ) L) {n : ℕ} (hn : 0 < n) {t : ℂ}
    (ht : (n : ℂ) * t ∈ L.lattice) : ∃ T, auxDef_8265 ι h T = aux_sym_8733 _ L t := by
  by_cases h_step_14728 : t ∈ L.lattice
  · exact ⟨0, (map_zero _).trans ((iff_of_complex_lem_109 hF hL t).2 h_step_14728).symm⟩
  obtain ⟨hns, e⟩ := eq_of_complex_lem_283 hF hL h_step_14728
  rw [← nsmul_eq_mul] at ht
  have h_step_38524 : n • aux_sym_8733 (W.map σ) L t = 0 :=
    (map_nsmul (complexDef_458 hF hL) n t).symm.trans ((iff_of_complex_lem_109 hF hL _).2 ht)
  rw [e] at h_step_38524 ⊢
  obtain ⟨hx, hy⟩ := aux_lem_7691 hU hF W σ hΔ hn hns h_step_38524
  exact eq_of_weierstrass_ring_hom_lem_5 ι h hns (aux_lem_1235 ι hx)
    (aux_lem_1235 ι hy)

open Classical in
private lemma ring_hom_complex_eq_of_weierstrass_lem_2 {F : Type} [Field F] (W : WeierstrassCurve F)
    (σ : F →+* ℂ) (ι : AlgebraicClosure F →+* ℂ)
    (h : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ) (τ : ℂ ≃+* ℂ)
    (hτ : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ) (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (hg : ∀ x, τ (ι x) = ι (g x)) (P : auxDef_4766 W) :
    auxDef_8265 ι h (aux_sym_5431 W g P) = auxDef_8265 (τ : ℂ →+* ℂ) hτ (auxDef_8265 ι h P) := by
  cases P with
  | zero =>
    change auxDef_8265 ι h (aux_sym_5431 W g 0) = auxDef_8265 (τ : ℂ →+* ℂ) hτ (auxDef_8265 ι h 0)
    simp only [map_zero]
  | some x y hxy =>
    obtain ⟨hQ, aux_sym_1855⟩ : ∃ hQ, aux_sym_5431 W g (.some x y hxy) = .some (g x) (g y) hQ :=
      ⟨_, Point.map_some _ hxy⟩
    obtain ⟨h₁, e₁⟩ := aux_eq_lem_948 ι h hxy
    obtain ⟨h₂, e₂⟩ := aux_eq_lem_948 (τ : ℂ →+* ℂ) hτ h₁
    obtain ⟨h₃, e₃⟩ := aux_eq_lem_948 ι h hQ
    rw [aux_sym_1855, e₁, e₂, e₃]
    simp only [RingEquiv.coe_toRingHom, hg]

open Classical in
theorem alg_hom_finset_iff_of_weierstrass_lem (hU : weierstrassComplexDef_31) (hF : weierstrassComplexDef_18) {F : Type}
    [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (hΔ₁ : W₁.Δ ≠ 0)
    (σ : F →+* ℂ) {L₁ L₂ : PeriodPair} (hL₁ : weierstrassComplexDef_10 (W₁.map σ) L₁)
    (hL₂ : weierstrassComplexDef_10 (W₂.map σ) L₂) {α : F} (hα : α ≠ 0)
    (hmul : ∀ ω ∈ L₁.lattice, σ α * ω ∈ L₂.lattice) :
    ∃ (φ : auxDef_4766 W₁ →+ auxDef_4766 W₂) (S : Finset (auxDef_4766 W₁)),
      (∀ T, T ∈ S ↔ T ≠ 0 ∧ φ T = 0) ∧
      (∀ g P, φ (aux_sym_5431 W₁ g P) = aux_sym_5431 W₂ g (φ P)) ∧
      ∀ P, φ P ≠ 0 → (∀ T ∈ S, aux_sym_6969 P ≠ aux_sym_6969 T) ∧
        aux_sym_6969 (φ P) = (algebraMap F (AlgebraicClosure F) α)⁻¹ ^ 2 *
          (aux_sym_6969 P + algebraMap F (AlgebraicClosure F) W₁.b₂ / 12 +
            ∑ T ∈ S, (aux_sym_6969 (P + T) - aux_sym_6969 T)) -
          algebraMap F (AlgebraicClosure F) W₂.b₂ / 12 := by
  obtain ⟨ι, hι⟩ : ∃ ι : AlgebraicClosure F →+* ℂ, ι.comp (algebraMap F _) = σ := by
    let : Algebra F ℂ := σ.toAlgebra
    exact ⟨_, (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).comp_algebraMap⟩
  have h_step_23635 : ∀ a, ι (algebraMap F _ a) = σ a := fun a ↦ RingHom.congr_fun hι a
  have hW : ∀ W : WeierstrassCurve F, (W.baseChange (AlgebraicClosure F)).map ι = W.map σ :=
    fun W ↦ by rw [WeierstrassCurve.baseChange, map_map, hι]
  have h₁ := hW W₁
  have h₂ := hW W₂
  have h_step_3465 := aux_injective_lem_246 ι h₁
  have h_step_3273 := aux_injective_lem_246 ι h₂
  obtain ⟨Ψ, hΨ⟩ := eq_of_weierstrass_complex_lem_12 hF hL₁ hL₂ hmul
  have hβ : IsAlgebraic ℚ (σ α) := (Algebra.IsAlgebraic.isAlgebraic α).algHom σ.toRatAlgHom
  obtain ⟨φ, hφ⟩ := aux_eq_lem_12885 (Ψ.comp (auxDef_8265 ι h₁)) (auxDef_8265 ι h₂) h_step_3273
    (mem_of_weierstrass_number_field_lem_2 hU hF W₁ W₂ hΔ₁ σ ι h₁ h₂ hL₁ hL₂ hβ hmul hΨ)
  simp only [AddMonoidHom.comp_apply] at hφ
  have h_step_45916 : σ α ≠ 0 := (map_ne_zero σ).2 hα
  obtain ⟨L', hL', -, -, -⟩ := weierstrass_iff_of_complex_lem_2 L₂ h_step_45916
  have hle : L₁.lattice ≤ L'.lattice := fun ω hω ↦ (hL' ω).2 (hmul ω hω)
  obtain ⟨s, hs⟩ := complex_finset_exists_lem hle
  obtain ⟨n, hn, h_step_15⟩ := complex_lt_lem_19 hle
  have aux_sym_5181 : ∀ P z, auxDef_8265 ι h₁ P = aux_sym_8733 _ L₁ z → (φ P = 0 ↔ z ∈ L'.lattice) := by
    intro P z hz
    rw [← map_eq_zero_iff _ h_step_3273, hφ, hz, hΨ, iff_of_complex_lem_109 hF hL₂, hL']
  have h_step_54194 : ∀ z t, z - t ∈ L₁.lattice →
      aux_sym_8733 (W₁.map σ) L₁ z = aux_sym_8733 _ L₁ t := by
    intro z t h
    have e := eq_of_complex_lem_104 hF hL₁ (z - t) t
    rwa [sub_add_cancel, (iff_of_complex_lem_109 hF hL₁ _).2 h, zero_add] at e
  have : Nonempty (auxDef_4766 W₁) := ⟨0⟩
  choose! T hT using fun t (ht : t ∈ s) ↦
    eq_of_weierstrass_number_field_lem hU hF W₁ hΔ₁ σ ι h₁ hL₁ hn (h_step_15 t (hs.2.1 t ht).1)
  have h_step_13983 : Set.InjOn T s := by
    intro t ht t' ht' e
    apply hs.2.2.1 t ht t' ht'
    have e₂ : aux_sym_8733 (W₁.map σ) L₁ t = aux_sym_8733 _ L₁ t' := by
      rw [← hT t ht, ← hT t' ht', e]
    rw [← iff_of_complex_lem_109 hF hL₁]
    have e₃ := eq_of_complex_lem_104 hF hL₁ (t - t') t'
    rw [sub_add_cancel, e₂] at e₃
    exact add_right_cancel (e₃.symm.trans (zero_add _).symm)
  have hS : ∀ Q, Q ∈ s.image T ↔ Q ≠ 0 ∧ φ Q = 0 := by
    intro Q
    constructor
    · intro hQ
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hQ
      refine ⟨fun h0 ↦ (hs.2.1 t ht).2 ?_, (aux_sym_5181 _ t (hT t ht)).2 (hs.2.1 t ht).1⟩
      rw [← iff_of_complex_lem_109 hF hL₁, ← hT t ht, h0, map_zero]
    · rintro ⟨h0, h_step_1004⟩
      obtain ⟨z, hz⟩ := aux_surjective_lem_66 hF hL₁ (auxDef_8265 ι h₁ Q)
      have h_step_45087 := (aux_sym_5181 Q z hz.symm).1 h_step_1004
      rcases hs.2.2.2 z h_step_45087 with hz₁ | ⟨t, ht, hzt⟩
      · exact absurd (h_step_3465 (by rw [← hz, (iff_of_complex_lem_109 hF hL₁ z).2 hz₁, map_zero]))
          h0
      · exact Finset.mem_image.2 ⟨t, ht, h_step_3465 (by rw [hT t ht, ← hz, h_step_54194 z t hzt])⟩
  have h_step_28755 : ∀ Q ∈ s.image T, -Q ∈ s.image T := by
    intro Q hQ
    rw [hS] at hQ ⊢
    exact ⟨neg_ne_zero.2 hQ.1, by rw [map_neg, hQ.2, neg_zero]⟩
  refine ⟨φ, s.image T, hS, ?_, ?_⟩
  ·
    intro g P
    have : CharZero (AlgebraicClosure F) := ι.charZero
    have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
    obtain ⟨τ, hτ⟩ := ring_hom_eq_lem_17 ι (ι.comp (g : AlgebraicClosure F →+* _))
    have h_step_47946 : ∀ a, τ (σ a) = σ a := fun a ↦ by
      rw [← h_step_23635, hτ, RingHom.comp_apply]
      exact congrArg ι (g.commutes a)
    have aux_sym_8195 : ∀ W : WeierstrassCurve F, (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := fun W ↦ by
      rw [map_map]
      congr 1
      ext a
      simp [h_step_47946]
    have h_step_44832 : ∀ z, Ψ (aux_sym_8733 _ L₁ z) = aux_sym_8733 _ L₂ (τ (σ α) * z) := by
      rw [h_step_47946]
      exact hΨ
    have key := ring_hom_complex_eq_of_weierstrass_lem_3 hF τ (aux_sym_8195 W₁) (aux_sym_8195 W₂) hL₁ hL₂ hmul hΨ h_step_44832
    have hg : ∀ x, τ (ι x) = ι (g x) := fun x ↦ hτ x
    apply h_step_3273
    rw [hφ, ring_hom_complex_eq_of_weierstrass_lem_2 W₁ σ ι h₁ τ (aux_sym_8195 W₁) g hg, ← key, ← hφ,
      ring_hom_complex_eq_of_weierstrass_lem_2 W₂ σ ι h₂ τ (aux_sym_8195 W₂) g hg]
  ·
    intro P hP
    obtain ⟨z, hz⟩ := aux_surjective_lem_66 hF hL₁ (auxDef_8265 ι h₁ P)
    have h_step_45087 : z ∉ L'.lattice := fun h ↦ hP ((aux_sym_5181 P z hz.symm).2 h)
    have hz₁ : z ∉ L₁.lattice := fun h ↦ h_step_45087 (hle h)
    have hxP := eq_of_weierstrass_ring_hom_lem_16 ι h₁ hF hL₁ hz₁ hz.symm
    have h_step_14262 : ∀ t ∈ s, ι (aux_sym_6969 (T t)) = aux_sym_2585 (W₁.map σ) L₁ t := fun t ht ↦
      eq_of_weierstrass_ring_hom_lem_16 ι h₁ hF hL₁ (hs.2.1 t ht).2 (hT t ht)
    have hzt : ∀ t ∈ s, z - t ∉ L₁.lattice := fun t ht h ↦
      h_step_45087 (by simpa using add_mem (hle h) (hs.2.1 t ht).1)
    have h_step_13233 : ∀ t ∈ s, ι (aux_sym_6969 (P - T t)) = aux_sym_2585 (W₁.map σ) L₁ (z - t) := by
      intro t ht
      refine eq_of_weierstrass_ring_hom_lem_16 ι h₁ hF hL₁ (hzt t ht) ?_
      rw [map_sub, hT t ht, ← hz, sub_eq_iff_eq_add, ← eq_of_complex_lem_104 hF hL₁, sub_add_cancel]
    refine ⟨fun Q hQ hx ↦ ?_, ?_⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hQ
      have e : L₁.weierstrassP z = L₁.weierstrassP t := by
        have e' := congrArg ι hx
        rw [hxP, h_step_14262 t ht, aux_sym_2585, aux_sym_2585] at e'
        exact sub_left_injective e'
      rcases (hF L₁).2 z hz₁ t (hs.2.1 t ht).2 e with h | h
      · exact h_step_45087 (by simpa using add_mem (hle h) (hs.2.1 t ht).1)
      · exact h_step_45087 (by simpa using sub_mem (hle h) (hs.2.1 t ht).1)
    · apply ι.injective
      have h_step_23628 : σ α * z ∉ L₂.lattice := fun h ↦ h_step_45087 ((hL' z).2 h)
      have hx₂ : ι (aux_sym_6969 (φ P)) = aux_sym_2585 (W₂.map σ) L₂ (σ α * z) :=
        eq_of_weierstrass_ring_hom_lem_16 ι h₂ hF hL₂ h_step_23628 (by rw [hφ, ← hz, hΨ])
      have hsym : ∑ Q ∈ s.image T, aux_sym_6969 (P + Q) = ∑ Q ∈ s.image T, aux_sym_6969 (P - Q) :=
        Finset.sum_nbij' (fun Q ↦ -Q) (fun Q ↦ -Q) h_step_28755 h_step_28755 (fun Q _ ↦ neg_neg Q)
          (fun Q _ ↦ neg_neg Q) (fun Q _ ↦ by rw [sub_neg_eq_add])
      have hsum : ∑ t ∈ s, (ι (aux_sym_6969 (P - T t)) - ι (aux_sym_6969 (T t))) =
          ∑ t ∈ s, (L₁.weierstrassP (z - t) - L₁.weierstrassP t) :=
        Finset.sum_congr rfl fun t ht ↦ by rw [h_step_13233 t ht, h_step_14262 t ht, aux_sym_2585, aux_sym_2585]; ring
      rw [Finset.sum_sub_distrib, hsym, ← Finset.sum_sub_distrib, Finset.sum_image h_step_13983, hx₂]
      simp only [map_sub, map_mul, map_pow, map_inv₀, map_add, map_div₀, map_sum, map_ofNat, h_step_23635,
        hxP, hsum]
      obtain ⟨aux_sym_2418, -⟩ := weierstrass_sum_eq_of_complex_lem h_step_45916 hL' hs z
      rw [aux_sym_2585, aux_sym_2585, aux_sym_2418, map_b₂, map_b₂]
      ring

end AuxNs3019
