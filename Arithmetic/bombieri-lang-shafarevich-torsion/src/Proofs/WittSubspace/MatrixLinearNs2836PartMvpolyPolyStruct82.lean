module
public import Proofs.WittSubspace.MatrixLinearNs2836LawsCoreArithmeticNs2822

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836

open MvPolynomial MatrixLinearNs24

namespace WittSubspaceNs1094

structure MvpolyPolyStruct82 {𝒞 : Cone} {g : ℕ} (𝓗 : WittSubspaceLawsNs2 𝒞 g) {k : Type} [Field k]
    (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (p b : ℕ) (ω : k) (P : 𝓗.WittSubspaceNs186 k) : Prop where
  weight : ∀ l f e, (P.const l f e).IsWeightedHomogeneous 𝒞.mvpolyPolyIdealDef (p * (𝒞.k₁ + 1) + b) ∧
    ∀ c, (P.lin l f e c).IsWeightedHomogeneous 𝒞.mvpolyPolyIdealDef (p * 𝒞.k₁ + b)
  witt_subspace_eq_of_mvpoly_poly_lem_350 : ∀ (S : Type) [CommRing S] [Algebra k S] (x : 𝒞.θ ⊕ 𝒞.η → S), 𝓗.IsWittSubspaceExistsPred6 x →
    aeval x root = algebraMap k S ω → P.SumStruct78 p x
  rank : ∀ x : 𝒞.θ ⊕ 𝒞.η → k, 𝓗.IsWittSubspaceExistsPred6 x → aeval x root = ω → ∀ f E₀,
    aeval x (𝒞.W f * 𝓗.D E₀) ≠ 0 → ∀ ξ, LinearIndependent k fun j l => P.value_2 x ξ l f (E₀ j)

private theorem mvpoly_poly_ideal_eq_zero_lem_16 (p : ℕ) {K : Type} [CommRing K] (a : K) : sumDef_32 p a 0 = 0 :=
  Finset.sum_eq_zero fun i hi => by
    rw [zero_pow (Nat.sub_pos_of_lt (Finset.mem_Ioo.1 hi).2).ne', mul_zero, zero_mul]

section Part

variable {𝒞 : Cone} {k : Type} [Field k] {J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)}
  {𝒮 : MatrixLinearNs708 k} {𝒜 : MatrixLinearNs52 𝒮} (π : 𝒞.MvpolyPolyStruct84 J 𝒜)

private theorem witt_subspace_eq_zero_lem_112 {A : Type} [CommRing A] [Algebra k A] {z : 𝒞.θ ⊕ 𝒞.η → A}
    (hz : ∀ G ∈ 𝒞.I, aeval z G = 0) (matrix_eq_zero_lem_168 : ∀ G ∈ J, aeval z G = 0) :
    ∀ G ∈ RingHom.ker π.mvpoly_poly_fld, aeval z G = 0 := fun G hG => by
  rw [π.prop_fld_774] at hG
  refine (sup_le ?_ ?_ : 𝒞.I.map (map (Int.castRingHom k)) ⊔ J ≤ RingHom.ker (aeval z)) hG
  · rw [Ideal.map_le_iff_le_comap]
    intro G hG
    rw [Ideal.mem_comap, RingHom.mem_ker, ← algebraMap_int_eq, aeval_map_algebraMap]
    exact hz G hG
  · exact fun G hG => RingHom.mem_ker.mpr (matrix_eq_zero_lem_168 G hG)

private def core_arithmetic_prop_lem_28 {A : Type} [CommRing A] [Algebra k A] (z : 𝒞.θ ⊕ 𝒞.η → A)
    (hz : ∀ G ∈ 𝒞.I, aeval z G = 0) (matrix_eq_zero_lem_168 : ∀ G ∈ J, aeval z G = 0) : 𝒮.Red →ₐ[k] A :=
  (Ideal.Quotient.liftₐ (RingHom.ker π.mvpoly_poly_fld) (aeval z) (witt_subspace_eq_zero_lem_112 π hz matrix_eq_zero_lem_168)).comp
    (Ideal.quotientKerAlgEquivOfSurjective π.surj_fld_4).symm.toAlgHom

variable {A : Type} [CommRing A] [Algebra k A] {z : 𝒞.θ ⊕ 𝒞.η → A}
  (hz : ∀ G ∈ 𝒞.I, aeval z G = 0) (matrix_eq_zero_lem_168 : ∀ G ∈ J, aeval z G = 0)

private theorem witt_subspace_eq_of_mvpoly_poly_lem_348 (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k) :
    core_arithmetic_prop_lem_28 π z hz matrix_eq_zero_lem_168 (π.mvpoly_poly_fld G) = aeval z G := by
  have h : (Ideal.quotientKerAlgEquivOfSurjective π.surj_fld_4).symm (π.mvpoly_poly_fld G) =
      Ideal.Quotient.mk _ G := (AlgEquiv.symm_apply_eq _).mpr rfl
  show Ideal.Quotient.liftₐ (RingHom.ker π.mvpoly_poly_fld) (aeval z) (witt_subspace_eq_zero_lem_112 π hz matrix_eq_zero_lem_168)
    ((Ideal.quotientKerAlgEquivOfSurjective π.surj_fld_4).symm (π.mvpoly_poly_fld G)) = _
  rw [h]
  rfl

private theorem witt_subspace_eq_of_mvpoly_poly_lem_372 (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    core_arithmetic_prop_lem_28 π z hz matrix_eq_zero_lem_168 (𝒮.red (π.toBase G)) = aeval z G := by
  rw [π.prop_fld_1686, witt_subspace_eq_of_mvpoly_poly_lem_348, ← algebraMap_int_eq, aeval_map_algebraMap]

include hz matrix_eq_zero_lem_168 in
private theorem witt_subspace_eq_zero_lem_268 {φ : 𝒞.Φ} (hφ : φ ∉ Set.range π.index) : aeval z (𝒞.W φ) = 0 := by
  have h := congrArg (core_arithmetic_prop_lem_28 π z hz matrix_eq_zero_lem_168) (π.prop_fld_908 φ hφ)
  rwa [witt_subspace_eq_of_mvpoly_poly_lem_348, map_zero, ← algebraMap_int_eq, aeval_map_algebraMap] at h

private def mvpolyPolyDef_1150 (w : 𝒮.Base) : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ :=
  Function.surjInv π.surj_eq_lem_6 w

private theorem mvpoly_poly_mem_lem_72 (w : 𝒮.Base) : π.toBase (mvpolyPolyDef_1150 π w) = w :=
  Function.surjInv_eq _ _

private theorem witt_subspace_mem_of_mvpoly_poly_lem_74 {G G' : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ}
    (h : π.toBase G = π.toBase G') : G - G' ∈ 𝒞.I := by
  rw [← π.prop_fld_2384, RingHom.mem_ker, map_sub, h, sub_self]

include hz in
private theorem witt_subspace_eq_of_mvpoly_poly_lem_218 {p : ℕ} {δ : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ → A} (hδ : IsMvpolyPolyPropPred126 p 𝒞.I z δ)
    {G G' : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ} (h : π.toBase G = π.toBase G') : δ G = δ G' := by
  have hH := witt_subspace_mem_of_mvpoly_poly_lem_74 π h
  have h1 := hδ.1.map_add G' (G - G')
  rw [show G' + (G - G') = G by ring, hδ.2 _ hH] at h1
  have h0 : aeval z (G - G') = 0 := hz _ hH
  rw [h1]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h0, mvpoly_poly_ideal_eq_zero_lem_16, mul_zero, add_zero,
    sub_zero]

private theorem witt_subspace_eq_of_mvpoly_poly_lem_346 {p : ℕ} {δ : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ → A} (hδ : IsMvpolyPolyPropPred126 p 𝒞.I z δ) :
    CoreArithmeticNs1076 p ((core_arithmetic_prop_lem_28 π z hz matrix_eq_zero_lem_168 : 𝒮.Red →+* A).comp 𝒮.red) 1 fun w => δ (mvpolyPolyDef_1150 π w) := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · obtain ⟨G, rfl⟩ := π.surj_eq_lem_6 a
    obtain ⟨H, rfl⟩ := π.surj_eq_lem_6 b
    simp only [RingHom.comp_apply, RingHom.coe_coe, witt_subspace_eq_of_mvpoly_poly_lem_372]
    rw [witt_subspace_eq_of_mvpoly_poly_lem_218 π hz hδ (G := mvpolyPolyDef_1150 π _) (G' := G + H)
        (by rw [mvpoly_poly_mem_lem_72, map_add]),
      witt_subspace_eq_of_mvpoly_poly_lem_218 π hz hδ (mvpoly_poly_mem_lem_72 π _), witt_subspace_eq_of_mvpoly_poly_lem_218 π hz hδ (mvpoly_poly_mem_lem_72 π _),
      hδ.1.map_add]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  · obtain ⟨G, rfl⟩ := π.surj_eq_lem_6 a
    obtain ⟨H, rfl⟩ := π.surj_eq_lem_6 b
    simp only [RingHom.comp_apply, RingHom.coe_coe, witt_subspace_eq_of_mvpoly_poly_lem_372]
    rw [witt_subspace_eq_of_mvpoly_poly_lem_218 π hz hδ (G := mvpolyPolyDef_1150 π _) (G' := G * H)
        (by rw [mvpoly_poly_mem_lem_72, map_mul]),
      witt_subspace_eq_of_mvpoly_poly_lem_218 π hz hδ (mvpoly_poly_mem_lem_72 π _), witt_subspace_eq_of_mvpoly_poly_lem_218 π hz hδ (mvpoly_poly_mem_lem_72 π _),
      hδ.1.map_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

private def mvpolyPolyDerivDef_50 (z v : 𝒞.θ ⊕ 𝒞.η → A) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) : A :=
  ∑ l, v l * aeval z (pderiv l G)

private theorem witt_subspace_eq_of_mvpoly_poly_lem_148 (v : 𝒞.θ ⊕ 𝒞.η → A) (G H : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    mvpolyPolyDerivDef_50 z v (G - H) = mvpolyPolyDerivDef_50 z v G - mvpolyPolyDerivDef_50 z v H := by
  simp only [mvpolyPolyDerivDef_50, map_sub, mul_sub, Finset.sum_sub_distrib]

private theorem witt_subspace_eq_of_mvpoly_poly_lem_418 (v : 𝒞.θ ⊕ 𝒞.η → A) (G H : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    mvpolyPolyDerivDef_50 z v (G + H) = mvpolyPolyDerivDef_50 z v G + mvpolyPolyDerivDef_50 z v H := by
  simp only [mvpolyPolyDerivDef_50, map_add, mul_add, Finset.sum_add_distrib]

private theorem witt_subspace_eq_of_mvpoly_poly_lem_494 (v : 𝒞.θ ⊕ 𝒞.η → A) (G H : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    mvpolyPolyDerivDef_50 z v (G * H) = aeval z G * mvpolyPolyDerivDef_50 z v H + aeval z H * mvpolyPolyDerivDef_50 z v G := by
  simp only [mvpolyPolyDerivDef_50, Derivation.leibniz, smul_eq_mul, map_add, map_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun l _ => by ring

private theorem deriv_eq_lem_134 (v : 𝒞.θ ⊕ 𝒞.η → A) (c : 𝒞.θ ⊕ 𝒞.η) : mvpolyPolyDerivDef_50 z v (X c) = v c := by
  simp [mvpolyPolyDerivDef_50, pderiv_X, Pi.single_apply]

private def tangent_2 (v : 𝒞.θ ⊕ 𝒞.η → A) (core_arithmetic_eq_lem_15176 : WittSubspaceLawsNs2.ConvexMeasureConeNs6 𝒞 z v) : 𝒮.Base →+ A :=
  AddMonoidHom.mk' (fun w => mvpolyPolyDerivDef_50 z v (mvpolyPolyDef_1150 π w)) fun a b => by
    have key : ∀ {G G'}, π.toBase G = π.toBase G' → mvpolyPolyDerivDef_50 z v G = mvpolyPolyDerivDef_50 z v G' := fun h =>
      sub_eq_zero.mp (by rw [← witt_subspace_eq_of_mvpoly_poly_lem_148]; exact core_arithmetic_eq_lem_15176 _ (witt_subspace_mem_of_mvpoly_poly_lem_74 π h))
    rw [← witt_subspace_eq_of_mvpoly_poly_lem_418]
    exact key (by rw [mvpoly_poly_mem_lem_72, map_add, mvpoly_poly_mem_lem_72, mvpoly_poly_mem_lem_72])

private theorem witt_subspace_eq_of_mvpoly_poly_lem_208 (v : 𝒞.θ ⊕ 𝒞.η → A) (core_arithmetic_eq_lem_15176 : WittSubspaceLawsNs2.ConvexMeasureConeNs6 𝒞 z v)
    (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) : tangent_2 π v core_arithmetic_eq_lem_15176 (π.toBase G) = mvpolyPolyDerivDef_50 z v G :=
  sub_eq_zero.mp (by
    rw [show tangent_2 π v core_arithmetic_eq_lem_15176 (π.toBase G) = mvpolyPolyDerivDef_50 z v (mvpolyPolyDef_1150 π (π.toBase G)) from rfl,
      ← witt_subspace_eq_of_mvpoly_poly_lem_148]
    exact core_arithmetic_eq_lem_15176 _ (witt_subspace_mem_of_mvpoly_poly_lem_74 π (mvpoly_poly_mem_lem_72 π _)))

end Part

private theorem witt_subspace_eq_zero_lem_26 {𝒞 : Cone} {k : Type} [Field k]
    {root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ} {A : Type} [CommRing A] [Algebra k A]
    {z : 𝒞.θ ⊕ 𝒞.η → A} {ω : k} (h : aeval z root = algebraMap k A ω) :
    ∀ G ∈ 𝒞.mvpolyPolyIdealDef_192 root ω, aeval z G = 0 := by
  refine fun G hG => (Ideal.span_le.mpr ?_ : 𝒞.mvpolyPolyIdealDef_192 root ω ≤ RingHom.ker (aeval z)) hG
  rw [Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub, aeval_C,
    ← algebraMap_int_eq, aeval_map_algebraMap, h, sub_self]

section Lift

variable {𝒞 : Cone} {k : Type} [Field k] {J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)}
  {𝒮 : MatrixLinearNs708 k} {𝒜 : MatrixLinearNs52 𝒮} (π : 𝒞.MvpolyPolyStruct84 J 𝒜)

open Classical in
private def mvpolyPolyWeightedHomogDef_6 (d : ℕ) (c : 𝒮.Red) : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k :=
  if hc : c ∈ 𝒮.grade d then (π.sum_exists_lem_64 d c hc).choose else 0

private theorem weighted_homog_prop_lem_28 (d : ℕ) (c : 𝒮.Red) :
    (mvpolyPolyWeightedHomogDef_6 π d c).IsWeightedHomogeneous 𝒞.mvpolyPolyIdealDef d := by
  unfold mvpolyPolyWeightedHomogDef_6
  split_ifs with hc
  · exact (π.sum_exists_lem_64 d c hc).choose_spec.1
  · exact isWeightedHomogeneous_zero _ _ _

private theorem witt_subspace_eq_lem_3094 {d : ℕ} {c : 𝒮.Red} (hc : c ∈ 𝒮.grade d) :
    π.mvpoly_poly_fld (mvpolyPolyWeightedHomogDef_6 π d c) = c := by
  unfold mvpolyPolyWeightedHomogDef_6
  rw [dif_pos hc]
  exact (π.sum_exists_lem_64 d c hc).choose_spec.2

variable {g : ℕ} {𝓗 : WittSubspaceLawsNs2 𝒞 g} {ℒ : Type} {d₀ d₁ : ℕ} {P₀ : ℒ → 𝒮.Frame → 𝓗.E → 𝒮.Red}
  {P : ℒ → 𝒮.Frame → 𝓗.E → 𝒮.Coord → 𝒮.Red}

variable (𝓗 d₀ d₁ P₀ P) in
open Classical in
private def wittSubspaceDef_276 : 𝓗.WittSubspaceNs186 k where
  Label := ℒ
  const l φ e := if hφ : ∃ f, π.index f = φ then mvpolyPolyWeightedHomogDef_6 π d₀ (P₀ l hφ.choose e) else 0
  lin l φ e c := if hφ : ∃ f, π.index f = φ then
    ∑ i ∈ Finset.univ.filter (fun i => π.convexMeasureDef_638 hφ.choose i = c), mvpolyPolyWeightedHomogDef_6 π d₁ (P l hφ.choose e i)
    else 0

private theorem witt_subspace_eq_lem_1664 (l : (wittSubspaceDef_276 π 𝓗 d₀ d₁ P₀ P).Label) (f : 𝒮.Frame) (e : 𝓗.E) :
    (wittSubspaceDef_276 π 𝓗 d₀ d₁ P₀ P).const l (π.index f) e = mvpolyPolyWeightedHomogDef_6 π d₀ (P₀ l f e) := by
  have h : ∃ f', π.index f' = π.index f := ⟨f, rfl⟩
  have hc : h.choose = f := π.index.injective h.choose_spec
  simp only [wittSubspaceDef_276, dif_pos h, hc]

private theorem sum_mem_lem_1652 (l : (wittSubspaceDef_276 π 𝓗 d₀ d₁ P₀ P).Label) (f : 𝒮.Frame) (e : 𝓗.E)
    (c : 𝒞.θ) :
    (wittSubspaceDef_276 π 𝓗 d₀ d₁ P₀ P).lin l (π.index f) e c =
      ∑ i ∈ Finset.univ.filter (fun i => π.convexMeasureDef_638 f i = c), mvpolyPolyWeightedHomogDef_6 π d₁ (P l f e i) := by
  have h : ∃ f', π.index f' = π.index f := ⟨f, rfl⟩
  have hc : h.choose = f := π.index.injective h.choose_spec
  simp only [wittSubspaceDef_276, dif_pos h, hc]

private theorem witt_subspace_eq_zero_lem_194 {φ : 𝒞.Φ} (hφ : ¬∃ f, π.index f = φ)
    (l : (wittSubspaceDef_276 π 𝓗 d₀ d₁ P₀ P).Label) (e : 𝓗.E) :
    (wittSubspaceDef_276 π 𝓗 d₀ d₁ P₀ P).const l φ e = 0 := by
  simp only [wittSubspaceDef_276, dif_neg hφ]

private theorem witt_subspace_eq_zero_lem_76 {φ : 𝒞.Φ} (hφ : ¬∃ f, π.index f = φ)
    (l : (wittSubspaceDef_276 π 𝓗 d₀ d₁ P₀ P).Label) (e : 𝓗.E) (c : 𝒞.θ) :
    (wittSubspaceDef_276 π 𝓗 d₀ d₁ P₀ P).lin l φ e c = 0 := by
  simp only [wittSubspaceDef_276, dif_neg hφ]

private theorem witt_subspace_eq_zero_lem_210 {A : Type} [CommRing A] [Algebra k A] {z : 𝒞.θ ⊕ 𝒞.η → A}
    {φ : 𝒞.Φ} (hφ : ¬∃ f, π.index f = φ) (ξ : 𝒞.θ → A) (l : (wittSubspaceDef_276 π 𝓗 d₀ d₁ P₀ P).Label)
    (e : 𝓗.E) :
    (wittSubspaceDef_276 π 𝓗 d₀ d₁ P₀ P).value_2 z ξ l φ e = 0 := by
  simp [WittSubspaceLawsNs2.WittSubspaceNs186.value_2, witt_subspace_eq_zero_lem_194 π hφ, witt_subspace_eq_zero_lem_76 π hφ]

variable {A : Type} [CommRing A] [Algebra k A] {z : 𝒞.θ ⊕ 𝒞.η → A}
  (hz : ∀ G ∈ 𝒞.I, aeval z G = 0) (matrix_eq_zero_lem_168 : ∀ G ∈ J, aeval z G = 0)
  (hP₀ : ∀ l f e, P₀ l f e ∈ 𝒮.grade d₀) (hP : ∀ l f e i, P l f e i ∈ 𝒮.grade d₁)

include hP in
private theorem sum_mem_lem_1858 (l : (wittSubspaceDef_276 π 𝓗 d₀ d₁ P₀ P).Label) (f : 𝒮.Frame) (e : 𝓗.E)
    (F : 𝒞.θ → A) :
    ∑ c, aeval z ((wittSubspaceDef_276 π 𝓗 d₀ d₁ P₀ P).lin l (π.index f) e c) * F c =
      ∑ i, core_arithmetic_prop_lem_28 π z hz matrix_eq_zero_lem_168 (P l f e i) * F (π.convexMeasureDef_638 f i) := by
  simp only [sum_mem_lem_1652, map_sum, Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ (π.convexMeasureDef_638 f)
    fun i => core_arithmetic_prop_lem_28 π z hz matrix_eq_zero_lem_168 (P l f e i) * F (π.convexMeasureDef_638 f i)]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2, ← witt_subspace_eq_of_mvpoly_poly_lem_348 π hz matrix_eq_zero_lem_168, witt_subspace_eq_lem_3094 π (hP l f e i)]

include hP₀ hP in
private theorem sum_eq_lem_2148 (ξ : 𝒞.θ → A) (l : (wittSubspaceDef_276 π 𝓗 d₀ d₁ P₀ P).Label) (f : 𝒮.Frame)
    (e : 𝓗.E) :
    (wittSubspaceDef_276 π 𝓗 d₀ d₁ P₀ P).value_2 z ξ l (π.index f) e =
      core_arithmetic_prop_lem_28 π z hz matrix_eq_zero_lem_168 (P₀ l f e) + ∑ i, core_arithmetic_prop_lem_28 π z hz matrix_eq_zero_lem_168 (P l f e i) * ξ (π.convexMeasureDef_638 f i) := by
  simp only [WittSubspaceLawsNs2.WittSubspaceNs186.value_2]
  rw [sum_mem_lem_1858 π hz matrix_eq_zero_lem_168 hP, witt_subspace_eq_lem_1664, ← witt_subspace_eq_of_mvpoly_poly_lem_348 π hz matrix_eq_zero_lem_168,
    witt_subspace_eq_lem_3094 π (hP₀ l f e)]

end Lift

theorem witt_subspace_prop_of_mvpoly_poly_lem_144 {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] {𝒞 : Cone}
    {𝒮 : MatrixLinearNs708 k} {𝒜 : MatrixLinearNs52 𝒮} {g : ℕ} (𝓗 : WittSubspaceLawsNs2 𝒞 g) {root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ}
    {ω : k} {b : ℕ} (π : 𝒞.MvpolyPolyStruct84 (𝒞.mvpolyPolyIdealDef_192 root ω) 𝒜) (h : g = 𝒮.dim) {ℒ : Type}
    (P₀ : ℒ → 𝒮.Frame → 𝓗.E → 𝒮.Red) (P : ℒ → 𝒮.Frame → 𝓗.E → 𝒮.Coord → 𝒮.Red)
    (hΔ : ∀ α, ∃ n : ℕ, ¬p ∣ n ∧ 𝒞.Δ α = n • 𝓗.U α) (hk : 𝒮.val_fld_3806 = 𝒞.k₁)
    (hcol : IsWittSubspaceEqPred530 𝒜 (𝓗.IsCardAbsSumLePred2 h π.toBase) p b P₀ P) :
    ∃ P' : 𝓗.WittSubspaceNs186 k, MvpolyPolyStruct82 𝓗 root p b ω P' := by
  subst h
  obtain ⟨hW, hC, hX, hF, hR⟩ := hcol
  have hP₀ : ∀ l f e, P₀ l f e ∈ 𝒮.grade (p * (𝒞.k₁ + 1) + b) := fun l f e => by
    rw [← hk]; exact (hW l f e).1
  have hP : ∀ l f e i, P l f e i ∈ 𝒮.grade (p * 𝒞.k₁ + b) := fun l f e i => by
    rw [← hk]; exact (hW l f e).2.1 i
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hn : ∀ α, ∃ n : ℕ, (n : k) ≠ 0 ∧ 𝒞.Δ α = n • 𝓗.U α := fun α => by
    obtain ⟨n, hn, h⟩ := hΔ α
    exact ⟨n, (CharP.cast_eq_zero_iff k p n).not.mpr hn, h⟩
  refine ⟨wittSubspaceDef_276 π 𝓗 (p * (𝒞.k₁ + 1) + b) (p * 𝒞.k₁ + b) P₀ P, fun l φ e => ?_,
    fun S _ _ x hx witt_subspace_prop_of_mvpoly_poly_lem_138 => ?_, fun x hx witt_subspace_prop_of_mvpoly_poly_lem_138 φ E₀ coeff_ne_zero_of_val_lem ξ => ?_⟩
  · by_cases hφ : ∃ f, π.index f = φ
    · obtain ⟨f, rfl⟩ := hφ
      refine ⟨?_, fun c => ?_⟩
      · rw [witt_subspace_eq_lem_1664]; exact weighted_homog_prop_lem_28 π _ _
      · rw [sum_mem_lem_1652]
        exact IsWeightedHomogeneous.sum _ _ _ fun i _ => weighted_homog_prop_lem_28 π _ _
    · refine ⟨?_, fun c => ?_⟩
      · rw [witt_subspace_eq_zero_lem_194 π hφ]; exact isWeightedHomogeneous_zero _ _ _
      · rw [witt_subspace_eq_zero_lem_76 π hφ]; exact isWeightedHomogeneous_zero _ _ _
  · have hJx := witt_subspace_eq_zero_lem_26 witt_subspace_prop_of_mvpoly_poly_lem_138
    have h_step_hyp_26672 := witt_subspace_eq_of_mvpoly_poly_lem_372 π hx.1 hJx
    have hcov : 𝒜.CoreArithmeticNs150 (core_arithmetic_prop_lem_28 π x hx.1 hJx : 𝒮.Red →+* S) := by
      obtain ⟨α, hα⟩ := hx.2
      obtain ⟨n, hn, h_exists_hyp_266⟩ := hn α
      refine π.covers S _ α ?_
      show IsUnit (core_arithmetic_prop_lem_28 π x hx.1 hJx (𝒮.red _))
      rw [h_step_hyp_26672, h_exists_hyp_266, map_nsmul, nsmul_eq_mul, ← map_natCast (algebraMap k S)]
      exact ((Ne.isUnit hn).map _).mul hα
    have h_step_hyp_5298 : ∀ f, aeval x (𝒞.W (π.index f)) = core_arithmetic_prop_lem_28 π x hx.1 hJx (𝒮.red (𝒮.jacobian f)) :=
      fun f => by rw [π.deriv_eq_lem_320, h_step_hyp_26672]
    refine ⟨fun l φ e => ?_, fun δ hδ l φ φ' e => ?_, fun ξ l φ e E₀ => ?_,
      fun v core_arithmetic_eq_lem_15176 a φ E₀ hu submoduleDef_176 h_eq_hyp_7932 l => ?_⟩
    · by_cases hφ : ∃ f, π.index f = φ
      · obtain ⟨f, rfl⟩ := hφ
        rw [sum_mem_lem_1858 π hx.1 hJx hP l f e (fun c => x (.inl c) ^ p)]
        have := congrArg (core_arithmetic_prop_lem_28 π x hx.1 hJx) (hW l f e).2.2
        simpa only [map_sum, map_mul, map_pow, map_zero, π.frame_eq, h_step_hyp_26672, aeval_X] using this
      · simp [witt_subspace_eq_zero_lem_76 π hφ]
    · have prop_fld_1140 : ∀ G, δ (mvpolyPolyDef_1150 π (π.toBase G)) = δ G := fun G =>
        witt_subspace_eq_of_mvpoly_poly_lem_218 π hx.1 hδ (mvpoly_poly_mem_lem_72 π _)
      by_cases hφ' : ∃ f', π.index f' = φ'
      · obtain ⟨f', rfl⟩ := hφ'
        by_cases hφ : ∃ f, π.index f = φ
        · obtain ⟨f, rfl⟩ := hφ
          have IsFinrankClosedConvexExistsPred := hX S _ _ hcov (witt_subspace_eq_of_mvpoly_poly_lem_346 π hx.1 hJx hδ) l f f' e
          simp only [RingHom.coe_coe, π.frame_eq, prop_fld_1140] at IsFinrankClosedConvexExistsPred
          rw [sum_eq_lem_2148 π hx.1 hJx hP₀ hP, sum_eq_lem_2148 π hx.1 hJx hP₀ hP, h_step_hyp_5298, h_step_hyp_5298]
          exact IsFinrankClosedConvexExistsPred
        · rw [witt_subspace_eq_zero_lem_210 π hφ, witt_subspace_eq_zero_lem_268 π hx.1 hJx hφ, zero_pow hp0, zero_mul, mul_zero]
      · rw [witt_subspace_eq_zero_lem_210 π hφ', witt_subspace_eq_zero_lem_268 π hx.1 hJx hφ', zero_pow hp0, zero_mul, mul_zero]
    · by_cases hφ : ∃ f, π.index f = φ
      · obtain ⟨f, rfl⟩ := hφ
        have h1 : aeval x (𝓗.D E₀) ^ p * core_arithmetic_prop_lem_28 π x hx.1 hJx (P₀ l f e) =
            ∑ j, 𝓗.wittSubspaceDef_16 x E₀ e j ^ p * core_arithmetic_prop_lem_28 π x hx.1 hJx (P₀ l f (E₀ j)) := by
          have := congrArg (core_arithmetic_prop_lem_28 π x hx.1 hJx) (hC l f e E₀).1
          simpa only [map_mul, map_pow, map_sum, WittSubspaceLawsNs2.IsCardAbsSumLePred2, Fin.cast_refl, Function.comp_id,
            h_step_hyp_26672, WittSubspaceLawsNs2.wittSubspaceDef_16] using this
        have h2 : ∀ i, aeval x (𝓗.D E₀) ^ p * core_arithmetic_prop_lem_28 π x hx.1 hJx (P l f e i) =
            ∑ j, 𝓗.wittSubspaceDef_16 x E₀ e j ^ p * core_arithmetic_prop_lem_28 π x hx.1 hJx (P l f (E₀ j) i) := fun i => by
          have := congrArg (core_arithmetic_prop_lem_28 π x hx.1 hJx) ((hC l f e E₀).2 i)
          simpa only [map_mul, map_pow, map_sum, WittSubspaceLawsNs2.IsCardAbsSumLePred2, Fin.cast_refl, Function.comp_id,
            h_step_hyp_26672, WittSubspaceLawsNs2.wittSubspaceDef_16] using this
        simp only [sum_eq_lem_2148 π hx.1 hJx hP₀ hP, mul_add, Finset.sum_add_distrib]
        rw [h1]
        congr 1
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [← mul_assoc]
        rw [← Finset.sum_mul, h2 i]
      · simp [witt_subspace_eq_zero_lem_210 π hφ]
    · by_cases hφ : ∃ f, π.index f = φ
      · obtain ⟨f, rfl⟩ := hφ
        have hmul : ∀ a b, tangent_2 π v core_arithmetic_eq_lem_15176 (a * b) =
            (core_arithmetic_prop_lem_28 π x hx.1 hJx : 𝒮.Red →+* S) (𝒮.red a) * tangent_2 π v core_arithmetic_eq_lem_15176 b +
              (core_arithmetic_prop_lem_28 π x hx.1 hJx : 𝒮.Red →+* S) (𝒮.red b) * tangent_2 π v core_arithmetic_eq_lem_15176 a := by
          intro a b
          obtain ⟨G, rfl⟩ := π.surj_eq_lem_6 a
          obtain ⟨H, rfl⟩ := π.surj_eq_lem_6 b
          rw [← map_mul π.toBase G H, witt_subspace_eq_of_mvpoly_poly_lem_208, witt_subspace_eq_of_mvpoly_poly_lem_208, witt_subspace_eq_of_mvpoly_poly_lem_208, witt_subspace_eq_of_mvpoly_poly_lem_494]
          show _ = core_arithmetic_prop_lem_28 π x hx.1 hJx _ * _ + core_arithmetic_prop_lem_28 π x hx.1 hJx _ * _
          rw [h_step_hyp_26672, h_step_hyp_26672]
        have hunit : IsUnit ((core_arithmetic_prop_lem_28 π x hx.1 hJx : 𝒮.Red →+* S) (𝒮.red
            ((𝓗.IsCardAbsSumLePred2 rfl π.toBase).t a * 𝒮.jacobian f * (𝓗.IsCardAbsSumLePred2 rfl π.toBase).D E₀))) := by
          simpa only [RingHom.coe_coe, map_mul, WittSubspaceLawsNs2.IsCardAbsSumLePred2, Fin.cast_refl, Function.comp_id,
            π.deriv_eq_lem_320, h_step_hyp_26672, aeval_X, mul_assoc] using hu
        have HF := hF S _ (tangent_2 π v core_arithmetic_eq_lem_15176) hcov hmul a f E₀ hunit submoduleDef_176 (fun e' => by
          simpa only [RingHom.coe_coe, WittSubspaceLawsNs2.IsCardAbsSumLePred2, h_step_hyp_26672, witt_subspace_eq_of_mvpoly_poly_lem_208, deriv_eq_lem_134,
            WittSubspaceLawsNs2.derivDef_2] using h_eq_hyp_7932 e') l
        simp only [π.frame_eq, witt_subspace_eq_of_mvpoly_poly_lem_208, deriv_eq_lem_134, mul_assoc, ← Finset.mul_sum,
          RingHom.coe_coe] at HF
        simp only [mul_assoc, ← Finset.mul_sum]
        refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) HF
        rw [sum_mem_lem_1858 π hx.1 hJx hP l f e (fun c => v (.inl c) ^ p)]
      · simp [witt_subspace_eq_zero_lem_76 π hφ]
  · have hJx := witt_subspace_eq_zero_lem_26 (witt_subspace_prop_of_mvpoly_poly_lem_138.trans (Algebra.algebraMap_self_apply ω).symm)
    have h_step_hyp_26672 := witt_subspace_eq_of_mvpoly_poly_lem_372 π hx.1 hJx
    by_cases hφ : ∃ f, π.index f = φ
    · obtain ⟨f, rfl⟩ := hφ
      obtain ⟨α, hα⟩ := hx.2
      obtain ⟨n, hn, h_exists_hyp_266⟩ := hn α
      have hreg := (π.regular (core_arithmetic_prop_lem_28 π x hx.1 hJx) α (by
        rw [h_step_hyp_26672, h_exists_hyp_266, map_nsmul, nsmul_eq_mul]; exact mul_ne_zero hn hα.ne_zero)).1
      have IsCombinatoricsGraphPropPred20 := hR k _ f E₀ (ξ ∘ π.convexMeasureDef_638 f) hreg (by
        simpa only [RingHom.coe_coe, map_mul, π.deriv_eq_lem_320, h_step_hyp_26672, WittSubspaceLawsNs2.IsCardAbsSumLePred2, Fin.cast_refl,
          Function.comp_id] using coeff_ne_zero_of_val_lem)
      simp only [sum_eq_lem_2148 π hx.1 hJx hP₀ hP]
      simp only [RingHom.coe_coe, Function.comp_apply] at IsCombinatoricsGraphPropPred20
      exact IsCombinatoricsGraphPropPred20
    · exact (coeff_ne_zero_of_val_lem (by rw [map_mul, witt_subspace_eq_zero_lem_268 π hx.1 hJx hφ, zero_mul])).elim

end WittSubspaceNs1094

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
