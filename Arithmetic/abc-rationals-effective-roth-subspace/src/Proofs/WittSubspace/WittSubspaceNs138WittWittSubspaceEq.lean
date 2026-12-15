import Proofs.WittSubspace.WittSubspaceNs138AtPrimeWittSubspaceAt
import Proofs.WittSubspace.WittSubspaceWeightsNs12WittSubspaceWitt

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

section General
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

private theorem witt_subspace_eq_lem_2296 (φ : S →+* S') (c : γ → S) (x : ι → S) :
    φ.comp (mvpolyPolyDef_56 c x) = mvpolyPolyDef_56 (φ ∘ c) (φ ∘ x) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [mvpolyPolyDef_56]
  · intro i; cases i <;> simp [mvpolyPolyDef_56]

private theorem deriv_sum_eq_of_mvpoly_poly_lem_70 (φ : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (mvpolyPolyDef_56 c x f) = mvpolyPolyDef_56 (φ ∘ c) (φ ∘ x) f := by
  rw [← witt_subspace_eq_lem_2296]; rfl

private theorem poly_deriv_eq_of_mvpoly_lem_32 (φ : S →+* S') (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (mvpolyPolyDef_1012 c x Θ a) = mvpolyPolyDef_1012 (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  simp only [mvpolyPolyDef_1012, Polynomial.hom_eval₂, witt_subspace_eq_lem_2296]

private theorem witt_subspace_prop_of_mvpoly_poly_lem_276 {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (φ : S →+* S')
    (h : IsMvpolyPolyPropPred66 I c) : IsMvpolyPolyPropPred66 I (φ ∘ c) := by
  intro g hg
  have e : aeval (φ ∘ c) g = φ.toIntAlgHom (aeval c g) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  rw [e, h g hg, map_zero]

private theorem polynomial_rings_prop_lem_524 {Φ B : Type} {s : ℕ} (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ B) (φ : S →+* S')
    {c : γ → S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : WittSubspaceWeightsNs12.IsWittSubspacePropPred14 𝓜 c T Θ v) :
    WittSubspaceWeightsNs12.IsWittSubspacePropPred14 𝓜 (φ ∘ c) (φ ∘ T) (φ Θ) (φ ∘ v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← deriv_sum_eq_of_mvpoly_poly_lem_70]; exact h1.map φ, by rw [← poly_deriv_eq_of_mvpoly_lem_32, h2, map_zero], fun f => ?_⟩
  simp only [Function.comp_apply]
  rw [← deriv_sum_eq_of_mvpoly_poly_lem_70, ← poly_deriv_eq_of_mvpoly_lem_32, ← map_mul, h3 f]

end General

section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

private theorem witt_eq_lem_202 (j : ℕ) (z u : WittVector p R) :
    WittVector.verschiebung^[j] z * u =
      WittVector.verschiebung^[j] (z * WittVector.frobenius^[j] u) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, ← WittVector.verschiebung_mul_frobenius,
      ← Function.iterate_succ_apply' WittVector.frobenius]
    exact (Function.iterate_succ_apply _ _ _).symm

private theorem witt_coeff_eq_lem_86 [CharP R p] (u : WittVector p R) (j : ℕ) :
    (WittVector.frobenius^[j] u).coeff 0 = u.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

private theorem polynomial_rings_eq_zero_of_witt_coeff_lem [CharP R p] {e u : WittVector p R} (he : e * u = 0)
    (hu : IsUnit (u.coeff 0)) : e = 0 := by
  have key : ∀ j, ∀ i < j, e.coeff i = 0 := by
    intro j
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih i hi
      · have h1 : (e * u).coeff i = e.coeff i * u.coeff 0 ^ p ^ i := by
          rw [WittVector.eq_iterate_verschiebung ih, witt_eq_lem_202]
          have h2 :=
            WittVector.iterate_verschiebung_coeff (e.shift i * WittVector.frobenius^[i] u) i 0
          rw [zero_add] at h2
          rw [h2, WittVector.mul_coeff_zero, witt_coeff_eq_lem_86, WittVector.shift_coeff,
            add_zero, ← WittVector.eq_iterate_verschiebung ih]
        rw [he, WittVector.zero_coeff] at h1
        exact ((hu.pow _).mul_left_eq_zero).mp h1.symm
  ext i
  rw [WittVector.zero_coeff]
  exact key (i + 1) i (Nat.lt_succ_self i)

private theorem polynomial_rings_eq_of_witt_poly_lem [CharP R p] (g : Polynomial (WittVector p R)) {a b : WittVector p R}
    (ha : g.eval a = 0) (hb : g.eval b = 0) (h0 : a.coeff 0 = b.coeff 0)
    (hu : IsUnit (((Polynomial.derivative g).eval a).coeff 0)) : b = a := by
  obtain ⟨r, hr⟩ := Polynomial.binomExpansion g a (b - a)
  rw [add_sub_cancel, hb, ha] at hr
  have hz : (b - a).coeff 0 = 0 := by
    have := map_sub (WittVector.constantCoeff (p := p) (R := R)) b a
    simp only [WittVector.constantCoeff_apply] at this
    rw [this, h0, sub_self]
  have hm : (b - a) * ((Polynomial.derivative g).eval a + r * (b - a)) = 0 := by
    linear_combination -hr
  refine sub_eq_zero.mp (polynomial_rings_eq_zero_of_witt_coeff_lem hm ?_)
  rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, hz, mul_zero, add_zero]
  exact hu

private theorem polynomial_rings_prop_of_witt_coeff_lem [CharP R p] {x : WittVector p R}
    (h : IsUnit (x.coeff 0)) : IsUnit x :=
  ⟨WittVector.mkUnit (a := h.unit) (A := x) rfl, rfl⟩

private theorem witt_subspace_prop_lem_912 {A : Type} [CommRing A] [Nontrivial A] (f : AlgClosureLoc6 p →+* A) :
    CharP A p :=
  charP_of_injective_ringHom f.injective p

end Witt

section CoreArithmeticNs1128
variable {C : Type} [CommRing C] (g : Polynomial C)

private def mvpolyPolyDef_738 : AdjoinRoot g →+* AdjoinRoot (g.map (algebraMap C (FractionRing C))) :=
  AdjoinRoot.lift ((AdjoinRoot.of _).comp (algebraMap C (FractionRing C))) (AdjoinRoot.root _) (by
    rw [← Polynomial.eval₂_map, AdjoinRoot.eval₂_root])

private theorem witt_subspace_eq_lem_2864 (a : C) :
    mvpolyPolyDef_738 g (AdjoinRoot.of g a) = AdjoinRoot.of _ (algebraMap C (FractionRing C) a) :=
  AdjoinRoot.lift_of _

private theorem inj_eq_lem_366 (hg : g.Monic) : Function.Injective (mvpolyPolyDef_738 g) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨a, rfl⟩ := AdjoinRoot.mk_surjective z
  have e : mvpolyPolyDef_738 g (AdjoinRoot.mk g a) =
      AdjoinRoot.mk _ (a.map (algebraMap C (FractionRing C))) := by
    rw [mvpolyPolyDef_738, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map, ← AdjoinRoot.aeval_eq,
      Polynomial.aeval_def, AdjoinRoot.algebraMap_eq]
  rw [e, AdjoinRoot.mk_eq_zero] at hz
  have hm : (a %ₘ g).map (algebraMap C (FractionRing C)) = 0 := by
    rw [Polynomial.map_modByMonic (algebraMap C (FractionRing C)) hg]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd (hg.map _)).mpr hz
  have hm' : a %ₘ g = 0 :=
    Polynomial.map_injective _ (IsFractionRing.injective C (FractionRing C))
      (by rw [hm, Polynomial.map_zero])
  exact AdjoinRoot.mk_eq_zero.mpr ((Polynomial.modByMonic_eq_zero_iff_dvd hg).mp hm')

private theorem witt_subspace_prop_of_poly_separable_lem {K : Type} [Field K] {h : Polynomial K} (hs : h.Separable) :
    IsReduced (AdjoinRoot h) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨m, hm⟩ := hx
  obtain ⟨b, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [← map_pow, AdjoinRoot.mk_eq_zero] at hm
  rw [AdjoinRoot.mk_eq_zero]
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [pow_zero] at hm
    exact hm.trans (one_dvd b)
  · exact (hs.squarefree.dvd_pow_iff_dvd hm0.ne').mp hm

end CoreArithmeticNs1128

section Universal
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} (η : Type) [Fintype η] {s : ℕ}
  (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ B) (c : γ → WittVector p (AlgClosureLoc6 p))

private abbrev PolynomialRingsFintypeNs (p s : ℕ) [Fact p.Prime] (η : Type) : Type :=
  MvPolynomial ((Fin s ⊕ η) × ℕ) (AlgClosureLoc6 p)

private def primeCoeffDef_4 : γ → PolynomialRingsFintypeNs p s η := fun g => C ((c g).coeff 0)

private def primeDef_166 (p s : ℕ) [Fact p.Prime] : Fin s → PolynomialRingsFintypeNs p s η :=
  fun i => X (Sum.inl i, 0)

private def mvpolyPolyDef_770 : PolynomialRingsFintypeNs p s η :=
  mvpolyPolyDef_56 (primeCoeffDef_4 η (s := s) c) (primeDef_166 η p s) 𝓜.dl * ∏ j : η, X (Sum.inr j, 0)

private abbrev PolyStruct10 : Type := Localization.Away (mvpolyPolyDef_770 η 𝓜 c)

private def polyDef_98 : Polynomial (PolyStruct10 η 𝓜 c) :=
  𝓜.W.map ((algebraMap (PolynomialRingsFintypeNs p s η) (PolyStruct10 η 𝓜 c)).comp
    (mvpolyPolyDef_56 (primeCoeffDef_4 η c) (primeDef_166 η p s)))

private abbrev WittSubspaceStruct16 : Type := AdjoinRoot (polyDef_98 η 𝓜 c)

private def wittDef_60 : PolynomialRingsFintypeNs p s η →+* WittSubspaceStruct16 η 𝓜 c :=
  (AdjoinRoot.of (polyDef_98 η 𝓜 c)).comp (algebraMap (PolynomialRingsFintypeNs p s η) (PolyStruct10 η 𝓜 c))

private def wittDef_34 : γ → WittVector p (WittSubspaceStruct16 η 𝓜 c) :=
  fun g => WittVector.map ((wittDef_60 η 𝓜 c).comp C) (c g)

private def wittDef_58 : Fin s → WittVector p (WittSubspaceStruct16 η 𝓜 c) :=
  fun i => WittVector.mk p fun j => wittDef_60 η 𝓜 c (X (Sum.inl i, j))

private theorem witt_subspace_eq_lem_270 {S : Type} [CommRing S] (μ : PolyStruct10 η 𝓜 c →+* S) (x : S) :
    (polyDef_98 η 𝓜 c).eval₂ μ x =
      mvpolyPolyDef_1012 ((μ.comp (algebraMap (PolynomialRingsFintypeNs p s η) (PolyStruct10 η 𝓜 c))) ∘ primeCoeffDef_4 η c)
        ((μ.comp (algebraMap (PolynomialRingsFintypeNs p s η) (PolyStruct10 η 𝓜 c))) ∘ primeDef_166 η p s) x 𝓜.W := by
  unfold polyDef_98 mvpolyPolyDef_1012
  rw [Polynomial.eval₂_map, ← RingHom.comp_assoc, witt_subspace_eq_lem_2296]

private theorem witt_subspace_eq_zero_lem_64 :
    mvpolyPolyDef_1012 (wittDef_60 η 𝓜 c ∘ primeCoeffDef_4 η c) (wittDef_60 η 𝓜 c ∘ primeDef_166 η p s)
      (AdjoinRoot.root (polyDef_98 η 𝓜 c)) 𝓜.W = 0 := by
  have := witt_subspace_eq_lem_270 η 𝓜 c (AdjoinRoot.of (polyDef_98 η 𝓜 c))
    (AdjoinRoot.root (polyDef_98 η 𝓜 c))
  rw [AdjoinRoot.eval₂_root] at this
  exact this.symm

private theorem mvpoly_poly_ideal_eq_lem_48 : IsUnit (wittDef_60 η 𝓜 c (mvpolyPolyDef_770 η 𝓜 c)) :=
  (IsLocalization.Away.algebraMap_isUnit (mvpolyPolyDef_770 η 𝓜 c)).map (AdjoinRoot.of _)

private theorem witt_subspace_prop_lem_798 :
    IsUnit (wittDef_60 η 𝓜 c (mvpolyPolyDef_56 (primeCoeffDef_4 η (s := s) c) (primeDef_166 η p s) 𝓜.dl)) := by
  have h : IsUnit (wittDef_60 η 𝓜 c (mvpolyPolyDef_56 (primeCoeffDef_4 η (s := s) c) (primeDef_166 η p s) 𝓜.dl *
      ∏ j : η, X (Sum.inr j, 0))) := mvpoly_poly_ideal_eq_lem_48 η 𝓜 c
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_left h

private theorem witt_subspace_eq_lem_1024 (j : η) : IsUnit (wittDef_60 η 𝓜 c (X (Sum.inr j, 0))) := by
  have h : IsUnit (wittDef_60 η 𝓜 c (mvpolyPolyDef_56 (primeCoeffDef_4 η (s := s) c) (primeDef_166 η p s) 𝓜.dl *
      ∏ j : η, X (Sum.inr j, 0))) := mvpoly_poly_ideal_eq_lem_48 η 𝓜 c
  rw [map_mul, map_prod] at h
  exact IsUnit.prod_univ_iff.mp (isUnit_of_mul_isUnit_right h) j

private theorem witt_subspace_prop_of_mvpoly_poly_lem_94 {I : Ideal (MvPolynomial γ ℤ)} (hc : IsMvpolyPolyPropPred66 I c) :
    IsMvpolyPolyPropPred66 I (wittDef_60 η 𝓜 c ∘ primeCoeffDef_4 η (s := s) c) :=
  witt_subspace_prop_of_mvpoly_poly_lem_276 ((wittDef_60 η 𝓜 c).comp (C.comp WittVector.constantCoeff)) hc

private theorem poly_deriv_prop_of_mvpoly_lem_4 {I : Ideal (MvPolynomial γ ℤ)} (hM : IsMvpolyPolyPropPred122 𝓜 I)
    (hc : IsMvpolyPolyPropPred66 I c) :
    IsUnit (mvpolyPolyDef_1012 (wittDef_60 η 𝓜 c ∘ primeCoeffDef_4 η c) (wittDef_60 η 𝓜 c ∘ primeDef_166 η p s)
      (AdjoinRoot.root (polyDef_98 η 𝓜 c)) (Polynomial.derivative 𝓜.W)) := by
  have hd :
      IsUnit (mvpolyPolyDef_56 (wittDef_60 η 𝓜 c ∘ primeCoeffDef_4 η c) (wittDef_60 η 𝓜 c ∘ primeDef_166 η p s)
          𝓜.dl) := by
    rw [← deriv_sum_eq_of_mvpoly_poly_lem_70]; exact witt_subspace_prop_lem_798 η 𝓜 c
  exact (hM _ _ _ _ (fun f => ↑hd.unit⁻¹ * mvpolyPolyDef_1012 (wittDef_60 η 𝓜 c ∘ primeCoeffDef_4 η c)
    (wittDef_60 η 𝓜 c ∘ primeDef_166 η p s) (AdjoinRoot.root _) (𝓜.el f)) (witt_subspace_prop_of_mvpoly_poly_lem_94 η 𝓜 c hc) hd
    (witt_subspace_eq_zero_lem_64 η 𝓜 c) (fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])).1

private theorem separable_prop_of_mvpoly_poly_lem_2 {I : Ideal (MvPolynomial γ ℤ)} (hM : IsMvpolyPolyPropPred122 𝓜 I)
    (hc : IsMvpolyPolyPropPred66 I c) : (polyDef_98 η 𝓜 c).Separable := by
  have h := poly_deriv_prop_of_mvpoly_lem_4 η 𝓜 c hM hc
  have e : mvpolyPolyDef_1012 (wittDef_60 η 𝓜 c ∘ primeCoeffDef_4 η c) (wittDef_60 η 𝓜 c ∘ primeDef_166 η p s)
      (AdjoinRoot.root (polyDef_98 η 𝓜 c)) (Polynomial.derivative 𝓜.W) =
        AdjoinRoot.mk _ (Polynomial.derivative (polyDef_98 η 𝓜 c)) := by
    have hd : Polynomial.derivative (polyDef_98 η 𝓜 c) = (Polynomial.derivative 𝓜.W).map
        ((algebraMap (PolynomialRingsFintypeNs p s η) (PolyStruct10 η 𝓜 c)).comp
          (mvpolyPolyDef_56 (primeCoeffDef_4 η c) (primeDef_166 η p s))) :=
      Polynomial.derivative_map _ _
    rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, AdjoinRoot.algebraMap_eq, hd,
      Polynomial.eval₂_map, ← RingHom.comp_assoc, witt_subspace_eq_lem_2296]
    rfl
  rw [e] at h
  obtain ⟨u, hu⟩ := h
  obtain ⟨b, hb⟩ := AdjoinRoot.mk_surjective (↑u⁻¹ : AdjoinRoot (polyDef_98 η 𝓜 c))
  have h1 : AdjoinRoot.mk (polyDef_98 η 𝓜 c) (Polynomial.derivative (polyDef_98 η 𝓜 c) * b) =
      AdjoinRoot.mk _ 1 := by
    rw [map_mul, hb, ← hu, Units.mul_inv, map_one]
  obtain ⟨q, hq⟩ := AdjoinRoot.mk_eq_mk.mp h1
  exact ⟨-q, b, by linear_combination hq⟩

private theorem witt_eq_lem_32 :
    WittVector.constantCoeff ∘ wittDef_34 η 𝓜 c = wittDef_60 η 𝓜 c ∘ primeCoeffDef_4 η c := by
  funext g; simp [wittDef_34, primeCoeffDef_4, WittVector.map_coeff]

private theorem witt_eq_lem_190 :
    WittVector.constantCoeff ∘ wittDef_58 η 𝓜 c = wittDef_60 η 𝓜 c ∘ primeDef_166 η p s := by
  funext i; simp [wittDef_58, primeDef_166]

private theorem witt_coeff_exists_of_mvpoly_poly_lem_2 {I : Ideal (MvPolynomial γ ℤ)} (hM : IsMvpolyPolyPropPred122 𝓜 I)
    (hc : IsMvpolyPolyPropPred66 I c) [Nontrivial (WittSubspaceStruct16 η 𝓜 c)] :
    ∃ (Θ : WittVector p (WittSubspaceStruct16 η 𝓜 c)) (v : Φ → WittVector p (WittSubspaceStruct16 η 𝓜 c)),
      Θ.coeff 0 = AdjoinRoot.root (polyDef_98 η 𝓜 c) ∧
      WittSubspaceWeightsNs12.IsWittSubspacePropPred14 𝓜 (wittDef_34 η 𝓜 c) (wittDef_58 η 𝓜 c) Θ v := by
  have : CharP (WittSubspaceStruct16 η 𝓜 c) p := witt_subspace_prop_lem_912 ((wittDef_60 η 𝓜 c).comp C)
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (θ : WittVector p (WittSubspaceStruct16 η 𝓜 c)),
      (mvpolyPolyDef_1012 (wittDef_34 η 𝓜 c) (wittDef_58 η 𝓜 c) θ a).coeff 0 =
        mvpolyPolyDef_1012 (wittDef_60 η 𝓜 c ∘ primeCoeffDef_4 η c) (wittDef_60 η 𝓜 c ∘ primeDef_166 η p s) (θ.coeff
            0) a := by
    intro a θ
    have := poly_deriv_eq_of_mvpoly_lem_32 WittVector.constantCoeff (wittDef_34 η 𝓜 c) (wittDef_58 η 𝓜 c) θ a
    rw [witt_eq_lem_32, witt_eq_lem_190] at this
    exact this
  have hat : ∀ f : MvPolynomial (γ ⊕ Fin s) ℤ,
      (mvpolyPolyDef_56 (wittDef_34 η 𝓜 c) (wittDef_58 η 𝓜 c) f).coeff 0 =
        mvpolyPolyDef_56 (wittDef_60 η 𝓜 c ∘ primeCoeffDef_4 η c) (wittDef_60 η 𝓜 c ∘ primeDef_166 η p s) f := by
    intro f
    have := deriv_sum_eq_of_mvpoly_poly_lem_70 WittVector.constantCoeff (wittDef_34 η 𝓜 c) (wittDef_58 η 𝓜 c) f
    rw [witt_eq_lem_32, witt_eq_lem_190] at this
    exact this
  obtain ⟨Θ, hΘ, h_le_hyp_6660⟩ := WittSubspaceWeightsNs12.witt_eq_lem_212 p (WittSubspaceStruct16 η 𝓜 c) 1
    (𝓜.W.map (mvpolyPolyDef_56 (wittDef_34 η 𝓜 c) (wittDef_58 η 𝓜 c)))
    (WittVector.teichmuller p (AdjoinRoot.root (polyDef_98 η 𝓜 c))) one_pos
    (by
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      have h := witt_subspace_prop_of_mvpoly_poly_lem_138 𝓜.W (WittVector.teichmuller p (AdjoinRoot.root (polyDef_98 η 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero, witt_subspace_eq_zero_lem_64] at h
      exact h)
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      have h := witt_subspace_prop_of_mvpoly_poly_lem_138 (Polynomial.derivative 𝓜.W)
        (WittVector.teichmuller p (AdjoinRoot.root (polyDef_98 η 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero] at h
      exact (congrArg IsUnit h).mpr (poly_deriv_prop_of_mvpoly_lem_4 η 𝓜 c hM hc))
  have hdl : IsUnit (mvpolyPolyDef_56 (wittDef_34 η 𝓜 c) (wittDef_58 η 𝓜 c) 𝓜.dl) := by
    apply polynomial_rings_prop_of_witt_coeff_lem
    rw [hat, ← deriv_sum_eq_of_mvpoly_poly_lem_70]
    exact witt_subspace_prop_lem_798 η 𝓜 c
  refine ⟨Θ,
      fun f => ↑hdl.unit⁻¹ * mvpolyPolyDef_1012 (wittDef_34 η 𝓜 c) (wittDef_58 η 𝓜 c) Θ (𝓜.el f),
    (h_le_hyp_6660 0 one_pos).trans (WittVector.teichmuller_coeff_zero _ _), hdl, ?_, fun f => ?_⟩
  · rw [Polynomial.eval_map] at hΘ; exact hΘ
  · rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]

private theorem witt_coeff_eq_lem_78 [Nontrivial (WittSubspaceStruct16 η 𝓜 c)] :
    ∃ u : η → (WittVector p (WittSubspaceStruct16 η 𝓜 c))ˣ,
      ∀ j k, (u j : WittVector p (WittSubspaceStruct16 η 𝓜 c)).coeff k = wittDef_60 η 𝓜 c (X (Sum.inr j, k)) := by
  have : CharP (WittSubspaceStruct16 η 𝓜 c) p := witt_subspace_prop_lem_912 ((wittDef_60 η 𝓜 c).comp C)
  refine ⟨fun j => (polynomial_rings_prop_of_witt_coeff_lem
    (x := WittVector.mk p fun k => wittDef_60 η 𝓜 c (X (Sum.inr j, k)))
    (by rw [WittVector.coeff_mk]; exact witt_subspace_eq_lem_1024 η 𝓜 c j)).unit, fun j k => ?_⟩
  rw [IsUnit.unit_spec, WittVector.coeff_mk]

end Universal

section Point
variable {p : ℕ} [Fact p.Prime] {Φ η : Type}

private theorem computable_eq_lem_1182 {ι S S' : Type} [CommRing S] [CommRing S'] [Algebra (AlgClosureLoc6 p) S'] {dep : ι → ℕ}
    (f : AlgClosureLoc6 p →+* S) (φ : S →+* S') (hf : algebraMap (AlgClosureLoc6 p) S' = φ.comp f) (z : ArtinGaloisNs1088 p ι S)
    (Q : CoreArithmeticNs16 (AlgClosureLoc6 p) dep) :
    ev (AlgClosureLoc6 p) dep (fun l => WittVector.map φ (z l)) Q =
      φ (eval₂ f (fun w => (z w.1.1).coeff w.1.2) Q) := by
  rw [MvPolynomial.eval₂_comp_left, ← hf]
  simp [ev, MvPolynomial.aeval_def, WittVector.map_coeff, Function.comp_def]

private theorem witt_eq_lem_210 {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A')
    (v : ArtinGaloisNs1088 p Φ A) (u : η → (WittVector p A)ˣ) :
    (fun l => WittVector.map φ (Sum.elim v (Sum.elim (fun j => (u j : WittVector p A))
      fun j => ((u j)⁻¹ : (WittVector p A)ˣ)) l)) =
    Sum.elim (fun f => WittVector.map φ (v f))
      (Sum.elim (fun j => (Units.map (WittVector.map φ).toMonoidHom (u j) : WittVector p A'))
        fun j => ((Units.map (WittVector.map φ).toMonoidHom (u j))⁻¹ : (WittVector p A')ˣ)) := by
  funext l
  rcases l with f | j | j <;> simp

end Point

section ArtinGaloisNs1996
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} (η : Type) [Fintype η] {s : ℕ}
  (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ Unit) (c : γ → WittVector p (AlgClosureLoc6 p))

private theorem InjMvpolyPolyStruct2 {I : Ideal (MvPolynomial γ ℤ)} (hM : IsMvpolyPolyPropPred122 𝓜 I)
    (hc : IsMvpolyPolyPropPred66 I c) {z : WittSubspaceStruct16 η 𝓜 c} (hz : z ≠ 0) :
    ∃ (F : Type) (_ : Field F) (ψ : WittSubspaceStruct16 η 𝓜 c →+* F),
      Function.Injective (ψ.comp (wittDef_60 η 𝓜 c)) ∧ ψ z ≠ 0 := by
  have hd : mvpolyPolyDef_770 η 𝓜 c ≠ 0 := by
    intro h
    have hsub : Subsingleton (PolyStruct10 η 𝓜 c) :=
      IsLocalization.subsingleton (M := Submonoid.powers (mvpolyPolyDef_770 η 𝓜 c)) ⟨1, by simp [h]⟩
    apply hz
    have h_step_hyp_48100 : (1 : WittSubspaceStruct16 η 𝓜 c) = 0 := by
      rw [← map_one (AdjoinRoot.of (polyDef_98 η 𝓜 c)),
        ← map_zero (AdjoinRoot.of (polyDef_98 η 𝓜 c)), Subsingleton.elim (1 : PolyStruct10 η 𝓜 c) 0]
    rw [← mul_one z, h_step_hyp_48100, mul_zero]
  have : IsDomain (PolyStruct10 η 𝓜 c) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  have hρ := inj_eq_lem_366 (polyDef_98 η 𝓜 c) (𝓜.monic.1.map _)
  have h_step_hyp_26672 := witt_subspace_prop_of_poly_separable_lem
    (h := (polyDef_98 η 𝓜 c).map (algebraMap _ (FractionRing (PolyStruct10 η 𝓜 c))))
    (separable_prop_of_mvpoly_poly_lem_2 η 𝓜 c hM hc).map
  have hz' : mvpolyPolyDef_738 (polyDef_98 η 𝓜 c) z ≠ 0 := fun h =>
    hz (hρ (h.trans (map_zero _).symm))
  obtain ⟨Q, hQ, h_step_hyp_31988⟩ : ∃ Q : Ideal (AdjoinRoot ((polyDef_98 η 𝓜 c).map
      (algebraMap _ (FractionRing (PolyStruct10 η 𝓜 c))))), Q.IsPrime ∧
        mvpolyPolyDef_738 (polyDef_98 η 𝓜 c) z ∉ Q := by
    by_contra h
    push Not at h
    have hn : mvpolyPolyDef_738 (polyDef_98 η 𝓜 c) z ∈ nilradical _ := by
      rw [nilradical_eq_sInf, Ideal.mem_sInf]
      exact fun Q hQ => h Q hQ
    exact hz' (h_step_hyp_26672.eq_zero _ (mem_nilradical.mp hn))
  let L := AdjoinRoot ((polyDef_98 η 𝓜 c).map (algebraMap _ (FractionRing (PolyStruct10 η 𝓜 c))))
  let κ : L →+* FractionRing (L ⧸ Q) :=
    (algebraMap (L ⧸ Q) (FractionRing (L ⧸ Q))).comp (Ideal.Quotient.mk Q)
  refine ⟨FractionRing (L ⧸ Q), inferInstance, κ.comp (mvpolyPolyDef_738 (polyDef_98 η 𝓜 c)), ?_, ?_⟩
  · have e : ∀ a, (κ.comp (mvpolyPolyDef_738 (polyDef_98 η 𝓜 c))).comp (wittDef_60 η 𝓜 c) a =
        (κ.comp (AdjoinRoot.of _)) (algebraMap (PolyStruct10 η 𝓜 c) (FractionRing (PolyStruct10 η 𝓜 c))
          (algebraMap (PolynomialRingsFintypeNs p s η) (PolyStruct10 η 𝓜 c) a)) := fun a => by
      simp only [wittDef_60, RingHom.comp_apply]
      exact congrArg κ (witt_subspace_eq_lem_2864 _ _)
    intro a b h
    rw [e, e] at h
    exact IsLocalization.injective (M := Submonoid.powers (mvpolyPolyDef_770 η 𝓜 c)) (PolyStruct10 η 𝓜 c)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
      (IsFractionRing.injective (PolyStruct10 η 𝓜 c) (FractionRing (PolyStruct10 η 𝓜 c))
        ((κ.comp (AdjoinRoot.of _)).injective h))
  · intro h
    apply h_step_hyp_31988
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact IsFractionRing.injective (L ⧸ Q) (FractionRing (L ⧸ Q)) (h.trans (map_zero _).symm)

private theorem witt_subspace_prop_of_witt_inj_lem {n : ℕ} (P : WittSubspaceNs940.WittMvpolyPolyStruct12 (AlgClosureLoc6 p) n (Φ ⊕ η ⊕ η))
    (hgen : ∀ (Ω : Type) [Field Ω] [Algebra (AlgClosureLoc6 p) Ω] T Θ (v : ArtinGaloisNs1088 p Φ Ω)
      (u : η → (WittVector p Ω)ˣ), ArtinGaloisNs1010 𝓜 p c T Θ v →
      Function.Injective (ev (AlgClosureLoc6 p) (fun _ : Fin s => n) T) →
      ev (AlgClosureLoc6 p) _ (Sum.elim v (Sum.elim (fun j => u j)
        fun j => ((u j)⁻¹ : (WittVector p Ω)ˣ))) P = 0)
    {h_witt_hyp_6 : WittVector p (WittSubspaceStruct16 η 𝓜 c)} {artinGaloisDef_1546 : Φ → WittVector p (WittSubspaceStruct16 η 𝓜 c)}
    (hU : WittSubspaceWeightsNs12.IsWittSubspacePropPred14 𝓜 (wittDef_34 η 𝓜 c) (wittDef_58 η 𝓜 c) h_witt_hyp_6 artinGaloisDef_1546)
    (artinGaloisDef_738 : η → (WittVector p (WittSubspaceStruct16 η 𝓜 c))ˣ) {F : Type} [Field F] (ψ : WittSubspaceStruct16 η 𝓜 c →+* F)
    (hψ : Function.Injective (ψ.comp (wittDef_60 η 𝓜 c))) :
    ψ (eval₂ ((wittDef_60 η 𝓜 c).comp C) (fun w => (Sum.elim artinGaloisDef_1546 (Sum.elim
      (fun j => (artinGaloisDef_738 j : WittVector p _)) fun j => ((artinGaloisDef_738 j)⁻¹ : (WittVector p (WittSubspaceStruct16 η 𝓜 c))ˣ))
        w.1.1).coeff w.1.2) P) = 0 := by
  let _ : Algebra (AlgClosureLoc6 p) F := (ψ.comp ((wittDef_60 η 𝓜 c).comp C)).toAlgebra
  let emb : ConvexMeasureNs106 (fun _ : Fin s => n) → (Fin s ⊕ η) × ℕ := fun w => (Sum.inl w.1.1, w.1.2)
  have h_eq_hyp_2418 : Function.Injective emb := by
    intro a b h
    simp only [emb, Prod.mk.injEq, Sum.inl.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ Q' : WittSubspaceNs940.WittMvpolyPolyStruct12 (AlgClosureLoc6 p) n (Fin s),
      ev (AlgClosureLoc6 p) (fun _ : Fin s => n) (fun i => WittVector.map ψ (wittDef_58 η 𝓜 c i)) Q' =
        ψ (wittDef_60 η 𝓜 c (rename emb Q')) := by
    intro Q'
    rw [computable_eq_lem_1182 ((wittDef_60 η 𝓜 c).comp C) ψ rfl]
    congr 1
    calc eval₂ ((wittDef_60 η 𝓜 c).comp C) (fun w => (wittDef_58 η 𝓜 c w.1.1).coeff w.1.2) Q'
        = eval₂ ((wittDef_60 η 𝓜 c).comp C) ((wittDef_60 η 𝓜 c ∘ X) ∘ emb) Q' := rfl
      _ = eval₂ ((wittDef_60 η 𝓜 c).comp C) (wittDef_60 η 𝓜 c ∘ X) (rename emb Q') :=
        (eval₂_rename _ _ _ _).symm
      _ = wittDef_60 η 𝓜 c (eval₂ C X (rename emb Q')) := (eval₂_comp_left _ _ _ _).symm
      _ = wittDef_60 η 𝓜 c (rename emb Q') := by rw [eval₂_eta]
  have hinj : Function.Injective
      (ev (AlgClosureLoc6 p) (fun _ : Fin s => n) (fun i => WittVector.map ψ (wittDef_58 η 𝓜 c i))) := by
    intro a b h
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_of_mvpoly_poly_lem_12] at h
    exact rename_injective emb h_eq_hyp_2418 (hψ h)
  have matrix_linear_exists_lem_288 := polynomial_rings_prop_lem_524 𝓜 (WittVector.map ψ) hU
  have e1 : WittVector.map ψ ∘ wittDef_34 η 𝓜 c =
      fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) F) (c g) := by
    funext g; ext j; simp [wittDef_34, WittVector.map_coeff, RingHom.algebraMap_toAlgebra]
  rw [e1] at matrix_linear_exists_lem_288
  have h0 := hgen F (fun i => WittVector.map ψ (wittDef_58 η 𝓜 c i)) (WittVector.map ψ h_witt_hyp_6)
    (fun f => WittVector.map ψ (artinGaloisDef_1546 f))
    (fun j => Units.map (WittVector.map ψ).toMonoidHom (artinGaloisDef_738 j)) matrix_linear_exists_lem_288 hinj
  rw [← witt_eq_lem_210, computable_eq_lem_1182 ((wittDef_60 η 𝓜 c).comp C) ψ rfl] at h0
  exact h0

end ArtinGaloisNs1996

theorem abs_eq_lem_630 : WittPrimeInjStruct := by
  intro γ Φ η _ s 𝓜 I hM p _ n c P hc _ hgen S _ _ T Θ v u matrix_linear_exists_lem_288
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact Subsingleton.elim _ _
  have : CharP S p := witt_subspace_prop_lem_912 (algebraMap (AlgClosureLoc6 p) S)
  set cS : γ → WittVector p S := fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c g)
  have h_step_hyp_36812 : WittSubspaceWeightsNs12.IsWittSubspacePropPred14 𝓜 cS T Θ v := matrix_linear_exists_lem_288
  let β₀ : PolynomialRingsFintypeNs p s η →+* S := eval₂Hom (algebraMap (AlgClosureLoc6 p) S) fun mvpolyPolyAbsDef_78 =>
    (Sum.elim T (fun j => (u j : WittVector p S)) mvpolyPolyAbsDef_78.1).coeff mvpolyPolyAbsDef_78.2
  have h_step_hyp_47598 : β₀ ∘ primeCoeffDef_4 η (s := s) c = WittVector.constantCoeff ∘ cS := by
    funext g; simp [β₀, primeCoeffDef_4, cS, WittVector.map_coeff]
  have h_step_hyp_61750 : β₀ ∘ primeDef_166 η p s = WittVector.constantCoeff ∘ T := by
    funext i; simp [β₀, primeDef_166]
  have h_eq_hyp_6626 : IsUnit (β₀ (mvpolyPolyDef_770 η 𝓜 c)) := by
    change IsUnit (β₀ (mvpolyPolyDef_56 (primeCoeffDef_4 η (s := s) c) (primeDef_166 η p s) 𝓜.dl *
      ∏ j : η, X (Sum.inr j, 0)))
    rw [map_mul, deriv_sum_eq_of_mvpoly_poly_lem_70, h_step_hyp_47598, h_step_hyp_61750, ← deriv_sum_eq_of_mvpoly_poly_lem_70, map_prod]
    refine (h_step_hyp_36812.1.map _).mul (IsUnit.prod_univ_iff.mpr fun j => ?_)
    have := (u j).isUnit.map (WittVector.constantCoeff (p := p) (R := S))
    simpa [β₀] using this
  let μ : PolyStruct10 η 𝓜 c →+* S := IsLocalization.Away.lift (mvpolyPolyDef_770 η 𝓜 c) h_eq_hyp_6626
  have hμ : μ.comp (algebraMap (PolynomialRingsFintypeNs p s η) (PolyStruct10 η 𝓜 c)) = β₀ :=
    IsLocalization.Away.lift_comp _ h_eq_hyp_6626
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : (polyDef_98 η 𝓜 c).eval₂ μ (Θ.coeff 0) = 0 := by
    rw [witt_subspace_eq_lem_270, hμ, h_step_hyp_47598, h_step_hyp_61750]
    have := poly_deriv_eq_of_mvpoly_lem_32 WittVector.constantCoeff cS T Θ 𝓜.W
    rw [h_step_hyp_36812.2.1, map_zero] at this
    exact this.symm
  let φ : WittSubspaceStruct16 η 𝓜 c →+* S := AdjoinRoot.lift μ (Θ.coeff 0) witt_subspace_prop_of_mvpoly_poly_lem_138
  have hφ : ∀ a, φ (wittDef_60 η 𝓜 c a) = β₀ a := fun a => by
    simp only [φ, wittDef_60, RingHom.comp_apply, AdjoinRoot.lift_of]
    exact RingHom.congr_fun hμ a
  have : Nontrivial (WittSubspaceStruct16 η 𝓜 c) := φ.domain_nontrivial
  obtain ⟨h_witt_hyp_6, artinGaloisDef_1546, h_le_hyp_6660, hU⟩ := witt_coeff_exists_of_mvpoly_poly_lem_2 η 𝓜 c hM hc
  obtain ⟨artinGaloisDef_738, h_eq_hyp_4496⟩ := witt_coeff_eq_lem_78 η 𝓜 c
  have hP : WittVector.map φ ∘ wittDef_34 η 𝓜 c = cS := by
    funext g; ext j; simp [wittDef_34, cS, WittVector.map_coeff, hφ, β₀]
  have hC : WittVector.map φ ∘ wittDef_58 η 𝓜 c = T := by
    funext i; ext j; simp [wittDef_58, WittVector.map_coeff, hφ, β₀]
  have hS' := polynomial_rings_prop_lem_524 𝓜 (WittVector.map φ) hU
  rw [hP, hC] at hS'
  have hΘ : WittVector.map φ h_witt_hyp_6 = Θ := by
    refine polynomial_rings_eq_of_witt_poly_lem (𝓜.W.map (mvpolyPolyDef_56 cS T)) ?_ ?_ ?_ ?_
    · rw [Polynomial.eval_map]; exact h_step_hyp_36812.2.1
    · rw [Polynomial.eval_map]; exact hS'.2.1
    · simp only [WittVector.map_coeff, h_le_hyp_6660, φ, AdjoinRoot.lift_root]
    · rw [Polynomial.derivative_map, Polynomial.eval_map]
      have h_mem_hyp_1054 : IsMvpolyPolyPropPred66 I cS := witt_subspace_prop_of_mvpoly_poly_lem_276 (WittVector.map (algebraMap (AlgClosureLoc6 p) S)) hc
      exact ((hM (WittVector p S) cS T Θ v h_mem_hyp_1054 h_step_hyp_36812.1 h_step_hyp_36812.2.1 h_step_hyp_36812.2.2).1).map
        WittVector.constantCoeff
  have core_arithmetic_eq_lem_15176 : (fun f => WittVector.map φ (artinGaloisDef_1546 f)) = v := by
    funext f
    apply h_step_hyp_36812.1.mul_left_cancel
    rw [h_step_hyp_36812.2.2 f]
    have := hS'.2.2 f
    rw [hΘ] at this
    exact this
  have hu : ∀ j, Units.map (WittVector.map φ).toMonoidHom (artinGaloisDef_738 j) = u j := fun j => by
    ext k
    simp [WittVector.map_coeff, h_eq_hyp_4496, hφ, β₀]
  have hf : algebraMap (AlgClosureLoc6 p) S = φ.comp ((wittDef_60 η 𝓜 c).comp C) := by
    ext k; simp [hφ, β₀]
  have e : (Sum.elim v (Sum.elim (fun j => (u j : WittVector p S))
      fun j => ((u j)⁻¹ : (WittVector p S)ˣ)) : ArtinGaloisNs1088 p (Φ ⊕ η ⊕ η) S) =
      fun l => WittVector.map φ (Sum.elim artinGaloisDef_1546 (Sum.elim (fun j => (artinGaloisDef_738 j : WittVector p _))
        fun j => ((artinGaloisDef_738 j)⁻¹ : (WittVector p (WittSubspaceStruct16 η 𝓜 c))ˣ)) l) := by
    rw [witt_eq_lem_210, core_arithmetic_eq_lem_15176]
    simp only [hu]
  rw [e, computable_eq_lem_1182 ((wittDef_60 η 𝓜 c).comp C) φ hf _ P]
  refine (congrArg φ ?_).trans (map_zero φ)
  by_contra hz
  obtain ⟨F, _, ψ, hψ, h_lt_hyp_204⟩ := InjMvpolyPolyStruct2 η 𝓜 c hM hc hz
  exact h_lt_hyp_204 (witt_subspace_prop_of_witt_inj_lem η 𝓜 c P hgen hU artinGaloisDef_738 ψ hψ)

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
