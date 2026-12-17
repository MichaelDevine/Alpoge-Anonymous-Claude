import Proofs.WittVector.WittNumberFieldPlaceDefs4
import Proofs.WittVector.WittPolyPrime2

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs896
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

section AuxNs1889
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

private theorem eq_of_ring_hom_lem_290 (φ : S →+* S') (c : γ → S) (x : ι → S) :
    φ.comp (aux_sym_416 c x) = aux_sym_416 (φ ∘ c) (φ ∘ x) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [aux_sym_416]
  · intro i; cases i <;> simp [aux_sym_416]

private theorem of_mvpoly_lem_168 (φ : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (aux_sym_416 c x f) = aux_sym_416 (φ ∘ c) (φ ∘ x) f := by
  rw [← eq_of_ring_hom_lem_290]; rfl

private theorem eq_of_mvpoly_poly_lem_26 (φ : S →+* S') (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (mvpolyPolyEvalDef_8 c x Θ a) = mvpolyPolyEvalDef_8 (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  simp only [mvpolyPolyEvalDef_8, Polynomial.hom_eval₂, eq_of_ring_hom_lem_290]

private theorem of_mvpoly_ideal_lem_41 {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (φ : S →+* S')
    (h : mvpolyIdealAevalDef_2 I c) : mvpolyIdealAevalDef_2 I (φ ∘ c) := by
  intro g hg
  have e : aeval (φ ∘ c) g = φ.toIntAlgHom (aeval c g) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  rw [e, h g hg, map_zero]

private theorem of_ring_hom_lem_58 {Φ B : Type} {s : ℕ} (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ B) (φ : S →+* S')
    {c : γ → S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : AuxNs6637.auxDef_4822 𝓜 c T Θ v) :
    AuxNs6637.auxDef_4822 𝓜 (φ ∘ c) (φ ∘ T) (φ Θ) (φ ∘ v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← of_mvpoly_lem_168]; exact h1.map φ, by rw [← eq_of_mvpoly_poly_lem_26, h2, map_zero], fun f => ?_⟩
  simp only [Function.comp_apply]
  rw [← of_mvpoly_lem_168, ← eq_of_mvpoly_poly_lem_26, ← map_mul, h3 f]

end AuxNs1889

section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

private theorem witt_lem_57 (j : ℕ) (z u : WittVector p R) :
    WittVector.verschiebung^[j] z * u =
      WittVector.verschiebung^[j] (z * WittVector.frobenius^[j] u) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, ← WittVector.verschiebung_mul_frobenius,
      ← Function.iterate_succ_apply' WittVector.frobenius]
    exact (Function.iterate_succ_apply _ _ _).symm

private theorem witt_coeff_eq_lem_28 [CharP R p] (u : WittVector p R) (j : ℕ) :
    (WittVector.frobenius^[j] u).coeff 0 = u.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

private theorem aux_eq_zero_lem_552 [CharP R p] {e u : WittVector p R} (he : e * u = 0)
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
          rw [WittVector.eq_iterate_verschiebung ih, witt_lem_57]
          have h2 :=
            WittVector.iterate_verschiebung_coeff (e.shift i * WittVector.frobenius^[i] u) i 0
          rw [zero_add] at h2
          rw [h2, WittVector.mul_coeff_zero, witt_coeff_eq_lem_28, WittVector.shift_coeff,
            add_zero, ← WittVector.eq_iterate_verschiebung ih]
        rw [he, WittVector.zero_coeff] at h1
        exact ((hu.pow _).mul_left_eq_zero).mp h1.symm
  ext i
  rw [WittVector.zero_coeff]
  exact key (i + 1) i (Nat.lt_succ_self i)

private theorem eq_of_witt_poly_lem [CharP R p] (g : Polynomial (WittVector p R)) {a b : WittVector p R}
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
  refine sub_eq_zero.mp (aux_eq_zero_lem_552 hm ?_)
  rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, hz, mul_zero, add_zero]
  exact hu

private theorem of_witt_coeff_lem_6 [CharP R p] {x : WittVector p R}
    (h : IsUnit (x.coeff 0)) : IsUnit x :=
  ⟨WittVector.mkUnit (a := h.unit) (A := x) rfl, rfl⟩

private theorem of_ring_hom_lem_198 {A : Type} [CommRing A] [Nontrivial A] (f : aux_sym_7932 p →+* A) :
    CharP A p :=
  charP_of_injective_ringHom f.injective p

end Witt

section aux_sym_2892
variable {C : Type} [CommRing C] (g : Polynomial C)

private def localizationRingHomAlgHomDef_2 : AdjoinRoot g →+* AdjoinRoot (g.map (algebraMap C (FractionRing C))) :=
  AdjoinRoot.lift ((AdjoinRoot.of _).comp (algebraMap C (FractionRing C))) (AdjoinRoot.root _) (by
    rw [← Polynomial.eval₂_map, AdjoinRoot.eval₂_root])

private theorem localization_alg_hom_eq_lem_8 (a : C) :
    localizationRingHomAlgHomDef_2 g (AdjoinRoot.of g a) = AdjoinRoot.of _ (algebraMap C (FractionRing C) a) :=
  AdjoinRoot.lift_of _

private theorem injective_of_poly_lem_2 (hg : g.Monic) : Function.Injective (localizationRingHomAlgHomDef_2 g) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨a, rfl⟩ := AdjoinRoot.mk_surjective z
  have e : localizationRingHomAlgHomDef_2 g (AdjoinRoot.mk g a) =
      AdjoinRoot.mk _ (a.map (algebraMap C (FractionRing C))) := by
    rw [localizationRingHomAlgHomDef_2, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map, ← AdjoinRoot.aeval_eq,
      Polynomial.aeval_def, AdjoinRoot.algebraMap_eq]
  rw [e, AdjoinRoot.mk_eq_zero] at hz
  have hm : (a %ₘ g).map (algebraMap C (FractionRing C)) = 0 := by
    rw [Polynomial.map_modByMonic (algebraMap C (FractionRing C)) hg]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd (hg.map _)).mpr hz
  have hm' : a %ₘ g = 0 :=
    Polynomial.map_injective _ (IsFractionRing.injective C (FractionRing C))
      (by rw [hm, Polynomial.map_zero])
  exact AdjoinRoot.mk_eq_zero.mpr ((Polynomial.modByMonic_eq_zero_iff_dvd hg).mp hm')

private theorem of_poly_lem_107 {K : Type} [Field K] {h : Polynomial K} (hs : h.Separable) :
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

end aux_sym_2892

section Universal
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} (η : Type) [Fintype η] {s : ℕ}
  (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ B) (c : γ → WittVector p (aux_sym_7932 p))

private abbrev AuxNs3636 (p s : ℕ) [Fact p.Prime] (η : Type) : Type :=
  MvPolynomial ((Fin s ⊕ η) × ℕ) (aux_sym_7932 p)

private def coeffDef_18 : γ → AuxNs3636 p s η := fun g => C ((c g).coeff 0)

private def primeDef_107 (p s : ℕ) [Fact p.Prime] : Fin s → AuxNs3636 p s η :=
  fun i => X (Sum.inl i, 0)

private def auxDef_7118 : AuxNs3636 p s η :=
  aux_sym_416 (coeffDef_18 η (s := s) c) (primeDef_107 η p s) 𝓜.dl * ∏ j : η, X (Sum.inr j, 0)

private abbrev localizationDef_4 : Type := Localization.Away (auxDef_7118 η 𝓜 c)

private def aux_sym_7275 : Polynomial (localizationDef_4 η 𝓜 c) :=
  𝓜.W.map ((algebraMap (AuxNs3636 p s η) (localizationDef_4 η 𝓜 c)).comp
    (aux_sym_416 (coeffDef_18 η c) (primeDef_107 η p s)))

private abbrev auxDef_642 : Type := AdjoinRoot (aux_sym_7275 η 𝓜 c)

private def ringHomAlgHomDef_47 : AuxNs3636 p s η →+* auxDef_642 η 𝓜 c :=
  (AdjoinRoot.of (aux_sym_7275 η 𝓜 c)).comp (algebraMap (AuxNs3636 p s η) (localizationDef_4 η 𝓜 c))

private def wittDef_6 : γ → WittVector p (auxDef_642 η 𝓜 c) :=
  fun g => WittVector.map ((ringHomAlgHomDef_47 η 𝓜 c).comp C) (c g)

private def wittDef_16 : Fin s → WittVector p (auxDef_642 η 𝓜 c) :=
  fun i => WittVector.mk p fun j => ringHomAlgHomDef_47 η 𝓜 c (X (Sum.inl i, j))

private theorem alg_hom_eval_of_ring_hom_lem {S : Type} [CommRing S] (μ : localizationDef_4 η 𝓜 c →+* S) (x : S) :
    (aux_sym_7275 η 𝓜 c).eval₂ μ x =
      mvpolyPolyEvalDef_8 ((μ.comp (algebraMap (AuxNs3636 p s η) (localizationDef_4 η 𝓜 c))) ∘ coeffDef_18 η c)
        ((μ.comp (algebraMap (AuxNs3636 p s η) (localizationDef_4 η 𝓜 c))) ∘ primeDef_107 η p s) x 𝓜.W := by
  unfold aux_sym_7275 mvpolyPolyEvalDef_8
  rw [Polynomial.eval₂_map, ← RingHom.comp_assoc, eq_of_ring_hom_lem_290]

private theorem aux_eq_zero_lem_378 :
    mvpolyPolyEvalDef_8 (ringHomAlgHomDef_47 η 𝓜 c ∘ coeffDef_18 η c) (ringHomAlgHomDef_47 η 𝓜 c ∘ primeDef_107 η p s)
      (AdjoinRoot.root (aux_sym_7275 η 𝓜 c)) 𝓜.W = 0 := by
  have := alg_hom_eval_of_ring_hom_lem η 𝓜 c (AdjoinRoot.of (aux_sym_7275 η 𝓜 c))
    (AdjoinRoot.root (aux_sym_7275 η 𝓜 c))
  rw [AdjoinRoot.eval₂_root] at this
  exact this.symm

private theorem aux_lem_10903 : IsUnit (ringHomAlgHomDef_47 η 𝓜 c (auxDef_7118 η 𝓜 c)) :=
  (IsLocalization.Away.algebraMap_isUnit (auxDef_7118 η 𝓜 c)).map (AdjoinRoot.of _)

private theorem aux_lem_26599 :
    IsUnit (ringHomAlgHomDef_47 η 𝓜 c (aux_sym_416 (coeffDef_18 η (s := s) c) (primeDef_107 η p s) 𝓜.dl)) := by
  have h : IsUnit (ringHomAlgHomDef_47 η 𝓜 c (aux_sym_416 (coeffDef_18 η (s := s) c) (primeDef_107 η p s) 𝓜.dl *
      ∏ j : η, X (Sum.inr j, 0))) := aux_lem_10903 η 𝓜 c
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_left h

private theorem aux_lem_9807 (j : η) : IsUnit (ringHomAlgHomDef_47 η 𝓜 c (X (Sum.inr j, 0))) := by
  have h : IsUnit (ringHomAlgHomDef_47 η 𝓜 c (aux_sym_416 (coeffDef_18 η (s := s) c) (primeDef_107 η p s) 𝓜.dl *
      ∏ j : η, X (Sum.inr j, 0))) := aux_lem_10903 η 𝓜 c
  rw [map_mul, map_prod] at h
  exact IsUnit.prod_univ_iff.mp (isUnit_of_mul_isUnit_right h) j

private theorem of_mvpoly_ideal_lem_18 {I : Ideal (MvPolynomial γ ℤ)} (hc : mvpolyIdealAevalDef_2 I c) :
    mvpolyIdealAevalDef_2 I (ringHomAlgHomDef_47 η 𝓜 c ∘ coeffDef_18 η (s := s) c) :=
  of_mvpoly_ideal_lem_41 ((ringHomAlgHomDef_47 η 𝓜 c).comp (C.comp WittVector.constantCoeff)) hc

private theorem poly_of_mvpoly_ideal_lem {I : Ideal (MvPolynomial γ ℤ)} (hM : mvpolyPolyIdealDef_13 𝓜 I)
    (hc : mvpolyIdealAevalDef_2 I c) :
    IsUnit (mvpolyPolyEvalDef_8 (ringHomAlgHomDef_47 η 𝓜 c ∘ coeffDef_18 η c) (ringHomAlgHomDef_47 η 𝓜 c ∘ primeDef_107 η p s)
      (AdjoinRoot.root (aux_sym_7275 η 𝓜 c)) (Polynomial.derivative 𝓜.W)) := by
  have hd :
      IsUnit (aux_sym_416 (ringHomAlgHomDef_47 η 𝓜 c ∘ coeffDef_18 η c) (ringHomAlgHomDef_47 η 𝓜 c ∘ primeDef_107 η p s)
          𝓜.dl) := by
    rw [← of_mvpoly_lem_168]; exact aux_lem_26599 η 𝓜 c
  exact (hM _ _ _ _ (fun f => ↑hd.unit⁻¹ * mvpolyPolyEvalDef_8 (ringHomAlgHomDef_47 η 𝓜 c ∘ coeffDef_18 η c)
    (ringHomAlgHomDef_47 η 𝓜 c ∘ primeDef_107 η p s) (AdjoinRoot.root _) (𝓜.el f)) (of_mvpoly_ideal_lem_18 η 𝓜 c hc) hd
    (aux_eq_zero_lem_378 η 𝓜 c) (fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])).1

private theorem of_mvpoly_ideal_lem_46 {I : Ideal (MvPolynomial γ ℤ)} (hM : mvpolyPolyIdealDef_13 𝓜 I)
    (hc : mvpolyIdealAevalDef_2 I c) : (aux_sym_7275 η 𝓜 c).Separable := by
  have h := poly_of_mvpoly_ideal_lem η 𝓜 c hM hc
  have e : mvpolyPolyEvalDef_8 (ringHomAlgHomDef_47 η 𝓜 c ∘ coeffDef_18 η c) (ringHomAlgHomDef_47 η 𝓜 c ∘ primeDef_107 η p s)
      (AdjoinRoot.root (aux_sym_7275 η 𝓜 c)) (Polynomial.derivative 𝓜.W) =
        AdjoinRoot.mk _ (Polynomial.derivative (aux_sym_7275 η 𝓜 c)) := by
    have hd : Polynomial.derivative (aux_sym_7275 η 𝓜 c) = (Polynomial.derivative 𝓜.W).map
        ((algebraMap (AuxNs3636 p s η) (localizationDef_4 η 𝓜 c)).comp
          (aux_sym_416 (coeffDef_18 η c) (primeDef_107 η p s))) :=
      Polynomial.derivative_map _ _
    rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, AdjoinRoot.algebraMap_eq, hd,
      Polynomial.eval₂_map, ← RingHom.comp_assoc, eq_of_ring_hom_lem_290]
    rfl
  rw [e] at h
  obtain ⟨u, hu⟩ := h
  obtain ⟨b, hb⟩ := AdjoinRoot.mk_surjective (↑u⁻¹ : AdjoinRoot (aux_sym_7275 η 𝓜 c))
  have h1 : AdjoinRoot.mk (aux_sym_7275 η 𝓜 c) (Polynomial.derivative (aux_sym_7275 η 𝓜 c) * b) =
      AdjoinRoot.mk _ 1 := by
    rw [map_mul, hb, ← hu, Units.mul_inv, map_one]
  obtain ⟨q, hq⟩ := AdjoinRoot.mk_eq_mk.mp h1
  exact ⟨-q, b, by linear_combination hq⟩

private theorem witt_eq_lem_5 :
    WittVector.constantCoeff ∘ wittDef_6 η 𝓜 c = ringHomAlgHomDef_47 η 𝓜 c ∘ coeffDef_18 η c := by
  funext g; simp [wittDef_6, coeffDef_18, WittVector.map_coeff]

private theorem witt_eq_lem_31 :
    WittVector.constantCoeff ∘ wittDef_16 η 𝓜 c = ringHomAlgHomDef_47 η 𝓜 c ∘ primeDef_107 η p s := by
  funext i; simp [wittDef_16, primeDef_107]

private theorem witt_coeff_eq_of_mvpoly_lem_3 {I : Ideal (MvPolynomial γ ℤ)} (hM : mvpolyPolyIdealDef_13 𝓜 I)
    (hc : mvpolyIdealAevalDef_2 I c) [Nontrivial (auxDef_642 η 𝓜 c)] :
    ∃ (Θ : WittVector p (auxDef_642 η 𝓜 c)) (v : Φ → WittVector p (auxDef_642 η 𝓜 c)),
      Θ.coeff 0 = AdjoinRoot.root (aux_sym_7275 η 𝓜 c) ∧
      AuxNs6637.auxDef_4822 𝓜 (wittDef_6 η 𝓜 c) (wittDef_16 η 𝓜 c) Θ v := by
  have : CharP (auxDef_642 η 𝓜 c) p := of_ring_hom_lem_198 ((ringHomAlgHomDef_47 η 𝓜 c).comp C)
  have aux_sym_5102 : ∀ (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (θ : WittVector p (auxDef_642 η 𝓜 c)),
      (mvpolyPolyEvalDef_8 (wittDef_6 η 𝓜 c) (wittDef_16 η 𝓜 c) θ a).coeff 0 =
        mvpolyPolyEvalDef_8 (ringHomAlgHomDef_47 η 𝓜 c ∘ coeffDef_18 η c) (ringHomAlgHomDef_47 η 𝓜 c ∘ primeDef_107 η p s) (θ.coeff
            0) a := by
    intro a θ
    have := eq_of_mvpoly_poly_lem_26 WittVector.constantCoeff (wittDef_6 η 𝓜 c) (wittDef_16 η 𝓜 c) θ a
    rw [witt_eq_lem_5, witt_eq_lem_31] at this
    exact this
  have hat : ∀ f : MvPolynomial (γ ⊕ Fin s) ℤ,
      (aux_sym_416 (wittDef_6 η 𝓜 c) (wittDef_16 η 𝓜 c) f).coeff 0 =
        aux_sym_416 (ringHomAlgHomDef_47 η 𝓜 c ∘ coeffDef_18 η c) (ringHomAlgHomDef_47 η 𝓜 c ∘ primeDef_107 η p s) f := by
    intro f
    have := of_mvpoly_lem_168 WittVector.constantCoeff (wittDef_6 η 𝓜 c) (wittDef_16 η 𝓜 c) f
    rw [witt_eq_lem_5, witt_eq_lem_31] at this
    exact this
  obtain ⟨Θ, hΘ, h_step_23845⟩ := AuxNs6637.aux_lem_27002 p (auxDef_642 η 𝓜 c) 1
    (𝓜.W.map (aux_sym_416 (wittDef_6 η 𝓜 c) (wittDef_16 η 𝓜 c)))
    (WittVector.teichmuller p (AdjoinRoot.root (aux_sym_7275 η 𝓜 c))) one_pos
    (by
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      have h := aux_sym_5102 𝓜.W (WittVector.teichmuller p (AdjoinRoot.root (aux_sym_7275 η 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero, aux_eq_zero_lem_378] at h
      exact h)
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      have h := aux_sym_5102 (Polynomial.derivative 𝓜.W)
        (WittVector.teichmuller p (AdjoinRoot.root (aux_sym_7275 η 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero] at h
      exact (congrArg IsUnit h).mpr (poly_of_mvpoly_ideal_lem η 𝓜 c hM hc))
  have hdl : IsUnit (aux_sym_416 (wittDef_6 η 𝓜 c) (wittDef_16 η 𝓜 c) 𝓜.dl) := by
    apply of_witt_coeff_lem_6
    rw [hat, ← of_mvpoly_lem_168]
    exact aux_lem_26599 η 𝓜 c
  refine ⟨Θ,
      fun f => ↑hdl.unit⁻¹ * mvpolyPolyEvalDef_8 (wittDef_6 η 𝓜 c) (wittDef_16 η 𝓜 c) Θ (𝓜.el f),
    (h_step_23845 0 one_pos).trans (WittVector.teichmuller_coeff_zero _ _), hdl, ?_, fun f => ?_⟩
  · rw [Polynomial.eval_map] at hΘ; exact hΘ
  · rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]

private theorem witt_coeff_eq_lem_21 [Nontrivial (auxDef_642 η 𝓜 c)] :
    ∃ u : η → (WittVector p (auxDef_642 η 𝓜 c))ˣ,
      ∀ j k, (u j : WittVector p (auxDef_642 η 𝓜 c)).coeff k = ringHomAlgHomDef_47 η 𝓜 c (X (Sum.inr j, k)) := by
  have : CharP (auxDef_642 η 𝓜 c) p := of_ring_hom_lem_198 ((ringHomAlgHomDef_47 η 𝓜 c).comp C)
  refine ⟨fun j => (of_witt_coeff_lem_6
    (x := WittVector.mk p fun k => ringHomAlgHomDef_47 η 𝓜 c (X (Sum.inr j, k)))
    (by rw [WittVector.coeff_mk]; exact aux_lem_9807 η 𝓜 c j)).unit, fun j k => ?_⟩
  rw [IsUnit.unit_spec, WittVector.coeff_mk]

end Universal

section Point
variable {p : ℕ} [Fact p.Prime] {Φ η : Type}

private theorem aux_lem_29786 {ι S S' : Type} [CommRing S] [CommRing S'] [Algebra (aux_sym_7932 p) S'] {dep : ι → ℕ}
    (f : aux_sym_7932 p →+* S) (φ : S →+* S') (hf : algebraMap (aux_sym_7932 p) S' = φ.comp f) (z : aux_sym_3628 p ι S)
    (Q : AuxStruct4 (aux_sym_7932 p) dep) :
    ev (aux_sym_7932 p) dep (fun l => WittVector.map φ (z l)) Q =
      φ (eval₂ f (fun w => (z w.1.1).coeff w.1.2) Q) := by
  rw [MvPolynomial.eval₂_comp_left, ← hf]
  simp [ev, MvPolynomial.aeval_def, WittVector.map_coeff, Function.comp_def]

private theorem witt_of_ring_hom_lem_3 {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A')
    (v : aux_sym_3628 p Φ A) (u : η → (WittVector p A)ˣ) :
    (fun l => WittVector.map φ (Sum.elim v (Sum.elim (fun j => (u j : WittVector p A))
      fun j => ((u j)⁻¹ : (WittVector p A)ˣ)) l)) =
    Sum.elim (fun f => WittVector.map φ (v f))
      (Sum.elim (fun j => (Units.map (WittVector.map φ).toMonoidHom (u j) : WittVector p A'))
        fun j => ((Units.map (WittVector.map φ).toMonoidHom (u j))⁻¹ : (WittVector p A')ˣ)) := by
  funext l
  rcases l with f | j | j <;> simp

end Point

section AuxNs4317
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} (η : Type) [Fintype η] {s : ℕ}
  (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ Unit) (c : γ → WittVector p (aux_sym_7932 p))

private theorem ring_hom_ne_zero_of_mvpoly_ideal_lem {I : Ideal (MvPolynomial γ ℤ)} (hM : mvpolyPolyIdealDef_13 𝓜 I)
    (hc : mvpolyIdealAevalDef_2 I c) {z : auxDef_642 η 𝓜 c} (hz : z ≠ 0) :
    ∃ (F : Type) (_ : Field F) (ψ : auxDef_642 η 𝓜 c →+* F),
      Function.Injective (ψ.comp (ringHomAlgHomDef_47 η 𝓜 c)) ∧ ψ z ≠ 0 := by
  have hd : auxDef_7118 η 𝓜 c ≠ 0 := by
    intro h
    have hsub : Subsingleton (localizationDef_4 η 𝓜 c) :=
      IsLocalization.subsingleton (M := Submonoid.powers (auxDef_7118 η 𝓜 c)) ⟨1, by simp [h]⟩
    apply hz
    have h_step_42554 : (1 : auxDef_642 η 𝓜 c) = 0 := by
      rw [← map_one (AdjoinRoot.of (aux_sym_7275 η 𝓜 c)),
        ← map_zero (AdjoinRoot.of (aux_sym_7275 η 𝓜 c)), Subsingleton.elim (1 : localizationDef_4 η 𝓜 c) 0]
    rw [← mul_one z, h_step_42554, mul_zero]
  have : IsDomain (localizationDef_4 η 𝓜 c) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  have hρ := injective_of_poly_lem_2 (aux_sym_7275 η 𝓜 c) (𝓜.monic.1.map _)
  have h_step_23599 := of_poly_lem_107
    (h := (aux_sym_7275 η 𝓜 c).map (algebraMap _ (FractionRing (localizationDef_4 η 𝓜 c))))
    (of_mvpoly_ideal_lem_46 η 𝓜 c hM hc).map
  have hz' : localizationRingHomAlgHomDef_2 (aux_sym_7275 η 𝓜 c) z ≠ 0 := fun h =>
    hz (hρ (h.trans (map_zero _).symm))
  obtain ⟨Q, hQ, h_step_28206⟩ : ∃ Q : Ideal (AdjoinRoot ((aux_sym_7275 η 𝓜 c).map
      (algebraMap _ (FractionRing (localizationDef_4 η 𝓜 c))))), Q.IsPrime ∧
        localizationRingHomAlgHomDef_2 (aux_sym_7275 η 𝓜 c) z ∉ Q := by
    by_contra h
    push Not at h
    have hn : localizationRingHomAlgHomDef_2 (aux_sym_7275 η 𝓜 c) z ∈ nilradical _ := by
      rw [nilradical_eq_sInf, Ideal.mem_sInf]
      exact fun Q hQ => h Q hQ
    exact hz' (h_step_23599.eq_zero _ (mem_nilradical.mp hn))
  let L := AdjoinRoot ((aux_sym_7275 η 𝓜 c).map (algebraMap _ (FractionRing (localizationDef_4 η 𝓜 c))))
  let κ : L →+* FractionRing (L ⧸ Q) :=
    (algebraMap (L ⧸ Q) (FractionRing (L ⧸ Q))).comp (Ideal.Quotient.mk Q)
  refine ⟨FractionRing (L ⧸ Q), inferInstance, κ.comp (localizationRingHomAlgHomDef_2 (aux_sym_7275 η 𝓜 c)), ?_, ?_⟩
  · have e : ∀ a, (κ.comp (localizationRingHomAlgHomDef_2 (aux_sym_7275 η 𝓜 c))).comp (ringHomAlgHomDef_47 η 𝓜 c) a =
        (κ.comp (AdjoinRoot.of _)) (algebraMap (localizationDef_4 η 𝓜 c) (FractionRing (localizationDef_4 η 𝓜 c))
          (algebraMap (AuxNs3636 p s η) (localizationDef_4 η 𝓜 c) a)) := fun a => by
      simp only [ringHomAlgHomDef_47, RingHom.comp_apply]
      exact congrArg κ (localization_alg_hom_eq_lem_8 _ _)
    intro a b h
    rw [e, e] at h
    exact IsLocalization.injective (M := Submonoid.powers (auxDef_7118 η 𝓜 c)) (localizationDef_4 η 𝓜 c)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
      (IsFractionRing.injective (localizationDef_4 η 𝓜 c) (FractionRing (localizationDef_4 η 𝓜 c))
        ((κ.comp (AdjoinRoot.of _)).injective h))
  · intro h
    apply h_step_28206
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact IsFractionRing.injective (L ⧸ Q) (FractionRing (L ⧸ Q)) (h.trans (map_zero _).symm)

private theorem witt_coeff_eq_zero_of_ring_hom_lem {n : ℕ} (P : aux_sym_8528.auxDef_4972 (aux_sym_7932 p) n (Φ ⊕ η ⊕ η))
    (hgen : ∀ (Ω : Type) [Field Ω] [Algebra (aux_sym_7932 p) Ω] T Θ (v : aux_sym_3628 p Φ Ω)
      (u : η → (WittVector p Ω)ˣ), AuxNs2342 𝓜 p c T Θ v →
      Function.Injective (ev (aux_sym_7932 p) (fun _ : Fin s => n) T) →
      ev (aux_sym_7932 p) _ (Sum.elim v (Sum.elim (fun j => u j)
        fun j => ((u j)⁻¹ : (WittVector p Ω)ˣ))) P = 0)
    {h_step_22685 : WittVector p (auxDef_642 η 𝓜 c)} {aux_sym_10412 : Φ → WittVector p (auxDef_642 η 𝓜 c)}
    (hU : AuxNs6637.auxDef_4822 𝓜 (wittDef_6 η 𝓜 c) (wittDef_16 η 𝓜 c) h_step_22685 aux_sym_10412)
    (aux_sym_5034 : η → (WittVector p (auxDef_642 η 𝓜 c))ˣ) {F : Type} [Field F] (ψ : auxDef_642 η 𝓜 c →+* F)
    (hψ : Function.Injective (ψ.comp (ringHomAlgHomDef_47 η 𝓜 c))) :
    ψ (eval₂ ((ringHomAlgHomDef_47 η 𝓜 c).comp C) (fun w => (Sum.elim aux_sym_10412 (Sum.elim
      (fun j => (aux_sym_5034 j : WittVector p _)) fun j => ((aux_sym_5034 j)⁻¹ : (WittVector p (auxDef_642 η 𝓜 c))ˣ))
        w.1.1).coeff w.1.2) P) = 0 := by
  let _ : Algebra (aux_sym_7932 p) F := (ψ.comp ((ringHomAlgHomDef_47 η 𝓜 c).comp C)).toAlgebra
  let emb : aux_sym_384 (fun _ : Fin s => n) → (Fin s ⊕ η) × ℕ := fun w => (Sum.inl w.1.1, w.1.2)
  have h_step_13798 : Function.Injective emb := by
    intro a b h
    simp only [emb, Prod.mk.injEq, Sum.inl.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  have aux_sym_398 : ∀ Q' : aux_sym_8528.auxDef_4972 (aux_sym_7932 p) n (Fin s),
      ev (aux_sym_7932 p) (fun _ : Fin s => n) (fun i => WittVector.map ψ (wittDef_16 η 𝓜 c i)) Q' =
        ψ (ringHomAlgHomDef_47 η 𝓜 c (rename emb Q')) := by
    intro Q'
    rw [aux_lem_29786 ((ringHomAlgHomDef_47 η 𝓜 c).comp C) ψ rfl]
    congr 1
    calc eval₂ ((ringHomAlgHomDef_47 η 𝓜 c).comp C) (fun w => (wittDef_16 η 𝓜 c w.1.1).coeff w.1.2) Q'
        = eval₂ ((ringHomAlgHomDef_47 η 𝓜 c).comp C) ((ringHomAlgHomDef_47 η 𝓜 c ∘ X) ∘ emb) Q' := rfl
      _ = eval₂ ((ringHomAlgHomDef_47 η 𝓜 c).comp C) (ringHomAlgHomDef_47 η 𝓜 c ∘ X) (rename emb Q') :=
        (eval₂_rename _ _ _ _).symm
      _ = ringHomAlgHomDef_47 η 𝓜 c (eval₂ C X (rename emb Q')) := (eval₂_comp_left _ _ _ _).symm
      _ = ringHomAlgHomDef_47 η 𝓜 c (rename emb Q') := by rw [eval₂_eta]
  have hinj : Function.Injective
      (ev (aux_sym_7932 p) (fun _ : Fin s => n) (fun i => WittVector.map ψ (wittDef_16 η 𝓜 c i))) := by
    intro a b h
    rw [aux_sym_398, aux_sym_398] at h
    exact rename_injective emb h_step_13798 (hψ h)
  have aux_sym_2202 := of_ring_hom_lem_58 𝓜 (WittVector.map ψ) hU
  have e1 : WittVector.map ψ ∘ wittDef_6 η 𝓜 c =
      fun g => WittVector.map (algebraMap (aux_sym_7932 p) F) (c g) := by
    funext g; ext j; simp [wittDef_6, WittVector.map_coeff, RingHom.algebraMap_toAlgebra]
  rw [e1] at aux_sym_2202
  have h0 := hgen F (fun i => WittVector.map ψ (wittDef_16 η 𝓜 c i)) (WittVector.map ψ h_step_22685)
    (fun f => WittVector.map ψ (aux_sym_10412 f))
    (fun j => Units.map (WittVector.map ψ).toMonoidHom (aux_sym_5034 j)) aux_sym_2202 hinj
  rw [← witt_of_ring_hom_lem_3, aux_lem_29786 ((ringHomAlgHomDef_47 η 𝓜 c).comp C) ψ rfl] at h0
  exact h0

end AuxNs4317

theorem aux_lem_13205 : wittPrimeDef_13 := by
  intro γ Φ η _ s 𝓜 I hM p _ n c P hc _ hgen S _ _ T Θ v u aux_sym_2202
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact Subsingleton.elim _ _
  have : CharP S p := of_ring_hom_lem_198 (algebraMap (aux_sym_7932 p) S)
  set cS : γ → WittVector p S := fun g => WittVector.map (algebraMap (aux_sym_7932 p) S) (c g)
  have h_step_32494 : AuxNs6637.auxDef_4822 𝓜 cS T Θ v := aux_sym_2202
  let β₀ : AuxNs3636 p s η →+* S := eval₂Hom (algebraMap (aux_sym_7932 p) S) fun aux_sym_9412 =>
    (Sum.elim T (fun j => (u j : WittVector p S)) aux_sym_9412.1).coeff aux_sym_9412.2
  have h_step_42089 : β₀ ∘ coeffDef_18 η (s := s) c = WittVector.constantCoeff ∘ cS := by
    funext g; simp [β₀, coeffDef_18, cS, WittVector.map_coeff]
  have h_step_54648 : β₀ ∘ primeDef_107 η p s = WittVector.constantCoeff ∘ T := by
    funext i; simp [β₀, primeDef_107]
  have h_step_38061 : IsUnit (β₀ (auxDef_7118 η 𝓜 c)) := by
    change IsUnit (β₀ (aux_sym_416 (coeffDef_18 η (s := s) c) (primeDef_107 η p s) 𝓜.dl *
      ∏ j : η, X (Sum.inr j, 0)))
    rw [map_mul, of_mvpoly_lem_168, h_step_42089, h_step_54648, ← of_mvpoly_lem_168, map_prod]
    refine (h_step_32494.1.map _).mul (IsUnit.prod_univ_iff.mpr fun j => ?_)
    have := (u j).isUnit.map (WittVector.constantCoeff (p := p) (R := S))
    simpa [β₀] using this
  let μ : localizationDef_4 η 𝓜 c →+* S := IsLocalization.Away.lift (auxDef_7118 η 𝓜 c) h_step_38061
  have hμ : μ.comp (algebraMap (AuxNs3636 p s η) (localizationDef_4 η 𝓜 c)) = β₀ :=
    IsLocalization.Away.lift_comp _ h_step_38061
  have aux_sym_5102 : (aux_sym_7275 η 𝓜 c).eval₂ μ (Θ.coeff 0) = 0 := by
    rw [alg_hom_eval_of_ring_hom_lem, hμ, h_step_42089, h_step_54648]
    have := eq_of_mvpoly_poly_lem_26 WittVector.constantCoeff cS T Θ 𝓜.W
    rw [h_step_32494.2.1, map_zero] at this
    exact this.symm
  let φ : auxDef_642 η 𝓜 c →+* S := AdjoinRoot.lift μ (Θ.coeff 0) aux_sym_5102
  have hφ : ∀ a, φ (ringHomAlgHomDef_47 η 𝓜 c a) = β₀ a := fun a => by
    simp only [φ, ringHomAlgHomDef_47, RingHom.comp_apply, AdjoinRoot.lift_of]
    exact RingHom.congr_fun hμ a
  have : Nontrivial (auxDef_642 η 𝓜 c) := φ.domain_nontrivial
  obtain ⟨h_step_22685, aux_sym_10412, h_step_23845, hU⟩ := witt_coeff_eq_of_mvpoly_lem_3 η 𝓜 c hM hc
  obtain ⟨aux_sym_5034, h_step_25903⟩ := witt_coeff_eq_lem_21 η 𝓜 c
  have hP : WittVector.map φ ∘ wittDef_6 η 𝓜 c = cS := by
    funext g; ext j; simp [wittDef_6, cS, WittVector.map_coeff, hφ, β₀]
  have hC : WittVector.map φ ∘ wittDef_16 η 𝓜 c = T := by
    funext i; ext j; simp [wittDef_16, WittVector.map_coeff, hφ, β₀]
  have hS' := of_ring_hom_lem_58 𝓜 (WittVector.map φ) hU
  rw [hP, hC] at hS'
  have hΘ : WittVector.map φ h_step_22685 = Θ := by
    refine eq_of_witt_poly_lem (𝓜.W.map (aux_sym_416 cS T)) ?_ ?_ ?_ ?_
    · rw [Polynomial.eval_map]; exact h_step_32494.2.1
    · rw [Polynomial.eval_map]; exact hS'.2.1
    · simp only [WittVector.map_coeff, h_step_23845, φ, AdjoinRoot.lift_root]
    · rw [Polynomial.derivative_map, Polynomial.eval_map]
      have h_step_13127 : mvpolyIdealAevalDef_2 I cS := of_mvpoly_ideal_lem_41 (WittVector.map (algebraMap (aux_sym_7932 p) S)) hc
      exact ((hM (WittVector p S) cS T Θ v h_step_13127 h_step_32494.1 h_step_32494.2.1 h_step_32494.2.2).1).map
        WittVector.constantCoeff
  have aux_sym_6589 : (fun f => WittVector.map φ (aux_sym_10412 f)) = v := by
    funext f
    apply h_step_32494.1.mul_left_cancel
    rw [h_step_32494.2.2 f]
    have := hS'.2.2 f
    rw [hΘ] at this
    exact this
  have hu : ∀ j, Units.map (WittVector.map φ).toMonoidHom (aux_sym_5034 j) = u j := fun j => by
    ext k
    simp [WittVector.map_coeff, h_step_25903, hφ, β₀]
  have hf : algebraMap (aux_sym_7932 p) S = φ.comp ((ringHomAlgHomDef_47 η 𝓜 c).comp C) := by
    ext k; simp [hφ, β₀]
  have e : (Sum.elim v (Sum.elim (fun j => (u j : WittVector p S))
      fun j => ((u j)⁻¹ : (WittVector p S)ˣ)) : aux_sym_3628 p (Φ ⊕ η ⊕ η) S) =
      fun l => WittVector.map φ (Sum.elim aux_sym_10412 (Sum.elim (fun j => (aux_sym_5034 j : WittVector p _))
        fun j => ((aux_sym_5034 j)⁻¹ : (WittVector p (auxDef_642 η 𝓜 c))ˣ)) l) := by
    rw [witt_of_ring_hom_lem_3, aux_sym_6589]
    simp only [hu]
  rw [e, aux_lem_29786 ((ringHomAlgHomDef_47 η 𝓜 c).comp C) φ hf _ P]
  refine (congrArg φ ?_).trans (map_zero φ)
  by_contra hz
  obtain ⟨F, _, ψ, hψ, h_step_5275⟩ := ring_hom_ne_zero_of_mvpoly_ideal_lem η 𝓜 c hM hc hz
  exact h_step_5275 (witt_coeff_eq_zero_of_ring_hom_lem η 𝓜 c P hgen hU aux_sym_5034 ψ hψ)

end aux_sym_4781.aux_sym_9190.AuxNs896
