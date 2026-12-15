import Proofs.WittSubspace.WittSubspaceReductionNsReductionWittSubspaceEqPart2
import Proofs.WittSubspace.WittSubspaceWeightsNs12WittSubspaceWitt

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138.WittSubspaceReductionNs
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

theorem witt_eq_lem_202 (j : ℕ) (z u : WittVector p R) :
    WittVector.verschiebung^[j] z * u =
      WittVector.verschiebung^[j] (z * WittVector.frobenius^[j] u) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, ← WittVector.verschiebung_mul_frobenius,
      ← Function.iterate_succ_apply' WittVector.frobenius]
    exact (Function.iterate_succ_apply _ _ _).symm

theorem witt_coeff_eq_lem_86 [CharP R p] (u : WittVector p R) (j : ℕ) :
    (WittVector.frobenius^[j] u).coeff 0 = u.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

theorem polynomial_rings_eq_zero_of_witt_coeff_lem [CharP R p] {e u : WittVector p R} (he : e * u = 0)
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

theorem polynomial_rings_eq_of_witt_poly_lem [CharP R p] (g : Polynomial (WittVector p R)) {a b : WittVector p R}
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

theorem polynomial_rings_prop_of_witt_coeff_lem [CharP R p] {x : WittVector p R}
    (h : IsUnit (x.coeff 0)) : IsUnit x :=
  ⟨WittVector.mkUnit (a := h.unit) (A := x) rfl, rfl⟩

end Witt

section Universal
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} {s : ℕ} (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ B)
  (c : γ → WittVector p (AlgClosureLoc6 p))

abbrev PolynomialRingsFintypeNs (p s : ℕ) [Fact p.Prime] : Type := MvPolynomial (Fin s × ℕ) (AlgClosureLoc6 p)

def primeCoeffDef_4 : γ → PolynomialRingsFintypeNs p s := fun g => C ((c g).coeff 0)

def primeDef_166 (p s : ℕ) [Fact p.Prime] : Fin s → PolynomialRingsFintypeNs p s := fun i => X (i, 0)

def mvpolyPolyDef_770 : PolynomialRingsFintypeNs p s := mvpolyPolyDef_56 (primeCoeffDef_4 (s := s) c) (primeDef_166 p s) 𝓜.dl

abbrev PolyStruct10 : Type := Localization.Away (mvpolyPolyDef_770 𝓜 c)

def polyDef_98 : Polynomial (PolyStruct10 𝓜 c) :=
  𝓜.W.map ((algebraMap (PolynomialRingsFintypeNs p s) (PolyStruct10 𝓜 c)).comp (mvpolyPolyDef_56 (primeCoeffDef_4 c)
      (primeDef_166 p s)))

abbrev WittSubspaceStruct16 : Type := AdjoinRoot (polyDef_98 𝓜 c)

def wittDef_60 : PolynomialRingsFintypeNs p s →+* WittSubspaceStruct16 𝓜 c :=
  (AdjoinRoot.of (polyDef_98 𝓜 c)).comp (algebraMap (PolynomialRingsFintypeNs p s) (PolyStruct10 𝓜 c))

def wittDef_34 : γ → WittVector p (WittSubspaceStruct16 𝓜 c) :=
  fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) (WittSubspaceStruct16 𝓜 c)) (c g)

def wittDef_58 : Fin s → WittVector p (WittSubspaceStruct16 𝓜 c) :=
  fun i => WittVector.mk p fun j => wittDef_60 𝓜 c (X (i, j))

theorem witt_subspace_eq_lem_3040 (k : AlgClosureLoc6 p) : wittDef_60 𝓜 c (C k) = algebraMap (AlgClosureLoc6 p) (WittSubspaceStruct16 𝓜 c) k := rfl

theorem witt_subspace_eq_lem_270 {S : Type} [CommRing S] (μ : PolyStruct10 𝓜 c →+* S) (x : S) :
    (polyDef_98 𝓜 c).eval₂ μ x =
      mvpolyPolyDef_1012 ((μ.comp (algebraMap (PolynomialRingsFintypeNs p s) (PolyStruct10 𝓜 c))) ∘ primeCoeffDef_4 c)
        ((μ.comp (algebraMap (PolynomialRingsFintypeNs p s) (PolyStruct10 𝓜 c))) ∘ primeDef_166 p s) x 𝓜.W := by
  unfold polyDef_98 mvpolyPolyDef_1012
  rw [Polynomial.eval₂_map, ← RingHom.comp_assoc, witt_subspace_eq_lem_2296]

theorem witt_subspace_eq_zero_lem_64 :
    mvpolyPolyDef_1012 (wittDef_60 𝓜 c ∘ primeCoeffDef_4 c) (wittDef_60 𝓜 c ∘ primeDef_166 p s)
      (AdjoinRoot.root (polyDef_98 𝓜 c)) 𝓜.W = 0 := by
  have := witt_subspace_eq_lem_270 𝓜 c (AdjoinRoot.of (polyDef_98 𝓜 c))
    (AdjoinRoot.root (polyDef_98 𝓜 c))
  rw [AdjoinRoot.eval₂_root] at this
  exact this.symm

theorem mvpoly_poly_ideal_eq_lem_48 : IsUnit (wittDef_60 𝓜 c (mvpolyPolyDef_770 𝓜 c)) :=
  (IsLocalization.Away.algebraMap_isUnit (mvpolyPolyDef_770 𝓜 c)).map (AdjoinRoot.of _)

theorem witt_subspace_prop_of_mvpoly_poly_lem_94 {I : Ideal (MvPolynomial γ ℤ)} (hc : IsMvpolyPolyPropPred66 I c) :
    IsMvpolyPolyPropPred66 I (wittDef_60 𝓜 c ∘ primeCoeffDef_4 c) :=
  witt_subspace_prop_of_mvpoly_poly_lem_276 ((wittDef_60 𝓜 c).comp (C.comp WittVector.constantCoeff)) hc

theorem poly_deriv_prop_of_mvpoly_lem_4 {I : Ideal (MvPolynomial γ ℤ)} (hM : IsMvpolyPolyPropPred122 𝓜 I)
    (hc : IsMvpolyPolyPropPred66 I c) :
    IsUnit (mvpolyPolyDef_1012 (wittDef_60 𝓜 c ∘ primeCoeffDef_4 c) (wittDef_60 𝓜 c ∘ primeDef_166 p s)
      (AdjoinRoot.root (polyDef_98 𝓜 c)) (Polynomial.derivative 𝓜.W)) := by
  have hd : IsUnit (mvpolyPolyDef_56 (wittDef_60 𝓜 c ∘ primeCoeffDef_4 c) (wittDef_60 𝓜 c ∘ primeDef_166 p s) 𝓜.dl) :=
      by
    rw [← deriv_sum_eq_of_mvpoly_poly_lem_70]; exact mvpoly_poly_ideal_eq_lem_48 𝓜 c
  exact (hM _ _ _ _ (fun f => ↑hd.unit⁻¹ * mvpolyPolyDef_1012 (wittDef_60 𝓜 c ∘ primeCoeffDef_4 c)
    (wittDef_60 𝓜 c ∘ primeDef_166 p s) (AdjoinRoot.root _) (𝓜.el f)) (witt_subspace_prop_of_mvpoly_poly_lem_94 𝓜 c hc) hd
    (witt_subspace_eq_zero_lem_64 𝓜 c) (fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])).1

theorem witt_subspace_prop_lem_912 {A : Type} [CommRing A] [Nontrivial A] (f : AlgClosureLoc6 p →+* A) :
    CharP A p :=
  charP_of_injective_ringHom f.injective p

theorem witt_eq_lem_32 :
    WittVector.constantCoeff ∘ wittDef_34 𝓜 c = wittDef_60 𝓜 c ∘ primeCoeffDef_4 c := by
  funext g; simp [wittDef_34, primeCoeffDef_4, WittVector.map_coeff, witt_subspace_eq_lem_3040]

theorem witt_eq_lem_190 :
    WittVector.constantCoeff ∘ wittDef_58 𝓜 c = wittDef_60 𝓜 c ∘ primeDef_166 p s := by
  funext i; simp [wittDef_58, primeDef_166]

theorem witt_coeff_exists_of_mvpoly_poly_lem_2 {I : Ideal (MvPolynomial γ ℤ)} (hM : IsMvpolyPolyPropPred122 𝓜 I)
    (hc : IsMvpolyPolyPropPred66 I c) [Nontrivial (WittSubspaceStruct16 𝓜 c)] :
    ∃ (Θ : WittVector p (WittSubspaceStruct16 𝓜 c)) (v : Φ → WittVector p (WittSubspaceStruct16 𝓜 c)),
      Θ.coeff 0 = AdjoinRoot.root (polyDef_98 𝓜 c) ∧
      WittSubspaceWeightsNs12.IsWittSubspacePropPred14 𝓜 (wittDef_34 𝓜 c) (wittDef_58 𝓜 c) Θ v := by
  have : CharP (WittSubspaceStruct16 𝓜 c) p := witt_subspace_prop_lem_912 ((wittDef_60 𝓜 c).comp C)
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (θ : WittVector p (WittSubspaceStruct16 𝓜 c)),
      (mvpolyPolyDef_1012 (wittDef_34 𝓜 c) (wittDef_58 𝓜 c) θ a).coeff 0 =
        mvpolyPolyDef_1012 (wittDef_60 𝓜 c ∘ primeCoeffDef_4 c) (wittDef_60 𝓜 c ∘ primeDef_166 p s) (θ.coeff 0) a :=
            by
    intro a θ
    have := poly_deriv_eq_of_mvpoly_lem_32 WittVector.constantCoeff (wittDef_34 𝓜 c) (wittDef_58 𝓜 c) θ a
    rw [witt_eq_lem_32, witt_eq_lem_190] at this
    exact this
  have hat : ∀ f : MvPolynomial (γ ⊕ Fin s) ℤ,
      (mvpolyPolyDef_56 (wittDef_34 𝓜 c) (wittDef_58 𝓜 c) f).coeff 0 =
        mvpolyPolyDef_56 (wittDef_60 𝓜 c ∘ primeCoeffDef_4 c) (wittDef_60 𝓜 c ∘ primeDef_166 p s) f := by
    intro f
    have := deriv_sum_eq_of_mvpoly_poly_lem_70 WittVector.constantCoeff (wittDef_34 𝓜 c) (wittDef_58 𝓜 c) f
    rw [witt_eq_lem_32, witt_eq_lem_190] at this
    exact this
  obtain ⟨Θ, hΘ, h_le_hyp_6660⟩ := WittSubspaceWeightsNs12.witt_eq_lem_212 p (WittSubspaceStruct16 𝓜 c) 1
    (𝓜.W.map (mvpolyPolyDef_56 (wittDef_34 𝓜 c) (wittDef_58 𝓜 c)))
    (WittVector.teichmuller p (AdjoinRoot.root (polyDef_98 𝓜 c))) one_pos
    (by
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      have h := witt_subspace_prop_of_mvpoly_poly_lem_138 𝓜.W (WittVector.teichmuller p (AdjoinRoot.root (polyDef_98 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero, witt_subspace_eq_zero_lem_64] at h
      exact h)
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      have h := witt_subspace_prop_of_mvpoly_poly_lem_138 (Polynomial.derivative 𝓜.W)
        (WittVector.teichmuller p (AdjoinRoot.root (polyDef_98 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero] at h
      exact (congrArg IsUnit h).mpr (poly_deriv_prop_of_mvpoly_lem_4 𝓜 c hM hc))
  have hdl : IsUnit (mvpolyPolyDef_56 (wittDef_34 𝓜 c) (wittDef_58 𝓜 c) 𝓜.dl) := by
    apply polynomial_rings_prop_of_witt_coeff_lem
    rw [hat, ← deriv_sum_eq_of_mvpoly_poly_lem_70]
    exact mvpoly_poly_ideal_eq_lem_48 𝓜 c
  refine ⟨Θ, fun f => ↑hdl.unit⁻¹ * mvpolyPolyDef_1012 (wittDef_34 𝓜 c) (wittDef_58 𝓜 c) Θ (𝓜.el f),
    (h_le_hyp_6660 0 one_pos).trans (WittVector.teichmuller_coeff_zero _ _), hdl, ?_, fun f => ?_⟩
  · rw [Polynomial.eval_map] at hΘ; exact hΘ
  · rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]

theorem coeff_eq_of_witt_lem_94 {S : Type} [CommRing S] [Algebra (AlgClosureLoc6 p) S]
    {T : Fin s → WittVector p S}
    {Θ : WittVector p S} {v : Φ → WittVector p S}
    (matrix_linear_exists_lem_288 : WittSubspaceWeightsNs12.IsWittSubspacePropPred14 𝓜
        (fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c g)) T Θ v) :
    ∃ φ : WittSubspaceStruct16 𝓜 c →+* S,
      (∀ q, φ (wittDef_60 𝓜 c q) = eval₂ (algebraMap (AlgClosureLoc6 p) S) (fun mvpolyPolyAbsDef_78 => (T mvpolyPolyAbsDef_78.1).coeff mvpolyPolyAbsDef_78.2) q) ∧
        φ (AdjoinRoot.root (polyDef_98 𝓜 c)) = Θ.coeff 0 := by
  set cS : γ → WittVector p S := fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c g)
  let β₀ : PolynomialRingsFintypeNs p s →+* S := eval₂Hom (algebraMap (AlgClosureLoc6 p) S) fun mvpolyPolyAbsDef_78 => (T mvpolyPolyAbsDef_78.1).coeff mvpolyPolyAbsDef_78.2
  have h_step_hyp_47598 : β₀ ∘ primeCoeffDef_4 c = WittVector.constantCoeff ∘ cS := by
    funext g; simp [β₀, primeCoeffDef_4, cS, WittVector.map_coeff]
  have h_step_hyp_61750 : β₀ ∘ primeDef_166 p s = WittVector.constantCoeff ∘ T := by
    funext i; simp [β₀, primeDef_166]
  have h_eq_hyp_6626 : IsUnit (β₀ (mvpolyPolyDef_770 𝓜 c)) := by
    rw [mvpolyPolyDef_770, deriv_sum_eq_of_mvpoly_poly_lem_70, h_step_hyp_47598, h_step_hyp_61750, ← deriv_sum_eq_of_mvpoly_poly_lem_70]
    exact matrix_linear_exists_lem_288.1.map _
  let μ : PolyStruct10 𝓜 c →+* S := IsLocalization.Away.lift (mvpolyPolyDef_770 𝓜 c) h_eq_hyp_6626
  have hμ : μ.comp (algebraMap (PolynomialRingsFintypeNs p s) (PolyStruct10 𝓜 c)) = β₀ :=
    IsLocalization.Away.lift_comp _ h_eq_hyp_6626
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : (polyDef_98 𝓜 c).eval₂ μ (Θ.coeff 0) = 0 := by
    rw [witt_subspace_eq_lem_270, hμ, h_step_hyp_47598, h_step_hyp_61750]
    have := poly_deriv_eq_of_mvpoly_lem_32 WittVector.constantCoeff cS T Θ 𝓜.W
    rw [matrix_linear_exists_lem_288.2.1, map_zero] at this
    exact this.symm
  refine ⟨AdjoinRoot.lift μ (Θ.coeff 0) witt_subspace_prop_of_mvpoly_poly_lem_138, fun q => ?_, AdjoinRoot.lift_root witt_subspace_prop_of_mvpoly_poly_lem_138⟩
  simp only [wittDef_60, RingHom.comp_apply, AdjoinRoot.lift_of]
  exact RingHom.congr_fun hμ q

end Universal

theorem witt_subspace_eq_lem_746 {p : ℕ} [Fact p.Prime] {ι S S' : Type} [CommRing S] [Algebra (AlgClosureLoc6 p) S] [CommRing S']
    [Algebra (AlgClosureLoc6 p) S'] {dep : ι → ℕ} (φ : S →+* S')
    (hf : ∀ k, φ (algebraMap (AlgClosureLoc6 p) S k) = algebraMap (AlgClosureLoc6 p) S' k) (z : ArtinGaloisNs1088 p ι S)
    (Q : CoreArithmeticNs16 (AlgClosureLoc6 p) dep) :
    ev (AlgClosureLoc6 p) dep (fun l => WittVector.map φ (z l)) Q = φ (ev (AlgClosureLoc6 p) dep z Q) := by
  simp only [ev, MvPolynomial.aeval_def, WittVector.map_coeff]
  rw [MvPolynomial.hom_eval₂]
  congr 1
  ext k
  exact (hf k).symm

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138.WittSubspaceReductionNs
