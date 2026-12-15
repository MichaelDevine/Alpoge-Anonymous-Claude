import Mathlib
import Proofs.ArtinGalois.SchemesCurvesNsPolynomialRingsLemmas

set_option autoImplicit false
noncomputable section
namespace PureShimura.SchemesCurvesNs
open Matrix PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618

theorem mvpoly_poly_eq_lem_1766 {σ X Y : Type} [CommRing X] [CommRing Y] (g : X →+* Y) (x : σ → X)
    (P : MvPolynomial σ ℤ) : g (MvPolynomial.aeval x P) = MvPolynomial.aeval (g ∘ x) P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left,
    Subsingleton.elim (g.comp (algebraMap ℤ X)) (algebraMap ℤ Y)]

theorem poly_eq_lem_122 {X Y : Type} [CommRing X] [CommRing Y] (g : X →+* Y) (x : X)
    (P : Polynomial ℤ) : g (Polynomial.aeval x P) = Polynomial.aeval (g x) P := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂,
    Subsingleton.elim (g.comp (algebraMap ℤ X)) (algebraMap ℤ Y)]

theorem mvpoly_poly_zmod_eq_lem {σ B : Type} [CommRing B] (p : ℕ) [Algebra (ZMod p) B] (v : σ → B)
    (P : MvPolynomial σ ℤ) :
    MvPolynomial.aeval v (MvPolynomial.map (Int.castRingHom (ZMod p)) P) = MvPolynomial.aeval v P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
    Subsingleton.elim ((algebraMap (ZMod p) B).comp (Int.castRingHom (ZMod p))) (algebraMap ℤ B)]

theorem poly_zmod_eq_lem {B : Type} [CommRing B] (p : ℕ) [Algebra (ZMod p) B] (v : B)
    (P : Polynomial ℤ) :
    Polynomial.aeval v (Polynomial.map (Int.castRingHom (ZMod p)) P) = Polynomial.aeval v P := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map,
    Subsingleton.elim ((algebraMap (ZMod p) B).comp (Int.castRingHom (ZMod p))) (algebraMap ℤ B)]

theorem zmod_prop_of_poly_prime_lem {B : Type} [CommRing B] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) B] (c : B)
    (P : Polynomial ℤ) (hP : Polynomial.aeval c P = 0) (hc : ∃ n, ¬ (p : ℤ) ∣ P.coeff n) :
    IsAlgebraic (ZMod p) c := by
  refine ⟨P.map (Int.castRingHom (ZMod p)), ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hc
    intro h0
    apply hn
    have h1 := congrArg (fun q => Polynomial.coeff q n) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] at h1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1
  · rw [poly_zmod_eq_lem]; exact hP

theorem coeff_exists_of_poly_prime_lem (p : ℕ) [Fact p.Prime] (P : Polynomial ℤ) (hP : P.IsPrimitive) :
    ∃ n, ¬ (p : ℤ) ∣ P.coeff n := by
  by_contra core_arithmetic_eq_lem_7230
  push Not at core_arithmetic_eq_lem_7230
  have hd : Polynomial.C (p : ℤ) ∣ P := (Polynomial.C_dvd_iff_dvd_coeff _ _).2 core_arithmetic_eq_lem_7230
  have hu := hP _ hd
  have h2 := Int.isUnit_iff.1 hu
  have h3 := (Fact.out : p.Prime).two_le
  omega

theorem polynomial_rings_mem_lem_146 {R B : Type} [CommRing R] [CommRing B] (G : Set R) (f : Subring.closure G →+* B)
    (MatrixLinearNs1520 : Subring B) (h : ∀ g (hg : g ∈ G), f ⟨g, Subring.subset_closure hg⟩ ∈ MatrixLinearNs1520)
    (a : Subring.closure G) : f a ∈ MatrixLinearNs1520 := by
  have hle : Subring.closure G ≤ (MatrixLinearNs1520.comap f).map (Subring.closure G).subtype := by
    rw [Subring.closure_le]
    intro g hg
    exact ⟨⟨g, Subring.subset_closure hg⟩, h g hg, rfl⟩
  obtain ⟨a', ha', he⟩ := hle a.2
  have : a' = a := Subtype.ext he
  rw [← this]; exact ha'

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_58 {B : Type} [CommRing B] [IsDomain B] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) B]
    {L : Type} [Field L] (χ : B →+* L) {N : ℕ} (x y : Fin N → B)
    (halg : Algebra.IsAlgebraic (Algebra.adjoin (ZMod p) (Set.range x)) B)
    (hind : ∀ Q : MvPolynomial (Fin N) (ZMod p), χ (MvPolynomial.aeval y Q) = 0 → Q = 0)
    (b : B) (hb : χ b = 0) : b = 0 := by
  have := halg
  by_contra coeff_ne_zero_of_val_lem
  have h_eq_hyp_3784 : AlgebraicIndependent (ZMod p) y := by
    show Function.Injective (MvPolynomial.aeval (R := ZMod p) y)
    refine (injective_iff_map_eq_zero (MvPolynomial.aeval (R := ZMod p) y).toRingHom).2 ?_
    intro Q hQ
    exact hind Q (by rw [show MvPolynomial.aeval y Q = 0 from hQ, map_zero])
  have matrix_linear_mem_lem_1702 : Algebra.trdeg (ZMod p) B ≤ Cardinal.mk (Fin N) :=
    (Algebra.IsAlgebraic.trdeg_le_cardinalMk (ZMod p) (Set.range x)).trans Cardinal.mk_range_le
  have hB := h_eq_hyp_3784.isTranscendenceBasis_of_trdeg_le_of_finite matrix_linear_mem_lem_1702
  have := hB.isAlgebraic
  have h_step_hyp_4280 : IsAlgebraic (Algebra.adjoin (ZMod p) (Set.range y)) b :=
    Algebra.IsAlgebraic.isAlgebraic b
  obtain ⟨r, hr0, t, ht⟩ := h_step_hyp_4280.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero coeff_ne_zero_of_val_lem)
  have hr : (r : B) ∈ (MvPolynomial.aeval (R := ZMod p) y).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact r.2
  obtain ⟨Q, hQ⟩ := (AlgHom.mem_range _).1 hr
  have hχ : χ (MvPolynomial.aeval y Q) = 0 := by
    have e : MvPolynomial.aeval y Q = b * t := by rw [hQ]; exact ht
    rw [e, map_mul, hb, zero_mul]
  have h_ne_zero_hyp_604 := hind Q hχ
  apply hr0
  apply Subtype.ext
  simp [← hQ, h_ne_zero_hyp_604]

theorem polynomial_rings_eq_lem_4448 (b : AlgebraicNumbers) : IsAlgebraic ℤ b := by
  have h : IsAlgebraic ℚ b := Algebra.IsAlgebraic.isAlgebraic b
  exact (IsFractionRing.isAlgebraic_iff ℤ ℚ AlgebraicNumbers).2 h

section tower
variable {T : CombinatoricsGraphNs618} (m : T.MatrixLinearNs1644) (V : ValuationSubring ℂ)

theorem ideal_prime_mem_of_val_lem (p : ℕ) (hp : V.valuation (p : ℂ) < 1) : (p : m.A V ⊤) ∈ m.coreArithmeticDef_62 V ⊤ := by
  apply Ideal.subset_span
  refine ⟨(p : AlgebraicNumbers), ?_, ?_⟩
  · simpa using hp
  · simp

theorem ideal_zmod_prop_of_prime_lem (K' : IntermediateField ℚ ℂ) (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) (m.A V ⊤ ⧸ m.coreArithmeticDef_62 V ⊤)] (u : T.R) (hu : u ∈ T.IsAbelianHeightsLePred24 V K') (h_abs_le_hyp_170 : u ∈ m.A V ⊤) :
    IsAlgebraic (ZMod p) (Ideal.Quotient.mk (m.coreArithmeticDef_62 V ⊤) ⟨u, h_abs_le_hyp_170⟩) := by
  obtain ⟨b, -, rfl⟩ := Subring.mem_map.1 hu
  obtain ⟨P, hP0, hPb⟩ := polynomial_rings_eq_lem_4448 b
  have h_le_hyp_7020 : Polynomial.aeval b P.primPart = 0 := Polynomial.aeval_primPart_eq_zero hP0 hPb
  refine zmod_prop_of_poly_prime_lem p _ P.primPart ?_ (coeff_exists_of_poly_prime_lem p _ (Polynomial.isPrimitive_primPart P))
  have e2 : Polynomial.aeval (⟨algebraMap AlgebraicNumbers T.R b, h_abs_le_hyp_170⟩ : m.A V ⊤) P.primPart = 0 := by
    apply Subtype.ext
    calc ((Polynomial.aeval (⟨algebraMap AlgebraicNumbers T.R b, h_abs_le_hyp_170⟩ : m.A V ⊤) P.primPart : m.A V ⊤) : T.R)
        = (m.A V ⊤).subtype (Polynomial.aeval (⟨algebraMap AlgebraicNumbers T.R b, h_abs_le_hyp_170⟩ : m.A V ⊤) P.primPart) := rfl
      _ = Polynomial.aeval (algebraMap AlgebraicNumbers T.R b) P.primPart :=
          poly_eq_lem_122 (m.A V ⊤).subtype (⟨algebraMap AlgebraicNumbers T.R b, h_abs_le_hyp_170⟩ : m.A V ⊤) P.primPart
      _ = algebraMap AlgebraicNumbers T.R (Polynomial.aeval b P.primPart) := (poly_eq_lem_122 (algebraMap AlgebraicNumbers T.R) b P.primPart).symm
      _ = ((0 : m.A V ⊤) : T.R) := by simp [h_le_hyp_7020]
  rw [← poly_eq_lem_122 (Ideal.Quotient.mk (m.coreArithmeticDef_62 V ⊤)) _ P.primPart, e2, map_zero]

theorem polynomial_rings_eq_lem_5170 : PolynomialRingsNs1888 := by
  intro T m V p h_eq_hyp_7670 L _ χ y I hy mvpoly_poly_submodule_exists_lem_6 hind a ha
  obtain ⟨hp, K, π, s, -, h_step_hyp_58940⟩ := h_eq_hyp_7670
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : (m.coreArithmeticDef_62 V ⊤).IsPrime := h_step_hyp_58940.mvpoly_poly_ideal_eq_zero_lem_18
  have hp0 : ((p : ℕ) : m.A V ⊤ ⧸ m.coreArithmeticDef_62 V ⊤) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (m.coreArithmeticDef_62 V ⊤))]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (ideal_prime_mem_of_val_lem m V p h_step_hyp_58940.polynomial_rings_eq_zero_of_inj_lem_4.1)
  haveI : CharP (m.A V ⊤ ⧸ m.coreArithmeticDef_62 V ⊤) p := by
    exact (CharP.charP_iff_prime_eq_zero hp).2 hp0
  letI : Algebra (ZMod p) (m.A V ⊤ ⧸ m.coreArithmeticDef_62 V ⊤) := ZMod.algebra _ p
  let q := Ideal.Quotient.mk (m.coreArithmeticDef_62 V ⊤)
  let h_step_hyp_21032 : m.A V ⊤ ⧸ m.coreArithmeticDef_62 V ⊤ →+* L := Ideal.Quotient.lift (m.coreArithmeticDef_62 V ⊤) χ mvpoly_poly_submodule_exists_lem_6
  let x : Fin (T.n + 1) → T.R := π.map (Int.cast : ℤ → T.R) *ᵥ m.z
  let A₀ : Subring T.R := Subring.closure ((T.IsAbelianHeightsLePred24 V K : Set T.R) ∪ Set.range x)
  have hint : ∀ i, IsIntegral A₀ (m.z i) := h_step_hyp_58940.core_arithmetic_eq_lem_22208.2.1
  have h_mem_hyp_1534 : ∀ i, m.z i ∈ m.A V ⊤ := fun i => Subring.subset_closure (Or.inr ⟨i, rfl⟩)
  have hxA : ∀ j, x j ∈ m.A V ⊤ := by
    intro j
    simp only [x, Matrix.mulVec, dotProduct, Matrix.map_apply]
    exact sum_mem (fun i _ => mul_mem (intCast_mem _ _) (h_mem_hyp_1534 i))
  have hcst : ∀ u, u ∈ T.IsAbelianHeightsLePred24 V K → u ∈ m.A V ⊤ := by
    intro u hu
    apply Subring.subset_closure
    left
    obtain ⟨b, hb, rfl⟩ := Subring.mem_map.1 hu
    refine Subring.mem_map.2 ⟨b, ?_, rfl⟩
    simp only [Subring.mem_comap, Subring.mem_inf] at hb ⊢
    exact ⟨hb.1, by simp⟩
  have h_le_hyp_920 : A₀ ≤ m.A V ⊤ := by
    refine Subring.closure_le.2 ?_
    rintro u (hu | ⟨j, rfl⟩)
    · exact hcst u hu
    · exact hxA j
  let coreArithmeticDef_2134 : Fin (T.n + 1) → m.A V ⊤ ⧸ m.coreArithmeticDef_62 V ⊤ := fun j => q ⟨x j, hxA j⟩
  let S₀ := Algebra.adjoin (ZMod p) (Set.range coreArithmeticDef_2134)
  let C := Subalgebra.algebraicClosure S₀ (m.A V ⊤ ⧸ m.coreArithmeticDef_62 V ⊤)
  have h_step_hyp_30748 : ∀ K' u (hu : u ∈ T.IsAbelianHeightsLePred24 V K') (h_abs_le_hyp_170 : u ∈ m.A V ⊤), q ⟨u, h_abs_le_hyp_170⟩ ∈ C := by
    intro K' u hu h_abs_le_hyp_170
    show IsAlgebraic S₀ _
    exact (ideal_zmod_prop_of_prime_lem m V K' p u hu h_abs_le_hyp_170).extendScalars (algebraMap (ZMod p) S₀).injective
  have h_step_hyp_16930 : ∀ a₀ : A₀, q (Subring.inclusion h_le_hyp_920 a₀) ∈ C := by
    intro a₀
    refine polynomial_rings_mem_lem_146 _ (q.comp (Subring.inclusion h_le_hyp_920)) C.toSubring ?_ a₀
    rintro g (hg | ⟨j, rfl⟩)
    · exact h_step_hyp_30748 K g hg (h_le_hyp_920 (Subring.subset_closure (Or.inl hg)))
    · show IsAlgebraic S₀ _
      exact isAlgebraic_algebraMap (⟨coreArithmeticDef_2134 j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : S₀)
  have hzC : ∀ i, q ⟨m.z i, h_mem_hyp_1534 i⟩ ∈ C := by
    intro i
    let ψ : A₀ →+* C := (q.comp (Subring.inclusion h_le_hyp_920)).codRestrict C h_step_hyp_16930
    obtain ⟨f, hfm, hf⟩ := hint i
    have hI : IsIntegral C (q ⟨m.z i, h_mem_hyp_1534 i⟩) := by
      refine ⟨f.map ψ, hfm.map ψ, ?_⟩
      rw [Polynomial.eval₂_map]
      have e1 : (algebraMap C (m.A V ⊤ ⧸ m.coreArithmeticDef_62 V ⊤)).comp ψ = q.comp (Subring.inclusion h_le_hyp_920) := by
        rfl
      rw [e1, ← Polynomial.hom_eval₂]
      have e2 : f.eval₂ (Subring.inclusion h_le_hyp_920) ⟨m.z i, h_mem_hyp_1534 i⟩ = 0 := by
        apply Subtype.ext
        have h3 := Polynomial.hom_eval₂ f (Subring.inclusion h_le_hyp_920) (m.A V ⊤).subtype ⟨m.z i, h_mem_hyp_1534 i⟩
        rw [show (m.A V ⊤).subtype.comp (Subring.inclusion h_le_hyp_920) = algebraMap A₀ T.R from
          RingHom.ext fun _ => rfl] at h3
        exact h3.trans hf
      rw [e2, map_zero]
    haveI : Algebra.IsAlgebraic S₀ C :=
      inferInstanceAs (Algebra.IsAlgebraic S₀ (Subalgebra.algebraicClosure S₀ (m.A V ⊤ ⧸ m.coreArithmeticDef_62 V ⊤)))
    show IsAlgebraic S₀ _
    exact hI.trans_isAlgebraic S₀
  have h_step_hyp_51844 : Algebra.IsAlgebraic S₀ (m.A V ⊤ ⧸ m.coreArithmeticDef_62 V ⊤) := by
    refine ⟨fun b => ?_⟩
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective b
    refine polynomial_rings_mem_lem_146 ((T.IsAbelianHeightsLePred24 V ⊤ : Set T.R) ∪ Set.range m.z) q C.toSubring ?_ a'
    rintro g (hg | ⟨i, rfl⟩)
    · exact h_step_hyp_30748 ⊤ g hg (Subring.subset_closure (Or.inl hg))
    · exact hzC i
  haveI := h_step_hyp_51844
  let yb : Fin (T.n + 1) → m.A V ⊤ ⧸ m.coreArithmeticDef_62 V ⊤ := fun b => q (y b)
  have h_inj_hyp_40 : ∀ Q : MvPolynomial (Fin (T.n + 1)) (ZMod p),
      h_step_hyp_21032 (MvPolynomial.aeval yb Q) = 0 → Q = 0 := by
    intro Q hQ
    obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective Q
    have e : h_step_hyp_21032 (MvPolynomial.aeval yb (MvPolynomial.map (Int.castRingHom (ZMod p)) P)) =
        χ (MvPolynomial.aeval y P) := by
      rw [mvpoly_poly_zmod_eq_lem p yb P]
      exact (congrArg h_step_hyp_21032 (mvpoly_poly_eq_lem_1766 q y P)).symm
    have hQ' : χ (MvPolynomial.aeval y P) = 0 := e.symm.trans hQ
    have log_height_le_lem_26 := hind P hQ'
    ext μ
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (log_height_le_lem_26 μ)
  have h0 := polynomial_rings_eq_zero_of_mvpoly_poly_lem_58 p h_step_hyp_21032 coreArithmeticDef_2134 yb h_step_hyp_51844 h_inj_hyp_40 (q a) ha
  exact Ideal.Quotient.eq_zero_iff_mem.1 h0

end tower

end PureShimura.SchemesCurvesNs
