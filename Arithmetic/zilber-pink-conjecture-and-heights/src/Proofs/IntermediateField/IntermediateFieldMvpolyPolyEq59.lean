import Mathlib
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly141

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs64
open Matrix aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157

theorem mvpoly_aeval_eq_of_ring_hom_lem_9 {σ X Y : Type} [CommRing X] [CommRing Y] (g : X →+* Y) (x : σ → X)
    (P : MvPolynomial σ ℤ) : g (MvPolynomial.aeval x P) = MvPolynomial.aeval (g ∘ x) P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left,
    Subsingleton.elim (g.comp (algebraMap ℤ X)) (algebraMap ℤ Y)]

theorem poly_aeval_eq_of_ring_hom_lem {X Y : Type} [CommRing X] [CommRing Y] (g : X →+* Y) (x : X)
    (P : Polynomial ℤ) : g (Polynomial.aeval x P) = Polynomial.aeval (g x) P := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂,
    Subsingleton.elim (g.comp (algebraMap ℤ X)) (algebraMap ℤ Y)]

theorem mvpoly_zmod_eq_lem {σ B : Type} [CommRing B] (p : ℕ) [Algebra (ZMod p) B] (v : σ → B)
    (P : MvPolynomial σ ℤ) :
    MvPolynomial.aeval v (MvPolynomial.map (Int.castRingHom (ZMod p)) P) = MvPolynomial.aeval v P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
    Subsingleton.elim ((algebraMap (ZMod p) B).comp (Int.castRingHom (ZMod p))) (algebraMap ℤ B)]

theorem poly_zmod_eq_lem {B : Type} [CommRing B] (p : ℕ) [Algebra (ZMod p) B] (v : B)
    (P : Polynomial ℤ) :
    Polynomial.aeval v (Polynomial.map (Int.castRingHom (ZMod p)) P) = Polynomial.aeval v P := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map,
    Subsingleton.elim ((algebraMap (ZMod p) B).comp (Int.castRingHom (ZMod p))) (algebraMap ℤ B)]

theorem zmod_of_poly_prime_lem_3 {B : Type} [CommRing B] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) B] (c : B)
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
  by_contra aux_sym_3246
  push Not at aux_sym_3246
  have hd : Polynomial.C (p : ℤ) ∣ P := (Polynomial.C_dvd_iff_dvd_coeff _ _).2 aux_sym_3246
  have hu := hP _ hd
  have h2 := Int.isUnit_iff.1 hu
  have h3 := (Fact.out : p.Prime).two_le
  omega

theorem mem_of_ring_hom_subring_lem_2 {R B : Type} [CommRing R] [CommRing B] (G : Set R) (f : Subring.closure G →+* B)
    (aux_sym_5898 : Subring B) (h : ∀ g (hg : g ∈ G), f ⟨g, Subring.subset_closure hg⟩ ∈ aux_sym_5898)
    (a : Subring.closure G) : f a ∈ aux_sym_5898 := by
  have hle : Subring.closure G ≤ (aux_sym_5898.comap f).map (Subring.closure G).subtype := by
    rw [Subring.closure_le]
    intro g hg
    exact ⟨⟨g, Subring.subset_closure hg⟩, h g hg, rfl⟩
  obtain ⟨a', ha', he⟩ := hle a.2
  have : a' = a := Subtype.ext he
  rw [← this]; exact ha'

theorem eq_zero_of_mvpoly_ring_hom_lem_2 {B : Type} [CommRing B] [IsDomain B] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) B]
    {L : Type} [Field L] (χ : B →+* L) {N : ℕ} (x y : Fin N → B)
    (halg : Algebra.IsAlgebraic (Algebra.adjoin (ZMod p) (Set.range x)) B)
    (hind : ∀ Q : MvPolynomial (Fin N) (ZMod p), χ (MvPolynomial.aeval y Q) = 0 → Q = 0)
    (b : B) (hb : χ b = 0) : b = 0 := by
  have := halg
  by_contra aux_sym_8036
  have h_step_21468 : AlgebraicIndependent (ZMod p) y := by
    show Function.Injective (MvPolynomial.aeval (R := ZMod p) y)
    refine (injective_iff_map_eq_zero (MvPolynomial.aeval (R := ZMod p) y).toRingHom).2 ?_
    intro Q hQ
    exact hind Q (by rw [show MvPolynomial.aeval y Q = 0 from hQ, map_zero])
  have aux_sym_6778 : Algebra.trdeg (ZMod p) B ≤ Cardinal.mk (Fin N) :=
    (Algebra.IsAlgebraic.trdeg_le_cardinalMk (ZMod p) (Set.range x)).trans Cardinal.mk_range_le
  have hB := h_step_21468.isTranscendenceBasis_of_trdeg_le_of_finite aux_sym_6778
  have := hB.isAlgebraic
  have h_step_3772 : IsAlgebraic (Algebra.adjoin (ZMod p) (Set.range y)) b :=
    Algebra.IsAlgebraic.isAlgebraic b
  obtain ⟨r, hr0, t, ht⟩ := h_step_3772.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero aux_sym_8036)
  have hr : (r : B) ∈ (MvPolynomial.aeval (R := ZMod p) y).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact r.2
  obtain ⟨Q, hQ⟩ := (AlgHom.mem_range _).1 hr
  have hχ : χ (MvPolynomial.aeval y Q) = 0 := by
    have e : MvPolynomial.aeval y Q = b * t := by rw [hQ]; exact ht
    rw [e, map_mul, hb, zero_mul]
  have h_step_17208 := hind Q hχ
  apply hr0
  apply Subtype.ext
  simp [← hQ, h_step_17208]

theorem aux_lem_20075 (b : aux_sym_4014) : IsAlgebraic ℤ b := by
  have h : IsAlgebraic ℚ b := Algebra.IsAlgebraic.isAlgebraic b
  exact (IsFractionRing.isAlgebraic_iff ℤ ℚ aux_sym_4014).2 h

section aux_sym_8097
variable {T : aux_sym_6157} (m : T.aux_sym_6412) (V : ValuationSubring ℂ)

theorem mem_of_complex_lem_23 (p : ℕ) (hp : V.valuation (p : ℂ) < 1) : (p : m.A V ⊤) ∈ m.aux_sym_251 V ⊤ := by
  apply Ideal.subset_span
  refine ⟨(p : aux_sym_4014), ?_, ?_⟩
  · simpa using hp
  · simp

theorem ideal_zmod_of_intermediate_field_lem (K' : IntermediateField ℚ ℂ) (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) (m.A V ⊤ ⧸ m.aux_sym_251 V ⊤)] (u : T.R) (hu : u ∈ T.aux_sym_2745 V K') (h_step_33724 : u ∈ m.A V ⊤) :
    IsAlgebraic (ZMod p) (Ideal.Quotient.mk (m.aux_sym_251 V ⊤) ⟨u, h_step_33724⟩) := by
  obtain ⟨b, -, rfl⟩ := Subring.mem_map.1 hu
  obtain ⟨P, hP0, hPb⟩ := aux_lem_20075 b
  have h_step_25160 : Polynomial.aeval b P.primPart = 0 := Polynomial.aeval_primPart_eq_zero hP0 hPb
  refine zmod_of_poly_prime_lem_3 p _ P.primPart ?_ (coeff_exists_of_poly_prime_lem p _ (Polynomial.isPrimitive_primPart P))
  have e2 : Polynomial.aeval (⟨algebraMap aux_sym_4014 T.R b, h_step_33724⟩ : m.A V ⊤) P.primPart = 0 := by
    apply Subtype.ext
    calc ((Polynomial.aeval (⟨algebraMap aux_sym_4014 T.R b, h_step_33724⟩ : m.A V ⊤) P.primPart : m.A V ⊤) : T.R)
        = (m.A V ⊤).subtype (Polynomial.aeval (⟨algebraMap aux_sym_4014 T.R b, h_step_33724⟩ : m.A V ⊤) P.primPart) := rfl
      _ = Polynomial.aeval (algebraMap aux_sym_4014 T.R b) P.primPart :=
          poly_aeval_eq_of_ring_hom_lem (m.A V ⊤).subtype (⟨algebraMap aux_sym_4014 T.R b, h_step_33724⟩ : m.A V ⊤) P.primPart
      _ = algebraMap aux_sym_4014 T.R (Polynomial.aeval b P.primPart) := (poly_aeval_eq_of_ring_hom_lem (algebraMap aux_sym_4014 T.R) b P.primPart).symm
      _ = ((0 : m.A V ⊤) : T.R) := by simp [h_step_25160]
  rw [← poly_aeval_eq_of_ring_hom_lem (Ideal.Quotient.mk (m.aux_sym_251 V ⊤)) _ P.primPart, e2, map_zero]

theorem aux_lem_23141 : aux_sym_8992 := by
  intro T m V p h_step_43943 L _ χ y I hy aux_sym_2720 hind a ha
  obtain ⟨hp, K, π, s, -, h_step_52168⟩ := h_step_43943
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : (m.aux_sym_251 V ⊤).IsPrime := h_step_52168.aux_sym_9431
  have hp0 : ((p : ℕ) : m.A V ⊤ ⧸ m.aux_sym_251 V ⊤) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (m.aux_sym_251 V ⊤))]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (mem_of_complex_lem_23 m V p h_step_52168.aux_sym_4978.1)
  haveI : CharP (m.A V ⊤ ⧸ m.aux_sym_251 V ⊤) p := by
    exact (CharP.charP_iff_prime_eq_zero hp).2 hp0
  letI : Algebra (ZMod p) (m.A V ⊤ ⧸ m.aux_sym_251 V ⊤) := ZMod.algebra _ p
  let q := Ideal.Quotient.mk (m.aux_sym_251 V ⊤)
  let h_step_18608 : m.A V ⊤ ⧸ m.aux_sym_251 V ⊤ →+* L := Ideal.Quotient.lift (m.aux_sym_251 V ⊤) χ aux_sym_2720
  let x : Fin (T.n + 1) → T.R := π.map (Int.cast : ℤ → T.R) *ᵥ m.z
  let A₀ : Subring T.R := Subring.closure ((T.aux_sym_2745 V K : Set T.R) ∪ Set.range x)
  have hint : ∀ i, IsIntegral A₀ (m.z i) := h_step_52168.aux_sym_9531.2.1
  have h_step_19002 : ∀ i, m.z i ∈ m.A V ⊤ := fun i => Subring.subset_closure (Or.inr ⟨i, rfl⟩)
  have hxA : ∀ j, x j ∈ m.A V ⊤ := by
    intro j
    simp only [x, Matrix.mulVec, dotProduct, Matrix.map_apply]
    exact sum_mem (fun i _ => mul_mem (intCast_mem _ _) (h_step_19002 i))
  have hcst : ∀ u, u ∈ T.aux_sym_2745 V K → u ∈ m.A V ⊤ := by
    intro u hu
    apply Subring.subset_closure
    left
    obtain ⟨b, hb, rfl⟩ := Subring.mem_map.1 hu
    refine Subring.mem_map.2 ⟨b, ?_, rfl⟩
    simp only [Subring.mem_comap, Subring.mem_inf] at hb ⊢
    exact ⟨hb.1, by simp⟩
  have h_step_3254 : A₀ ≤ m.A V ⊤ := by
    refine Subring.closure_le.2 ?_
    rintro u (hu | ⟨j, rfl⟩)
    · exact hcst u hu
    · exact hxA j
  let aux_sym_7898 : Fin (T.n + 1) → m.A V ⊤ ⧸ m.aux_sym_251 V ⊤ := fun j => q ⟨x j, hxA j⟩
  let S₀ := Algebra.adjoin (ZMod p) (Set.range aux_sym_7898)
  let C := Subalgebra.algebraicClosure S₀ (m.A V ⊤ ⧸ m.aux_sym_251 V ⊤)
  have h_step_27142 : ∀ K' u (hu : u ∈ T.aux_sym_2745 V K') (h_step_33724 : u ∈ m.A V ⊤), q ⟨u, h_step_33724⟩ ∈ C := by
    intro K' u hu h_step_33724
    show IsAlgebraic S₀ _
    exact (ideal_zmod_of_intermediate_field_lem m V K' p u hu h_step_33724).extendScalars (algebraMap (ZMod p) S₀).injective
  have h_step_14917 : ∀ a₀ : A₀, q (Subring.inclusion h_step_3254 a₀) ∈ C := by
    intro a₀
    refine mem_of_ring_hom_subring_lem_2 _ (q.comp (Subring.inclusion h_step_3254)) C.toSubring ?_ a₀
    rintro g (hg | ⟨j, rfl⟩)
    · exact h_step_27142 K g hg (h_step_3254 (Subring.subset_closure (Or.inl hg)))
    · show IsAlgebraic S₀ _
      exact isAlgebraic_algebraMap (⟨aux_sym_7898 j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : S₀)
  have hzC : ∀ i, q ⟨m.z i, h_step_19002 i⟩ ∈ C := by
    intro i
    let ψ : A₀ →+* C := (q.comp (Subring.inclusion h_step_3254)).codRestrict C h_step_14917
    obtain ⟨f, hfm, hf⟩ := hint i
    have hI : IsIntegral C (q ⟨m.z i, h_step_19002 i⟩) := by
      refine ⟨f.map ψ, hfm.map ψ, ?_⟩
      rw [Polynomial.eval₂_map]
      have e1 : (algebraMap C (m.A V ⊤ ⧸ m.aux_sym_251 V ⊤)).comp ψ = q.comp (Subring.inclusion h_step_3254) := by
        rfl
      rw [e1, ← Polynomial.hom_eval₂]
      have e2 : f.eval₂ (Subring.inclusion h_step_3254) ⟨m.z i, h_step_19002 i⟩ = 0 := by
        apply Subtype.ext
        have h3 := Polynomial.hom_eval₂ f (Subring.inclusion h_step_3254) (m.A V ⊤).subtype ⟨m.z i, h_step_19002 i⟩
        rw [show (m.A V ⊤).subtype.comp (Subring.inclusion h_step_3254) = algebraMap A₀ T.R from
          RingHom.ext fun _ => rfl] at h3
        exact h3.trans hf
      rw [e2, map_zero]
    haveI : Algebra.IsAlgebraic S₀ C :=
      inferInstanceAs (Algebra.IsAlgebraic S₀ (Subalgebra.algebraicClosure S₀ (m.A V ⊤ ⧸ m.aux_sym_251 V ⊤)))
    show IsAlgebraic S₀ _
    exact hI.trans_isAlgebraic S₀
  have h_step_45906 : Algebra.IsAlgebraic S₀ (m.A V ⊤ ⧸ m.aux_sym_251 V ⊤) := by
    refine ⟨fun b => ?_⟩
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective b
    refine mem_of_ring_hom_subring_lem_2 ((T.aux_sym_2745 V ⊤ : Set T.R) ∪ Set.range m.z) q C.toSubring ?_ a'
    rintro g (hg | ⟨i, rfl⟩)
    · exact h_step_27142 ⊤ g hg (Subring.subset_closure (Or.inl hg))
    · exact hzC i
  haveI := h_step_45906
  let yb : Fin (T.n + 1) → m.A V ⊤ ⧸ m.aux_sym_251 V ⊤ := fun b => q (y b)
  have h_step_5858 : ∀ Q : MvPolynomial (Fin (T.n + 1)) (ZMod p),
      h_step_18608 (MvPolynomial.aeval yb Q) = 0 → Q = 0 := by
    intro Q hQ
    obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective Q
    have e : h_step_18608 (MvPolynomial.aeval yb (MvPolynomial.map (Int.castRingHom (ZMod p)) P)) =
        χ (MvPolynomial.aeval y P) := by
      rw [mvpoly_zmod_eq_lem p yb P]
      exact (congrArg h_step_18608 (mvpoly_aeval_eq_of_ring_hom_lem_9 q y P)).symm
    have hQ' : χ (MvPolynomial.aeval y P) = 0 := e.symm.trans hQ
    have aux_sym_2075 := hind P hQ'
    ext μ
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (aux_sym_2075 μ)
  have h0 := eq_zero_of_mvpoly_ring_hom_lem_2 p h_step_18608 aux_sym_7898 yb h_step_45906 h_step_5858 (q a) ha
  exact Ideal.Quotient.eq_zero_iff_mem.1 h0

end aux_sym_8097

end aux_sym_6671.AuxNs64
