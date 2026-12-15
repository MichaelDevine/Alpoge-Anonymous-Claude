import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace SchemesCurvesNs738

open IsLocalRing Polynomial

lemma mvpoly_poly_val_iff_lem {K : Type} [Field K] {A : LocalSubring K} {V : ValuationSubring K}
    (h : A ≤ V.toLocalSubring) (x : A.toSubring) :
    V.valuation x.1 < 1 ↔ x ∈ maximalIdeal A.toSubring := by
  obtain ⟨hle, hloc⟩ := h
  have e := isUnit_map_iff (Subring.inclusion hle) x
  rw [mem_maximalIdeal, mem_nonunits_iff, ← e]
  have := (V.valuation_lt_one_iff ⟨x.1, hle x.2⟩)
  rw [mem_maximalIdeal, mem_nonunits_iff] at this
  exact this.symm

lemma ideal_val_lt_lem (M : ArtinGaloisNs80) : ∃ W : ValuationSubring M.K, Over M.O W ∧
    ∀ a ∈ maximalIdeal M.O, W.valuation (algebraMap M.O M.K a) < 1 := by
  have inj : Function.Injective (algebraMap M.O M.K) := by
    rw [IsScalarTower.algebraMap_eq M.O M.F M.K]
    exact (algebraMap M.F M.K).injective.comp (IsFractionRing.injective M.O M.F)
  obtain ⟨W, hW⟩ := (LocalSubring.range (algebraMap M.O M.K)).exists_le_valuationSubring
  refine ⟨W, fun a => hW.1 ⟨a, rfl⟩, fun a ha => ?_⟩
  refine (mvpoly_poly_val_iff_lem hW ⟨algebraMap M.O M.K a, ⟨a, rfl⟩⟩).2 ?_
  rw [mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, hu⟩
  apply (mem_maximalIdeal _).1 ha
  obtain ⟨b, hb⟩ := (u⁻¹ : _).1.2
  refine isUnit_iff_exists_inv.2 ⟨b, inj ?_⟩
  have := congrArg Subtype.val u.mul_inv
  rw [hu] at this
  simpa [← hb] using this

lemma ideal_prime_eq_of_val_lem (M : ArtinGaloisNs80) (W : ValuationSubring M.K)
    (h_step_hyp_59764 : ∀ a ∈ maximalIdeal M.O, W.valuation (algebraMap M.O M.K a) < 1)
    (B : Subalgebra M.O M.K) (h_mem_hyp_3230 : (B : Set M.K) ⊆ W) (z : B)
    (het : (aeval z : M.O[X] →ₐ[M.O] B).toRingHom.Etale) :
    ∃ P : Ideal B, P.IsPrime ∧
      P.comap (aeval z : M.O[X] →ₐ[M.O] B).toRingHom = RingHom.ker (mapRingHom (residue M.O)) := by
  set φ := (aeval z : M.O[X] →ₐ[M.O] B).toRingHom with hφ
  let _ := φ.toAlgebra
  have : Algebra.Etale M.O[X] B := het
  let ψ : B →+* W := (B.val.toRingHom).codRestrict W.toSubring (fun b => h_mem_hyp_3230 b.2)
  let Q : Ideal B := (maximalIdeal W).comap ψ
  have : Q.IsPrime := Ideal.comap_isPrime _ _
  let q : Ideal M.O[X] := Q.under M.O[X]
  have : Q.LiesOver q := ⟨rfl⟩
  let p0 := RingHom.ker (mapRingHom (residue M.O))
  have : p0.IsPrime := RingHom.ker_isPrime _
  have hle : p0 ≤ q := by
    show RingHom.ker (mapRingHom (residue M.O)) ≤ q
    rw [Polynomial.ker_mapRingHom, ker_residue, Ideal.map_le_iff_le_comap]
    intro a ha
    change ψ (φ (C a)) ∈ maximalIdeal W
    rw [ValuationSubring.valuation_lt_one_iff]
    convert h_step_hyp_59764 a ha using 2
    simp [φ, ψ]
  obtain ⟨P, -, hP, h_ideal_hyp_142⟩ := Q.exists_ideal_le_liesOver_of_le (p := p0) (q := q) hle
  exact ⟨P, hP, h_ideal_hyp_142.over.symm⟩

end SchemesCurvesNs738

theorem SchemesCurvesNs738 : IsCoreArithmeticEqPred338 := by
  intro _ _ _ M
  obtain ⟨W, h_det_mem_hyp_6, h_step_hyp_59764⟩ := SchemesCurvesNs738.ideal_val_lt_lem M
  obtain ⟨c, hc, h_step_hyp_42952⟩ := M.atlas.cover W h_det_mem_hyp_6
  obtain ⟨-, hz, het⟩ := M.atlas.artin_galois_eq_lem_7100 c hc
  obtain ⟨P, hP, hPc⟩ := SchemesCurvesNs738.ideal_prime_eq_of_val_lem M W h_step_hyp_59764 c.1 h_step_hyp_42952 ⟨c.2, hz⟩ het
  let P' : Ideal c.1.toSubring := P
  have : P'.IsPrime := hP
  let A : LocalSubring M.K := LocalSubring.ofPrime c.1.toSubring P'
  obtain ⟨V, hV⟩ := A.exists_le_valuationSubring
  have h_prod_eq_hyp_14 : ∀ b ∈ c.1, b ∈ V := fun b hb => hV.1 (LocalSubring.le_ofPrime _ _ hb)
  have key : ∀ b : c.1.toSubring, V.valuation b.1 < 1 ↔ b ∈ P' := by
    intro b
    rw [show b.1 = (algebraMap c.1.toSubring A.toSubring b).1 from rfl,
      SchemesCurvesNs738.mvpoly_poly_val_iff_lem hV,
      IsLocalization.AtPrime.to_map_mem_maximal_iff A.toSubring P' b]
  have h_eq_hyp_4406 : ∀ a ∈ IsLocalRing.maximalIdeal M.O, V.valuation (algebraMap M.O M.K a) < 1 := by
    intro a ha
    have hC : Polynomial.C a ∈ P.comap
        (Polynomial.aeval (⟨c.2, hz⟩ : c.1) : Polynomial M.O →ₐ[M.O] c.1).toRingHom := by
      rw [hPc, RingHom.mem_ker]
      simpa using ha
    exact (key ⟨algebraMap M.O M.K a, c.1.algebraMap_mem a⟩).2 (by simpa using hC)
  let f : M.O →+* V := (algebraMap M.O M.K).codRestrict V.toSubring
    (fun a => h_prod_eq_hyp_14 _ (c.1.algebraMap_mem a))
  have : IsLocalHom f := ⟨fun a ha => by
    by_contra h
    have core_arithmetic_eq_lem_15176 := h_eq_hyp_4406 a ((IsLocalRing.mem_maximalIdeal _).2 h)
    exact (ne_of_lt core_arithmetic_eq_lem_15176) ((V.valuation_eq_one_iff (f a)).1 ha)⟩
  let _ : Algebra M.PolynomialRingsStruct14 (IsLocalRing.ResidueField V) :=
    (IsLocalRing.ResidueField.map f).toAlgebra
  refine ⟨{
    V := V
    L := IsLocalRing.ResidueField V
    ρ := IsLocalRing.residue V
    combinatorics_graph_eq_lem_462 := IsLocalRing.residue_surjective
    base := fun a => h_prod_eq_hyp_14 _ (c.1.algebraMap_mem a)
    const := fun a => ?_
    generic := ⟨c, hc, h_prod_eq_hyp_14, ⟨c.2, h_prod_eq_hyp_14 _ hz⟩, rfl, ?_⟩ }⟩
  · exact (IsLocalRing.ResidueField.map_residue f a).symm
  · rintro ⟨p, hp0, hp⟩
    obtain ⟨g, rfl⟩ := Polynomial.map_surjective (IsLocalRing.residue M.O)
      IsLocalRing.residue_surjective p
    apply hp0
    set x : V := ⟨c.2, h_prod_eq_hyp_14 _ hz⟩
    have h1 : IsLocalRing.residue V (Polynomial.eval₂ f x g) = 0 := by
      rw [Polynomial.hom_eval₂]
      rw [Polynomial.aeval_def, Polynomial.eval₂_map] at hp
      convert hp using 2
      ext a
      exact (IsLocalRing.ResidueField.map_residue f a).symm
    have h2 := (V.valuation_lt_one_iff _).1 ((IsLocalRing.residue_eq_zero_iff _).1 h1)
    let b := Polynomial.aeval (⟨c.2, hz⟩ : c.1) g
    have hb : b.1 = (Polynomial.eval₂ f x g).1 := by
      rw [Polynomial.aeval_subalgebra_coe, Polynomial.aeval_def]
      exact (Polynomial.hom_eval₂ g f V.subtype x).symm
    have h3 : g ∈ P.comap
        (Polynomial.aeval (⟨c.2, hz⟩ : c.1) : Polynomial M.O →ₐ[M.O] c.1).toRingHom :=
      (key b).1 (hb ▸ h2)
    rw [hPc] at h3
    exact h3

end Arithmetic2.SmoothCurve
