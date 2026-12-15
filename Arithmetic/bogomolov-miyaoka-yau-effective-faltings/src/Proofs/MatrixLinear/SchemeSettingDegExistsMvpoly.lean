module

public import Proofs.SchemesCurves.SchemeSettingBombieriLang

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open MvPolynomial

private theorem deg_exists_of_mvpoly_poly_lem_2 {k : Type} [Field k] {d : ℕ}
    {h : MvPolynomial (Fin d) k} (h0 : h ≠ 0) (hu : ¬ IsUnit h) : ∃ i, degreeOf i h ≠ 0 := by
  by_contra! H
  have ht : h.totalDegree = 0 := by
    rw [totalDegree_eq_zero_iff]
    intro m hm i
    have := monomial_le_degreeOf i hm
    rw [H i] at this
    omega
  rw [totalDegree_eq_zero_iff_eq_C] at ht
  apply hu
  rw [ht]
  refine (isUnit_iff_ne_zero.mpr fun hc => h0 ?_).map C
  rw [ht, hc, map_zero]

private theorem mvpoly_poly_ne_zero_of_ideal_prime_lem (k A : Type) [Field k] [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (n : ℕ)
    (hn : Algebra.trdeg k A = n) (p : Ideal A) [p.IsPrime] (hp : p.height = 1) :
    ∃ z : Fin (n - 1) → A,
      ∀ P : MvPolynomial (Fin (n - 1)) k, P ≠ 0 → aeval z P ∉ p := by
  obtain ⟨d, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg k A
  let P := MvPolynomial (Fin d) k
  algebraize [g.toRingHom]
  have : IsScalarTower k P A := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  have : Module.Finite P A := hfin
  have : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).mpr hinj
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hd : n = d := by
    have h1 : Algebra.trdeg k P = d := by simp [P, MvPolynomial.trdeg_of_isDomain]
    have h2 : Algebra.trdeg P A = 0 := trdeg_eq_zero
    have := trdeg_add_eq k P (A := A)
    rw [h1, h2, add_zero, hn] at this
    exact_mod_cast this.symm
  subst hd
  set q := p.under P
  have h_ne_hyp_18 : q ≠ ⊥ := Ideal.under_ne_bot P (p.ne_bot_of_height_eq_one hp)
  have hq : q.height = 1 := by
    refine le_antisymm ?_ ?_
    · rw [← hp, Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown q p]
      exact le_self_add
    · rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
      exact h_ne_hyp_18
  obtain ⟨h, h_ideal_hyp_76, h_step_hyp_11700⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot inferInstance h_ne_hyp_18
  have hqs := q.eq_span_singleton_of_height_eq_one hq h_ideal_hyp_76 h_step_hyp_11700
  obtain ⟨i, hi⟩ := deg_exists_of_mvpoly_poly_lem_2 h_step_hyp_11700.ne_zero h_step_hyp_11700.not_isUnit
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.2; omega⟩
  rw [Nat.add_sub_cancel]
  refine ⟨fun j => g (X (i.succAbove j)), fun F hF hmem => ?_⟩
  have zmodDef_48 : aeval (fun j => g (X (i.succAbove j))) F = g (rename i.succAbove F) := by
    have he : (aeval fun j => g (X (i.succAbove j)) : MvPolynomial (Fin m) k →ₐ[k] A) =
        g.comp (rename i.succAbove) := by
      ext j
      simp
    exact DFunLike.congr_fun he F
  have h_mem_hyp_2004 : rename i.succAbove F ∈ q := by
    rw [Ideal.mem_comap]
    rw [zmodDef_48] at hmem
    exact hmem
  rw [hqs, Ideal.mem_span_singleton] at h_mem_hyp_2004
  obtain ⟨c, hc⟩ := h_mem_hyp_2004
  have hF0 : rename i.succAbove F ≠ 0 := fun h0 =>
    hF (rename_injective _ Fin.succAbove_right_injective (h0.trans (map_zero _).symm))
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hc
    exact hF0 hc
  have IsPolyCoeffNatDegLePred6 := degreeOf_mul_eq (n := i) h_step_hyp_11700.ne_zero hc0
  rw [← hc] at IsPolyCoeffNatDegLePred6
  have witt_subspace_eq_zero_lem_174 : degreeOf i (rename i.succAbove F) = 0 := by
    rw [degreeOf_eq_sup]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun e he => ?_)
    rw [support_rename_of_injective Fin.succAbove_right_injective, Finset.mem_image] at he
    obtain ⟨e', -, rfl⟩ := he
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨j, hj⟩
    exact Fin.succAbove_ne i j hj
  omega

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem matrix_linear_prop_lem_360 {n : ℕ} {A : Subalgebra k K}
    (hA : IsIdealPrimeSumExistsPred n A) : IsFractionRing A K := by
  have : FaithfulSMul A K :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
  refine IsFractionRing.of_field _ _ fun z => ?_
  obtain ⟨a, s, ha, hs, -, rfl⟩ := hA.2.1 z
  exact ⟨⟨a, ha⟩, ⟨s, hs⟩, rfl⟩

private theorem matrix_linear_eq_lem_10172 {n : ℕ} {A : Subalgebra k K} (hA : IsIdealPrimeSumExistsPred n A)
    (h : HasTrdeg k K n) : Algebra.trdeg k A = n := by
  have := matrix_linear_prop_lem_360 hA
  have : FaithfulSMul A K :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
  have : FaithfulSMul k A :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap k _).injective
  have : Algebra.IsAlgebraic A K :=
    IsLocalization.isAlgebraic K (nonZeroDivisors A)
  obtain ⟨s, hs⟩ := h
  have h1 := hs.cardinalMk_eq_trdeg
  have h2 := trdeg_add_eq k A (A := K)
  have h3 : Algebra.trdeg A K = 0 := trdeg_eq_zero
  rw [h3, add_zero, ← h1] at h2
  simpa using h2

theorem matrix_linear_eq_lem_1692 : IdealPrimeStruct72 := by
  intro k K _ _ _ _ n A hY matrix_linear_mem_lem_1702 p hp
  have hfr : IsFractionRing A K := matrix_linear_prop_lem_360 hY
  have hft : Algebra.FiniteType k A := ⟨(Subalgebra.fg_top A).mpr hY.1⟩
  have hle : p.asIdeal.primeCompl ≤ nonZeroDivisors A :=
    p.asIdeal.primeCompl_le_nonZeroDivisors
  set L := Localization.subalgebra.ofField K p.asIdeal.primeCompl hle
  have coeff_ne_zero_of_val_lem : ∀ s : A, s ∉ p.asIdeal → (s : K) ≠ 0 := fun s hs h0 =>
    hs (by rw [show s = 0 from Subtype.ext h0]; exact p.asIdeal.zero_mem)
  have h_mem_hyp_3774 : ∀ x : K, x ∈ L ↔ x ∈ IsIdealAbsPrimeExistsPred A p := by
    intro x
    change (∃ (a s : A) (_ : s ∈ p.asIdeal.primeCompl),
      x = algebraMap A K a * (algebraMap A K s)⁻¹) ↔ _
    constructor
    · rintro ⟨a, s, hs, rfl⟩
      refine ⟨s, hs, ?_⟩
      change (s : K) * ((a : K) * (s : K)⁻¹) ∈ A
      rw [mul_left_comm, mul_inv_cancel₀ (coeff_ne_zero_of_val_lem s hs), mul_one]
      exact a.2
    · rintro ⟨s, hs, hsx⟩
      refine ⟨⟨_, hsx⟩, s, hs, ?_⟩
      change x = (s : K) * x * (s : K)⁻¹
      rw [mul_comm (s : K) x, mul_assoc, mul_inv_cancel₀ (coeff_ne_zero_of_val_lem s hs), mul_one]
  have := hY.2.2.1 p
  have hreg : IsRegularLocalRing L :=
    IsRegularLocalRing.of_ringEquiv
      (IsLocalization.algEquiv p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal) L).toRingEquiv
  have hdim : ringKrullDim L = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal L, hp]
    rfl
  have submodule_le_lem_172 : ¬ IsField L := fun h => by
    let := h.toField
    rw [ringKrullDim_eq_zero_of_field L] at hdim
    exact zero_ne_one hdim
  have h_finrank_hyp_24 : Module.finrank (IsLocalRing.ResidueField L) (IsLocalRing.CotangentSpace L) = 1 := by
    have := (IsRegularLocalRing.iff_finrank_cotangentSpace L).mp hreg
    rw [hdim] at this
    exact_mod_cast this
  have zmodDef_48 : ValuationRing L := ((IsDiscreteValuationRing.TFAE L submodule_le_lem_172).out 2 6).mpr h_finrank_hyp_24
  have matrix_eq_of_mvpoly_poly_lem_14 : ∀ x : K, x ∈ L.toSubring ∨ x⁻¹ ∈ L.toSubring := fun x => by
    rcases ValuationRing.isInteger_or_isInteger L x with ⟨y, hy⟩ | ⟨y, hy⟩
    · left
      rw [← hy]
      exact y.2
    · right
      rw [← hy]
      exact y.2
  set O := ValuationSubring.ofSubring L.toSubring matrix_eq_of_mvpoly_poly_lem_14
  have h_step_hyp_55358 : ∀ x : K, x ∈ O ↔ x ∈ IsIdealAbsPrimeExistsPred A p := h_mem_hyp_3774
  have hA : ∀ a : A, (a : K) ∈ O := fun a =>
    (h_step_hyp_55358 _).mpr ⟨1, p.asIdeal.primeCompl.one_mem, by simp⟩
  obtain ⟨z, hz⟩ :=
    mvpoly_poly_ne_zero_of_ideal_prime_lem k A n (matrix_linear_eq_lem_10172 hY matrix_linear_mem_lem_1702) p.asIdeal hp
  refine ⟨O, ⟨fun a => hA (algebraMap k A a), fun htop => ?_, fun j => (z j : K),
    fun j => hA (z j), fun P hP => ?_⟩, Set.ext h_step_hyp_55358⟩
  · obtain ⟨t, htp, matrix_linear_exists_lem_1318⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (p.asIdeal.ne_bot_of_height_eq_one hp)
    have h_ne_zero_hyp_1770 : (t : K) ≠ 0 := fun h => matrix_linear_exists_lem_1318 (Subtype.ext h)
    have hmem : (t : K)⁻¹ ∈ O := by
      rw [htop]
      exact ValuationSubring.mem_top _
    obtain ⟨s, hs, hst⟩ := (h_step_hyp_55358 _).mp hmem
    apply hs
    have hs' : s = ⟨_, hst⟩ * t := Subtype.ext (by
      change (s : K) = (s : K) * (t : K)⁻¹ * t
      rw [mul_assoc, inv_mul_cancel₀ h_ne_zero_hyp_1770, mul_one])
    rw [hs']
    exact p.asIdeal.mul_mem_left _ htp
  · set w := aeval z P
    have hw := hz P hP
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : aeval (fun j => (z j : K)) P = (w : K) :=
      (DFunLike.congr_fun (MvPolynomial.comp_aeval (R := k) z A.val) P).symm
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
    have hw0 := coeff_ne_zero_of_val_lem w hw
    have hinv : (w : K)⁻¹ ∈ O :=
      (h_step_hyp_55358 _).mpr ⟨w, hw, by rw [mul_inv_cancel₀ hw0]; exact one_mem _⟩
    exact (O.valuation_eq_one_iff ⟨_, hA w⟩).mp
      (isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hw0)⟩)

end Arithmetic2.V.SchemeSetting
