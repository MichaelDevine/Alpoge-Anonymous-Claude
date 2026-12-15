module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs1094
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace PolynomialRingsNs1094
variable (T : PolynomialRingsNs1094 ρ)

private theorem polynomial_rings_eq_lem_5064 {R : Type} [CommRing R] [Algebra k R] {P : T.ArtinGaloisNs1088 R} {j : Fin (r + 1)}
    {x y : Fin (r + 1) → R} (hx : T.ArtinGaloisNs1958 P j x) (hy : T.ArtinGaloisNs1958 P j y) : x = y := by
  have h := T.prop_fld_2234 hx hy
  rwa [(T.matrix_linear_iff_lem_538 hx).1, one_smul] at h

private theorem polynomial_rings_eq_lem_2088 {R S S' : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    [CommRing S'] [Algebra k S'] (f : R →ₐ[k] S) (g : S →ₐ[k] S') {P : T.ArtinGaloisNs1088 R} {j : Fin (r + 1)}
    {x : Fin (r + 1) → S} (h : T.ArtinGaloisNs1958 (T.map f P) j x) : T.ArtinGaloisNs1958 (T.map (g.comp f) P) j fun l => g (x l) := by
  rw [← T.map_map]
  exact T.abelian_heights_iff_lem_144 g h

private def IsMvpolyPolyPropPred176 {R : Type} [CommRing R] [Algebra k R] (P : T.ArtinGaloisNs1088 R) (b : Fin (r + 1))
    (q : MvPolynomial (Fin (r + 1)) k) {S : Type} [CommRing S] [Algebra k S] (f : R →ₐ[k] S) : Prop :=
  ∃ x, T.ArtinGaloisNs1958 (T.map f P) b x ∧ IsUnit (aeval x q)

end PolynomialRingsNs1094

private theorem prime_iff_of_ideal_lem_2 {S : Type} [CommRing S] [Algebra k S] (m : Ideal S) [m.IsMaximal] (s : S) :
    IsUnit (IsScalarTower.toAlgHom k S (Localization.AtPrime m) s) ↔ s ∉ m := by
  rw [IsScalarTower.coe_toAlgHom', IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime m) m s]
  rfl

private theorem prime_ne_of_ideal_lem {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (m : Ideal S) [m.IsMaximal] (f : R →ₐ[k] S) (J : Ideal R) (matrix_eq_zero_lem_168 : ∀ a ∈ J, f a ∈ m) :
    J.map ((IsScalarTower.toAlgHom k S (Localization.AtPrime m)).comp f) ≠ ⊤ := by
  intro h
  have hle : J.map ((IsScalarTower.toAlgHom k S (Localization.AtPrime m)).comp f) ≤
      IsLocalRing.maximalIdeal (Localization.AtPrime m) := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, AlgHom.comp_apply,
      prime_iff_of_ideal_lem_2 (k := k) m]
    exact not_not.2 (matrix_eq_zero_lem_168 a ha)
  rw [h, top_le_iff] at hle
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top hle

private theorem polynomial_rings_eq_lem_3990 {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (a : R)
    (f : R →ₐ[k] S) (ha : IsUnit (f a)) :
    ∃ g : Localization.Away a →ₐ[k] S, g.comp (IsScalarTower.toAlgHom k R (Localization.Away a)) = f := by
  refine ⟨IsLocalization.liftAlgHom (M := Submonoid.powers a) (f := f) ?_, ?_⟩
  · rintro ⟨y, hy⟩
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 hy
    simpa using ha.pow n
  · refine AlgHom.ext fun x => ?_
    simp [IsLocalization.lift_eq]

private theorem polynomial_rings_iff_lem_518 {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] {a : R}
    {z : Localization.Away a} {d r' : R} (hd : d ∈ Submonoid.powers a)
    (hz : z * algebraMap R (Localization.Away a) d = algebraMap R (Localization.Away a) r')
    (g : Localization.Away a →ₐ[k] S) :
    IsUnit (g z) ↔ IsUnit (g (algebraMap R (Localization.Away a) r')) := by
  have hu : IsUnit (g (algebraMap R (Localization.Away a) d)) :=
    (IsLocalization.map_units (Localization.Away a) (⟨d, hd⟩ : Submonoid.powers a)).map g
  rw [← hz, map_mul, IsUnit.mul_iff]
  exact ⟨fun h => ⟨h, hu⟩, fun h => h.1⟩

theorem PolynomialRingsNs1094.IdealMvpolyPolyStruct (T : PolynomialRingsNs1094 ρ) {R : Type} [CommRing R] [Algebra k R]
    (P : T.ArtinGaloisNs1088 R) (b : Fin (r + 1)) (q : MvPolynomial (Fin (r + 1)) k) :
    ∃ I : Ideal R, ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S),
      (∃ x, T.ArtinGaloisNs1958 (T.map f P) b x ∧ IsUnit (aeval x q)) ↔ I.map f = ⊤ := by
  obtain ⟨h_eq_hyp_2410, h_le_hyp_2164⟩ := T.isOpen P b
  refine ⟨Ideal.span {a | ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S), IsUnit (f a) →
    T.IsMvpolyPolyPropPred176 P b q f}, fun S _ _ f => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨x, hx, hxq⟩
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ coeff_ne_zero_of_val_lem
    have h_step_hyp_3558 : h_eq_hyp_2410.map f = ⊤ := (h_le_hyp_2164 S f).1 ⟨x, hx⟩
    obtain ⟨a₀, ha₀, h_measurable_hyp_4⟩ : ∃ a₀ ∈ h_eq_hyp_2410, f a₀ ∉ m := by
      by_contra! H
      have h_le_hyp_14936 : h_eq_hyp_2410.map f ≤ m := Ideal.map_le_iff_le_comap.2 fun a ha => H a ha
      rw [h_step_hyp_3558, top_le_iff] at h_le_hyp_14936
      exact hm.ne_top h_le_hyp_14936
    have hf₀ : IsUnit (IsScalarTower.toAlgHom k R (Localization.Away a₀) a₀) :=
      IsLocalization.Away.algebraMap_isUnit a₀
    obtain ⟨x₀, hx₀⟩ := (h_le_hyp_2164 _ (IsScalarTower.toAlgHom k R (Localization.Away a₀))).2
      (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ ha₀) hf₀)
    obtain ⟨⟨r₀, d, hd⟩, hz⟩ := IsLocalization.surj (Submonoid.powers a₀) (aeval x₀ q)
    have key : ∀ (S' : Type) [CommRing S'] [Algebra k S'] (f' : R →ₐ[k] S')
        (h : Localization.Away a₀ →ₐ[k] S'), h.comp (IsScalarTower.toAlgHom k R (Localization.Away a₀)) = f' →
        T.ArtinGaloisNs1958 (T.map f' P) b (fun l => h (x₀ l)) ∧
          (IsUnit (aeval (fun l => h (x₀ l)) q) ↔ IsUnit (f' r₀)) := by
      intro S' _ _ f' h hh
      subst hh
      refine ⟨T.polynomial_rings_eq_lem_2088 _ h hx₀, ?_⟩
      rw [← comp_aeval_apply]
      exact polynomial_rings_iff_lem_518 hd hz h
    have h_step_hyp_58940 : a₀ * r₀ ∈ {a | ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S), IsUnit (f a) →
        T.IsMvpolyPolyPropPred176 P b q f} := by
      intro S' _ _ f' hu
      rw [map_mul, IsUnit.mul_iff] at hu
      obtain ⟨h, hh⟩ := polynomial_rings_eq_lem_3990 a₀ f' hu.1
      exact ⟨_, (key S' f' h hh).1, (key S' f' h hh).2.2 hu.2⟩
    haveI := hm
    obtain ⟨h, hh⟩ := polynomial_rings_eq_lem_3990 a₀ ((IsScalarTower.toAlgHom k S (Localization.AtPrime m)).comp f)
      ((prime_iff_of_ideal_lem_2 (k := k) m _).2 h_measurable_hyp_4)
    obtain ⟨hat, hiff⟩ := key _ _ h hh
    have h_step_hyp_61310 := T.polynomial_rings_eq_lem_5064 hat (T.polynomial_rings_eq_lem_2088 f _ hx)
    have hr₀ := hiff.1 (by rw [h_step_hyp_61310, ← comp_aeval_apply]; exact hxq.map _)
    have hmem : f (a₀ * r₀) ∈ m := hle (Ideal.mem_map_of_mem f (Ideal.subset_span h_step_hyp_58940))
    rw [map_mul] at hmem
    exact (hm.isPrime.mem_or_mem hmem).elim h_measurable_hyp_4 ((prime_iff_of_ideal_lem_2 (k := k) m _).1 hr₀)
  · have loc : ∀ (m : Ideal S) [m.IsMaximal],
        T.IsMvpolyPolyPropPred176 P b q ((IsScalarTower.toAlgHom k S (Localization.AtPrime m)).comp f) := by
      intro m hm
      obtain ⟨a, ha, ham⟩ : ∃ a ∈ {a | ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S),
          IsUnit (f a) → T.IsMvpolyPolyPropPred176 P b q f}, f a ∉ m := by
        by_contra! H
        have hle : (Ideal.span {a | ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S),
            IsUnit (f a) → T.IsMvpolyPolyPropPred176 P b q f}).map f ≤ m :=
          Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 fun a ha => H a ha)
        rw [h, top_le_iff] at hle
        exact hm.ne_top hle
      exact ha _ _ ((prime_iff_of_ideal_lem_2 (k := k) m _).2 ham)
    obtain ⟨x, hx⟩ : ∃ x, T.ArtinGaloisNs1958 (T.map f P) b x := by
      refine (h_le_hyp_2164 S f).2 (by_contra fun coeff_ne_zero_of_val_lem => ?_)
      obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ coeff_ne_zero_of_val_lem
      haveI := hm
      obtain ⟨y, hy, -⟩ := loc m
      exact prime_ne_of_ideal_lem m f h_eq_hyp_2410 (fun a ha => hle (Ideal.mem_map_of_mem f ha)) ((h_le_hyp_2164 _ _).1 ⟨y, hy⟩)
    refine ⟨x, hx, by_contra fun h_eq_hyp_2426 => ?_⟩
    obtain ⟨m, hm, hqm⟩ := exists_max_ideal_of_mem_nonunits h_eq_hyp_2426
    haveI := hm
    obtain ⟨y, hy, polynomial_rings_eq_lem_3176⟩ := loc m
    rw [T.polynomial_rings_eq_lem_5064 hy (T.polynomial_rings_eq_lem_2088 f _ hx), ← comp_aeval_apply] at polynomial_rings_eq_lem_3176
    exact (prime_iff_of_ideal_lem_2 (k := k) m _).1 polynomial_rings_eq_lem_3176 hqm

end Corollaries.LogCotangent
