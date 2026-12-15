module

public import Mathlib

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

private theorem ideal_prime_le_lem_6 (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.HasGoingDown R S] (p : Ideal R) [p.IsPrime] (Q : Ideal S) [Q.IsPrime]
    (hle : p ≤ Ideal.under R Q) :
    ∃ P : Ideal S, P ≤ Q ∧ P.IsPrime ∧ Ideal.under R P = p := by
  rcases eq_or_lt_of_le hle with h | h
  · exact ⟨Q, le_rfl, ‹Q.IsPrime›, h.symm⟩
  · obtain ⟨P, hPQ, hP, hlo⟩ :=
      Algebra.HasGoingDown.exists_ideal_le_liesOver_of_lt (R := R) Q h
    exact ⟨P, hPQ, hP, hlo.over.symm⟩

private theorem ideal_prime_le_lem_14 (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.HasGoingDown R S] (n : ℕ) :
    ∀ (p : LTSeries (PrimeSpectrum R)), p.length = n →
      ∀ (Q : Ideal S), Q.IsPrime → p.last.asIdeal ≤ Ideal.under R Q →
        ∃ q : LTSeries (PrimeSpectrum S), q.length = n ∧ q.last.asIdeal ≤ Q ∧
          Ideal.under R q.last.asIdeal = p.last.asIdeal := by
  induction n with
  | zero =>
      intro p hp Q hQ hle
      have : p.last.asIdeal.IsPrime := p.last.isPrime
      obtain ⟨P, hPQ, hP, h_eq_hyp_5534⟩ := ideal_prime_le_lem_6 R S p.last.asIdeal Q hle
      exact ⟨RelSeries.singleton _ ⟨P, hP⟩, rfl, hPQ, h_eq_hyp_5534⟩
  | succ n ih =>
      intro p hp Q hQ hle
      have : p.last.asIdeal.IsPrime := p.last.isPrime
      obtain ⟨P, hPQ, hP, h_eq_hyp_5534⟩ := ideal_prime_le_lem_6 R S p.last.asIdeal Q hle
      have hlen : p.length ≠ 0 := by omega
      have hlt : p.eraseLast.last < p.last := p.eraseLast_last_rel_last hlen
      have h_ideal_lt_hyp_2 : p.eraseLast.last.asIdeal < p.last.asIdeal :=
        (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hlt
      have hlen' : p.eraseLast.length = n := by
        have := RelSeries.eraseLast_length p
        omega
      have hle' : p.eraseLast.last.asIdeal ≤ Ideal.under R P := by
        rw [h_eq_hyp_5534]
        exact le_of_lt h_ideal_lt_hyp_2
      obtain ⟨q, polynomial_rings_eq_lem_774, norm_le_lem_540, hq3⟩ := ih p.eraseLast hlen' P hP hle'
      have coeff_ne_zero_of_val_lem : q.last.asIdeal ≠ P := by
        intro h
        rw [h, h_eq_hyp_5534] at hq3
        exact (ne_of_lt h_ideal_lt_hyp_2) hq3.symm
      have hrel : q.last < (⟨P, hP⟩ : PrimeSpectrum S) :=
        (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp (lt_of_le_of_ne norm_le_lem_540 coeff_ne_zero_of_val_lem)
      refine ⟨q.snoc ⟨P, hP⟩ hrel, ?_, ?_, ?_⟩
      · rw [RelSeries.snoc_length, polynomial_rings_eq_lem_774]
      · rw [RelSeries.last_snoc]; exact hPQ
      · rw [RelSeries.last_snoc]; exact h_eq_hyp_5534

private theorem schemes_curves_le_lem_38 (R S : Type*) [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    [Algebra.HasGoingDown R S] :
    ringKrullDim R ≤ ringKrullDim S := by
  have key : ∀ p : LTSeries (PrimeSpectrum R), (p.length : WithBot ℕ∞) ≤ ringKrullDim S := by
    intro p
    have hmax : p.last.asIdeal ≤ IsLocalRing.maximalIdeal R :=
      IsLocalRing.le_maximalIdeal p.last.isPrime.ne_top
    have hp : p.last.asIdeal ≤ Ideal.under R (IsLocalRing.maximalIdeal S) := by
      intro x hx
      exact map_nonunit (algebraMap R S) x (hmax hx)
    obtain ⟨q, polynomial_rings_eq_lem_774, -, -⟩ :=
      ideal_prime_le_lem_14 R S p.length p rfl (IsLocalRing.maximalIdeal S)
        inferInstance hp
    calc (p.length : WithBot ℕ∞) = (q.length : WithBot ℕ∞) := by rw [polynomial_rings_eq_lem_774]
      _ ≤ ringKrullDim S := Order.LTSeries.length_le_krullDim q
  exact iSup_le key

private theorem schemes_curves_prop_lem_100 (R S : Type*) [CommRing R]
    [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [IsRegularLocalRing R] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S]
    [Module.Flat R S] :
    IsRegularLocalRing S := by
  have : Algebra.HasGoingDown R S := inferInstance
  have h1 : ringKrullDim R ≤ ringKrullDim S := schemes_curves_le_lem_38 R S
  have hR : ((IsLocalRing.maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R :=
    (isRegularLocalRing_iff R).mp inferInstance
  have hmax : IsLocalRing.maximalIdeal S = (IsLocalRing.maximalIdeal R).map (algebraMap R S) :=
    (Algebra.FormallyUnramified.map_maximalIdeal (R := R) (S := S)).symm
  have h4 : (IsLocalRing.maximalIdeal S).spanFinrank
      ≤ (IsLocalRing.maximalIdeal R).spanFinrank := by
    rw [hmax]
    exact Ideal.spanFinrank_map_le_of_fg _ (IsNoetherian.noetherian _)
  have hh : (IsLocalRing.maximalIdeal S).height
      ≤ ((IsLocalRing.maximalIdeal S).spanFinrank : ℕ∞) :=
    Ideal.height_le_spanFinrank _ (IsLocalRing.maximalIdeal.isMaximal S).ne_top
  have h_val_hyp_138 : ringKrullDim S ≤ ((IsLocalRing.maximalIdeal S).spanFinrank : WithBot ℕ∞) := by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := S)]
    exact_mod_cast hh
  refine (isRegularLocalRing_iff S).mpr (le_antisymm ?_ h_val_hyp_138)
  calc ((IsLocalRing.maximalIdeal S).spanFinrank : WithBot ℕ∞)
      ≤ ((IsLocalRing.maximalIdeal R).spanFinrank : WithBot ℕ∞) := by exact_mod_cast h4
    _ = ringKrullDim R := hR
    _ ≤ ringKrullDim S := h1

theorem prime_prop_of_ideal_lem_12 (P S : Type*) [CommRing P] [CommRing S]
    [Algebra P S] [Algebra.Etale P S] [IsRegularRing P] (q : Ideal S) [q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime q) := by
  set A := Localization.AtPrime q
  have : Algebra.FiniteType P S := inferInstance
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing P S
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing q.primeCompl A inferInstance
  have : Module.Flat P S := inferInstance
  have : Module.Flat S A := IsLocalization.flat A q.primeCompl
  have : Module.Flat P A := Module.Flat.trans P S A
  have : Algebra.FormallyUnramified P S := inferInstance
  have : Algebra.FormallyUnramified S A :=
    Algebra.FormallyUnramified.of_isLocalization q.primeCompl
  have : Algebra.FormallyUnramified P A := Algebra.FormallyUnramified.comp P S A
  have : Algebra.EssFiniteType P S := inferInstance
  have : Algebra.EssFiniteType S A := Algebra.EssFiniteType.of_isLocalization A q.primeCompl
  have : Algebra.EssFiniteType P A := Algebra.EssFiniteType.comp P S A
  set p := q.comap (algebraMap P S)
  have h_ideal_le_hyp_8 : ∀ y : p.primeCompl, IsUnit (algebraMap P A (y : P)) := by
    rintro ⟨y, hy⟩
    have hy' : algebraMap P S y ∈ q.primeCompl := hy
    have h := IsLocalization.map_units A ⟨algebraMap P S y, hy'⟩
    rw [IsScalarTower.algebraMap_apply P S A]
    exact h
  let : Algebra (Localization.AtPrime p) A := (IsLocalization.lift h_ideal_le_hyp_8).toAlgebra
  have : IsScalarTower P (Localization.AtPrime p) A :=
    IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.lift_eq h_ideal_le_hyp_8 x).symm
  have : Module.Flat (Localization.AtPrime p) A :=
    (Module.flat_iff_of_isLocalization (Localization.AtPrime p) p.primeCompl A).mpr ‹_›
  have : Algebra.FormallyUnramified (Localization.AtPrime p) A :=
    Algebra.FormallyUnramified.localization_base (M := p.primeCompl)
  have : Algebra.EssFiniteType (Localization.AtPrime p) A :=
    Algebra.EssFiniteType.of_comp P (Localization.AtPrime p) A
  have : IsLocalHom (algebraMap (Localization.AtPrime p) A) := by
    constructor
    intro r hr
    obtain ⟨⟨x, s⟩, hx⟩ := IsLocalization.surj (M := p.primeCompl) r
    have hxA : algebraMap (Localization.AtPrime p) A r * algebraMap P A (s : P) =
        algebraMap P A x := by
      have h := congrArg (algebraMap (Localization.AtPrime p) A) hx
      rw [map_mul] at h
      rw [IsScalarTower.algebraMap_apply P (Localization.AtPrime p) A (s : P),
        IsScalarTower.algebraMap_apply P (Localization.AtPrime p) A x]
      exact h
    have h2 : IsUnit (algebraMap P A x) := by
      rw [← hxA]
      exact hr.mul (h_ideal_le_hyp_8 s)
    have h3 : IsUnit (algebraMap S A (algebraMap P S x)) := by
      rw [← IsScalarTower.algebraMap_apply P S A]
      exact h2
    have h4 : algebraMap P S x ∈ q.primeCompl :=
      (IsLocalization.AtPrime.isUnit_to_map_iff A q (algebraMap P S x)).mp h3
    have core_arithmetic_eq_lem_23628 : IsUnit (algebraMap P (Localization.AtPrime p) x) :=
      IsLocalization.map_units _ (⟨x, h4⟩ : p.primeCompl)
    rw [← hx] at core_arithmetic_eq_lem_23628
    exact (IsUnit.mul_iff.mp core_arithmetic_eq_lem_23628).1
  exact schemes_curves_prop_lem_100 (Localization.AtPrime p) A

end Arithmetic2.V.SchemeSetting
