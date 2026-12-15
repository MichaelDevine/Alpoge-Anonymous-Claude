import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace ArtinGaloisFiniteNs

open IsLocalRing Polynomial IntermediateField

variable {M : ArtinGaloisNs80} (Γ : CoreArithmeticNs1128 M)

theorem ideal_val_iff_lem_2 (hC : SurjValStruct2) (f : Γ.V) : Γ.ρ f = 0 ↔ Γ.V.valuation f.1 < 1 :=
  (hC M.K Γ.L Γ.V Γ.ρ ⊤ Γ.combinatorics_graph_eq_lem_462).1 f

theorem ideal_val_iff_lem_14 (hC : SurjValStruct2) (a : M.O) :
    Γ.V.valuation (algebraMap M.O M.K a) < 1 ↔ a ∈ maximalIdeal M.O := by
  rw [← ideal_val_iff_lem_2 Γ hC ⟨_, Γ.base a⟩, Γ.const, map_eq_zero_iff _ (algebraMap M.PolynomialRingsStruct14 Γ.L).injective,
    residue_eq_zero_iff]

theorem artin_galois_iff_lem_628 (hC : SurjValStruct2) (a : M.F) :
    algebraMap M.F M.K a ∈ Γ.V ↔ a ∈ (algebraMap M.O M.F).range := by
  constructor
  · intro ha
    rcases ValuationRing.isInteger_or_isInteger M.O a with h | h
    · obtain ⟨b, hb⟩ := h
      exact ⟨b, hb⟩
    · obtain ⟨b, hb⟩ := h
      by_cases hu : IsUnit b
      · refine ⟨(hu.unit⁻¹ : M.Oˣ), ?_⟩
        have hb' : algebraMap M.O M.F b = a⁻¹ := hb
        rw [← inv_inv a, ← hb', map_units_inv]
        rfl
      · have hm : b ∈ maximalIdeal M.O := hu
        have hlt := (ideal_val_iff_lem_14 Γ hC b).2 hm
        have hb' : algebraMap M.O M.K b = (algebraMap M.F M.K a)⁻¹ := by
          rw [IsScalarTower.algebraMap_apply M.O M.F M.K, show algebraMap M.O M.F b = a⁻¹ from hb,
            map_inv₀]
        by_cases ha0 : a = 0
        · exact ⟨0, by simp [ha0]⟩
        exfalso
        have coeff_ne_zero_of_val_lem : algebraMap M.F M.K a ≠ 0 := by simpa using ha0
        have h1 : Γ.V.valuation (algebraMap M.F M.K a) *
            Γ.V.valuation (algebraMap M.O M.K b) = 1 := by
          rw [← map_mul, hb', mul_inv_cancel₀ coeff_ne_zero_of_val_lem, map_one]
        have hle := (Γ.V.valuation_le_one_iff _).2 ha
        have : Γ.V.valuation (algebraMap M.F M.K a) * Γ.V.valuation (algebraMap M.O M.K b) < 1 :=
          lt_of_le_of_lt (mul_le_of_le_one_left' hle) hlt
        exact absurd h1 (ne_of_lt this)
  · rintro ⟨b, rfl⟩
    rw [← IsScalarTower.algebraMap_apply]
    exact Γ.base b


section ComplexAnalyticNs64

variable {C : Subalgebra M.O M.K} (h_step_hyp_40454 : (C : Set M.K) ⊆ Γ.V)

def IsTensorLiouvilleEqPred10 : C →+* Γ.V where
  toFun c := ⟨c.1, h_step_hyp_40454 c.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def prime_eventually_lem : Ideal C := (maximalIdeal Γ.V).comap (IsTensorLiouvilleEqPred10 Γ h_step_hyp_40454)

instance : (prime_eventually_lem Γ h_step_hyp_40454).IsPrime := Ideal.comap_isPrime _ _

theorem ideal_norm_iff_lem_8 (c : C) : c ∈ prime_eventually_lem Γ h_step_hyp_40454 ↔ Γ.V.valuation c.1 < 1 :=
  Γ.V.valuation_lt_one_iff (IsTensorLiouvilleEqPred10 Γ h_step_hyp_40454 c)

theorem artin_galois_iff_lem_110 (hC : SurjValStruct2) (c : C) :
    Γ.ρ (IsTensorLiouvilleEqPred10 Γ h_step_hyp_40454 c) = 0 ↔ c ∈ prime_eventually_lem Γ h_step_hyp_40454 := by
  rw [ideal_val_iff_lem_2 Γ hC, ideal_norm_iff_lem_8]
  rfl

theorem artin_galois_eq_lem_7058 {w : M.K} (hw : w ∈ C) (z : Γ.V) (hz : z.1 = w) (g : M.O[X]) :
    Γ.ρ (IsTensorLiouvilleEqPred10 Γ h_step_hyp_40454 (aeval (⟨w, hw⟩ : C) g)) = aeval (Γ.ρ z) (g.map (residue M.O)) := by
  have h := Polynomial.ringHom_ext
    (f := (Γ.ρ.comp (IsTensorLiouvilleEqPred10 Γ h_step_hyp_40454)).comp (aeval (⟨w, hw⟩ : C)).toRingHom)
    (g := (aeval (Γ.ρ z)).toRingHom.comp (mapRingHom (residue M.O))) (fun a => ?_) ?_
  · exact DFunLike.congr_fun h g
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C,
      coe_mapRingHom, map_C]
    exact Γ.const a
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X,
      coe_mapRingHom, map_X]
    exact congrArg Γ.ρ (Subtype.ext hz.symm)

theorem artin_galois_prop_lem_2800 (hC : SurjValStruct2) (s : (prime_eventually_lem Γ h_step_hyp_40454).primeCompl) :
    IsUnit ((Γ.ρ.comp (IsTensorLiouvilleEqPred10 Γ h_step_hyp_40454)) s) :=
  isUnit_iff_ne_zero.2 fun h => s.2 ((artin_galois_iff_lem_110 Γ h_step_hyp_40454 hC s).1 h)

def zmodZmodDef (hC : SurjValStruct2) : Localization.AtPrime (prime_eventually_lem Γ h_step_hyp_40454) →+* Γ.L :=
  IsLocalization.lift (M := (prime_eventually_lem Γ h_step_hyp_40454).primeCompl) (artin_galois_prop_lem_2800 Γ h_step_hyp_40454 hC)

theorem artin_galois_eq_lem_9744 (hC : SurjValStruct2) (c : C) (s : (prime_eventually_lem Γ h_step_hyp_40454).primeCompl) :
    Γ.ρ (IsTensorLiouvilleEqPred10 Γ h_step_hyp_40454 c) =
      Γ.ρ (IsTensorLiouvilleEqPred10 Γ h_step_hyp_40454 s) * zmodZmodDef Γ h_step_hyp_40454 hC (IsLocalization.mk' _ c s) := by
  unfold zmodZmodDef
  exact (IsLocalization.lift_mk'_spec (S := Localization.AtPrime (prime_eventually_lem Γ h_step_hyp_40454))
    (artin_galois_prop_lem_2800 Γ h_step_hyp_40454 hC) c _ s).1 rfl

theorem artin_galois_eq_lem_2276 (hC : SurjValStruct2) : IsLocalHom (zmodZmodDef Γ h_step_hyp_40454 hC) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective (prime_eventually_lem Γ h_step_hyp_40454).primeCompl x
  dsimp only at hx
  rw [IsLocalization.AtPrime.isUnit_mk'_iff]
  intro hc
  have h := artin_galois_eq_lem_9744 Γ h_step_hyp_40454 hC c s
  rw [(artin_galois_iff_lem_110 Γ h_step_hyp_40454 hC c).2 hc] at h
  have hs : Γ.ρ (IsTensorLiouvilleEqPred10 Γ h_step_hyp_40454 s) ≠ 0 := fun h0 => s.2 ((artin_galois_iff_lem_110 Γ h_step_hyp_40454 hC s).1 h0)
  exact hx.ne_zero ((mul_eq_zero.1 h.symm).resolve_left hs)

def tensor_liouville_le_lem_2 (hC : SurjValStruct2) : (prime_eventually_lem Γ h_step_hyp_40454).ResidueField →+* Γ.L :=
  haveI := artin_galois_eq_lem_2276 Γ h_step_hyp_40454 hC
  IsLocalRing.ResidueField.lift (zmodZmodDef Γ h_step_hyp_40454 hC)

theorem artin_galois_eq_of_prime_lem_140 (hC : SurjValStruct2) (x : Localization.AtPrime (prime_eventually_lem Γ h_step_hyp_40454)) :
    tensor_liouville_le_lem_2 Γ h_step_hyp_40454 hC (residue _ x) = zmodZmodDef Γ h_step_hyp_40454 hC x := by
  have := artin_galois_eq_lem_2276 Γ h_step_hyp_40454 hC
  exact IsLocalRing.ResidueField.lift_residue_apply _ _

theorem surj_eq_lem_28 (hC : SurjValStruct2)
    (hloc : ∀ f ∈ Γ.V, ∃ s ∈ C, Γ.V.valuation s = 1 ∧ s * f ∈ C) :
    Function.Surjective (tensor_liouville_le_lem_2 Γ h_step_hyp_40454 hC) := by
  intro y
  obtain ⟨f, rfl⟩ := Γ.combinatorics_graph_eq_lem_462 y
  obtain ⟨s, hs, core_arithmetic_eq_lem_15176, polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩ := hloc f.1 f.2
  have mvpoly_poly_submodule_exists_lem_6 : (⟨s, hs⟩ : C) ∈ (prime_eventually_lem Γ h_step_hyp_40454).primeCompl := by
    show ¬ _ ∈ prime_eventually_lem Γ h_step_hyp_40454
    rw [ideal_norm_iff_lem_8]
    simp [core_arithmetic_eq_lem_15176]
  refine ⟨residue _ (IsLocalization.mk' _ (⟨s * f.1, polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩ : C) ⟨⟨s, hs⟩, mvpoly_poly_submodule_exists_lem_6⟩), ?_⟩
  rw [artin_galois_eq_of_prime_lem_140]
  have h := artin_galois_eq_lem_9744 Γ h_step_hyp_40454 hC ⟨s * f.1, polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩ ⟨⟨s, hs⟩, mvpoly_poly_submodule_exists_lem_6⟩
  have h2 : IsTensorLiouvilleEqPred10 Γ h_step_hyp_40454 ⟨s * f.1, polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩ = IsTensorLiouvilleEqPred10 Γ h_step_hyp_40454 ⟨s, hs⟩ * f := rfl
  have hs0 : Γ.ρ (IsTensorLiouvilleEqPred10 Γ h_step_hyp_40454 ⟨s, hs⟩) ≠ 0 := fun h0 => mvpoly_poly_submodule_exists_lem_6 ((artin_galois_iff_lem_110 Γ h_step_hyp_40454 hC _).1 h0)
  rw [h2, map_mul] at h
  exact (mul_left_cancel₀ hs0 h).symm

end ComplexAnalyticNs64


section Finite

variable {C : Subalgebra M.O M.K} (h_step_hyp_40454 : (C : Set M.K) ⊆ Γ.V)

theorem artin_galois_mem_lem_1094 {w : M.K} (hw : w ∈ C) (z : Γ.V) (hz : z.1 = w) (g : M.O[X]) :
    Γ.ρ (IsTensorLiouvilleEqPred10 Γ h_step_hyp_40454 (aeval (⟨w, hw⟩ : C) g)) ∈ M.PolynomialRingsStruct14⟮Γ.ρ z⟯ := by
  rw [artin_galois_eq_lem_7058 Γ h_step_hyp_40454 hw z hz]
  exact IntermediateField.algebra_adjoin_le_adjoin M.PolynomialRingsStruct14 _ (aeval_mem_adjoin_singleton M.PolynomialRingsStruct14 _)

set_option maxHeartbeats 800000 in
include h_step_hyp_40454 in
theorem convex_measure_eq_of_measurable_lem (hC : SurjValStruct2) {w : M.K} (hw : w ∈ C)
    (het : (aeval (⟨w, hw⟩ : C) : M.O[X] →ₐ[M.O] C).toRingHom.Etale)
    (hloc : ∀ f ∈ Γ.V, ∃ s ∈ C, Γ.V.valuation s = 1 ∧ s * f ∈ C) (z : Γ.V) (hz : z.1 = w) :
    FiniteDimensional M.PolynomialRingsStruct14⟮Γ.ρ z⟯ Γ.L := by
  classical
  let : Algebra M.O[X] C := (aeval (⟨w, hw⟩ : C)).toRingHom.toAlgebra
  have : Algebra.Etale M.O[X] C := het
  let q := prime_eventually_lem Γ h_step_hyp_40454
  let p' := q.under M.O[X]
  let := Localization.AtPrime.algebraOfLiesOver p' q
  have hfin : Module.Finite p'.ResidueField q.ResidueField := inferInstance
  have mvpoly_poly_log_height_exists_lem_14 : ∀ g : M.O[X], tensor_liouville_le_lem_2 Γ h_step_hyp_40454 hC (algebraMap M.O[X] q.ResidueField g) ∈ M.PolynomialRingsStruct14⟮Γ.ρ z⟯ := by
    intro g
    change tensor_liouville_le_lem_2 Γ h_step_hyp_40454 hC (residue _ (algebraMap C (Localization.AtPrime q)
      (aeval (⟨w, hw⟩ : C) g))) ∈ _
    rw [artin_galois_eq_of_prime_lem_140]
    unfold zmodZmodDef
    rw [IsLocalization.lift_eq]
    exact artin_galois_mem_lem_1094 Γ h_step_hyp_40454 hw z hz g
  have hg' : ∀ g : M.O[X], tensor_liouville_le_lem_2 Γ h_step_hyp_40454 hC (algebraMap p'.ResidueField q.ResidueField
      (residue _ (algebraMap M.O[X] (Localization.AtPrime p') g))) ∈ M.PolynomialRingsStruct14⟮Γ.ρ z⟯ := by
    intro g
    have e : residue (Localization.AtPrime p') (algebraMap M.O[X] _ g) =
      algebraMap M.O[X] p'.ResidueField g := rfl
    rw [e, ← IsScalarTower.algebraMap_apply]
    exact mvpoly_poly_log_height_exists_lem_14 g
  have hbase : ∀ a : p'.ResidueField,
      tensor_liouville_le_lem_2 Γ h_step_hyp_40454 hC (algebraMap p'.ResidueField q.ResidueField a) ∈ M.PolynomialRingsStruct14⟮Γ.ρ z⟯ := by
    intro a
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective a
    obtain ⟨⟨g, s⟩, rfl⟩ := IsLocalization.mk'_surjective p'.primeCompl x
    dsimp only
    have hspec := IsLocalization.mk'_spec (Localization.AtPrime p') g s
    have hs : residue (Localization.AtPrime p') (algebraMap M.O[X] _ (s : M.O[X])) ≠ 0 := by
      rw [Ne, residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
      exact IsLocalization.map_units _ s
    have heq : residue _ (IsLocalization.mk' (Localization.AtPrime p') g s) =
        residue _ (algebraMap M.O[X] (Localization.AtPrime p') g) /
          residue _ (algebraMap M.O[X] (Localization.AtPrime p') (s : M.O[X])) := by
      rw [eq_div_iff hs, ← map_mul, hspec]
    rw [heq, map_div₀, map_div₀]
    exact div_mem (hg' g) (hg' s)
  obtain ⟨T, hT⟩ := hfin.fg_top
  refine Module.Finite.of_fg_top ⟨T.image (tensor_liouville_le_lem_2 Γ h_step_hyp_40454 hC), ?_⟩
  rw [eq_top_iff]
  rintro y -
  obtain ⟨r, rfl⟩ := surj_eq_lem_28 Γ h_step_hyp_40454 hC hloc y
  have hr : r ∈ Submodule.span p'.ResidueField (T : Set q.ResidueField) := hT ▸ Submodule.mem_top
  induction hr using Submodule.span_induction with
  | mem x hx =>
    apply Submodule.subset_span
    rw [Finset.coe_image]
    exact ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    have e : tensor_liouville_le_lem_2 Γ h_step_hyp_40454 hC (a • x) =
        tensor_liouville_le_lem_2 Γ h_step_hyp_40454 hC (algebraMap p'.ResidueField q.ResidueField a) * tensor_liouville_le_lem_2 Γ h_step_hyp_40454 hC x := by
      rw [← map_mul, ← Algebra.smul_def a x]
    rw [e]
    exact Submodule.smul_mem _ (⟨_, hbase a⟩ : M.PolynomialRingsStruct14⟮Γ.ρ z⟯) hx

end Finite

section Gen

variable {C : Subalgebra M.O M.K} (h_step_hyp_40454 : (C : Set M.K) ⊆ Γ.V)

include h_step_hyp_40454 in
theorem mvpoly_poly_val_iff_lem (hC : SurjValStruct2) {w : M.K} (hw : w ∈ C) (z : Γ.V) (hz : z.1 = w)
    (ht : Transcendental M.PolynomialRingsStruct14 (Γ.ρ z)) {π : M.O} (hπ : Irreducible π) (g : M.O[X]) :
    Γ.V.valuation (aeval (⟨w, hw⟩ : C) g).1 < 1 ↔ g ∈ Ideal.span {Polynomial.C π} := by
  rw [← ideal_norm_iff_lem_8 Γ h_step_hyp_40454, ← artin_galois_iff_lem_110 Γ h_step_hyp_40454 hC, artin_galois_eq_lem_7058 Γ h_step_hyp_40454 hw z hz,
    Ideal.mem_span_singleton, Polynomial.C_dvd_iff_dvd_coeff]
  have hm := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ
  constructor
  · intro h n
    have h0 : g.map (residue M.O) = 0 := (transcendental_iff.1 ht) _ h
    have := congrArg (fun p => Polynomial.coeff p n) h0
    simp only [coeff_map, coeff_zero, residue_eq_zero_iff, hm] at this
    exact Ideal.mem_span_singleton.1 this
  · intro h
    have h0 : g.map (residue M.O) = 0 := by
      ext n
      rw [coeff_map, coeff_zero, residue_eq_zero_iff, hm]
      exact Ideal.mem_span_singleton.2 (h n)
    rw [h0, map_zero]

include h_step_hyp_40454 in
theorem ideal_prime_eq_of_irred_lem (hC : SurjValStruct2) {w : M.K} (hw : w ∈ C)
    (het : (aeval (⟨w, hw⟩ : C) : M.O[X] →ₐ[M.O] C).toRingHom.Etale) (z : Γ.V) (hz : z.1 = w)
    (ht : Transcendental M.PolynomialRingsStruct14 (Γ.ρ z)) {π : M.O} (hπ : Irreducible π) :
    maximalIdeal (Localization.AtPrime (prime_eventually_lem Γ h_step_hyp_40454)) =
      Ideal.span {algebraMap C (Localization.AtPrime (prime_eventually_lem Γ h_step_hyp_40454)) (algebraMap M.O C π)} := by
  let : Algebra M.O[X] C := (aeval (⟨w, hw⟩ : C)).toRingHom.toAlgebra
  have : Algebra.Etale M.O[X] C := het
  let q := prime_eventually_lem Γ h_step_hyp_40454
  let p' := q.under M.O[X]
  let := Localization.AtPrime.algebraOfLiesOver p' q
  have hu : Algebra.IsUnramifiedAt M.O[X] q := inferInstance
  have h := ((Algebra.isUnramifiedAt_iff_map_eq M.O[X] p' q).1 hu).2
  have hp' : p' = Ideal.span {Polynomial.C π} := by
    ext g
    rw [← mvpoly_poly_val_iff_lem Γ h_step_hyp_40454 hC hw z hz ht hπ g, ← ideal_norm_iff_lem_8 Γ h_step_hyp_40454]
    rfl
  rw [← h, hp', Ideal.map_span, Set.image_singleton, IsScalarTower.algebraMap_apply M.O[X] C]
  congr 3
  exact aeval_C _ _

end Gen


section Local

variable {C : Subalgebra M.O M.K} (h_step_hyp_40454 : (C : Set M.K) ⊆ Γ.V)

theorem val_eq_lem_402 (s : (prime_eventually_lem Γ h_step_hyp_40454).primeCompl) : Γ.V.valuation (s : C).1 = 1 :=
  le_antisymm ((Γ.V.valuation_le_one_iff _).2 (h_step_hyp_40454 (s : C).2))
    (not_lt.1 fun h => s.2 ((ideal_norm_iff_lem_8 Γ h_step_hyp_40454 _).2 h))

theorem artin_galois_eq_lem_3938 (s : (prime_eventually_lem Γ h_step_hyp_40454).primeCompl) : IsUnit (algebraMap C M.K s) := by
  refine isUnit_iff_ne_zero.2 fun h => ?_
  have := val_eq_lem_402 Γ h_step_hyp_40454 s
  rw [show (s : C).1 = 0 from h, map_zero] at this
  exact zero_ne_one this

def IsCoreArithmeticEqPred10 : Localization.AtPrime (prime_eventually_lem Γ h_step_hyp_40454) →+* M.K :=
  IsLocalization.lift (M := (prime_eventually_lem Γ h_step_hyp_40454).primeCompl) (artin_galois_eq_lem_3938 Γ h_step_hyp_40454)

theorem artin_galois_eq_lem_8782 (c : C) (s : (prime_eventually_lem Γ h_step_hyp_40454).primeCompl) :
    IsCoreArithmeticEqPred10 Γ h_step_hyp_40454 (IsLocalization.mk' _ c s) * (s : C).1 = c.1 := by
  unfold IsCoreArithmeticEqPred10
  have := (IsLocalization.lift_mk'_spec (S := Localization.AtPrime (prime_eventually_lem Γ h_step_hyp_40454))
    (artin_galois_eq_lem_3938 Γ h_step_hyp_40454) c _ s).1 rfl
  rw [mul_comm]
  exact this.symm

theorem prime_val_le_lem (c : C) : IsCoreArithmeticEqPred10 Γ h_step_hyp_40454 (algebraMap C _ c) = algebraMap C M.K c :=
  IsLocalization.lift_eq _ _

theorem val_le_of_prime_lem_2 (x : Localization.AtPrime (prime_eventually_lem Γ h_step_hyp_40454)) : Γ.V.valuation (IsCoreArithmeticEqPred10 Γ h_step_hyp_40454 x) ≤ 1 := by
  obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective (prime_eventually_lem Γ h_step_hyp_40454).primeCompl x
  dsimp only
  have h := congrArg Γ.V.valuation (artin_galois_eq_lem_8782 Γ h_step_hyp_40454 c s)
  rw [map_mul, val_eq_lem_402, mul_one] at h
  rw [h]
  exact (Γ.V.valuation_le_one_iff _).2 (h_step_hyp_40454 c.2)

theorem val_lt_of_prime_lem_6 (x : Localization.AtPrime (prime_eventually_lem Γ h_step_hyp_40454)) (hx : ¬ IsUnit x) :
    Γ.V.valuation (IsCoreArithmeticEqPred10 Γ h_step_hyp_40454 x) < 1 := by
  obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective (prime_eventually_lem Γ h_step_hyp_40454).primeCompl x
  dsimp only at hx ⊢
  rw [IsLocalization.AtPrime.isUnit_mk'_iff] at hx
  have h := congrArg Γ.V.valuation (artin_galois_eq_lem_8782 Γ h_step_hyp_40454 c s)
  rw [map_mul, val_eq_lem_402, mul_one] at h
  rw [h]
  exact (ideal_norm_iff_lem_8 Γ h_step_hyp_40454 c).1 (not_not.1 hx)

theorem artin_galois_exists_of_prime_lem_6 [IsFractionRing C M.K] [ValuationRing (Localization.AtPrime (prime_eventually_lem Γ h_step_hyp_40454))]
    (f : M.K) (hf : f ∈ Γ.V) : ∃ x, IsCoreArithmeticEqPred10 Γ h_step_hyp_40454 x = f := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C) f
  have polynomial_rings_eq_lem_496 : algebraMap C M.K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  obtain ⟨c, hc | hc⟩ := ValuationRing.cond (algebraMap C (Localization.AtPrime (prime_eventually_lem Γ h_step_hyp_40454)) a)
    (algebraMap C _ b)
  · have h1 := congrArg (IsCoreArithmeticEqPred10 Γ h_step_hyp_40454) hc
    rw [map_mul, prime_val_le_lem, prime_val_le_lem] at h1
    have ha : algebraMap C M.K a ≠ 0 := by
      rintro h
      exact polynomial_rings_eq_lem_496 (by rw [← h1]; exact mul_eq_zero_of_left h _)
    have hc0 : IsCoreArithmeticEqPred10 Γ h_step_hyp_40454 c ≠ 0 := by
      rintro h
      exact polynomial_rings_eq_lem_496 (by rw [← h1]; exact mul_eq_zero_of_right _ h)
    by_cases hu : IsUnit c
    · refine ⟨((hu.unit⁻¹ : (Localization.AtPrime (prime_eventually_lem Γ h_step_hyp_40454))ˣ) : _), ?_⟩
      rw [map_units_inv, IsUnit.unit_spec, ← h1]
      field_simp
    · exfalso
      have hlt := val_lt_of_prime_lem_6 Γ h_step_hyp_40454 c hu
      have mvpoly_poly_tot_deg_le_lem_206 : (algebraMap C M.K a / algebraMap C M.K b) * IsCoreArithmeticEqPred10 Γ h_step_hyp_40454 c = 1 := by
        rw [← h1]
        field_simp
      have := congrArg Γ.V.valuation mvpoly_poly_tot_deg_le_lem_206
      rw [map_mul, map_one] at this
      have hle := (Γ.V.valuation_le_one_iff _).2 hf
      exact absurd this (ne_of_lt (lt_of_le_of_lt (mul_le_of_le_one_left' hle) hlt))
  · have h1 := congrArg (IsCoreArithmeticEqPred10 Γ h_step_hyp_40454) hc
    rw [map_mul, prime_val_le_lem, prime_val_le_lem] at h1
    exact ⟨c, by rw [← h1]; field_simp⟩

end Local


theorem irred_exists_lem_8 {a : M.O} (ha : a ≠ 0) : algebraMap M.O M.K a ≠ 0 := by
  rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
  exact (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).2 ha)

theorem core_arithmetic_eq_lem_24 (hC : SurjValStruct2) (h_det_le_hyp : SchemesCurvesStruct192) {c : Subalgebra M.O M.K × M.K}
    (hc : c ∈ M.artin_galois_iff_of_mvpoly_poly_lem_72) (h_mem_hyp_452 : (c.1 : Set M.K) ⊆ Γ.V) (z : Γ.V) (hz : z.1 = c.2)
    (ht : Transcendental M.PolynomialRingsStruct14 (Γ.ρ z)) {π : M.O} (hπ : Irreducible π) :
    (∀ f ∈ Γ.V, ∃ s ∈ c.1, Γ.V.valuation s = 1 ∧ s * f ∈ c.1) ∧ IsNoetherianRing Γ.V ∧
      ∀ f ∈ Γ.V, Γ.V.valuation f < 1 → ∃ g ∈ Γ.V, f = algebraMap M.O M.K π * g := by
  obtain ⟨hfr, hw, het⟩ := M.atlas.artin_galois_eq_lem_7100 c hc
  have h_step_hyp_18930 : IsNoetherianRing c.1 := (h_det_le_hyp M.O M.K c.1 c.2 (M.atlas.artin_galois_eq_lem_7100 c hc)).1
  let D := Localization.AtPrime (prime_eventually_lem Γ h_mem_hyp_452)
  have : IsNoetherianRing D :=
    IsLocalization.isNoetherianRing (prime_eventually_lem Γ h_mem_hyp_452).primeCompl D h_step_hyp_18930
  have hmax := ideal_prime_eq_of_irred_lem Γ h_mem_hyp_452 hC hw het z hz ht hπ
  have matrix_linear_exists_lem_1318 : algebraMap c.1 D (algebraMap M.O c.1 π) ≠ 0 := by
    intro h
    have h' := IsLocalization.injective D (Ideal.primeCompl_le_nonZeroDivisors (prime_eventually_lem Γ h_mem_hyp_452))
      (h.trans (map_zero _).symm)
    exact irred_exists_lem_8 hπ.ne_zero (congrArg Subtype.val h')
  have submodule_le_lem_172 : ¬ IsField D := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hmax, Ideal.span_singleton_eq_bot]
    exact matrix_linear_exists_lem_1318
  have : ValuationRing D := ((IsDiscreteValuationRing.TFAE D submodule_le_lem_172).out 5 2).1
    (⟨⟨_, hmax⟩⟩ : (maximalIdeal D).IsPrincipal)
  have hsurj := artin_galois_exists_of_prime_lem_6 Γ h_mem_hyp_452 (C := c.1)
  refine ⟨fun f hf => ?_, ?_, fun f hf hlt => ?_⟩
  · obtain ⟨x, rfl⟩ := hsurj f hf
    obtain ⟨⟨c', s⟩, rfl⟩ := IsLocalization.mk'_surjective (prime_eventually_lem Γ h_mem_hyp_452).primeCompl x
    refine ⟨(s : c.1).1, (s : c.1).2, val_eq_lem_402 Γ h_mem_hyp_452 s, ?_⟩
    dsimp only
    rw [mul_comm, artin_galois_eq_lem_8782]
    exact c'.2
  · let ψ : D →+* Γ.V := (IsCoreArithmeticEqPred10 Γ h_mem_hyp_452).codRestrict Γ.V
      fun x => (Γ.V.valuation_le_one_iff _).1 (val_le_of_prime_lem_2 Γ h_mem_hyp_452 x)
    refine isNoetherianRing_of_surjective D Γ.V ψ fun f => ?_
    obtain ⟨x, hx⟩ := hsurj f.1 f.2
    exact ⟨x, Subtype.ext hx⟩
  · obtain ⟨x, rfl⟩ := hsurj f hf
    have hx : ¬ IsUnit x := by
      intro hu
      have h1 : IsCoreArithmeticEqPred10 Γ h_mem_hyp_452 x * IsCoreArithmeticEqPred10 Γ h_mem_hyp_452 ((hu.unit⁻¹ : Dˣ) : D) = 1 := by
        rw [← map_mul, IsUnit.mul_val_inv, map_one]
      have := congrArg Γ.V.valuation h1
      rw [map_mul, map_one] at this
      exact absurd this
        (ne_of_lt (lt_of_le_of_lt (mul_le_of_le_one_right' (val_le_of_prime_lem_2 Γ h_mem_hyp_452 _)) hlt))
    have hxm : x ∈ maximalIdeal D := (IsLocalRing.mem_maximalIdeal x).2 hx
    rw [hmax, Ideal.mem_span_singleton'] at hxm
    obtain ⟨y, rfl⟩ := hxm
    refine ⟨IsCoreArithmeticEqPred10 Γ h_mem_hyp_452 y, (Γ.V.valuation_le_one_iff _).1 (val_le_of_prime_lem_2 Γ h_mem_hyp_452 y), ?_⟩
    rw [map_mul, prime_val_le_lem, mul_comm, ← IsScalarTower.algebraMap_apply]

theorem schemes_curves_prop_lem_6 (z y : Γ.V) (ht : Transcendental M.PolynomialRingsStruct14 (Γ.ρ z))
    (h1 : FiniteDimensional M.PolynomialRingsStruct14⟮Γ.ρ y⟯ Γ.L) : Transcendental M.PolynomialRingsStruct14 (Γ.ρ y) := by
  intro halg
  have h2 : FiniteDimensional M.PolynomialRingsStruct14 M.PolynomialRingsStruct14⟮Γ.ρ y⟯ :=
    IntermediateField.adjoin.finiteDimensional halg.isIntegral
  have h3 : FiniteDimensional M.PolynomialRingsStruct14 Γ.L := Module.Finite.trans M.PolynomialRingsStruct14⟮Γ.ρ y⟯ Γ.L
  exact ht (Algebra.IsAlgebraic.isAlgebraic (Γ.ρ z))

end ArtinGaloisFiniteNs

theorem ArtinGaloisFiniteNs : IsCoreArithmeticEqPred184 := by
  intro h_det_le_hyp _ hC M Γ
  obtain ⟨c, hc, h_mem_hyp_452, z, hz, ht⟩ := Γ.generic
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  obtain ⟨hloc, h_step_hyp_18930, hmax⟩ := ArtinGaloisFiniteNs.core_arithmetic_eq_lem_24 Γ hC h_det_le_hyp hc h_mem_hyp_452 z hz ht hπ
  obtain ⟨-, hw, het⟩ := M.atlas.artin_galois_eq_lem_7100 c hc
  have h_mem_hyp_1878 : π ∈ IsLocalRing.maximalIdeal M.O := (IsLocalRing.mem_maximalIdeal π).2 hπ.not_isUnit
  have hϖ : Γ.V.valuation (algebraMap M.O M.K π) < 1 := (ArtinGaloisFiniteNs.ideal_val_iff_lem_14 Γ hC π).2 h_mem_hyp_1878
  let ϖ : Γ.V := ⟨_, Γ.base π⟩
  have h_ne_zero_hyp_1776 : ϖ ≠ 0 := fun h => ArtinGaloisFiniteNs.irred_exists_lem_8 hπ.ne_zero (congrArg Subtype.val h)
  have h_supp_subset_hyp_12 : IsLocalRing.maximalIdeal Γ.V = Ideal.span {ϖ} := by
    ext f
    rw [Ideal.mem_span_singleton', ValuationSubring.valuation_lt_one_iff]
    constructor
    · intro h
      obtain ⟨g, hg, he⟩ := hmax f.1 f.2 h
      exact ⟨⟨g, hg⟩, Subtype.ext (by rw [he, mul_comm]; rfl)⟩
    · rintro ⟨g, rfl⟩
      change Γ.V.valuation (g.1 * ϖ.1) < 1
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((Γ.V.valuation_le_one_iff _).2 g.2)) hϖ
  have h_not_hyp_32 : ¬ IsField Γ.V := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, h_supp_subset_hyp_12, Ideal.span_singleton_eq_bot]
    exact h_ne_zero_hyp_1776
  have h_step_hyp_16378 : IsDiscreteValuationRing Γ.V :=
    ((IsDiscreteValuationRing.TFAE Γ.V h_not_hyp_32).out 2 1).1
      (inferInstance : ValuationRing Γ.V)
  have hirr : Irreducible ϖ := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).2 h_supp_subset_hyp_12
  have deriv_coeff_nat_deg_le_lem_6 : ∀ y : Γ.V, y ≠ 0 →
      ∃ n : ℕ, Γ.V.valuation y.1 = Γ.V.valuation (algebraMap M.O M.K π) ^ n := by
    intro y hy
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy hirr
    refine ⟨n, ?_⟩
    have hy' : y.1 = ((u : Γ.V) : M.K) * (algebraMap M.O M.K π) ^ n := by
      rw [hu]
      simp [ϖ]
    rw [hy', map_mul, map_pow, Γ.V.valuation_unit u, one_mul]
  refine ⟨h_step_hyp_16378, ⟨Γ.ρ z, ht, ArtinGaloisFiniteNs.convex_measure_eq_of_measurable_lem Γ h_mem_hyp_452 hC hw het hloc z hz⟩, fun f => ?_,
    ArtinGaloisFiniteNs.artin_galois_iff_lem_628 Γ hC, fun c' hc' h_ne_zero_hyp_1624 => ?_⟩
  · by_cases core_arithmetic_eq_zero_lem_46 : f = 0
    · exact ⟨0, by simp [core_arithmetic_eq_zero_lem_46]⟩
    rcases Γ.V.mem_or_inv_mem f with h | h
    · obtain ⟨n, hn⟩ := deriv_coeff_nat_deg_le_lem_6 ⟨f, h⟩ fun h0 => core_arithmetic_eq_zero_lem_46 (congrArg Subtype.val h0)
      refine ⟨algebraMap M.O M.F π ^ n, ?_⟩
      rw [map_pow, ← IsScalarTower.algebraMap_apply, map_pow]
      exact hn
    · obtain ⟨n, hn⟩ := deriv_coeff_nat_deg_le_lem_6 ⟨f⁻¹, h⟩ fun h0 => core_arithmetic_eq_zero_lem_46 (inv_eq_zero.1 (congrArg Subtype.val h0))
      refine ⟨(algebraMap M.O M.F π ^ n)⁻¹, ?_⟩
      rw [map_inv₀, map_pow, ← IsScalarTower.algebraMap_apply, map_inv₀, map_pow, ← inv_inv f,
        map_inv₀ Γ.V.valuation f⁻¹]
      exact congrArg _ hn
  · obtain ⟨-, hw', h_step_hyp_53846⟩ := M.atlas.artin_galois_eq_lem_7100 c' hc'
    have hsep := M.atlas.separated Γ.V c' hc' c hc h_ne_zero_hyp_1624 h_mem_hyp_452
    have h_step_hyp_32146 : ∀ f ∈ Γ.V, ∃ s ∈ c'.1, Γ.V.valuation s = 1 ∧ s * f ∈ c'.1 := by
      intro f hf
      obtain ⟨t, core_arithmetic_eq_lem_1284, hvt, htf⟩ := hloc f hf
      obtain ⟨s1, hs1, hv1, h_step_hyp_37192⟩ := hsep _ htf
      obtain ⟨s2, det_eq_lem_132, matrix_linear_eq_lem_4296, h_step_hyp_24866⟩ := hsep _ core_arithmetic_eq_lem_1284
      refine ⟨s1 * (s2 * t), c'.1.mul_mem hs1 h_step_hyp_24866, ?_, ?_⟩
      · rw [map_mul, map_mul, hv1, matrix_linear_eq_lem_4296, hvt, one_mul, one_mul]
      · have e : s1 * (s2 * t) * f = s2 * (s1 * (t * f)) := by ring
        rw [e]
        exact c'.1.mul_mem det_eq_lem_132 h_step_hyp_37192
    refine ⟨h_step_hyp_32146, fun y hy => ?_⟩
    exact ArtinGaloisFiniteNs.schemes_curves_prop_lem_6 Γ z y ht (ArtinGaloisFiniteNs.convex_measure_eq_of_measurable_lem Γ h_ne_zero_hyp_1624 hC hw' h_step_hyp_53846 h_step_hyp_32146 y hy)

end Arithmetic2.SmoothCurve
