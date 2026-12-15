module
public import Proofs.SchemesCurves.CompleteVarietiesSchemesCurves680

@[expose] public section

namespace Arithmetic2.CompleteVarieties
open AlgebraicGeometry CategoryTheory Arithmetic2.V.SchemeSetting

section Scheme
variable {X : Scheme.{0}} [IsIntegral X]

noncomputable def localRing (x : X) : Subring X.functionField := (algebraMap (X.presheaf.stalk x) X.functionField).range

theorem norm_iff_lem_94 {x : X} {f : X.functionField} : f ∈ localRing x ↔ PolynomialRingsNs314 x f := Iff.rfl

theorem inj_eq_lem_484 (x : X) : Function.Injective (algebraMap (X.presheaf.stalk x) X.functionField) :=
  IsFractionRing.injective _ _

theorem schemes_curves_mem_lem_336 (f : X.functionField) : PolynomialRingsNs314 (genericPoint X) f := by
  refine ⟨f, ?_⟩
  change (X.presheaf.stalkSpecializes _).hom f = f
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

theorem schemes_curves_exists_lem_304 {U : X.Opens} {x : X} (hx : x ∈ U) : genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).2 ⟨x, trivial, hx⟩

theorem schemes_curves_mem_lem_404 {x : X} {f : X.functionField} (hf : PolynomialRingsNs314 x f) :
    ∃ U : X.Opens, x ∈ U ∧ ∀ y ∈ U, PolynomialRingsNs314 y f := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨U, hU, s, rfl⟩ := X.presheaf.exists_germ_eq a
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  exact ⟨U, hU, fun y hy => ⟨X.presheaf.germ U y hy s, (Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hy s).trans
    (Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hU s).symm⟩⟩

omit [IsIntegral X] in
theorem ideal_prime_iff_lem_22 {U : X.Opens} (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(X, U)) : hU.fromSpec p ∈ U := by
  rw [← SetLike.mem_coe, ← hU.range_fromSpec]
  exact ⟨p, rfl⟩

theorem ideal_iff_of_prime_lem_6 {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] (p : PrimeSpectrum Γ(X, U))
    (y : X.functionField) : PolynomialRingsNs314 (hU.fromSpec p) y ↔
      ∃ s ∉ p.asIdeal, X.germToFunctionField U s * y ∈ Set.range (X.germToFunctionField U) := by
  have hx : hU.fromSpec p ∈ U := ideal_prime_iff_lem_22 hU p
  let _ : Algebra Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec p, hx⟩
  have : IsLocalization p.asIdeal.primeCompl (X.presheaf.stalk (hU.fromSpec p)) :=
    hU.isLocalization_stalk' p hx
  have hcomp : ∀ f : Γ(X, U), algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField
      (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) f) = X.germToFunctionField U f :=
    fun f ↦ Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hx f
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl z
    refine ⟨s, s.2, a, ?_⟩
    have h := congrArg (algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField)
      (IsLocalization.mk'_spec (X.presheaf.stalk (hU.fromSpec p)) a s)
    rw [map_mul, hcomp, hcomp] at h
    rw [mul_comm, h]
  · rintro ⟨s, hs, a, ha⟩
    let s' : p.asIdeal.primeCompl := ⟨s, hs⟩
    refine ⟨IsLocalization.mk' (X.presheaf.stalk (hU.fromSpec p)) a s', ?_⟩
    have h := congrArg (algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField)
      (IsLocalization.mk'_spec (X.presheaf.stalk (hU.fromSpec p)) a s')
    rw [map_mul, hcomp, hcomp] at h
    have hs0 : X.germToFunctionField U s ≠ 0 := by
      intro h0
      apply hs
      rw [(Scheme.germToFunctionField_injective X U).eq_iff' (map_zero _)] at h0
      rw [h0]
      exact p.asIdeal.zero_mem
    apply mul_right_cancel₀ hs0
    rw [h, ha, mul_comm]

theorem schemes_curves_iff_lem_226 {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] (y : X.functionField) :
    y ∈ Set.range (X.germToFunctionField U) ↔ ∀ x ∈ U, PolynomialRingsNs314 x y := by
  constructor
  · rintro ⟨f, rfl⟩ x hx
    exact ⟨X.presheaf.germ U x hx f,
      Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hx f⟩
  · intro hy
    let I : Ideal Γ(X, U) :=
      { carrier := {a | X.germToFunctionField U a * y ∈ Set.range (X.germToFunctionField U)}
        add_mem' := by
          rintro a c ⟨a', ha⟩ ⟨c', hc⟩
          exact ⟨a' + c', by simp only [map_add, ha, hc, add_mul]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := by
          rintro c a ⟨a', ha⟩
          exact ⟨c * a', by simp only [smul_eq_mul, map_mul, ha, mul_assoc]⟩ }
    have hI : I = ⊤ := by
      by_contra coeff_ne_zero_of_val_lem
      obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I coeff_ne_zero_of_val_lem
      obtain ⟨s, hs, hsy⟩ := (ideal_iff_of_prime_lem_6 hU ⟨m, hm.isPrime⟩ y).1
        (hy _ (ideal_prime_iff_lem_22 hU _))
      exact hs (hIm hsy)
    obtain ⟨c, hc⟩ : (1 : Γ(X, U)) ∈ I := hI ▸ Submodule.mem_top
    exact ⟨c, by simpa using hc⟩

end Scheme

namespace SchemesCurvesPointsNs
variable {k : Type} [Field k] {V : SchemesCurvesPointsNs k} {x : V.X} {f g : V.K}

theorem schemes_curves_eq_lem_3922 (x : V.X) (c : k) : PolynomialRingsNs314 x (algebraMap k V.K c) := by
  have : Nonempty (⊤ : V.X.Opens) := ⟨⟨x, trivial⟩⟩
  rw [V.algebraMap_eq]
  exact ⟨V.X.presheaf.germ ⊤ x trivial (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ V.toBase.appTop).hom c),
    Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) (U := ⊤) trivial _⟩

theorem schemes_curves_prop_lem_1024 {s : Set V.K} (hs : ∀ y ∈ s, PolynomialRingsNs314 x y) (hf : f ∈ Algebra.adjoin k s) :
    PolynomialRingsNs314 x f := by
  induction hf using Algebra.adjoin_induction with
  | mem y hy => exact hs y hy
  | algebraMap c => exact schemes_curves_eq_lem_3922 x c
  | add _ _ _ _ ha hb => exact (localRing x).add_mem ha hb
  | mul _ _ _ _ ha hb => exact (localRing x).mul_mem ha hb

theorem schemes_curves_iff_lem_42 {a : V.X.presheaf.stalk x} : IsUnitAt x (algebraMap _ V.K a) ↔ IsUnit a := by
  constructor
  · rintro ⟨h₀, -, b, hb⟩
    exact IsUnit.of_mul_eq_one b (inj_eq_lem_484 x (by rw [map_mul, hb, mul_inv_cancel₀ h₀, map_one]))
  · rintro ⟨u, rfl⟩
    exact ⟨(u.isUnit.map _).ne_zero, ⟨_, rfl⟩, ↑u⁻¹, by simp⟩

theorem IsUnitAt.mul (hf : IsUnitAt x f) (hg : IsUnitAt x g) : IsUnitAt x (f * g) :=
  ⟨mul_ne_zero hf.1 hg.1, (localRing x).mul_mem hf.2.1 hg.2.1, mul_inv f g ▸ (localRing x).mul_mem hf.2.2 hg.2.2⟩

theorem IsUnitAt.core_arithmetic_eq_lem_90 (hf : IsUnitAt x f) : IsUnitAt x f⁻¹ := ⟨inv_ne_zero hf.1, hf.2.2, (inv_inv f).symm ▸ hf.2.1⟩

theorem SchemesCurvesNs8.schemes_curves_ne_zero_lem_142 (D : V.SchemesCurvesNs8) (x : V.X) : D.eqn x ≠ 0 := by
  obtain ⟨U, hx, h⟩ := D.locally x
  exact fun h₀ => (h x hx).1 (by rw [h₀, zero_div])

namespace CoreArithmeticNs62
variable {F : Type} [Field F] [Algebra k F] (P : V.CoreArithmeticNs62 F)

theorem artin_galois_eq_lem_1346 (a : V.X.presheaf.stalk P.pt) : P.value_2 (algebraMap _ V.K a) = P.eval a :=
  (inj_eq_lem_484 P.pt).extend_apply _ _ a

theorem polynomial_rings_eq_zero_lem_12 (c : k) : P.value_2 (algebraMap k V.K c) = algebraMap k F c := by
  obtain ⟨a, ha⟩ := schemes_curves_eq_lem_3922 P.pt c
  rw [← ha, artin_galois_eq_lem_1346, P.eval_const c a ha]

theorem schemes_curves_eq_lem_556 (hf : PolynomialRingsNs314 P.pt f) (hg : PolynomialRingsNs314 P.pt g) : P.value_2 (f + g) = P.value_2 f + P.value_2 g := by
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro hf hg
  rw [← map_add, artin_galois_eq_lem_1346, artin_galois_eq_lem_1346, artin_galois_eq_lem_1346, map_add]

theorem core_arithmetic_ne_zero_lem_250 (hf : PolynomialRingsNs314 P.pt f) (hg : PolynomialRingsNs314 P.pt g) : P.value_2 (f * g) = P.value_2 f * P.value_2 g := by
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro hf hg
  rw [← map_mul, artin_galois_eq_lem_1346, artin_galois_eq_lem_1346, artin_galois_eq_lem_1346, map_mul]

theorem schemes_curves_iff_lem_154 : P.value_2 f ≠ 0 ↔ IsUnitAt P.pt f := by
  by_cases hf : PolynomialRingsNs314 P.pt f
  · obtain ⟨a, rfl⟩ := hf
    have := P.isLocalHom
    rw [artin_galois_eq_lem_1346, schemes_curves_iff_lem_42, ← isUnit_iff_ne_zero, isUnit_map_iff]
  · exact ⟨fun h => absurd (Function.extend_apply' _ _ _ hf) h, fun h => absurd h.2.1 hf⟩

theorem schemes_curves_mem_lem_108 (hf : IsUnitAt P.pt f) : P.value_2 f⁻¹ = (P.value_2 f)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← P.core_arithmetic_ne_zero_lem_250 hf.2.2 hf.2.1, inv_mul_cancel₀ hf.1, ← map_one (algebraMap k V.K), polynomial_rings_eq_zero_lem_12, map_one]
end CoreArithmeticNs62
end SchemesCurvesPointsNs

theorem SchemesCurvesSchemeNs.schemes_curves_mem_lem_328 {k K ι : Type} [Field k] [NumberField k] [Field K] [Algebra k K]
    {O : ValuationSubring K} {t : ι → K} (h : SchemesCurvesSchemeNs O t) {f : K} (hf : f ∈ Algebra.adjoin k (Set.range t)) :
    f ∈ O := by
  induction hf using Algebra.adjoin_induction with
  | mem y hy => obtain ⟨j, rfl⟩ := hy; exact h.2 j
  | algebraMap c =>
    let ρ : ℚ →+* O := ((algebraMap k K).comp (algebraMap ℚ k)).codRestrict O fun q => by simpa using h.1 q
    have hc : IsIntegral O (algebraMap k K c) :=
      (Algebra.IsIntegral.isIntegral (R := ℚ) c).map_of_comp_eq ρ (algebraMap k K) (RingHom.ext fun _ => rfl)
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hc
    exact hy ▸ y.2
  | add _ _ _ _ ha hb => exact O.add_mem _ _ ha hb
  | mul _ _ _ _ ha hb => exact O.mul_mem _ _ ha hb

end Arithmetic2.CompleteVarieties
