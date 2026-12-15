import Proofs.MatrixLinear.SchemesCurvesNs440MatrixLinearLe
import Proofs.CoreArithmetic.SchemesCurvesNs440IdealEqPrime
import Proofs.SchemesCurves.SchemesCurvesNs440IdealStruct6
import Proofs.SchemesCurves.SchemesCurvesNs440SchemesCurves1336
import Proofs.SchemesCurves.HyperbolicSchemeStruct56

noncomputable section

open CategoryTheory AlgebraicGeometry Arithmetic2.V.SchemeSetting MvPolynomial

namespace Arithmetic2.Hyperbolic.Log2

namespace SchemesCurvesNs440

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem schemes_curves_iff_of_prime_lem (Y : ArtinGaloisNs80 k K) (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b))
    (w : K) : w ∈ Y.localRing b q ↔ ∃ t, idealPrimePrimeDef (Y.artin_galois_eq_lem_7100 b) q t = w := by
  constructor
  · rintro ⟨s, hs, h_step_hyp_14074⟩
    refine ⟨IsLocalization.mk' (Localization.AtPrime q.asIdeal) (⟨_, h_step_hyp_14074⟩ : Y.artin_galois_eq_lem_7100 b)
      (⟨s, hs⟩ : q.asIdeal.primeCompl), ?_⟩
    rw [idealPrimePrimeDef, IsLocalization.lift_mk'_spec]
    rfl
  · rintro ⟨t, rfl⟩
    obtain ⟨⟨a, s⟩, hst⟩ := IsLocalization.surj q.asIdeal.primeCompl t
    refine ⟨s, s.2, ?_⟩
    have h := congrArg (idealPrimePrimeDef (Y.artin_galois_eq_lem_7100 b) q) hst
    rw [map_mul, schemes_curves_eq_of_prime_lem_8, schemes_curves_eq_of_prime_lem_8] at h
    rw [mul_comm, h]
    exact a.2

theorem schemes_curves_nonempty_of_scheme_lem_8 [CharZero k] (h_step_hyp_13192 : IsSchemesCurvesExistsPred) {Y₀ : ArtinGaloisNs80 k K} {X : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of k)} (hY : ArtinGaloisNs766 Y₀ f) :
    ∃ t : SchemesCurvesNs936.SchemesCurvesNs174 X, Nonempty t.top ∧ Smooth (t.schemesCurvesDef_12 ≫ f) := by
  obtain ⟨R, hR⟩ := h_step_hyp_13192
  obtain ⟨h₁, h₂, h₃, h₄⟩ := SchemesCurvesNs306.SchemeStruct56 hY
  obtain ⟨polynomial_rings_eq_of_mvpoly_poly_lem_560, -, hiso, -, -, -⟩ := hR k X f
  obtain ⟨p, hp⟩ := (f.dense_smoothLocus_of_perfectField).nonempty
  exact ⟨R k X f,
    ⟨(Scheme.Opens.ι _).base ((inv ((R k X f).schemesCurvesDef_12 ∣_ f.smoothLocus)).base ⟨p, hp⟩)⟩, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩

theorem schemes_curves_prop_of_ideal_lem_278 {Y : ArtinGaloisNs80 k K} {X : Scheme.{0}} {F : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b)) ⟶ X}
    (hι : IsSchemePropPred14 Y F η ι) (hs : Smooth F) (b : Fin (Y.M + 1)) :
    Algebra.Smooth k (Y.artin_galois_eq_lem_7100 b) := by
  have := (hι.1 b).1
  have hs' : Smooth (ι b ≫ F) := inferInstance
  rw [(hι.1 b).2.1, HasRingHomProperty.Spec_iff (P := @Smooth)] at hs'
  exact RingHom.smooth_algebraMap.mp hs'

theorem schemes_curves_prop_of_scheme_lem_178 {Y : ArtinGaloisNs80 k K} {X : Scheme.{0}}
    {F : X ⟶ Spec (CommRingCat.of k)} {η : Spec (CommRingCat.of K) ⟶ X}
    {ι : ∀ b, Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b)) ⟶ X} (hι : IsSchemePropPred14 Y F η ι) : QuasiCompact F :=
  (SchemesCurvesNs306.SchemeStruct56 ⟨ι, η, hι⟩).2.1

theorem schemes_curves_prop_of_mvpoly_poly_lem_90 {Y₀ : ArtinGaloisNs80 k K} {X₀ : Scheme.{0}} {f₀ : X₀ ⟶ Spec (CommRingCat.of k)}
    {h_eq_hyp_66 : Spec (CommRingCat.of K) ⟶ X₀} {ι₀ : ∀ b, Spec (CommRingCat.of (Y₀.artin_galois_eq_lem_7100 b)) ⟶ X₀}
    (hc₀ : IsSchemePropPred14 Y₀ f₀ h_eq_hyp_66 ι₀) (hg₀ : IsIdealPrimeSchemeEqPred h_eq_hyp_66) {s d : ℕ}
    {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {J₀ : X₀.IdealSheafData}
    (hJ₀ : ∀ (x : X₀) (c : Fin (Y₀.M + 1)) (q : PrimeSpectrum (Y₀.artin_galois_eq_lem_7100 c)), (ι₀ c).base q = x →
      ∃ e : Fin s → X₀.presheaf.stalk x,
        (∀ l, schemeDef_114 h_eq_hyp_66 hg₀ x (e l) = aeval Y₀.x (g l) / Y₀.x c ^ d) ∧
        IsIdealPrimeAbsExistsPred4 J₀ x = Ideal.span (Set.range e))
    (coeff_ne_zero_of_val_lem : ∃ l, aeval Y₀.x (g l) ≠ 0) {X₁ : Scheme.{0}} (π : X₁ ⟶ X₀)
    {η₁ : Spec (CommRingCat.of K) ⟶ X₁} (hg₁ : IsIdealPrimeSchemeEqPred η₁) (hπ : η₁ ≫ π = h_eq_hyp_66) : J₀.comap π ≠ ⊥ := by
  intro hbot
  set x₁ := η₁.base (schemeDef_232 K)
  obtain ⟨-, hcov, -⟩ := hc₀
  obtain ⟨c, q, hq⟩ := hcov (π.base x₁)
  obtain ⟨e, he, hE⟩ := hJ₀ _ c q hq
  obtain ⟨l, hl⟩ := coeff_ne_zero_of_val_lem
  have h0 : IsIdealPrimeAbsExistsPred4 (J₀.comap π) x₁ = ⊥ := by rw [hbot, ideal_eq_of_scheme_lem_90]
  rw [schemes_curves_eq_of_ideal_scheme_lem_734, hE] at h0
  have hmem : (π.stalkMap x₁).hom (e l) ∈ (Ideal.span (Set.range e)).map (π.stalkMap x₁).hom :=
    Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨l, rfl⟩)
  rw [h0, Ideal.mem_bot] at hmem
  have := schemes_curves_eq_of_scheme_lem_600 π hg₀ hg₁ hπ x₁ (e l)
  rw [hmem, map_zero, he] at this
  exact div_ne_zero hl (pow_ne_zero _ (Y₀.x_ne c)) this.symm

theorem schemes_curves_prop_of_ideal_prime_lem_24 [CharZero k] {X : Scheme.{0}} [IsIntegral X] {η : Spec (CommRingCat.of K) ⟶ X}
    (hη : IsIdealPrimeSchemeEqPred η) {Y : ArtinGaloisNs80 k K} {n s d : ℕ} (hK : HasTrdeg k K n) (b : Fin (Y.M + 1))
    [Algebra.Smooth k (Y.artin_galois_eq_lem_7100 b)] (q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b)) (hq : q.asIdeal.IsMaximal)
    (y : X)
    (e : X.presheaf.stalk y ≃+* Localization.AtPrime q.asIdeal)
    (he : ∀ r, idealPrimePrimeDef (Y.artin_galois_eq_lem_7100 b) q (e r) = schemeDef_114 η hη y r)
    (ε : Fin s → X.presheaf.stalk y) (h : X.presheaf.stalk y) (h0 : h ≠ 0)
    (h_ideal_hyp_78 : Ideal.span (Set.range ε) = Ideal.span {h})
    (hreg : IsRegularLocalRing (X.presheaf.stalk y)) {m : ℕ} (z : Fin m → X.presheaf.stalk y)
    (hz : SchemesCurvesNs936.IsSchemesCurvesPropPred _ m z) (S : Finset (Fin m))
    (h_integral_hyp_2 : (Ideal.span {h}).radical = Ideal.span {∏ i ∈ S, z i})
    (v : K) (core_arithmetic_eq_lem_15176 : v ∈ Y.localRing b q) (hv' : v⁻¹ ∈ Y.localRing b q) (abs_sum_le_lem_246 : v ≠ 0)
    (G : Fin s → K) (hG : ∀ l, G l = schemeDef_114 η hη y (ε l) * v ^ d) :
    ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin s), (∀ i, z i ∈ Y.localRing b q ∧ z i ≠ 0 ∧
        ∀ w ∈ Y.localRing b q, w * (∏ j ∈ Finset.univ.erase i, z j) / z i ∈ Y.localRing b q →
          w / z i ∈ Y.localRing b q) ∧
      (∀ w ∈ Y.localRing b q, ∃ c : Fin n → K, (∀ i, c i ∈ Y.localRing b q) ∧
        KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i)) ∧
      G l ≠ 0 ∧ (∏ i, z i ^ a i) / G l ∈ Y.localRing b q ∧
        ∀ l', G l' / ∏ i, z i ^ a i ∈ Y.localRing b q := by
  classical
  have hφ : Function.Injective (schemeDef_114 η hη y) := inj_prop_of_scheme_lem η hη y
  set φ := schemeDef_114 η hη y with h_step_hyp_7710
  have hO : ∀ w, w ∈ Y.localRing b q ↔ ∃ r, φ r = w := by
    intro w
    rw [schemes_curves_iff_of_prime_lem]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨e.symm t, by rw [← he, RingEquiv.apply_symm_apply]⟩
    · rintro ⟨r, rfl⟩
      exact ⟨e r, he r⟩
  have hmn : m = n := by
    have hL : IsRegularLocalRing (Localization.AtPrime q.asIdeal) :=
      IsRegularLocalRing.of_ringEquiv e
    have h3 := hL.spanFinrank_maximalIdeal
    rw [ideal_prime_eq_lem Y hK b q hq, ← ringKrullDim_eq_of_ringEquiv e, ← hz.2] at h3
    exact_mod_cast h3.symm
  subst hmn
  have hp : ∀ i, Prime (z i) := prime_prop_lem_46 hz
  have hnd : ∀ i j, i ≠ j → ¬ z i ∣ z j := fun i j hij =>
    matrix_linear_dvd_lem_48 hz hij
  obtain ⟨u, a, h_lt_hyp_1910⟩ := prod_exists_of_ideal_prime_lem z hp S h0 h_integral_hyp_2
  have hh : h ∈ nonZeroDivisors (X.presheaf.stalk y) := mem_nonZeroDivisors_of_ne_zero h0
  obtain ⟨l, u', hl⟩ := core_arithmetic_eq_of_ideal_lem ε hh h_ideal_hyp_78
  have h_step_hyp_21172 : ∀ i, φ (z i) ≠ 0 := fun i => by
    rw [ne_eq, ← map_zero φ, hφ.eq_iff]
    exact (hp i).ne_zero
  have hP0 : ∏ i, φ (z i) ^ a i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (h_step_hyp_21172 i)
  have hU : ∀ w : (X.presheaf.stalk y)ˣ, φ w ≠ 0 := fun w => (w.isUnit.map φ).ne_zero
  have h_le_hyp_90 : φ (ε l) = φ (u' * u : (X.presheaf.stalk y)ˣ) * ∏ i, φ (z i) ^ a i := by
    rw [hl, h_lt_hyp_1910, ← mul_assoc, map_mul, map_prod]
    simp only [map_pow, Units.val_mul]
  obtain ⟨β, hβ⟩ := (hO _).mp hv'
  obtain ⟨α, hα⟩ := (hO _).mp core_arithmetic_eq_lem_15176
  refine ⟨fun i => φ (z i), a, l, fun i => ⟨(hO _).mpr ⟨z i, rfl⟩, h_step_hyp_21172 i, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro w hw hq'
    obtain ⟨ω, rfl⟩ := (hO _).mp hw
    obtain ⟨ρ, hρ⟩ := (hO _).mp hq'
    have key : ω * ∏ j ∈ Finset.univ.erase i, z j = ρ * z i := by
      apply hφ
      rw [map_mul, map_mul, hρ, map_prod, div_mul_cancel₀ _ (h_step_hyp_21172 i)]
    have hdvd : z i ∣ ω * ∏ j ∈ Finset.univ.erase i, z j := ⟨ρ, by rw [key, mul_comm]⟩
    rcases (hp i).dvd_or_dvd hdvd with ⟨τ, hτ⟩ | hd
    · exact (hO _).mpr ⟨τ, by rw [hτ, map_mul, mul_div_cancel_left₀ _ (h_step_hyp_21172 i)]⟩
    · obtain ⟨j, hj, hdj⟩ := ((hp i).dvd_finsetProd_iff _).mp hd
      exact absurd hdj (hnd i j (Finset.ne_of_mem_erase hj).symm)
  · intro w hw
    obtain ⟨r, rfl⟩ := (hO _).mp hw
    have h_mem_hyp_2074 : Ideal.span (Set.range (e ∘ z)) =
        IsLocalRing.maximalIdeal (Localization.AtPrime q.asIdeal) := by
      rw [Set.range_comp, ← Ideal.map_span, hz.1]
      exact IsLocalRing.map_ringEquiv_maximalIdeal e
    obtain ⟨c, hc⟩ := ideal_prime_sum_eq_lem Y b q hq (e ∘ z) h_mem_hyp_2074 (e r)
    refine ⟨fun i => idealPrimePrimeDef _ q (c i), fun i => (schemes_curves_iff_of_prime_lem Y b q _).mpr ⟨c i, rfl⟩, ?_⟩
    simpa only [Function.comp_apply, he] using hc
  · rw [hG, h_le_hyp_90]
    exact mul_ne_zero (mul_ne_zero (hU _) hP0) (pow_ne_zero _ abs_sum_le_lem_246)
  · refine (hO _).mpr ⟨(↑(u' * u)⁻¹ : X.presheaf.stalk y) * β ^ d, ?_⟩
    rw [map_mul, map_pow, hβ, hG, h_le_hyp_90, map_units_inv]
    field_simp [hU (u' * u), hP0, abs_sum_le_lem_246]
    rw [one_div, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ abs_sum_le_lem_246)]
  · intro l'
    have hm : ε l' ∈ Ideal.span {h} := h_ideal_hyp_78 ▸ Ideal.subset_span ⟨l', rfl⟩
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hm
    refine (hO _).mpr ⟨t * u * α ^ d, ?_⟩
    rw [hG, ← ht, h_lt_hyp_1910, map_mul, map_mul, map_mul, map_mul, map_pow, hα, map_prod]
    simp only [map_pow]
    field_simp [hP0]

theorem schemes_curves_prop_of_mvpoly_poly_lem_56 [CharZero k] {Y₀ : ArtinGaloisNs80 k K} {X₀ : Scheme.{0}}
    {f₀ : X₀ ⟶ Spec (CommRingCat.of k)} {h_eq_hyp_66 : Spec (CommRingCat.of K) ⟶ X₀}
    {ι₀ : ∀ b, Spec (CommRingCat.of (Y₀.artin_galois_eq_lem_7100 b)) ⟶ X₀} (hc₀ : IsSchemePropPred14 Y₀ f₀ h_eq_hyp_66 ι₀)
    (hg₀ : IsIdealPrimeSchemeEqPred h_eq_hyp_66) {n s d : ℕ} (hK : HasTrdeg k K n) {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k}
    {J₀ : X₀.IdealSheafData}
    (hJ₀ : ∀ (x : X₀) (c : Fin (Y₀.M + 1)) (q : PrimeSpectrum (Y₀.artin_galois_eq_lem_7100 c)), (ι₀ c).base q = x →
      ∃ e : Fin s → X₀.presheaf.stalk x,
        (∀ l, schemeDef_114 h_eq_hyp_66 hg₀ x (e l) = aeval Y₀.x (g l) / Y₀.x c ^ d) ∧
        IsIdealPrimeAbsExistsPred4 J₀ x = Ideal.span (Set.range e))
    {Y : ArtinGaloisNs80 k K} {X : Scheme.{0}} {F : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b)) ⟶ X}
    (hc : IsSchemePropPred14 Y F η ι) (hg : IsIdealPrimeSchemeEqPred η) (π : X ⟶ X₀) (hπ : η ≫ π = h_eq_hyp_66)
    (h_step_hyp_53988 : SchemesCurvesNs936.SchemesCurvesNs714 (J₀.comap π)) (h_step_hyp_59650 : SchemesCurvesNs936.SchemesCurvesNs636 (J₀.comap π).radical)
    (b : Fin (Y.M + 1)) [Algebra.Smooth k (Y.artin_galois_eq_lem_7100 b)] (b₀ : Fin (Y₀.M + 1))
    (hb : Y₀.artin_galois_eq_lem_7100 b₀ ≤ Y.artin_galois_eq_lem_7100 b) (q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b)) (hq : q.asIdeal.IsMaximal) :
    ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin s), (∀ i, z i ∈ Y.localRing b q ∧ z i ≠ 0 ∧
        ∀ w ∈ Y.localRing b q, w * (∏ j ∈ Finset.univ.erase i, z j) / z i ∈ Y.localRing b q →
          w / z i ∈ Y.localRing b q) ∧
      (∀ w ∈ Y.localRing b q, ∃ c : Fin n → K, (∀ i, c i ∈ Y.localRing b q) ∧
        KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i)) ∧
      aeval Y₀.x (g l) ≠ 0 ∧ (∏ i, z i ^ a i) / (aeval Y₀.x (g l) / Y₀.x b₀ ^ d) ∈ Y.localRing b q ∧
        ∀ l', aeval Y₀.x (g l') / Y₀.x b₀ ^ d / ∏ i, z i ^ a i ∈ Y.localRing b q := by
  have : IsIntegral X := schemes_curves_prop_of_scheme_lem_804 hc
  obtain ⟨e, he⟩ := ideal_prime_eq_of_scheme_lem_2 hc hg b q _ rfl
  have h_step_hyp_55358 : ∀ r, schemeDef_114 η hg ((ι b).base q) r ∈ Y.localRing b q := fun r =>
    (schemes_curves_iff_of_prime_lem Y b q _).mpr ⟨e r, he r⟩
  obtain ⟨-, hcov, -⟩ := id hc₀
  obtain ⟨c, q₀, hq₀⟩ := hcov (π.base ((ι b).base q))
  obtain ⟨e₀, he₀, h_step_hyp_40588⟩ := hJ₀ _ c q₀ hq₀
  obtain ⟨h_step_hyp_3376, h_ne_zero_hyp_1798⟩ := ideal_prime_eq_of_scheme_lem_2 hc₀ hg₀ c q₀ _ hq₀
  have hE : IsIdealPrimeAbsExistsPred4 (J₀.comap π) ((ι b).base q) =
      Ideal.span (Set.range fun l => (π.stalkMap ((ι b).base q)).hom (e₀ l)) := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_734, h_step_hyp_40588, Ideal.map_span, ← Set.range_comp]
    rfl
  obtain ⟨U, hh, hU, hm, h_ideal_le_hyp_2⟩ := h_step_hyp_53988 ((ι b).base q)
  have h_ideal_hyp_78 : IsIdealPrimeAbsExistsPred4 (J₀.comap π) ((ι b).base q) =
      Ideal.span {(X.presheaf.germ U.1 _ hU).hom hh} := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_866 _ U hU, h_ideal_le_hyp_2, Ideal.map_span, Set.image_singleton]
  have : Nonempty U.1 := ⟨⟨_, hU⟩⟩
  have infPlaceFinPlaceDiscrDef : (X.presheaf.germ U.1 _ hU).hom hh ≠ 0 := by
    intro h0
    exact nonZeroDivisors.ne_zero hm
      (germ_injective_of_isIntegral X _ hU (h0.trans (map_zero _).symm))
  obtain ⟨hreg, U', hU', m, abelianHeightsDef_16, S, h_step_hyp_57462, h_step_hyp_40914⟩ := h_step_hyp_59650 ((ι b).base q)
  have h_integral_hyp_2 : (Ideal.span {(X.presheaf.germ U.1 _ hU).hom hh}).radical =
      Ideal.span {∏ i ∈ S, (X.presheaf.germ U'.1 _ hU').hom (abelianHeightsDef_16 i)} := by
    rw [← h_ideal_hyp_78, ← schemes_curves_eq_of_ideal_scheme_lem_784, schemes_curves_eq_of_ideal_scheme_lem_866 _ U' hU', h_step_hyp_40914, Ideal.map_span,
      Set.image_singleton, map_prod]
  have h_step_hyp_260 : ∀ w ∈ Y.artin_galois_eq_lem_7100 b, w ∈ Y.localRing b q := fun w hw =>
    ⟨1, (Ideal.ne_top_iff_one _).mp q.isPrime.ne_top, by simpa using hw⟩
  have core_arithmetic_eq_lem_15176 : Y₀.x c / Y₀.x b₀ ∈ Y.localRing b q :=
    h_step_hyp_260 _ (hb (Algebra.subset_adjoin ⟨c, rfl⟩))
  have hv' : (Y₀.x c / Y₀.x b₀)⁻¹ ∈ Y.localRing b q := by
    rw [inv_div]
    set a : Y₀.artin_galois_eq_lem_7100 c := ⟨Y₀.x b₀ / Y₀.x c, Algebra.subset_adjoin ⟨b₀, rfl⟩⟩
    have h1 := h_ne_zero_hyp_1798 (h_step_hyp_3376.symm (algebraMap _ _ a))
    rw [RingEquiv.apply_symm_apply] at h1
    have h3 : (a : K) = schemeDef_114 h_eq_hyp_66 hg₀ _ (h_step_hyp_3376.symm (algebraMap _ _ a)) :=
      (schemes_curves_eq_of_prime_lem_8 _ q₀ a).symm.trans h1
    have h2 := schemes_curves_eq_of_scheme_lem_600 π hg₀ hg hπ ((ι b).base q) (h_step_hyp_3376.symm (algebraMap _ _ a))
    change (a : K) ∈ Y.localRing b q
    rw [h3, ← h2]
    exact h_step_hyp_55358 _
  have abs_sum_le_lem_246 : Y₀.x c / Y₀.x b₀ ≠ 0 := div_ne_zero (Y₀.x_ne c) (Y₀.x_ne b₀)
  obtain ⟨h_norm_le_hyp_170, a, l, h1, h2, h3, h4, h5⟩ := schemes_curves_prop_of_ideal_prime_lem_24 hg hK b q hq _ e he
    (fun l => (π.stalkMap ((ι b).base q)).hom (e₀ l)) _ infPlaceFinPlaceDiscrDef (hE.symm.trans h_ideal_hyp_78) hreg _ h_step_hyp_57462 S
    h_integral_hyp_2 _ core_arithmetic_eq_lem_15176 hv' abs_sum_le_lem_246 (fun l => aeval Y₀.x (g l) / Y₀.x b₀ ^ d) (fun l => by
      dsimp only
      rw [schemes_curves_eq_of_scheme_lem_600 π hg₀ hg hπ _ (e₀ l), he₀ l, div_pow]
      field_simp [Y₀.x_ne c, Y₀.x_ne b₀])
  refine ⟨h_norm_le_hyp_170, a, l, h1, h2, fun h => h3 (by simp only [h, zero_div]), h4, h5⟩

end SchemesCurvesNs440

open SchemesCurvesNs440 in
theorem schemes_curves_eq_lem_2974 : IsCoreArithmeticEqPred1382 := by
  intro h_step_hyp_13192 h_step_hyp_2788 h_step_hyp_17366 h_step_hyp_32852 k K _ _ _ _ Y₀ n s d g hK hg coeff_ne_zero_of_val_lem
  obtain ⟨X₀, f₀, ι₀, h_eq_hyp_66, hc₀⟩ := h_step_hyp_17366 k K Y₀
  have h_step_hyp_42924 : IsSchemePropPred14 Y₀ f₀ h_eq_hyp_66 ι₀ := hc₀
  have hg₀ := schemes_curves_prop_of_scheme_lem_646 h_step_hyp_42924
  obtain ⟨J₀, hJ₀⟩ := schemes_curves_eq_of_mvpoly_poly_lem_148 h_step_hyp_42924 hg₀ g hg
  obtain ⟨t₀, ht₀, h_le_hyp_12078⟩ := schemes_curves_nonempty_of_scheme_lem_8 h_step_hyp_13192 ⟨ι₀, h_eq_hyp_66, hc₀⟩
  obtain ⟨Y₁, η₁, ⟨ι₁, hc₁⟩, hη₁, hch₁⟩ := h_step_hyp_32852 k K Y₀ X₀ f₀ h_eq_hyp_66 t₀ ⟨ι₀, hc₀⟩ ht₀
  have hg₁ := schemes_curves_prop_of_scheme_lem_646 hc₁
  have := schemes_curves_prop_of_scheme_lem_804 hc₁
  have := h_le_hyp_12078
  have : QuasiCompact (t₀.schemesCurvesDef_12 ≫ f₀) := schemes_curves_prop_of_scheme_lem_178 hc₁
  have hJ₁ : J₀.comap t₀.schemesCurvesDef_12 ≠ ⊥ := schemes_curves_prop_of_mvpoly_poly_lem_90 h_step_hyp_42924 hg₀ hJ₀ coeff_ne_zero_of_val_lem t₀.schemesCurvesDef_12 hg₁ hη₁
  obtain ⟨t₁, ht₁, h_eq_hyp_5482, h_step_hyp_53988, h_step_hyp_59650⟩ := h_step_hyp_2788 k t₀.top (t₀.schemesCurvesDef_12 ≫ f₀) (J₀.comap t₀.schemesCurvesDef_12) hJ₁
  obtain ⟨Y, η₂, ⟨ι₂, hc₂⟩, hη₂, hch₂⟩ := h_step_hyp_32852 k K Y₁ t₀.top (t₀.schemesCurvesDef_12 ≫ f₀) η₁ t₁ ⟨ι₁, hc₁⟩ ht₁
  have hg₂ := schemes_curves_prop_of_scheme_lem_646 hc₂
  rw [← Scheme.IdealSheafData.comap_comp] at h_step_hyp_53988
  rw [supp_eq_of_ideal_scheme_lem_38, ← Scheme.IdealSheafData.comap_comp] at h_step_hyp_59650
  refine ⟨Y, fun b => ?_⟩
  have finrank_le_lem_260 : Algebra.Smooth k (Y.artin_galois_eq_lem_7100 b) := schemes_curves_prop_of_ideal_lem_278 hc₂ h_eq_hyp_5482 b
  obtain ⟨b₁, hb₁⟩ := hch₂ b
  obtain ⟨b₀, hb₀⟩ := hch₁ b₁
  refine ⟨finrank_le_lem_260, b₀, hb₀.trans hb₁, fun q hq => ?_⟩
  exact schemes_curves_prop_of_mvpoly_poly_lem_56 h_step_hyp_42924 hg₀ hK hJ₀ hc₂ hg₂ (t₁.schemesCurvesDef_12 ≫ t₀.schemesCurvesDef_12)
    (by rw [← Category.assoc, hη₂, hη₁]) h_step_hyp_53988 h_step_hyp_59650 b b₀ (hb₀.trans hb₁) q hq

end Arithmetic2.Hyperbolic.Log2
