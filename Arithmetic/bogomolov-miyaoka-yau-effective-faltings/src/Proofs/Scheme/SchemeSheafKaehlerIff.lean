import Proofs.Submodule.FinrankSubmoduleIdealLe
import Proofs.Ideal.IdealLocalRingPrimeEq
import Proofs.Derivation.DerivationKaehlerFinrank
import Proofs.Scheme.SchemeSheafMvpoly2
import Proofs.Scheme.SchemeRingHomCompactNonempty

noncomputable section

open CategoryTheory AlgebraicGeometry aux_sym_5167.V.aux_sym_956 MvPolynomial

namespace aux_sym_5167.AuxNs5459.AuxNs376

namespace AuxNs3109

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem aux_iff_lem_2058 (Y : AuxNs400 k K) (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.aux_sym_7565 b))
    (w : K) : w ∈ Y.aux_sym_5398 b q ↔ ∃ t, localizationRingHomSubalgebraDef (Y.aux_sym_7565 b) q t = w := by
  constructor
  · rintro ⟨s, hs, h_step_12413⟩
    refine ⟨IsLocalization.mk' (Localization.AtPrime q.asIdeal) (⟨_, h_step_12413⟩ : Y.aux_sym_7565 b)
      (⟨s, hs⟩ : q.asIdeal.primeCompl), ?_⟩
    rw [localizationRingHomSubalgebraDef, IsLocalization.lift_mk'_spec]
    rfl
  · rintro ⟨t, rfl⟩
    obtain ⟨⟨a, s⟩, hst⟩ := IsLocalization.surj q.asIdeal.primeCompl t
    refine ⟨s, s.2, ?_⟩
    have h := congrArg (localizationRingHomSubalgebraDef (Y.aux_sym_7565 b) q) hst
    rw [map_mul, alg_hom_eq_of_subalgebra_lem_5, alg_hom_eq_of_subalgebra_lem_5] at h
    rw [mul_comm, h]
    exact a.2

theorem exists_of_scheme_lem_5 [CharZero k] (h_step_11635 : auxDef_103) {Y₀ : AuxNs400 k K} {X : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of k)} (hY : AuxNs1843 Y₀ f) :
    ∃ t : AuxNs6572.AuxStruct71 X, Nonempty t.top ∧ Smooth (t.auxDef_109 ≫ f) := by
  obtain ⟨R, hR⟩ := h_step_11635
  obtain ⟨h₁, h₂, h₃, h₄⟩ := SchemeRingHomNs2.nonempty_of_scheme_lem_6 hY
  obtain ⟨aux_sym_4595, -, hiso, -, -, -⟩ := hR k X f
  obtain ⟨p, hp⟩ := (f.dense_smoothLocus_of_perfectField).nonempty
  exact ⟨R k X f,
    ⟨(Scheme.Opens.ι _).base ((inv ((R k X f).auxDef_109 ∣_ f.smoothLocus)).base ⟨p, hp⟩)⟩, aux_sym_4595⟩

theorem aux_lem_24680 {Y : AuxNs400 k K} {X : Scheme.{0}} {F : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.aux_sym_7565 b)) ⟶ X}
    (hι : schemeAlgHomDef_12 Y F η ι) (hs : Smooth F) (b : Fin (Y.M + 1)) :
    Algebra.Smooth k (Y.aux_sym_7565 b) := by
  have := (hι.1 b).1
  have hs' : Smooth (ι b ≫ F) := inferInstance
  rw [(hι.1 b).2.1, HasRingHomProperty.Spec_iff (P := @Smooth)] at hs'
  exact RingHom.smooth_algebraMap.mp hs'

theorem of_scheme_lem_109 {Y : AuxNs400 k K} {X : Scheme.{0}}
    {F : X ⟶ Spec (CommRingCat.of k)} {η : Spec (CommRingCat.of K) ⟶ X}
    {ι : ∀ b, Spec (CommRingCat.of (Y.aux_sym_7565 b)) ⟶ X} (hι : schemeAlgHomDef_12 Y F η ι) : QuasiCompact F :=
  (SchemeRingHomNs2.nonempty_of_scheme_lem_6 ⟨ι, η, hι⟩).2.1

theorem comap_ne_lem {Y₀ : AuxNs400 k K} {X₀ : Scheme.{0}} {f₀ : X₀ ⟶ Spec (CommRingCat.of k)}
    {h_step_565 : Spec (CommRingCat.of K) ⟶ X₀} {ι₀ : ∀ b, Spec (CommRingCat.of (Y₀.aux_sym_7565 b)) ⟶ X₀}
    (hc₀ : schemeAlgHomDef_12 Y₀ f₀ h_step_565 ι₀) (hg₀ : auxDef_704 h_step_565) {s d : ℕ}
    {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {J₀ : X₀.IdealSheafData}
    (hJ₀ : ∀ (x : X₀) (c : Fin (Y₀.M + 1)) (q : PrimeSpectrum (Y₀.aux_sym_7565 c)), (ι₀ c).base q = x →
      ∃ e : Fin s → X₀.presheaf.stalk x,
        (∀ l, schemeRingHomDef_15 h_step_565 hg₀ x (e l) = aeval Y₀.x (g l) / Y₀.x c ^ d) ∧
        sheafIdealDef J₀ x = Ideal.span (Set.range e))
    (aux_sym_8036 : ∃ l, aeval Y₀.x (g l) ≠ 0) {X₁ : Scheme.{0}} (π : X₁ ⟶ X₀)
    {η₁ : Spec (CommRingCat.of K) ⟶ X₁} (hg₁ : auxDef_704 η₁) (hπ : η₁ ≫ π = h_step_565) : J₀.comap π ≠ ⊥ := by
  intro hbot
  set x₁ := η₁.base (aux_decl_903 K)
  obtain ⟨-, hcov, -⟩ := hc₀
  obtain ⟨c, q, hq⟩ := hcov (π.base x₁)
  obtain ⟨e, he, hE⟩ := hJ₀ _ c q hq
  obtain ⟨l, hl⟩ := aux_sym_8036
  have h0 : sheafIdealDef (J₀.comap π) x₁ = ⊥ := by rw [hbot, sheaf_eq_lem_7]
  rw [comap_of_scheme_sheaf_lem_79, hE] at h0
  have hmem : (π.stalkMap x₁).hom (e l) ∈ (Ideal.span (Set.range e)).map (π.stalkMap x₁).hom :=
    Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨l, rfl⟩)
  rw [h0, Ideal.mem_bot] at hmem
  have := eq_of_scheme_lem_279 π hg₀ hg₁ hπ x₁ (e l)
  rw [hmem, map_zero, he] at this
  exact div_ne_zero hl (pow_ne_zero _ (Y₀.x_ne c)) this.symm

theorem kaehler_finset_ne_zero_of_scheme_lem_2 [CharZero k] {X : Scheme.{0}} [IsIntegral X] {η : Spec (CommRingCat.of K) ⟶ X}
    (hη : auxDef_704 η) {Y : AuxNs400 k K} {n s d : ℕ} (hK : HasTrdeg2 k K n) (b : Fin (Y.M + 1))
    [Algebra.Smooth k (Y.aux_sym_7565 b)] (q : PrimeSpectrum (Y.aux_sym_7565 b)) (hq : q.asIdeal.IsMaximal)
    (y : X)
    (e : X.presheaf.stalk y ≃+* Localization.AtPrime q.asIdeal)
    (he : ∀ r, localizationRingHomSubalgebraDef (Y.aux_sym_7565 b) q (e r) = schemeRingHomDef_15 η hη y r)
    (ε : Fin s → X.presheaf.stalk y) (h : X.presheaf.stalk y) (h0 : h ≠ 0)
    (h_step_29080 : Ideal.span (Set.range ε) = Ideal.span {h})
    (hreg : IsRegularLocalRing (X.presheaf.stalk y)) {m : ℕ} (z : Fin m → X.presheaf.stalk y)
    (hz : AuxNs6572.idealLocalRingDef _ m z) (S : Finset (Fin m))
    (h_step_3470 : (Ideal.span {h}).radical = Ideal.span {∏ i ∈ S, z i})
    (v : K) (aux_sym_6589 : v ∈ Y.aux_sym_5398 b q) (hv' : v⁻¹ ∈ Y.aux_sym_5398 b q) (aux_sym_10642 : v ≠ 0)
    (G : Fin s → K) (hG : ∀ l, G l = schemeRingHomDef_15 η hη y (ε l) * v ^ d) :
    ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin s), (∀ i, z i ∈ Y.aux_sym_5398 b q ∧ z i ≠ 0 ∧
        ∀ w ∈ Y.aux_sym_5398 b q, w * (∏ j ∈ Finset.univ.erase i, z j) / z i ∈ Y.aux_sym_5398 b q →
          w / z i ∈ Y.aux_sym_5398 b q) ∧
      (∀ w ∈ Y.aux_sym_5398 b q, ∃ c : Fin n → K, (∀ i, c i ∈ Y.aux_sym_5398 b q) ∧
        KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i)) ∧
      G l ≠ 0 ∧ (∏ i, z i ^ a i) / G l ∈ Y.aux_sym_5398 b q ∧
        ∀ l', G l' / ∏ i, z i ^ a i ∈ Y.aux_sym_5398 b q := by
  classical
  have hφ : Function.Injective (schemeRingHomDef_15 η hη y) := injective_of_scheme_lem η hη y
  set φ := schemeRingHomDef_15 η hη y with h_step_6776
  have hO : ∀ w, w ∈ Y.aux_sym_5398 b q ↔ ∃ r, φ r = w := by
    intro w
    rw [aux_iff_lem_2058]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨e.symm t, by rw [← he, RingEquiv.apply_symm_apply]⟩
    · rintro ⟨r, rfl⟩
      exact ⟨e r, he r⟩
  have hmn : m = n := by
    have hL : IsRegularLocalRing (Localization.AtPrime q.asIdeal) :=
      IsRegularLocalRing.of_ringEquiv e
    have h3 := hL.spanFinrank_maximalIdeal
    rw [local_ring_localization_eq_lem Y hK b q hq, ← ringKrullDim_eq_of_ringEquiv e, ← hz.2] at h3
    exact_mod_cast h3.symm
  subst hmn
  have hp : ∀ i, Prime (z i) := prime_lem_29 hz
  have hnd : ∀ i j, i ≠ j → ¬ z i ∣ z j := fun i j hij =>
    aux_lem_16022 hz hij
  obtain ⟨u, a, h_step_46259⟩ := prod_eq_of_ideal_prime_lem z hp S h0 h_step_3470
  have hh : h ∈ nonZeroDivisors (X.presheaf.stalk y) := mem_nonZeroDivisors_of_ne_zero h0
  obtain ⟨l, u', hl⟩ := eq_of_ideal_local_ring_lem ε hh h_step_29080
  have h_step_18726 : ∀ i, φ (z i) ≠ 0 := fun i => by
    rw [ne_eq, ← map_zero φ, hφ.eq_iff]
    exact (hp i).ne_zero
  have hP0 : ∏ i, φ (z i) ^ a i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (h_step_18726 i)
  have hU : ∀ w : (X.presheaf.stalk y)ˣ, φ w ≠ 0 := fun w => (w.isUnit.map φ).ne_zero
  have h_step_402 : φ (ε l) = φ (u' * u : (X.presheaf.stalk y)ˣ) * ∏ i, φ (z i) ^ a i := by
    rw [hl, h_step_46259, ← mul_assoc, map_mul, map_prod]
    simp only [map_pow, Units.val_mul]
  obtain ⟨β, hβ⟩ := (hO _).mp hv'
  obtain ⟨α, hα⟩ := (hO _).mp aux_sym_6589
  refine ⟨fun i => φ (z i), a, l, fun i => ⟨(hO _).mpr ⟨z i, rfl⟩, h_step_18726 i, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro w hw hq'
    obtain ⟨ω, rfl⟩ := (hO _).mp hw
    obtain ⟨ρ, hρ⟩ := (hO _).mp hq'
    have key : ω * ∏ j ∈ Finset.univ.erase i, z j = ρ * z i := by
      apply hφ
      rw [map_mul, map_mul, hρ, map_prod, div_mul_cancel₀ _ (h_step_18726 i)]
    have hdvd : z i ∣ ω * ∏ j ∈ Finset.univ.erase i, z j := ⟨ρ, by rw [key, mul_comm]⟩
    rcases (hp i).dvd_or_dvd hdvd with ⟨τ, hτ⟩ | hd
    · exact (hO _).mpr ⟨τ, by rw [hτ, map_mul, mul_div_cancel_left₀ _ (h_step_18726 i)]⟩
    · obtain ⟨j, hj, hdj⟩ := ((hp i).dvd_finsetProd_iff _).mp hd
      exact absurd hdj (hnd i j (Finset.ne_of_mem_erase hj).symm)
  · intro w hw
    obtain ⟨r, rfl⟩ := (hO _).mp hw
    have h_step_26873 : Ideal.span (Set.range (e ∘ z)) =
        IsLocalRing.maximalIdeal (Localization.AtPrime q.asIdeal) := by
      rw [Set.range_comp, ← Ideal.map_span, hz.1]
      exact IsLocalRing.map_ringEquiv_maximalIdeal e
    obtain ⟨c, hc⟩ := kaehler_localization_exists_of_ideal_lem Y b q hq (e ∘ z) h_step_26873 (e r)
    refine ⟨fun i => localizationRingHomSubalgebraDef _ q (c i), fun i => (aux_iff_lem_2058 Y b q _).mpr ⟨c i, rfl⟩, ?_⟩
    simpa only [Function.comp_apply, he] using hc
  · rw [hG, h_step_402]
    exact mul_ne_zero (mul_ne_zero (hU _) hP0) (pow_ne_zero _ aux_sym_10642)
  · refine (hO _).mpr ⟨(↑(u' * u)⁻¹ : X.presheaf.stalk y) * β ^ d, ?_⟩
    rw [map_mul, map_pow, hβ, hG, h_step_402, map_units_inv]
    field_simp [hU (u' * u), hP0, aux_sym_10642]
    rw [one_div, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ aux_sym_10642)]
  · intro l'
    have hm : ε l' ∈ Ideal.span {h} := h_step_29080 ▸ Ideal.subset_span ⟨l', rfl⟩
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hm
    refine (hO _).mpr ⟨t * u * α ^ d, ?_⟩
    rw [hG, ← ht, h_step_46259, map_mul, map_mul, map_mul, map_mul, map_pow, hα, map_prod]
    simp only [map_pow]
    field_simp [hP0]

theorem kaehler_finset_ne_zero_of_scheme_lem [CharZero k] {Y₀ : AuxNs400 k K} {X₀ : Scheme.{0}}
    {f₀ : X₀ ⟶ Spec (CommRingCat.of k)} {h_step_565 : Spec (CommRingCat.of K) ⟶ X₀}
    {ι₀ : ∀ b, Spec (CommRingCat.of (Y₀.aux_sym_7565 b)) ⟶ X₀} (hc₀ : schemeAlgHomDef_12 Y₀ f₀ h_step_565 ι₀)
    (hg₀ : auxDef_704 h_step_565) {n s d : ℕ} (hK : HasTrdeg2 k K n) {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k}
    {J₀ : X₀.IdealSheafData}
    (hJ₀ : ∀ (x : X₀) (c : Fin (Y₀.M + 1)) (q : PrimeSpectrum (Y₀.aux_sym_7565 c)), (ι₀ c).base q = x →
      ∃ e : Fin s → X₀.presheaf.stalk x,
        (∀ l, schemeRingHomDef_15 h_step_565 hg₀ x (e l) = aeval Y₀.x (g l) / Y₀.x c ^ d) ∧
        sheafIdealDef J₀ x = Ideal.span (Set.range e))
    {Y : AuxNs400 k K} {X : Scheme.{0}} {F : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.aux_sym_7565 b)) ⟶ X}
    (hc : schemeAlgHomDef_12 Y F η ι) (hg : auxDef_704 η) (π : X ⟶ X₀) (hπ : η ≫ π = h_step_565)
    (h_step_47782 : AuxNs6572.AuxNs5008 (J₀.comap π)) (h_step_52795 : AuxNs6572.AuxNs4531 (J₀.comap π).radical)
    (b : Fin (Y.M + 1)) [Algebra.Smooth k (Y.aux_sym_7565 b)] (b₀ : Fin (Y₀.M + 1))
    (hb : Y₀.aux_sym_7565 b₀ ≤ Y.aux_sym_7565 b) (q : PrimeSpectrum (Y.aux_sym_7565 b)) (hq : q.asIdeal.IsMaximal) :
    ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin s), (∀ i, z i ∈ Y.aux_sym_5398 b q ∧ z i ≠ 0 ∧
        ∀ w ∈ Y.aux_sym_5398 b q, w * (∏ j ∈ Finset.univ.erase i, z j) / z i ∈ Y.aux_sym_5398 b q →
          w / z i ∈ Y.aux_sym_5398 b q) ∧
      (∀ w ∈ Y.aux_sym_5398 b q, ∃ c : Fin n → K, (∀ i, c i ∈ Y.aux_sym_5398 b q) ∧
        KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i)) ∧
      aeval Y₀.x (g l) ≠ 0 ∧ (∏ i, z i ^ a i) / (aeval Y₀.x (g l) / Y₀.x b₀ ^ d) ∈ Y.aux_sym_5398 b q ∧
        ∀ l', aeval Y₀.x (g l') / Y₀.x b₀ ^ d / ∏ i, z i ^ a i ∈ Y.aux_sym_5398 b q := by
  have : IsIntegral X := of_scheme_lem_491 hc
  obtain ⟨e, he⟩ := localization_ring_hom_eq_of_scheme_lem hc hg b q _ rfl
  have h_step_49015 : ∀ r, schemeRingHomDef_15 η hg ((ι b).base q) r ∈ Y.aux_sym_5398 b q := fun r =>
    (aux_iff_lem_2058 Y b q _).mpr ⟨e r, he r⟩
  obtain ⟨-, hcov, -⟩ := id hc₀
  obtain ⟨c, q₀, hq₀⟩ := hcov (π.base ((ι b).base q))
  obtain ⟨e₀, he₀, h_step_35869⟩ := hJ₀ _ c q₀ hq₀
  obtain ⟨h_step_2939, h_step_48278⟩ := localization_ring_hom_eq_of_scheme_lem hc₀ hg₀ c q₀ _ hq₀
  have hE : sheafIdealDef (J₀.comap π) ((ι b).base q) =
      Ideal.span (Set.range fun l => (π.stalkMap ((ι b).base q)).hom (e₀ l)) := by
    rw [comap_of_scheme_sheaf_lem_79, h_step_35869, Ideal.map_span, ← Set.range_comp]
    rfl
  obtain ⟨U, hh, hU, hm, h_step_4137⟩ := h_step_47782 ((ι b).base q)
  have h_step_29080 : sheafIdealDef (J₀.comap π) ((ι b).base q) =
      Ideal.span {(X.presheaf.germ U.1 _ hU).hom hh} := by
    rw [eq_of_scheme_sheaf_lem_296 _ U hU, h_step_4137, Ideal.map_span, Set.image_singleton]
  have : Nonempty U.1 := ⟨⟨_, hU⟩⟩
  have aux_sym_8602 : (X.presheaf.germ U.1 _ hU).hom hh ≠ 0 := by
    intro h0
    exact nonZeroDivisors.ne_zero hm
      (germ_injective_of_isIntegral X _ hU (h0.trans (map_zero _).symm))
  obtain ⟨hreg, U', hU', m, aux_sym_403, S, h_step_50856, h_step_36136⟩ := h_step_52795 ((ι b).base q)
  have h_step_3470 : (Ideal.span {(X.presheaf.germ U.1 _ hU).hom hh}).radical =
      Ideal.span {∏ i ∈ S, (X.presheaf.germ U'.1 _ hU').hom (aux_sym_403 i)} := by
    rw [← h_step_29080, ← eq_of_scheme_sheaf_lem_270, eq_of_scheme_sheaf_lem_296 _ U' hU', h_step_36136, Ideal.map_span,
      Set.image_singleton, map_prod]
  have h_step_206 : ∀ w ∈ Y.aux_sym_7565 b, w ∈ Y.aux_sym_5398 b q := fun w hw =>
    ⟨1, (Ideal.ne_top_iff_one _).mp q.isPrime.ne_top, by simpa using hw⟩
  have aux_sym_6589 : Y₀.x c / Y₀.x b₀ ∈ Y.aux_sym_5398 b q :=
    h_step_206 _ (hb (Algebra.subset_adjoin ⟨c, rfl⟩))
  have hv' : (Y₀.x c / Y₀.x b₀)⁻¹ ∈ Y.aux_sym_5398 b q := by
    rw [inv_div]
    set a : Y₀.aux_sym_7565 c := ⟨Y₀.x b₀ / Y₀.x c, Algebra.subset_adjoin ⟨b₀, rfl⟩⟩
    have h1 := h_step_48278 (h_step_2939.symm (algebraMap _ _ a))
    rw [RingEquiv.apply_symm_apply] at h1
    have h3 : (a : K) = schemeRingHomDef_15 h_step_565 hg₀ _ (h_step_2939.symm (algebraMap _ _ a)) :=
      (alg_hom_eq_of_subalgebra_lem_5 _ q₀ a).symm.trans h1
    have h2 := eq_of_scheme_lem_279 π hg₀ hg hπ ((ι b).base q) (h_step_2939.symm (algebraMap _ _ a))
    change (a : K) ∈ Y.aux_sym_5398 b q
    rw [h3, ← h2]
    exact h_step_49015 _
  have aux_sym_10642 : Y₀.x c / Y₀.x b₀ ≠ 0 := div_ne_zero (Y₀.x_ne c) (Y₀.x_ne b₀)
  obtain ⟨h_step_53987, a, l, h1, h2, h3, h4, h5⟩ := kaehler_finset_ne_zero_of_scheme_lem_2 hg hK b q hq _ e he
    (fun l => (π.stalkMap ((ι b).base q)).hom (e₀ l)) _ aux_sym_8602 (hE.symm.trans h_step_29080) hreg _ h_step_50856 S
    h_step_3470 _ aux_sym_6589 hv' aux_sym_10642 (fun l => aeval Y₀.x (g l) / Y₀.x b₀ ^ d) (fun l => by
      dsimp only
      rw [eq_of_scheme_lem_279 π hg₀ hg hπ _ (e₀ l), he₀ l, div_pow]
      field_simp [Y₀.x_ne c, Y₀.x_ne b₀])
  refine ⟨h_step_53987, a, l, h1, h2, fun h => h3 (by simp only [h, zero_div]), h4, h5⟩

end AuxNs3109

open AuxNs3109 in
theorem aux_lem_24282 : auxDef_6532 := by
  intro h_step_11635 h_step_2395 h_step_15330 h_step_28962 k K _ _ _ _ Y₀ n s d g hK hg aux_sym_8036
  obtain ⟨X₀, f₀, ι₀, h_step_565, hc₀⟩ := h_step_15330 k K Y₀
  have h_step_37913 : schemeAlgHomDef_12 Y₀ f₀ h_step_565 ι₀ := hc₀
  have hg₀ := of_scheme_lem_389 h_step_37913
  obtain ⟨J₀, hJ₀⟩ := sheaf_ideal_eq_of_scheme_lem h_step_37913 hg₀ g hg
  obtain ⟨t₀, ht₀, h_step_43443⟩ := exists_of_scheme_lem_5 h_step_11635 ⟨ι₀, h_step_565, hc₀⟩
  obtain ⟨Y₁, η₁, ⟨ι₁, hc₁⟩, hη₁, hch₁⟩ := h_step_28962 k K Y₀ X₀ f₀ h_step_565 t₀ ⟨ι₀, hc₀⟩ ht₀
  have hg₁ := of_scheme_lem_389 hc₁
  have := of_scheme_lem_491 hc₁
  have := h_step_43443
  have : QuasiCompact (t₀.auxDef_109 ≫ f₀) := of_scheme_lem_109 hc₁
  have hJ₁ : J₀.comap t₀.auxDef_109 ≠ ⊥ := comap_ne_lem h_step_37913 hg₀ hJ₀ aux_sym_8036 t₀.auxDef_109 hg₁ hη₁
  obtain ⟨t₁, ht₁, h_step_31558, h_step_47782, h_step_52795⟩ := h_step_2395 k t₀.top (t₀.auxDef_109 ≫ f₀) (J₀.comap t₀.auxDef_109) hJ₁
  obtain ⟨Y, η₂, ⟨ι₂, hc₂⟩, hη₂, hch₂⟩ := h_step_28962 k K Y₁ t₀.top (t₀.auxDef_109 ≫ f₀) η₁ t₁ ⟨ι₁, hc₁⟩ ht₁
  have hg₂ := of_scheme_lem_389 hc₂
  rw [← Scheme.IdealSheafData.comap_comp] at h_step_47782
  rw [comap_eq_of_scheme_sheaf_lem_202, ← Scheme.IdealSheafData.comap_comp] at h_step_52795
  refine ⟨Y, fun b => ?_⟩
  have aux_sym_8090 : Algebra.Smooth k (Y.aux_sym_7565 b) := aux_lem_24680 hc₂ h_step_31558 b
  obtain ⟨b₁, hb₁⟩ := hch₂ b
  obtain ⟨b₀, hb₀⟩ := hch₁ b₁
  refine ⟨aux_sym_8090, b₀, hb₀.trans hb₁, fun q hq => ?_⟩
  exact kaehler_finset_ne_zero_of_scheme_lem h_step_37913 hg₀ hK hJ₀ hc₂ hg₂ (t₁.auxDef_109 ≫ t₀.auxDef_109)
    (by rw [← Category.assoc, hη₂, hη₁]) h_step_47782 h_step_52795 b b₀ (hb₀.trans hb₁) q hq

end aux_sym_5167.AuxNs5459.AuxNs376
