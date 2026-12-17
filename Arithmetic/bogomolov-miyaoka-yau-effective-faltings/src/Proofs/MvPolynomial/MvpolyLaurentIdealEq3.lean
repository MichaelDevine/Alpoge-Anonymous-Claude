import Proofs.LaurentSeries.LaurentAlgHomSubalgebraEq
import Proofs.General.AuxLemmas773

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs4853

open AuxNs204 (AuxNs66)
open AuxNs5779 (polyComplexEventuallyDef_2 complexAnalyticEventuallyDef_20)
open AuxNs204 (AuxNs66)
open AuxNs5779 (polyComplexEventuallyDef_2 complexAnalyticEventuallyDef_20)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace AuxNs2196

variable {g : ℕ} {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']

theorem aux_eq_lem_195 (C : AuxStruct209 R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [AuxStruct209.map, AuxStruct209.mk.injEq, true_and]
  funext j
  ext n
  simp [HahnSeries.map_coeff]

theorem eq_of_ring_hom_lem_345 (C : AuxStruct209 R g) (ρ : R →+* R') (j : ℕ) (w : ℤ) :
    (C.map ρ).c j w = ρ (C.c j w) := by
  simp [AuxStruct209.c, AuxStruct209.map, HahnSeries.map_coeff]

theorem aux_eq_lem_15516 {C D : AuxStruct209 R g} (hg : C.aux_sym_7455 = D.aux_sym_7455) (hc : ∀ j w, C.c j w = D.c j w) : C = D := by
  cases C
  cases D
  simp only [AuxStruct209.mk.injEq]
  refine ⟨hg, ?_⟩
  funext j
  ext n
  have := hc j (n + j)
  simpa [AuxStruct209.c] using this

theorem aux_eq_lem_504 {C D D' : AuxStruct209 R g} {μ : Rˣ} (h : C.AuxNs4645 μ D) (h' : C.AuxNs4645 μ D') :
    D = D' :=
  aux_eq_lem_15516 (h.1.trans h'.1.symm) fun j w => by rw [h.2, h'.2]

theorem aux_lem_462 {ρ : R →+* R'} (hρ : Function.Injective ρ) {x y : R⸨X⸩} (h : x.map ρ = y.map ρ) :
    x = y := by
  ext n
  apply hρ
  have := congrArg (fun z : R'⸨X⸩ => z.coeff n) h
  simpa [HahnSeries.map_coeff] using this

theorem of_ring_hom_lem_179 {ρ : R →+* R'} (hρ : Function.Injective ρ) (D : AuxStruct209 R g)
    (h : (D.map ρ).AuxNs285) : D.AuxNs285 := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨aux_lem_462 hρ ?_, fun k hk hgk => ?_⟩
  · rw [show (D.f (2 * g)).map ρ = (D.map ρ).f (2 * g) from rfl, h1]
    ext n
    simp [HahnSeries.map_coeff, HahnSeries.coeff_single]
  · have := h2 k hk hgk
    simp only [AuxStruct209.map, HahnSeries.map_coeff] at this
    exact (map_eq_zero_iff ρ hρ).1 (by simpa [AuxStruct209.top] using this)

theorem of_laurent_alg_hom_lem (aux_sym_7773 : auxDef_12298) {C D E : AuxStruct209 R g} {μ ν : Rˣ} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h1 : C.AuxNs199 D μ Φ) (h2 : D.AuxNs199 E ν Ψ) : C.AuxNs199 E (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((aux_sym_7773 R).2 μ).2 Φ h1.1).2.1 ν Ψ h2.1, ?_⟩
  rw [← h2.2, ← h1.2, Subalgebra.map_map]
  rfl

end AuxNs2196

theorem AuxNs2196 : auxDef_8425 := by
  intro cells g S₀ Q co cell hg hD K _ _ r C C' aux_sym_4336 _ aux_sym_8119 O ev μ aux_sym_7039 aux_sym_7472 aux_sym_1561
  obtain ⟨h_step_14422, aux_sym_8683, hsurj, aux_sym_5181⟩ := aux_sym_7039
  have := h_step_14422
  have hsub : algebraMap O K = O.subtype := RingHom.ext fun _ => rfl
  have hinj : Function.Injective (algebraMap O K) := by
    rw [hsub]; exact Subtype.val_injective
  have h_step_41736 : IsUnit (small g : O) := by
    have aux_sym_8036 : (small g : K) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hinv : ((small g : K))⁻¹ ∈ O := by simpa using aux_sym_8683 ((small g : ℚ)⁻¹)
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (by simp [aux_sym_8036])⟩
  obtain ⟨a, D, h_step_38058, aux_sym_9897, hnb⟩ := cells.aux_sym_9131 O K (Fin r) g C C' μ hg h_step_41736 aux_sym_4336.1 aux_sym_8119
    (by
      obtain ⟨a, ha⟩ := aux_sym_7472
      exact ⟨a, fun p hp => ⟨⟨_, ha p hp⟩, rfl⟩⟩)
    (by
      intro a
      obtain ⟨p, hp, aux_sym_6589⟩ := aux_sym_1561 a
      refine ⟨p, hp, ?_⟩
      rintro ⟨y, hy, hyx⟩
      rw [SetLike.mem_coe, ValuationSubring.valuation_lt_one_iff] at hy
      rw [ValuationSubring.algebraMap_apply] at hyx
      rw [hyx] at hy
      exact absurd aux_sym_6589 (not_le.mpr hy))
  obtain ⟨b, h_step_23509⟩ := aux_sym_8119.1 a
  obtain ⟨⟨-, h_step_31245, -, Φ₁, hΦ₁, -⟩, h_step_9951, -⟩ := id h_step_23509
  obtain ⟨C'', Φ₂, -, h_step_19931, h_step_46319, -, -, hn2, -⟩ :=
    (cells.aux_sym_10313.aux_sym_9134 K g (C' a) h_step_31245).2.2.2.2.1 μ
  have h_step_24322 : D.map (algebraMap O K) = C'' := AuxNs2196.aux_eq_lem_504 aux_sym_9897 h_step_19931
  have h_step_30864 : D.AuxNs285 := AuxNs2196.of_ring_hom_lem_179 hinj D (h_step_24322 ▸ hn2 h_step_9951)
  refine ⟨D, Φ₁.trans Φ₂, h_step_38058, h_step_30864, ?_, ?_, ?_⟩
  · rw [← hsub, h_step_24322]
    simpa using AuxNs2196.of_laurent_alg_hom_lem cells.aux_sym_10313.aux_sym_7914 hΦ₁ h_step_46319
  ·
    intro h_step_21078
    have h_step_42838 : maximalIdeal O = RingHom.ker ev := aux_sym_5181.symm
    let ψ : ResidueField O ≃+* ℂ :=
      (Ideal.quotEquivOfEq h_step_42838).trans (RingHom.quotientKerEquivOfSurjective hsurj)
    have hψ : (ψ.symm : ℂ →+* ResidueField O).comp ev = residue O := by
      ext x
      apply ψ.injective
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
      show ev x = (RingHom.quotientKerEquivOfSurjective hsurj)
        ((Ideal.quotEquivOfEq h_step_42838) (Ideal.Quotient.mk _ x))
      rw [Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
    have aux_sym_6589 : (D.map ev).AuxNs91 := ((cells.aux_sym_10313.aux_sym_9134 O g D h_step_38058).2.2.2.2.2.1 ℂ ev).1
    have := (cells.aux_sym_7213 ℂ g (D.map ev) hg aux_sym_6589).2.2.2 (ResidueField O) ψ.symm h_step_21078
    rw [AuxNs2196.aux_eq_lem_195, hψ] at this
    exact hnb this
  · intro hμ hic
    subst hμ
    have h_step_36023 : ∀ j w, (C' a).c j w = (D.c j w : K) := by
      intro j w
      have := aux_sym_9897.2 j w
      rw [AuxNs2196.eq_of_ring_hom_lem_345, ValuationSubring.algebraMap_apply] at this
      simpa using this.symm
    have hcell : (C' a).aux_sym_7455 ∈ Set.range cell := by
      rw [hD.cells.2.2]; exact ⟨h_step_31245.card, h_step_31245.range⟩
    obtain ⟨S, hS⟩ := hcell
    have h_step_26686 : D.aux_sym_7455 = cell S := by
      rw [hS]; exact aux_sym_9897.1
    have hdisc := hD.discr O D S h_step_41736 h_step_38058 h_step_30864 h_step_26686
    obtain ⟨l, hl⟩ := (hdisc ℂ ev).2 hic
    refine ⟨(S, (C' a).aux_sym_313 co),
      (hD.aux_sym_4531 K C aux_sym_4336 _).2 ⟨b, C' a, by rw [hS]; exact h_step_23509, rfl⟩,
      fun p => ?_, l, ?_⟩
    · simp only [AuxStruct209.aux_sym_313, h_step_36023]
      exact (D.c _ _).2
    · have hu : IsUnit (MvPolynomial.aeval (D.aux_sym_313 co) (Q.δ S l)) := by
        by_contra h_step_13830
        apply hl
        rw [← RingHom.mem_ker, aux_sym_5181]
        exact (IsLocalRing.mem_maximalIdeal _).2 h_step_13830
      rw [ValuationSubring.valuation_eq_one_iff] at hu
      refine (congrArg O.valuation ?_).trans hu
      rw [MvPolynomial.aeval_eq_eval₂Hom]
      change _ = O.subtype _
      rw [MvPolynomial.map_aeval]
      have hx : (S, (C' a).aux_sym_313 co).2 = fun i => O.subtype (D.aux_sym_313 co i) := by
        funext p
        simp [AuxStruct209.aux_sym_313, h_step_36023]
      rw [hx, RingHom.ext_int (algebraMap ℤ K) (O.subtype.comp (algebraMap ℤ O))]

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs4853
