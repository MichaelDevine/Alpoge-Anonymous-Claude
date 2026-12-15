import Proofs.CoreArithmetic.GenusMatrixLinearLe
import Proofs.CoreArithmetic.ArtinGaloisNs2220CoreArithmeticEq

noncomputable section

namespace Arithmetic2.MilnorWood.Genus.ArtinGaloisNs2220

open PolynomialRingsNs50 (ConvexMeasureNs20)
open LinearRecurrenceNs140 (IsAnalyticNatDegNormEventuallyPred IsSeparableProdEventuallyPred)
open PolynomialRingsNs50 (ConvexMeasureNs20)
open LinearRecurrenceNs140 (IsAnalyticNatDegNormEventuallyPred IsSeparableProdEventuallyPred)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace PolynomialRingsNs698

variable {g : ℕ} {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']

theorem matrix_eq_lem_46 (C : CoreArithmeticNs2430 R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [CoreArithmeticNs2430.map, CoreArithmeticNs2430.mk.injEq, true_and]
  funext j
  ext n
  simp [HahnSeries.map_coeff]

theorem core_arithmetic_eq_lem_19632 (C : CoreArithmeticNs2430 R g) (ρ : R →+* R') (j : ℕ) (w : ℤ) :
    (C.map ρ).c j w = ρ (C.c j w) := by
  simp [CoreArithmeticNs2430.c, CoreArithmeticNs2430.map, HahnSeries.map_coeff]

theorem polynomial_rings_eq_lem_6930 {C D : CoreArithmeticNs2430 R g} (hg : C.card_le_of_prime_lem_16 = D.card_le_of_prime_lem_16) (hc : ∀ j w, C.c j w = D.c j w) : C = D := by
  cases C
  cases D
  simp only [CoreArithmeticNs2430.mk.injEq]
  refine ⟨hg, ?_⟩
  funext j
  ext n
  have := hc j (n + j)
  simpa [CoreArithmeticNs2430.c] using this

theorem core_arithmetic_eq_lem_634 {C D D' : CoreArithmeticNs2430 R g} {μ : Rˣ} (h : C.CoreArithmeticNs2712 μ D) (h' : C.CoreArithmeticNs2712 μ D') :
    D = D' :=
  polynomial_rings_eq_lem_6930 (h.1.trans h'.1.symm) fun j w => by rw [h.2, h'.2]

theorem inj_prop_lem_2 {ρ : R →+* R'} (hρ : Function.Injective ρ) {x y : R⸨X⸩} (h : x.map ρ = y.map ρ) :
    x = y := by
  ext n
  apply hρ
  have := congrArg (fun z : R'⸨X⸩ => z.coeff n) h
  simpa [HahnSeries.map_coeff] using this

theorem polynomial_rings_prop_of_inj_lem_46 {ρ : R →+* R'} (hρ : Function.Injective ρ) (D : CoreArithmeticNs2430 R g)
    (h : (D.map ρ).PolynomialRingsNs74) : D.PolynomialRingsNs74 := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨inj_prop_lem_2 hρ ?_, fun k hk hgk => ?_⟩
  · rw [show (D.f (2 * g)).map ρ = (D.map ρ).f (2 * g) from rfl, h1]
    ext n
    simp [HahnSeries.map_coeff, HahnSeries.coeff_single]
  · have := h2 k hk hgk
    simp only [CoreArithmeticNs2430.map, HahnSeries.map_coeff] at this
    exact (map_eq_zero_iff ρ hρ).1 (by simpa [CoreArithmeticNs2430.top] using this)

theorem core_arithmetic_prop_lem_64 (val_fld_4704 : IdealCoeffStruct) {C D E : CoreArithmeticNs2430 R g} {μ ν : Rˣ} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h1 : C.MatrixLinearNs62 D μ Φ) (h2 : D.MatrixLinearNs62 E ν Ψ) : C.MatrixLinearNs62 E (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((val_fld_4704 R).2 μ).2 Φ h1.1).2.1 ν Ψ h2.1, ?_⟩
  rw [← h2.2, ← h1.2, Subalgebra.map_map]
  rfl

end PolynomialRingsNs698

theorem PolynomialRingsNs698 : IsCoreArithmeticEqPred1810 := by
  intro cells g S₀ Q co cell hg hD K _ _ r C C' sumDef_264 _ polynomial_rings_eq_lem_5442 O ev μ matrix_linear_eq_lem_8968 core_arithmetic_prop_lem_2620 IsSumExistsPred28
  obtain ⟨h_step_hyp_16378, log_height_finrank_le_lem_62, hsurj, det_exists_lem_30⟩ := matrix_linear_eq_lem_8968
  have := h_step_hyp_16378
  have hsub : algebraMap O K = O.subtype := RingHom.ext fun _ => rfl
  have hinj : Function.Injective (algebraMap O K) := by
    rw [hsub]; exact Subtype.val_injective
  have h_step_hyp_47216 : IsUnit (small g : O) := by
    have coeff_ne_zero_of_val_lem : (small g : K) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hinv : ((small g : K))⁻¹ ∈ O := by simpa using log_height_finrank_le_lem_62 ((small g : ℚ)⁻¹)
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (by simp [coeff_ne_zero_of_val_lem])⟩
  obtain ⟨a, D, h_step_hyp_43102, mvpoly_poly_supp_mem_lem_114, hnb⟩ := cells.matrix_linear_mem_of_val_lem_10 O K (Fin r) g C C' μ hg h_step_hyp_47216 sumDef_264.1 polynomial_rings_eq_lem_5442
    (by
      obtain ⟨a, ha⟩ := core_arithmetic_prop_lem_2620
      exact ⟨a, fun p hp => ⟨⟨_, ha p hp⟩, rfl⟩⟩)
    (by
      intro a
      obtain ⟨p, hp, core_arithmetic_eq_lem_15176⟩ := IsSumExistsPred28 a
      refine ⟨p, hp, ?_⟩
      rintro ⟨y, hy, hyx⟩
      rw [SetLike.mem_coe, ValuationSubring.valuation_lt_one_iff] at hy
      rw [ValuationSubring.algebraMap_apply] at hyx
      rw [hyx] at hy
      exact absurd core_arithmetic_eq_lem_15176 (not_le.mpr hy))
  obtain ⟨b, h_step_hyp_26574⟩ := polynomial_rings_eq_lem_5442.1 a
  obtain ⟨⟨-, h_step_hyp_35444, -, Φ₁, hΦ₁, -⟩, h_le_hyp_2696, -⟩ := id h_step_hyp_26574
  obtain ⟨C'', Φ₂, -, h_le_hyp_5540, h_step_hyp_52338, -, -, hn2, -⟩ :=
    (cells.core_arithmetic_eq_lem_24118.val_fld_5560 K g (C' a) h_step_hyp_35444).2.2.2.2.1 μ
  have h_step_hyp_27502 : D.map (algebraMap O K) = C'' := PolynomialRingsNs698.core_arithmetic_eq_lem_634 mvpoly_poly_supp_mem_lem_114 h_le_hyp_5540
  have h_exists_hyp_264 : D.PolynomialRingsNs74 := PolynomialRingsNs698.polynomial_rings_prop_of_inj_lem_46 hinj D (h_step_hyp_27502 ▸ hn2 h_le_hyp_2696)
  refine ⟨D, Φ₁.trans Φ₂, h_step_hyp_43102, h_exists_hyp_264, ?_, ?_, ?_⟩
  · rw [← hsub, h_step_hyp_27502]
    simpa using PolynomialRingsNs698.core_arithmetic_prop_lem_64 cells.core_arithmetic_eq_lem_24118.val_fld_4804 hΦ₁ h_step_hyp_52338
  ·
    intro h_step_hyp_23802
    have h_step_hyp_48420 : maximalIdeal O = RingHom.ker ev := det_exists_lem_30.symm
    let ψ : ResidueField O ≃+* ℂ :=
      (Ideal.quotEquivOfEq h_step_hyp_48420).trans (RingHom.quotientKerEquivOfSurjective hsurj)
    have hψ : (ψ.symm : ℂ →+* ResidueField O).comp ev = residue O := by
      ext x
      apply ψ.injective
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
      show ev x = (RingHom.quotientKerEquivOfSurjective hsurj)
        ((Ideal.quotEquivOfEq h_step_hyp_48420) (Ideal.Quotient.mk _ x))
      rw [Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
    have core_arithmetic_eq_lem_15176 : (D.map ev).CoreArithmeticModelNs := ((cells.core_arithmetic_eq_lem_24118.val_fld_5560 O g D h_step_hyp_43102).2.2.2.2.2.1 ℂ ev).1
    have := (cells.val_fld_4366 ℂ g (D.map ev) hg core_arithmetic_eq_lem_15176).2.2.2 (ResidueField O) ψ.symm h_step_hyp_23802
    rw [PolynomialRingsNs698.matrix_eq_lem_46, hψ] at this
    exact hnb this
  · intro hμ hic
    subst hμ
    have h_step_hyp_40776 : ∀ j w, (C' a).c j w = (D.c j w : K) := by
      intro j w
      have := mvpoly_poly_supp_mem_lem_114.2 j w
      rw [PolynomialRingsNs698.core_arithmetic_eq_lem_19632, ValuationSubring.algebraMap_apply] at this
      simpa using this.symm
    have hcell : (C' a).card_le_of_prime_lem_16 ∈ Set.range cell := by
      rw [hD.cells.2.2]; exact ⟨h_step_hyp_35444.card, h_step_hyp_35444.range⟩
    obtain ⟨S, hS⟩ := hcell
    have h_step_hyp_30238 : D.card_le_of_prime_lem_16 = cell S := by
      rw [hS]; exact mvpoly_poly_supp_mem_lem_114.1
    have hdisc := hD.discr O D S h_step_hyp_47216 h_step_hyp_43102 h_exists_hyp_264 h_step_hyp_30238
    obtain ⟨l, hl⟩ := (hdisc ℂ ev).2 hic
    refine ⟨(S, (C' a).combinatorics_graph_eq_of_finrank_lem co),
      (hD.forms K C sumDef_264 _).2 ⟨b, C' a, by rw [hS]; exact h_step_hyp_26574, rfl⟩,
      fun p => ?_, l, ?_⟩
    · simp only [CoreArithmeticNs2430.combinatorics_graph_eq_of_finrank_lem, h_step_hyp_40776]
      exact (D.c _ _).2
    · have hu : IsUnit (MvPolynomial.aeval (D.combinatorics_graph_eq_of_finrank_lem co) (Q.δ S l)) := by
        by_contra h_eq_hyp_2426
        apply hl
        rw [← RingHom.mem_ker, det_exists_lem_30]
        exact (IsLocalRing.mem_maximalIdeal _).2 h_eq_hyp_2426
      rw [ValuationSubring.valuation_eq_one_iff] at hu
      refine (congrArg O.valuation ?_).trans hu
      rw [MvPolynomial.aeval_eq_eval₂Hom]
      change _ = O.subtype _
      rw [MvPolynomial.map_aeval]
      have hx : (S, (C' a).combinatorics_graph_eq_of_finrank_lem co).2 = fun i => O.subtype (D.combinatorics_graph_eq_of_finrank_lem co i) := by
        funext p
        simp [CoreArithmeticNs2430.combinatorics_graph_eq_of_finrank_lem, h_step_hyp_40776]
      rw [hx, RingHom.ext_int (algebraMap ℤ K) (O.subtype.comp (algebraMap ℤ O))]

end Arithmetic2.MilnorWood.Genus.ArtinGaloisNs2220
