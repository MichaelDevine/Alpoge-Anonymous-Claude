import Proofs.CoreArithmetic.GenusMatrixLinearLe
import Proofs.CoreArithmetic.CoreArithmeticNs1042ConvexMeasureStruct48

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs1042

open Genus.ArtinGaloisNs2220
open Genus.ArtinGaloisNs2220 Set Cone Genus
open scoped LaurentSeries

namespace PolynomialRingsNs2080

variable {g n : ℕ} {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']

theorem core_arithmetic_eq_lem_25308 (C : CoreArithmeticNs2430 R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [CoreArithmeticNs2430.map, CoreArithmeticNs2430.mk.injEq, true_and]
  funext j
  ext n
  simp [HahnSeries.map_coeff]

theorem matrix_eq_lem_46 (D : SchemesCurvesNs12 R g n) (ρ : R →+* R') (σ : R' →+* R'') :
    (D.map ρ).map σ = D.map (σ.comp ρ) := by
  have h := core_arithmetic_eq_lem_25308 D.toCoreArithmeticNs2430 ρ σ
  simp only [SchemesCurvesNs12.map, h]
  rfl

theorem core_arithmetic_eq_lem_19632 (C : CoreArithmeticNs2430 R g) (ρ : R →+* R') (j : ℕ) (w : ℤ) :
    (C.map ρ).c j w = ρ (C.c j w) := by
  simp [CoreArithmeticNs2430.c, CoreArithmeticNs2430.map, HahnSeries.map_coeff]

theorem artin_galois_eq_lem_9782 (D : SchemesCurvesNs12 R g n) (ρ : R →+* R') (p : WittSubspaceNs16 n) :
    (D.map ρ).wittSubspaceDef_20 p = ρ (D.wittSubspaceDef_20 p) := by
  rcases p with ⟨j, w⟩ | ⟨i, j⟩
  · exact core_arithmetic_eq_lem_19632 D.toCoreArithmeticNs2430 ρ j w
  · rfl

theorem polynomial_rings_eq_lem_6930 {C D : CoreArithmeticNs2430 R g} (hg : C.card_le_of_prime_lem_16 = D.card_le_of_prime_lem_16) (hc : ∀ j w, C.c j w = D.c j w) :
    C = D := by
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

theorem inj_prop_lem_2 {ρ : R →+* R'} (hρ : Function.Injective ρ) {x y : R⸨X⸩}
    (h : x.map ρ = y.map ρ) : x = y := by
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

theorem core_arithmetic_prop_lem_64 (val_fld_4704 : Genus.IdealCoeffStruct) {C D E : CoreArithmeticNs2430 R g} {μ ν : Rˣ} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h1 : C.MatrixLinearNs62 D μ Φ) (h2 : D.MatrixLinearNs62 E ν Ψ) : C.MatrixLinearNs62 E (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((val_fld_4704 R).2 μ).2 Φ h1.1).2.1 ν Ψ h2.1, ?_⟩
  rw [← h2.2, ← h1.2, Subalgebra.map_map]
  rfl

theorem core_arithmetic_eq_of_matrix_lem_14 (ρ : R →+* R') (T : R⸨X⸩) (j : ℕ) : (T ^ j).map ρ = (T.map ρ) ^ j := by
  induction j with
  | zero =>
    rw [pow_zero, pow_zero]
    exact HahnSeries.map_one ρ.toMonoidWithZeroHom
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    exact HahnSeries.map_mul ρ.toNonUnitalRingHom

theorem core_arithmetic_eq_of_coeff_lem_6 (μ : Rˣ) (p q : ℕ → R) (hq : ∀ l : ℕ, q l = ((μ ^ (l : ℤ) : Rˣ) : R) * p l)
    (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (hΦ : ∀ y n, (Φ y).coeff n = ((μ ^ n : Rˣ) : R) * y.coeff n)
    (y : R⸨X⸩) : value_2 q (Φ y) = value_2 p y := by
  unfold value_2
  congr 1
  funext l
  rw [hΦ, hq]
  have h1 : ((μ ^ (-(l : ℤ)) : Rˣ) : R) * ((μ ^ (l : ℤ) : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
  linear_combination (y.coeff (-(l : ℤ)) * p l) * h1

theorem artin_galois_prop_lem_444 (hPL : CoreArithmeticStruct500) (h_step_hyp_30772 : Genus.MatrixLinearNs1716) (D : SchemesCurvesNs12 R g n) (core_arithmetic_eq_lem_15176 : D.CoreArithmeticModelNs)
    (ρ : R →+* R') : (D.map ρ).CoreArithmeticModelNs :=
  ⟨((h_step_hyp_30772 R g D.toCoreArithmeticNs2430 core_arithmetic_eq_lem_15176.1).2.2.2.2.2.1 R' ρ).1,
    fun i => (((hPL R g D.toCoreArithmeticNs2430 core_arithmetic_eq_lem_15176.1).2 (D.val i) (core_arithmetic_eq_lem_15176.2 i)).2.2.2.2.1 R' ρ).1⟩

theorem core_arithmetic_prop_lem_1032 (hPL : CoreArithmeticStruct500) (h_step_hyp_30772 : Genus.MatrixLinearNs1716) (D : SchemesCurvesNs12 R g n) (core_arithmetic_eq_lem_15176 : D.CoreArithmeticModelNs)
    (ρ : R →+* R') (h : D.ArtinGaloisNs2700) : (D.map ρ).ArtinGaloisNs2700 := by
  obtain ⟨T, hT, h_step_hyp_1460⟩ := h
  refine ⟨T.map ρ, ⟨?_, fun m hm => ?_⟩, fun j hj => ⟨?_, fun i => ?_⟩⟩
  · show ρ (T.coeff _) = 1
    rw [hT.1, map_one]
  · simp [HahnSeries.map_coeff, hT.2 m hm]
  · rw [← core_arithmetic_eq_of_matrix_lem_14]
    exact ((h_step_hyp_30772 R g D.toCoreArithmeticNs2430 core_arithmetic_eq_lem_15176.1).2.2.2.2.2.1 R' ρ).2.2.2.1 _ (h_step_hyp_1460 j hj).1
  · rw [← core_arithmetic_eq_of_matrix_lem_14]
    have := (((hPL R g D.toCoreArithmeticNs2430 core_arithmetic_eq_lem_15176.1).2 (D.val i) (core_arithmetic_eq_lem_15176.2 i)).2.2.2.2.1 R' ρ).2 (T ^ j)
    show value_2 (ρ ∘ D.val i) ((T ^ j).map ρ) = 0
    rw [this, (h_step_hyp_1460 j hj).2 i, map_zero]

end PolynomialRingsNs2080

theorem PolynomialRingsNs2080 : IsCoreArithmeticEqPred1358 := by
  intro mvpoly_poly_eventually_lem_40 g n S₀ Q co cell hg hD K _ _ r M M' sumDef_264 _ polynomial_rings_eq_lem_5442 O ev μ matrix_linear_eq_lem_8968 core_arithmetic_prop_lem_2620 IsSumExistsPred28
  obtain ⟨h_step_hyp_16378, log_height_finrank_le_lem_62, hsurj, det_exists_lem_30⟩ := matrix_linear_eq_lem_8968
  have := h_step_hyp_16378
  have hPL := mvpoly_poly_eventually_lem_40.core_arithmetic_eq_lem_4442
  have h_step_hyp_30772 := mvpoly_poly_eventually_lem_40.cells.core_arithmetic_eq_lem_24118.val_fld_5560
  have hsub : algebraMap O K = O.subtype := RingHom.ext fun _ => rfl
  have hinj : Function.Injective O.subtype := Subtype.val_injective
  have h_step_hyp_47216 : IsUnit (small g : O) := by
    have coeff_ne_zero_of_val_lem : (small g : K) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hinv : ((small g : K))⁻¹ ∈ O := by simpa using log_height_finrank_le_lem_62 ((small g : ℚ)⁻¹)
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (by simp [coeff_ne_zero_of_val_lem])⟩
  obtain ⟨a, D, h_step_hyp_43102, mvpoly_poly_supp_mem_lem_114, hnb⟩ := mvpoly_poly_eventually_lem_40.val_fld_2182.2 O K (Fin r) g n M M' μ hg h_step_hyp_47216 sumDef_264.2 polynomial_rings_eq_lem_5442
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
  rw [hsub] at mvpoly_poly_supp_mem_lem_114
  obtain ⟨b, h_step_hyp_26574⟩ := polynomial_rings_eq_lem_5442.1 a
  obtain ⟨⟨-, h_le_hyp_2696, -⟩, h_step_hyp_17900, Φ₁, hΦ₁, -⟩ := id h_step_hyp_26574
  obtain ⟨C'', Φ₂, -, h_le_hyp_5540, h_step_hyp_52338, hΦ₂, -, hn2, -⟩ :=
    (h_step_hyp_30772 K g (M' a).toCoreArithmeticNs2430 h_step_hyp_17900.1).2.2.2.2.1 μ
  have h_eq_hyp_788 : (M' a).toCoreArithmeticNs2430.CoreArithmeticNs2712 μ (D.toCoreArithmeticNs2430.map O.subtype) :=
    ⟨mvpoly_poly_supp_mem_lem_114.1, fun j w => mvpoly_poly_supp_mem_lem_114.2 (Sum.inl (j, w))⟩
  have h_step_hyp_27502 : D.toCoreArithmeticNs2430.map O.subtype = C'' := PolynomialRingsNs2080.core_arithmetic_eq_lem_634 h_eq_hyp_788 h_le_hyp_5540
  have h_exists_hyp_264 : D.PolynomialRingsNs74 := PolynomialRingsNs2080.polynomial_rings_prop_of_inj_lem_46 hinj D.toCoreArithmeticNs2430 (h_step_hyp_27502 ▸ hn2 h_le_hyp_2696)
  refine ⟨D, Φ₁.trans Φ₂, h_step_hyp_43102, h_exists_hyp_264, ⟨?_, fun i j => ?_⟩, ?_, ?_⟩
  · show M.toCoreArithmeticNs2430.MatrixLinearNs62 (D.toCoreArithmeticNs2430.map O.subtype) μ (Φ₁.trans Φ₂)
    rw [h_step_hyp_27502]
    simpa using PolynomialRingsNs2080.core_arithmetic_prop_lem_64 mvpoly_poly_eventually_lem_40.cells.core_arithmetic_eq_lem_24118.val_fld_4804 hΦ₁.1 h_step_hyp_52338
  · rw [hΦ₁.2 i j, AlgEquiv.trans_apply]
    exact (PolynomialRingsNs2080.core_arithmetic_eq_of_coeff_lem_6 μ _ _ (fun l => mvpoly_poly_supp_mem_lem_114.2 (Sum.inr (i, l))) Φ₂ hΦ₂ _).symm
  ·
    intro h_step_hyp_23802
    have h_step_hyp_48420 : IsLocalRing.maximalIdeal O = RingHom.ker ev := det_exists_lem_30.symm
    let ψ : IsLocalRing.ResidueField O ≃+* ℂ :=
      (Ideal.quotEquivOfEq h_step_hyp_48420).trans (RingHom.quotientKerEquivOfSurjective hsurj)
    have hψ : (ψ.symm : ℂ →+* IsLocalRing.ResidueField O).comp ev = IsLocalRing.residue O := by
      ext x
      apply ψ.injective
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
      show ev x = (RingHom.quotientKerEquivOfSurjective hsurj)
        ((Ideal.quotEquivOfEq h_step_hyp_48420) (Ideal.Quotient.mk _ x))
      rw [Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
    have core_arithmetic_eq_lem_15176 : (D.map ev).CoreArithmeticModelNs := PolynomialRingsNs2080.artin_galois_prop_lem_444 hPL h_step_hyp_30772 D h_step_hyp_43102 ev
    have := PolynomialRingsNs2080.core_arithmetic_prop_lem_1032 hPL h_step_hyp_30772 (D.map ev) core_arithmetic_eq_lem_15176
      (ψ.symm : ℂ →+* IsLocalRing.ResidueField O) h_step_hyp_23802
    rw [PolynomialRingsNs2080.matrix_eq_lem_46, hψ] at this
    exact hnb this
  · intro hμ hap
    subst hμ
    have h_step_hyp_40776 : ∀ p, (M' a).wittSubspaceDef_20 p = (D.wittSubspaceDef_20 p : K) := by
      intro p
      have := mvpoly_poly_supp_mem_lem_114.2 p
      rw [PolynomialRingsNs2080.artin_galois_eq_lem_9782] at this
      simpa using this.symm
    have hcell : (M' a).card_le_of_prime_lem_16 ∈ Set.range cell := by
      rw [hD.cells.2.2]; exact ⟨h_step_hyp_17900.1.card, h_step_hyp_17900.1.range⟩
    obtain ⟨S, hS⟩ := hcell
    have h_step_hyp_30238 : D.card_le_of_prime_lem_16 = cell S := by
      rw [hS]; exact mvpoly_poly_supp_mem_lem_114.1
    have hdisc := hD.discr O D S h_step_hyp_47216 h_step_hyp_43102 h_exists_hyp_264 h_step_hyp_30238
    obtain ⟨l, hl⟩ := (hdisc ℂ ev).2 hap
    refine ⟨(S, (M' a).wittSubspaceDef_20 ∘ co),
      (hD.forms K M sumDef_264 _).2 ⟨b, M' a, by show M.CoreArithmeticNs3540 (cell S) b (M' a); rw [hS]; exact h_step_hyp_26574,
        rfl⟩, fun p => ?_, l, ?_⟩
    · simp only [Function.comp, h_step_hyp_40776]
      exact (D.wittSubspaceDef_20 _).2
    · have hu : IsUnit (MvPolynomial.aeval (D.wittSubspaceDef_20 ∘ co) (Q.δ S l)) := by
        by_contra h_eq_hyp_2426
        apply hl
        rw [← RingHom.mem_ker, det_exists_lem_30]
        exact (IsLocalRing.mem_maximalIdeal _).2 h_eq_hyp_2426
      rw [ValuationSubring.valuation_eq_one_iff] at hu
      refine (congrArg O.valuation ?_).trans hu
      rw [MvPolynomial.aeval_eq_eval₂Hom]
      change _ = O.subtype _
      rw [MvPolynomial.map_aeval]
      have hx : (S, (M' a).wittSubspaceDef_20 ∘ co).2 = fun i => O.subtype (D.wittSubspaceDef_20 (co i)) := by
        funext p
        simp [h_step_hyp_40776]
      rw [hx, RingHom.ext_int (algebraMap ℤ K) (O.subtype.comp (algebraMap ℤ O))]
      rfl

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs1042
