import Proofs.CoreArithmetic.WittSubspaceNs1120CoreArithmeticEqPart2

open scoped LaurentSeries
open MvPolynomial

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120
open Cone

variable {g n : ℕ}

private lemma val_eq_lem_108 (L : Type) [Field L] [CharZero L] (g : ℕ) : IsUnit (Genus.small g : L) :=
  IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

private lemma polynomial_rings_prop_of_val_lem_8 {L : Type} [Field L] {O : ValuationSubring L}
    (h : O.valuation (Genus.small g : L) = 1) : IsUnit (Genus.small g : O) :=
  (O.valuation_eq_one_iff _).2 (by simpa using h)

private lemma polynomial_rings_prop_lem_260 {L : Type} [Field L] [CharZero L] {O : ValuationSubring L}
    (h : ∀ c : ℚ, (c : L) ∈ O) : IsUnit (Genus.small g : O) := by
  have coeff_ne_zero_of_val_lem : (Genus.small g : L) ≠ 0 := (val_eq_lem_108 L g).ne_zero
  refine isUnit_iff_exists_inv.2 ⟨⟨(Genus.small g : L)⁻¹, by simpa using h (Genus.small g : ℚ)⁻¹⟩, Subtype.ext ?_⟩
  simp [coeff_ne_zero_of_val_lem]

private lemma polynomial_rings_eq_lem_4618 {R R' : Type} [CommRing R] [CommRing R'] (C : Genus.CoreArithmeticNs2430 R g) (ρ : R →+* R') (j : ℕ) (w : ℤ) :
    (C.map ρ).c j w = ρ (C.c j w) :=
  rfl

private lemma polynomial_rings_eq_lem_7082 {R : Type} [CommRing R] {C C' : Genus.CoreArithmeticNs2430 R g} (hg : C.card_le_of_prime_lem_16 = C'.card_le_of_prime_lem_16)
    (hc : ∀ j w, C.c j w = C'.c j w) : C = C' := by
  cases C
  cases C'
  simp only at hg
  subst hg
  congr
  funext j
  ext n
  simpa [Genus.CoreArithmeticNs2430.c] using hc j (n + j)

private lemma polynomial_rings_eq_of_inj_lem_18 {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'}
    (hρ : Function.Injective ρ) {C C' : Genus.CoreArithmeticNs2430 R g} (h : C.map ρ = C'.map ρ) : C = C' := by
  have hg : C.card_le_of_prime_lem_16 = C'.card_le_of_prime_lem_16 := by simpa [Genus.CoreArithmeticNs2430.map] using congrArg Genus.CoreArithmeticNs2430.card_le_of_prime_lem_16 h
  exact polynomial_rings_eq_lem_7082 hg fun j w => hρ (by rw [← polynomial_rings_eq_lem_4618, ← polynomial_rings_eq_lem_4618, h])

private lemma matrix_linear_eq_lem_104 {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'} (hρ : Function.Injective ρ)
    {M M' : SchemesCurvesNs12 R g n} (h : M.map ρ = M'.map ρ) : M = M' := by
  have hc : M.toCoreArithmeticNs2430 = M'.toCoreArithmeticNs2430 := polynomial_rings_eq_of_inj_lem_18 hρ (congrArg SchemesCurvesNs12.toCoreArithmeticNs2430 h)
  have core_arithmetic_eq_lem_15176 : M.val = M'.val := by
    funext i j
    exact hρ (congrFun (congrFun (congrArg SchemesCurvesNs12.val h) i) j)
  cases M
  cases M'
  simp only at hc core_arithmetic_eq_lem_15176
  subst hc core_arithmetic_eq_lem_15176
  rfl

private lemma artin_galois_eq_lem_9782 {R R' : Type} [CommRing R] [CommRing R'] (M : SchemesCurvesNs12 R g n) (ρ : R →+* R') (p : WittSubspaceNs16 n) :
    (M.map ρ).wittSubspaceDef_20 p = ρ (M.wittSubspaceDef_20 p) := by
  rcases p with ⟨j, w⟩ | ⟨i, k⟩ <;> rfl

private lemma polynomial_rings_prop_lem_1794 (cells : Genus.PolynomialRingsNs50.ConvexMeasureNs20) {R : Type} [CommRing R] (C : Genus.CoreArithmeticNs2430 R g) :
    C.MatrixLinearNs62 C 1 AlgEquiv.refl :=
  ⟨(cells.core_arithmetic_eq_lem_24118.val_fld_4804 R).1, by rw [AlgEquiv.refl_toAlgHom, Subalgebra.map_id]⟩

private lemma polynomial_rings_prop_lem_1974 (cells : Genus.PolynomialRingsNs50.ConvexMeasureNs20) {R : Type} [CommRing R] {C D D' : Genus.CoreArithmeticNs2430 R g}
    {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.MatrixLinearNs62 D 1 Φ) (h' : C.MatrixLinearNs62 D' 1 Ψ) : D.MatrixLinearNs62 D' 1 (Φ.symm.trans Ψ) := by
  have hc := ((cells.core_arithmetic_eq_lem_24118.val_fld_4804 R).2 1).2 Φ h.1
  have hc' := ((cells.core_arithmetic_eq_lem_24118.val_fld_4804 R).2 1⁻¹).2 Φ.symm hc.1
  refine ⟨by simpa using hc'.2.1 1 Ψ h'.1, ?_⟩
  rw [← h.2, ← h'.2, Subalgebra.map_map]
  congr 1
  ext y
  simp

private lemma polynomial_rings_eq_lem_4154 {R : Type} [CommRing R] {M : SchemesCurvesNs12 R g n} (h : M.ArtinGaloisNs20) :
    M.toCoreArithmeticNs2430.CoreArithmeticNs946 fun _ : Unit => 1 := fun L _ _ ρ =>
  ⟨fun _ => ((h L ρ).1 ⟨(), by simp⟩).1, fun _ => ⟨(), by simp⟩⟩

private lemma polynomial_rings_prop_lem_1760 (cells : Genus.PolynomialRingsNs50.ConvexMeasureNs20) (val_fld_2018 : WittSubspaceStruct34) {L : Type} [Field L] [CharZero L]
    {M : SchemesCurvesNs12 L g n} {S : Finset ℕ} (hg : 0 < g) (hM : M.IsForm S) : M.CoreArithmeticNs3540 S 0 M := by
  obtain ⟨⟨hV, hE, hN, hS⟩, h_eq_hyp_9254⟩ := hM
  have matrix_eq_lem_224 : M.polynomial_rings_eq_lem_74 (0 : Fin (2 * g) → L) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 := by
    simp only [Genus.CoreArithmeticNs2430.polynomial_rings_eq_lem_74, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    exact hN.1
  refine ⟨⟨⟨fun _ _ => rfl, hV, hS, AlgEquiv.refl, polynomial_rings_prop_lem_1794 cells M.toCoreArithmeticNs2430, matrix_eq_lem_224⟩, hN,
    (cells.normalForm L g M.toCoreArithmeticNs2430 hg (val_eq_lem_108 L g) hV hE).1⟩, h_eq_hyp_9254, AlgEquiv.refl,
    (val_fld_2018 L g n M hg h_eq_hyp_9254).1, matrix_eq_lem_224⟩

private lemma combinatorics_graph_ne_lem_26 (cells : Genus.PolynomialRingsNs50.ConvexMeasureNs20) (val_fld_3660 : Genus.PolynomialRingsStruct76) {L : Type} [Field L]
    {D : Genus.CoreArithmeticNs2430 L g} (hg : 0 < g) (hD : D.CoreArithmeticModelNs) (hδ : D.CoreArithmeticNs946 fun _ : Unit => 1) : ¬ D.ArtinGaloisNs2700 := fun hb =>
  (val_fld_3660 L g D D hg hD).2.2 hδ L (RingHom.id L) ((cells.val_fld_4366 L g D hg hD).2.2.2 L (RingHom.id L) hb)

private lemma val_exists_lem_100 (maximal : Genus.IsArtinGaloisLePred) (val_fld_3660 : Genus.PolynomialRingsStruct76) {L : Type} [Field L]
    {O : ValuationSubring L} (hg : 0 < g) (hs : IsUnit (Genus.small g : O)) {D₀ : Genus.CoreArithmeticNs2430 O g}
    {D' : Genus.CoreArithmeticNs2430 L g} {Φ : L⸨X⸩ ≃ₐ[L] L⸨X⸩} (h₀ : D₀.CoreArithmeticModelNs) (hδ : D₀.CoreArithmeticNs946 fun _ : Unit => 1)
    (hV : D'.CoreArithmeticModelNs) (hN : D'.PolynomialRingsNs74) (hiso : (D₀.map O.subtype).MatrixLinearNs62 D' 1 Φ) :
    ∃ q ∈ Genus.matrixLinearDef_1268 g, ¬ O.valuation (D'.c q.1 q.2) < 1 := by
  by_contra h
  push Not at h
  exact (val_fld_3660 O g D₀ D₀ hg h₀).2.2 hδ _ (IsLocalRing.residue O) (maximal L O g D₀ D' Φ hg hs h₀ hV hN hiso h)

private lemma polynomial_rings_prop_lem_1668 (cells : Genus.PolynomialRingsNs50.ConvexMeasureNs20) {R : Type} [CommRing R] {M M' : SchemesCurvesNs12 R g n} {μ : Rˣ}
    (hV : M.toCoreArithmeticNs2430.CoreArithmeticModelNs) (hN : M.PolynomialRingsNs74) (h : M.CoreArithmeticNs2712 μ M') : M'.PolynomialRingsNs74 := by
  obtain ⟨C', -, -, mvpoly_poly_supp_mem_lem_114, -, -, -, hN', -⟩ := (cells.core_arithmetic_eq_lem_24118.val_fld_5560 R g M.toCoreArithmeticNs2430 hV).2.2.2.2.1 μ
  have hC : M'.toCoreArithmeticNs2430 = C' := polynomial_rings_eq_lem_7082 (h.1.trans mvpoly_poly_supp_mem_lem_114.1.symm) fun j w => by
    have hj := h.2 (Sum.inl (j, w))
    simp only [SchemesCurvesNs12.wittSubspaceDef_20, Sum.elim_inl, WittSubspaceNs16.mvpolyPolyIdealDef] at hj
    rw [hj, mvpoly_poly_supp_mem_lem_114.2]
  have hC' : C'.PolynomialRingsNs74 := hN' hN
  rw [← hC] at hC'
  exact hC'

private lemma polynomial_rings_le_lem_1030 {p : WittSubspaceNs16 n} (hp : p ∈ matrixLinearDef_1230 g n) : p.mvpolyPolyIdealDef.natAbs ≤ (4 * g + 2) ^ 4 := by
  have h1 : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : 4 * g + 2 ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  rcases p with ⟨j, w⟩ | ⟨i, k⟩
  · rw [matrixLinearDef_1230, Finset.inl_mem_disjSum] at hp
    simp only [Genus.matrixLinearDef_1230, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp
    have h3 : (4 * (g : ℤ) + 2) ^ 2 = (((4 * g + 2) ^ 2 : ℕ) : ℤ) := by push_cast; ring
    rw [h3] at hp
    simp only [WittSubspaceNs16.mvpolyPolyIdealDef, Sum.elim_inl]
    generalize (4 * g + 2) ^ 2 = M at h1 h2 hp
    omega
  · rw [matrixLinearDef_1230, Finset.inr_mem_disjSum] at hp
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc] at hp
    simp only [WittSubspaceNs16.mvpolyPolyIdealDef, Sum.elim_inr, Int.natAbs_natCast]
    omega

private lemma log_lt_of_prime_lem (hg : 0 < g) {p : WittSubspaceNs16 n} (hp : p ∈ matrixLinearDef_1268 g n) : 0 < p.mvpolyPolyIdealDef := by
  rcases p with ⟨j, w⟩ | ⟨i, k⟩
  · rw [matrixLinearDef_1268, Finset.inl_mem_disjSum] at hp
    simp only [Genus.matrixLinearDef_1268, Finset.mem_product, Finset.mem_Icc] at hp
    simp only [WittSubspaceNs16.mvpolyPolyIdealDef, Sum.elim_inl]
    omega
  · rw [matrixLinearDef_1268, Finset.inr_mem_disjSum] at hp
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc] at hp
    simp only [WittSubspaceNs16.mvpolyPolyIdealDef, Sum.elim_inr]
    omega

private lemma IdealPrimeNcardStruct {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → WittSubspaceNs16 n} {cell : Fin Q.r → Finset ℕ}
    (hQ : ArtinGaloisNs138 g n S₀ Q co cell) {q : ℕ × ℤ} (hq : q ∈ Genus.matrixLinearDef_1268 g) : ∃ p ∈ Q.matrix_linear_eq_lem_10600, co p = Sum.inl q := by
  have hq' : (Sum.inl q : WittSubspaceNs16 n) ∈ matrixLinearDef_1230 g n := by
    rw [matrixLinearDef_1230, Finset.inl_mem_disjSum]
    simp only [Genus.matrixLinearDef_1268, Genus.matrixLinearDef_1230, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hq ⊢
    omega
  have hr : (Sum.inl q : WittSubspaceNs16 n) ∈ Set.range co := by
    rw [hQ.box.1]
    exact hq'
  obtain ⟨p, hp⟩ := hr
  refine ⟨p, (hQ.box.2.2 p).2 ?_, hp⟩
  rw [hp, matrixLinearDef_1268, Finset.inl_mem_disjSum]
  exact hq

theorem polynomial_rings_eq_lem_4024 : IsCoreArithmeticEqPred2372 := by
  intro core_arithmetic_eq_lem_11594 val_fld_2018 table g n S₀ Q co cell hg hQ
  have cells := core_arithmetic_eq_lem_11594.cells
  have hwt : ∀ p, Q.wt p = (co p).mvpolyPolyIdealDef := hQ.box.2.1
  have hcell : ∀ p, co p ∈ matrixLinearDef_1230 g n := fun p => by
    have h : co p ∈ Set.range co := Set.mem_range_self p
    rw [hQ.box.1] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, fun p hp => ?_, fun p hp => ?_⟩
    · rw [hQ.matrix_linear_le_lem_2140.1]
      exact Nat.factorial_pos _
    · rw [hwt] at hp ⊢
      rw [hQ.matrix_linear_le_lem_2140.1, Genus.small, ← Int.natAbs_dvd]
      exact Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial (Int.natAbs_pos.mpr hp) (polynomial_rings_le_lem_1030 (hcell p)))
    · rw [hwt]
      exact log_lt_of_prime_lem hg ((hQ.box.2.2 p).1 hp)
  · intro L _ _ x hx
    obtain ⟨M, hM, rfl⟩ := (hQ.point L x).1 hx.1
    have h_step_hyp_58940 : M.ArtinGaloisNs20 := ((table g n S₀ Q co cell hg hQ L).1 M hM).1.1 hx
    have h_eq_hyp_9320 := val_fld_2018 L g n M hg hM.2
    refine ⟨?_, fun p hp => ?_, fun z hz => ?_, fun μ hμ => ?_⟩
    · refine (hQ.forms L M hM (Q.base, M.wittSubspaceDef_20 ∘ co)).2 ⟨0, M, ?_, rfl⟩
      rw [hQ.cells.1]
      exact polynomial_rings_prop_lem_1760 cells val_fld_2018 hg hM
    · rw [hwt] at hp ⊢
      simp only [Function.comp_apply]
      rcases matrix_linear_eq_lem_10524 : co p with ⟨j, w⟩ | ⟨i, k⟩
      · rw [matrix_linear_eq_lem_10524] at hp
        simp only [WittSubspaceNs16.mvpolyPolyIdealDef, Sum.elim_inl, SchemesCurvesNs12.wittSubspaceDef_20] at hp ⊢
        rcases hp.lt_or_eq with h | h
        · exact Or.inl (hM.1.2.1 _ _ h)
        · by_cases hj : j ∈ M.card_le_of_prime_lem_16
          · left
            simp [Genus.CoreArithmeticNs2430.c, hM.1.1.zero _ hj]
          · right
            refine ⟨h, ?_⟩
            rw [Genus.CoreArithmeticNs2430.c, h, zero_sub]
            simpa using hM.1.1.mvpoly_poly_submodule_exists_lem_28 _ hj _ hj
      · have hk := hcell p
        rw [matrix_linear_eq_lem_10524, matrixLinearDef_1230, Finset.inr_mem_disjSum] at hk
        simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc] at hk
        rw [matrix_linear_eq_lem_10524] at hp
        simp only [WittSubspaceNs16.mvpolyPolyIdealDef, Sum.elim_inr] at hp
        omega
    · obtain ⟨b, D, hD, hz⟩ := (hQ.forms L M hM z).1 hz
      obtain ⟨Φ, hΦ, -⟩ := hD.2.2
      have h_step_hyp_9514 : D.CoreArithmeticModelNs := hD.2.1
      have h_norm_le_hyp_60 : D.toCoreArithmeticNs2430.CoreArithmeticNs946 fun _ : Unit => 1 :=
        polynomial_rings_eq_lem_4154 ((h_eq_hyp_9320.2.2.2.1 D 1 Φ h_step_hyp_9514 hΦ).2.1 h_step_hyp_58940)
      by_contra coeff_ne_zero_of_val_lem
      push Not at coeff_ne_zero_of_val_lem
      refine combinatorics_graph_ne_lem_26 cells core_arithmetic_eq_lem_11594.scale hg h_step_hyp_9514.1 h_norm_le_hyp_60
        ((cells.val_fld_4366 L g D.toCoreArithmeticNs2430 hg h_step_hyp_9514.1).2.1 (val_eq_lem_108 L g).ne_zero hD.1.2.1 ?_)
      intro q hq
      obtain ⟨p, hp, hcop⟩ := IdealPrimeNcardStruct hQ hq
      have h0 := coeff_ne_zero_of_val_lem p hp
      rw [← hz] at h0
      simpa [SchemesCurvesNs12.wittSubspaceDef_20, hcop] using h0
    · obtain ⟨M', Φ, h_step_hyp_54788, mvpoly_poly_supp_mem_lem_114, hiso, sumDef_264⟩ := h_eq_hyp_9320.2.1 (Units.mk0 μ hμ)
      have matrix_linear_eq_lem_10524 : M'.wittSubspaceDef_20 ∘ co = Q.tensorLiouvilleDef_6 μ (M.wittSubspaceDef_20 ∘ co) := by
        funext p
        simp only [Function.comp_apply, System.tensorLiouvilleDef_6, mvpoly_poly_supp_mem_lem_114.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have h_step_hyp_36962 : M'.IsForm S₀ := sumDef_264 S₀ hM
      have h_step_hyp_57144 : M'.ArtinGaloisNs20 := (h_eq_hyp_9320.2.2.2.1 M' _ Φ h_step_hyp_54788 hiso).2.1 h_step_hyp_58940
      refine ⟨matrix_linear_eq_lem_10524 ▸ ((table g n S₀ Q co cell hg hQ L).1 M' h_step_hyp_36962).1.2 h_step_hyp_57144, fun z hz => ?_⟩
      obtain ⟨b, D, hD, hz⟩ := (hQ.forms L M hM z).1 hz
      obtain ⟨D', -, -, h_step_hyp_39126, -⟩ := (val_fld_2018 L g n D hg hD.2.1).2.1 (Units.mk0 μ hμ)
      obtain ⟨b', hb'⟩ := h_eq_hyp_9320.2.2.2.2.1 _ M' D D' (cell z.1) b mvpoly_poly_supp_mem_lem_114 h_step_hyp_39126 hD
      rw [← matrix_linear_eq_lem_10524]
      refine (hQ.forms L M' h_step_hyp_36962 _).2 ⟨b', D', hb', ?_⟩
      rw [← hz]
      funext p
      simp only [Function.comp_apply, System.tensorLiouvilleDef_6, h_step_hyp_39126.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  · intro L _ _ x S b hx hS v core_arithmetic_eq_lem_15176
    obtain ⟨M, hM, rfl⟩ := (hQ.point L x).1 hx.1
    exact hQ.core_arithmetic_eq_lem_5498 L M S b hM hS v core_arithmetic_eq_lem_15176
  · intro L _ _ x O hx hW z hz hO hl
    obtain ⟨M, hM, rfl⟩ := (hQ.point L x).1 hx.1
    obtain ⟨b, D, hD, hz2⟩ := (hQ.forms L M hM z).1 hz
    rw [hQ.matrix_linear_le_lem_2140.1] at hW
    have hs : IsUnit (Genus.small g : O) := polynomial_rings_prop_of_val_lem_8 hW
    have prop_fld_2140 : ∀ p, D.wittSubspaceDef_20 (co p) ∈ O := fun p => by
      have h := hO p
      rw [← hz2] at h
      exact h
    have h_exists_hyp_210 := table g n S₀ Q co cell hg hQ L
    obtain ⟨D₀, h₀, mvpoly_poly_coeff_eq_lem_106, hiff⟩ := h_exists_hyp_210.2.2 O D z.1 hs hD.2.1 hD.1.2.1 hD.1.1.2.2.1 prop_fld_2140
    have hδ₀ : D₀.ArtinGaloisNs20 := hiff.1 (by rw [hz2]; exact hl)
    have h_step_hyp_3410 : D₀.toCoreArithmeticNs2430.map O.subtype = D.toCoreArithmeticNs2430 := congrArg SchemesCurvesNs12.toCoreArithmeticNs2430 mvpoly_poly_coeff_eq_lem_106
    refine ⟨?_, fun η hη => ?_⟩
    · obtain ⟨q, hq, hnot⟩ := val_exists_lem_100 core_arithmetic_eq_lem_11594.maximal core_arithmetic_eq_lem_11594.scale hg hs h₀.1 (polynomial_rings_eq_lem_4154 hδ₀)
        hD.2.1.1 hD.1.2.1 (by rw [h_step_hyp_3410]; exact polynomial_rings_prop_lem_1794 cells D.toCoreArithmeticNs2430)
      obtain ⟨p, hp, hcop⟩ := IdealPrimeNcardStruct hQ hq
      refine ⟨p, hp, ?_⟩
      have hmem : D.c q.1 q.2 ∈ O := by simpa [SchemesCurvesNs12.wittSubspaceDef_20, hcop] using prop_fld_2140 p
      rw [← hz2]
      simp only [Function.comp_apply, hcop, SchemesCurvesNs12.wittSubspaceDef_20, Sum.elim_inl]
      exact le_antisymm ((O.valuation_le_one_iff _).2 hmem) (not_lt.1 hnot)
    · have h_lt_hyp_1032 : η ≠ 0 := by
        rintro rfl
        simp at hη
      have h_mem_hyp_1348 : η ∈ O := (O.valuation_le_one_iff _).1 hη.le
      obtain ⟨u, hu⟩ := (O.valuation_eq_one_iff ⟨η, h_mem_hyp_1348⟩).2 hη
      have deriv_coeff_nat_deg_le_lem_6 : ∀ w : ℤ, O.subtype ↑(u ^ w) = η ^ w := fun w => by
        have h : ((Units.map (O.subtype : O →* L) (u ^ w) : Lˣ) : L) = η ^ w := by
          rw [map_zpow, Units.val_zpow_eq_zpow_val, Units.coe_map, hu]
          rfl
        exact h
      have h_eq_hyp_8960 := val_fld_2018 L g n D hg hD.2.1
      obtain ⟨D', -, h_step_hyp_22624, h_step_hyp_39126, -⟩ := h_eq_hyp_8960.2.1 (Units.mk0 η h_lt_hyp_1032)
      obtain ⟨E, Ψ, h_le_hyp_11556, h_card_le_hyp_70, h_step_hyp_24132, -⟩ := (val_fld_2018 O g n D₀ hg h₀).2.1 u
      have h_step_hyp_44134 : E.ArtinGaloisNs20 := ((val_fld_2018 O g n D₀ hg h₀).2.2.2.1 E u Ψ h_le_hyp_11556 h_step_hyp_24132).2.1 hδ₀
      have hc : D'.wittSubspaceDef_20 ∘ co = Q.tensorLiouvilleDef_6 η z.2 := by
        rw [← hz2]
        funext p
        simp only [Function.comp_apply, System.tensorLiouvilleDef_6, h_step_hyp_39126.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have h_step_hyp_36122 : ∀ p, D'.wittSubspaceDef_20 (co p) ∈ O := fun p => by
        have h : (D'.wittSubspaceDef_20 ∘ co) p ∈ O := by
          rw [hc]
          refine O.mul_mem _ _ ((O.valuation_le_one_iff _).1 ?_) (hO p)
          rw [map_zpow₀, hη, one_zpow]
        exact h
      obtain ⟨E', -, h_step_hyp_11792, h_step_hyp_62744⟩ := h_exists_hyp_210.2.2 O D' z.1 hs h_step_hyp_22624 (polynomial_rings_prop_lem_1668 cells hD.2.1.1 hD.1.2.1 h_step_hyp_39126)
        (h_step_hyp_39126.1.trans hD.1.1.2.2.1) h_step_hyp_36122
      have h_step_hyp_3634 : E.map O.subtype = D' := by
        refine h_eq_hyp_8960.2.2.1 (Units.mk0 η h_lt_hyp_1032) _ _ ⟨?_, fun p => ?_⟩ h_step_hyp_39126
        · rw [← mvpoly_poly_coeff_eq_lem_106]
          exact h_card_le_hyp_70.1
        · rw [← mvpoly_poly_coeff_eq_lem_106, artin_galois_eq_lem_9782, artin_galois_eq_lem_9782, h_card_le_hyp_70.2, map_mul, deriv_coeff_nat_deg_le_lem_6, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have h_step_hyp_336 : E' = E := matrix_linear_eq_lem_104 (ρ := O.subtype) Subtype.val_injective (h_step_hyp_11792.trans h_step_hyp_3634.symm)
      rw [h_step_hyp_336] at h_step_hyp_62744
      rw [← hc]
      exact h_step_hyp_62744.2 h_step_hyp_44134
  · rintro L _ _ x O hx h_step_hyp_61046 ⟨z, hz, hO, hl⟩ z' hz'
    obtain ⟨M, hM, rfl⟩ := (hQ.point L x).1 hx.1
    obtain ⟨b, D, hD, hz2⟩ := (hQ.forms L M hM z).1 hz
    obtain ⟨b', D', hD', h_log_hyp_204⟩ := (hQ.forms L M hM z').1 hz'
    have hs : IsUnit (Genus.small g : O) := polynomial_rings_prop_lem_260 h_step_hyp_61046
    have prop_fld_2140 : ∀ p, D.wittSubspaceDef_20 (co p) ∈ O := fun p => by
      have h := hO p
      rw [← hz2] at h
      exact h
    obtain ⟨D₀, h₀, mvpoly_poly_coeff_eq_lem_106, hiff⟩ :=
      (table g n S₀ Q co cell hg hQ L).2.2 O D z.1 hs hD.2.1 hD.1.2.1 hD.1.1.2.2.1 prop_fld_2140
    have hδ₀ : D₀.ArtinGaloisNs20 := hiff.1 (by rw [hz2]; exact hl)
    have h_step_hyp_3410 : D₀.toCoreArithmeticNs2430.map O.subtype = D.toCoreArithmeticNs2430 := congrArg SchemesCurvesNs12.toCoreArithmeticNs2430 mvpoly_poly_coeff_eq_lem_106
    obtain ⟨Φ, hΦ, -⟩ := hD.1.1.2.2.2
    obtain ⟨Ψ, hΨ, -⟩ := hD'.1.1.2.2.2
    obtain ⟨q, hq, hnot⟩ := val_exists_lem_100 core_arithmetic_eq_lem_11594.maximal core_arithmetic_eq_lem_11594.scale hg hs h₀.1 (polynomial_rings_eq_lem_4154 hδ₀)
      hD'.2.1.1 hD'.1.2.1 (by rw [h_step_hyp_3410]; exact polynomial_rings_prop_lem_1974 cells hΦ hΨ)
    obtain ⟨p, hp, hcop⟩ := IdealPrimeNcardStruct hQ hq
    refine ⟨p, hp, ?_⟩
    rw [one_zpow, map_one, ← h_log_hyp_204]
    simpa [SchemesCurvesNs12.wittSubspaceDef_20, hcop] using not_lt.1 hnot

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120
