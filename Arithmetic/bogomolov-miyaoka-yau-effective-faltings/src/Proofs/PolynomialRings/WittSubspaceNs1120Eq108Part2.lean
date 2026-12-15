import Proofs.CoreArithmetic.WittSubspaceNs1120CoreArithmeticEqPart3

open scoped LaurentSeries
open MvPolynomial

namespace Arithmetic2.MilnorWood.Genus.WittSubspaceNs1120
open PolynomialRingsNs50 Cone

variable {g : ℕ}

private lemma val_eq_lem_108 (L : Type) [Field L] [CharZero L] (g : ℕ) : IsUnit (small g : L) :=
  IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

private lemma polynomial_rings_prop_of_val_lem_8 {L : Type} [Field L] {O : ValuationSubring L}
    (h : O.valuation (small g : L) = 1) : IsUnit (small g : O) :=
  (O.valuation_eq_one_iff _).2 (by simpa using h)

private lemma polynomial_rings_prop_lem_260 {L : Type} [Field L] [CharZero L] {O : ValuationSubring L}
    (h : ∀ c : ℚ, (c : L) ∈ O) : IsUnit (small g : O) := by
  have coeff_ne_zero_of_val_lem : (small g : L) ≠ 0 := (val_eq_lem_108 L g).ne_zero
  refine isUnit_iff_exists_inv.2 ⟨⟨(small g : L)⁻¹, by simpa using h (small g : ℚ)⁻¹⟩, Subtype.ext ?_⟩
  simp [coeff_ne_zero_of_val_lem]

private lemma polynomial_rings_eq_lem_4618 {R R' : Type} [CommRing R] [CommRing R'] (C : CoreArithmeticNs2430 R g) (ρ : R →+* R') (j : ℕ) (w : ℤ) :
    (C.map ρ).c j w = ρ (C.c j w) :=
  rfl

private lemma polynomial_rings_eq_lem_7082 {R : Type} [CommRing R] {C C' : CoreArithmeticNs2430 R g} (hg : C.card_le_of_prime_lem_16 = C'.card_le_of_prime_lem_16)
    (hc : ∀ j w, C.c j w = C'.c j w) : C = C' := by
  cases C
  cases C'
  simp only at hg
  subst hg
  congr
  funext j
  ext n
  simpa [CoreArithmeticNs2430.c] using hc j (n + j)

private lemma matrix_linear_eq_lem_104 {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'} (hρ : Function.Injective ρ)
    {C C' : CoreArithmeticNs2430 R g} (h : C.map ρ = C'.map ρ) : C = C' := by
  have hg : C.card_le_of_prime_lem_16 = C'.card_le_of_prime_lem_16 := by simpa [CoreArithmeticNs2430.map] using congrArg CoreArithmeticNs2430.card_le_of_prime_lem_16 h
  exact polynomial_rings_eq_lem_7082 hg fun j w => hρ (by rw [← polynomial_rings_eq_lem_4618, ← polynomial_rings_eq_lem_4618, h])

private lemma polynomial_rings_prop_lem_1794 (cells : ConvexMeasureNs20) {R : Type} [CommRing R] (C : CoreArithmeticNs2430 R g) : C.MatrixLinearNs62 C 1 AlgEquiv.refl :=
  ⟨(cells.core_arithmetic_eq_lem_24118.val_fld_4804 R).1, by rw [AlgEquiv.refl_toAlgHom, Subalgebra.map_id]⟩

private lemma polynomial_rings_prop_lem_1760 (cells : ConvexMeasureNs20) {L : Type} [Field L] [CharZero L] {C : CoreArithmeticNs2430 L g} {S : Finset ℕ}
    (hg : 0 < g) (hC : C.IsForm S) : C.CoreArithmeticNs3540 S 0 C := by
  obtain ⟨hV, hE, hN, hS⟩ := hC
  refine ⟨⟨fun _ _ => rfl, hV, hS, AlgEquiv.refl, polynomial_rings_prop_lem_1794 cells C, ?_⟩, hN, ?_⟩
  · simp only [CoreArithmeticNs2430.polynomial_rings_eq_lem_74, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    exact hN.1
  · exact (cells.normalForm L g C hg (val_eq_lem_108 L g) hV hE).1

private lemma polynomial_rings_prop_lem_1974 (cells : ConvexMeasureNs20) {R : Type} [CommRing R] {C D D' : CoreArithmeticNs2430 R g} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h : C.MatrixLinearNs62 D 1 Φ) (h' : C.MatrixLinearNs62 D' 1 Ψ) : D.MatrixLinearNs62 D' 1 (Φ.symm.trans Ψ) := by
  have hc := ((cells.core_arithmetic_eq_lem_24118.val_fld_4804 R).2 1).2 Φ h.1
  have hc' := ((cells.core_arithmetic_eq_lem_24118.val_fld_4804 R).2 1⁻¹).2 Φ.symm hc.1
  refine ⟨by simpa using hc'.2.1 1 Ψ h'.1, ?_⟩
  rw [← h.2, ← h'.2, Subalgebra.map_map]
  congr 1
  ext y
  simp

private lemma combinatorics_graph_ne_lem_26 (cells : ConvexMeasureNs20) (val_fld_3660 : PolynomialRingsStruct76) {L : Type} [Field L] {D : CoreArithmeticNs2430 L g} (hg : 0 < g)
    (hD : D.CoreArithmeticModelNs) (hδ : D.CoreArithmeticNs946 fun _ : Unit => 1) : ¬ D.ArtinGaloisNs2700 := fun hb =>
  (val_fld_3660 L g D D hg hD).2.2 hδ L (RingHom.id L) ((cells.val_fld_4366 L g D hg hD).2.2.2 L (RingHom.id L) hb)

private lemma val_exists_lem_100 (maximal : IsArtinGaloisLePred) (val_fld_3660 : PolynomialRingsStruct76) {L : Type} [Field L]
    {O : ValuationSubring L} (hg : 0 < g) (hs : IsUnit (small g : O)) {D₀ : CoreArithmeticNs2430 O g} {D' : CoreArithmeticNs2430 L g}
    {Φ : L⸨X⸩ ≃ₐ[L] L⸨X⸩} (h₀ : D₀.CoreArithmeticModelNs) (hδ : D₀.CoreArithmeticNs946 fun _ : Unit => 1) (hV : D'.CoreArithmeticModelNs) (hN : D'.PolynomialRingsNs74)
    (hiso : (D₀.map O.subtype).MatrixLinearNs62 D' 1 Φ) : ∃ q ∈ matrixLinearDef_1268 g, ¬ O.valuation (D'.c q.1 q.2) < 1 := by
  by_contra h
  push Not at h
  exact (val_fld_3660 O g D₀ D₀ hg h₀).2.2 hδ _ (IsLocalRing.residue O) (maximal L O g D₀ D' Φ hg hs h₀ hV hN hiso h)

private lemma IdealPrimeNcardStruct {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → ℕ × ℤ} {cell : Fin Q.r → Finset ℕ}
    (hQ : ArtinGaloisNs138 g S₀ Q co cell) {q : ℕ × ℤ} (hq : q ∈ matrixLinearDef_1268 g) : ∃ p ∈ Q.matrix_linear_eq_lem_10600, co p = q := by
  have hq' : q ∈ (matrixLinearDef_1230 g : Set (ℕ × ℤ)) := by
    simp only [matrixLinearDef_1268, matrixLinearDef_1230, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_range] at hq ⊢
    omega
  obtain ⟨p, hp⟩ := hQ.box.1 ▸ hq'
  exact ⟨p, (hQ.box.2.2 p).2 (hp ▸ hq), hp⟩

private lemma log_eventually_lem_42 {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → ℕ × ℤ} {cell : Fin Q.r → Finset ℕ}
    (hQ : ArtinGaloisNs138 g S₀ Q co cell) {L : Type} [Field L] [CharZero L] {x : Fin Q.N → L} (hx : Q.IsWittSubspacePropPred52 x) :
    ∃ C : CoreArithmeticNs2430 L g, C.IsForm S₀ ∧ C.combinatorics_graph_eq_of_finrank_lem co = x :=
  (hQ.point L x).1 hx.1

theorem polynomial_rings_eq_lem_7438 : IsCoreArithmeticEqPred954 := by
  intro cells maximal val_fld_3660 core_arithmetic_eq_lem_12134 g S₀ Q co cell hg hQ
  have hwt : ∀ p, Q.wt p = (co p).2 := hQ.box.2.1
  have hcell : ∀ p, co p ∈ matrixLinearDef_1230 g := fun p => by
    have h : co p ∈ Set.range co := Set.mem_range_self p
    rw [hQ.box.1] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, fun p hp => ?_, fun p hp => ?_⟩
    · rw [hQ.matrix_linear_le_lem_2140.1]
      exact Nat.factorial_pos _
    · have hb := hcell p
      simp only [matrixLinearDef_1230, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hb
      have h1 : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have h2 : 4 * g + 2 ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
      have h3 : (4 * (g : ℤ) + 2) ^ 2 = (((4 * g + 2) ^ 2 : ℕ) : ℤ) := by push_cast; ring
      rw [h3] at hb
      rw [hwt] at hp ⊢
      rw [hQ.matrix_linear_le_lem_2140.1, small, ← Int.natAbs_dvd]
      refine Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial (Int.natAbs_pos.mpr hp) ?_)
      generalize (4 * g + 2) ^ 2 = M at h1 h2 hb
      omega
    · rw [hwt]
      have h := (hQ.box.2.2 p).1 hp
      simp only [matrixLinearDef_1268, Finset.mem_product, Finset.mem_Icc] at h
      omega
  · intro L _ _ x hx
    obtain ⟨C, hC, rfl⟩ := log_eventually_lem_42 hQ hx
    have h_mem_hyp_3756 : C.CoreArithmeticNs946 fun _ : Unit => 1 := ((core_arithmetic_eq_lem_12134 g S₀ Q co cell hg hQ L).1 C hC).1.1 hx
    refine ⟨?_, fun p hp => ?_, fun z hz => ?_, fun μ hμ => ?_⟩
    · refine (hQ.forms L C hC (Q.base, C.combinatorics_graph_eq_of_finrank_lem co)).2 ⟨0, C, ?_, rfl⟩
      rw [hQ.cells.1]
      exact polynomial_rings_prop_lem_1760 cells hg hC
    · rw [hwt] at hp
      rw [hwt]
      simp only [CoreArithmeticNs2430.combinatorics_graph_eq_of_finrank_lem]
      rcases hp.lt_or_eq with h | h
      · exact Or.inl (hC.2.1 _ _ h)
      · by_cases hj : (co p).1 ∈ C.card_le_of_prime_lem_16
        · left
          simp [CoreArithmeticNs2430.c, hC.1.zero _ hj]
        · right
          refine ⟨h, ?_⟩
          rw [CoreArithmeticNs2430.c, h, zero_sub]
          simpa using hC.1.mvpoly_poly_submodule_exists_lem_28 _ hj _ hj
    · obtain ⟨b, D, hD, hz⟩ := (hQ.forms L C hC z).1 hz
      have h_step_hyp_9514 := hD.1.2.1
      obtain ⟨Φ, hΦ, -⟩ := hD.1.2.2.2
      have h_norm_le_hyp_60 := (val_fld_3660 L g C D hg hC.1).2.1 1 Φ h_step_hyp_9514 hΦ h_mem_hyp_3756
      by_contra coeff_ne_zero_of_val_lem
      push Not at coeff_ne_zero_of_val_lem
      refine combinatorics_graph_ne_lem_26 cells val_fld_3660 hg h_step_hyp_9514 h_norm_le_hyp_60 ((cells.val_fld_4366 L g D hg h_step_hyp_9514).2.1 (val_eq_lem_108 L g).ne_zero hD.2.1 ?_)
      intro q hq
      obtain ⟨p, hp, rfl⟩ := IdealPrimeNcardStruct hQ hq
      rw [← hz] at coeff_ne_zero_of_val_lem
      exact coeff_ne_zero_of_val_lem p hp
    · obtain ⟨C', Φ, h_step_hyp_4082, mvpoly_poly_supp_mem_lem_114, hiso, -, -, hN, hE⟩ :=
        (cells.core_arithmetic_eq_lem_24118.val_fld_5560 L g C hC.1).2.2.2.2.1 (Units.mk0 μ hμ)
      have matrix_linear_eq_lem_10524 : C'.combinatorics_graph_eq_of_finrank_lem co = Q.tensorLiouvilleDef_6 μ (C.combinatorics_graph_eq_of_finrank_lem co) := by
        funext p
        simp only [CoreArithmeticNs2430.combinatorics_graph_eq_of_finrank_lem, System.tensorLiouvilleDef_6, mvpoly_poly_supp_mem_lem_114.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have h_step_hyp_47582 : C'.IsForm S₀ := ⟨h_step_hyp_4082, hE hC.2.1, hN hC.2.2.1, mvpoly_poly_supp_mem_lem_114.1.trans hC.2.2.2⟩
      have h_eq_hyp_2954 := (val_fld_3660 L g C C' hg hC.1).2.1 _ Φ h_step_hyp_4082 hiso h_mem_hyp_3756
      refine ⟨matrix_linear_eq_lem_10524 ▸ ((core_arithmetic_eq_lem_12134 g S₀ Q co cell hg hQ L).1 C' h_step_hyp_47582).1.2 h_eq_hyp_2954, fun z hz => ?_⟩
      obtain ⟨b, D, hD, hz⟩ := (hQ.forms L C hC z).1 hz
      obtain ⟨D', Ψ, h_step_hyp_22624, h_step_hyp_39126, -⟩ := (cells.core_arithmetic_eq_lem_24118.val_fld_5560 L g D hD.1.2.1).2.2.2.2.1 (Units.mk0 μ hμ)
      obtain ⟨b', hb'⟩ := (val_fld_3660 L g C D hg hC.1).1 _ C' D' _ b mvpoly_poly_supp_mem_lem_114 h_step_hyp_39126 hD
      rw [← matrix_linear_eq_lem_10524]
      refine (hQ.forms L C' h_step_hyp_47582 _).2 ⟨b', D', hb', ?_⟩
      rw [← hz]
      funext p
      simp only [CoreArithmeticNs2430.combinatorics_graph_eq_of_finrank_lem, System.tensorLiouvilleDef_6, h_step_hyp_39126.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  · intro L _ _ x S b hx hS v core_arithmetic_eq_lem_15176
    obtain ⟨C, hC, rfl⟩ := log_eventually_lem_42 hQ hx
    exact hQ.core_arithmetic_eq_lem_5498 L C S b hC hS v core_arithmetic_eq_lem_15176
  · intro L _ _ x O hx hW z hz hO hl
    obtain ⟨C, hC, rfl⟩ := log_eventually_lem_42 hQ hx
    obtain ⟨b, D, hD, hz2⟩ := (hQ.forms L C hC z).1 hz
    rw [hQ.matrix_linear_le_lem_2140.1] at hW
    have hs : IsUnit (small g : O) := polynomial_rings_prop_of_val_lem_8 hW
    have prop_fld_2140 : ∀ p, D.combinatorics_graph_eq_of_finrank_lem co p ∈ O := by rw [hz2]; exact hO
    obtain ⟨D₀, h₀, mvpoly_poly_coeff_eq_lem_106, hiff⟩ :=
      (core_arithmetic_eq_lem_12134 g S₀ Q co cell hg hQ L).2.2 O D z.1 hs hD.1.2.1 hD.2.1 hD.1.2.2.1 prop_fld_2140
    have hδ₀ := hiff.1 (by rw [hz2]; exact hl)
    refine ⟨?_, fun η hη => ?_⟩
    · obtain ⟨q, hq, hnot⟩ := val_exists_lem_100 maximal val_fld_3660 hg hs h₀ hδ₀ hD.1.2.1 hD.2.1
        (by rw [mvpoly_poly_coeff_eq_lem_106]; exact polynomial_rings_prop_lem_1794 cells D)
      obtain ⟨p, hp, rfl⟩ := IdealPrimeNcardStruct hQ hq
      refine ⟨p, hp, ?_⟩
      rw [← hz2]
      exact le_antisymm ((O.valuation_le_one_iff _).2 (prop_fld_2140 p)) (not_lt.1 hnot)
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
      obtain ⟨D', -, h_step_hyp_22624, h_step_hyp_39126, -, -, -, hN', -⟩ :=
        (cells.core_arithmetic_eq_lem_24118.val_fld_5560 L g D hD.1.2.1).2.2.2.2.1 (Units.mk0 η h_lt_hyp_1032)
      obtain ⟨E, Ψ, h_le_hyp_11556, h_card_le_hyp_70, h_step_hyp_24132, -⟩ := (cells.core_arithmetic_eq_lem_24118.val_fld_5560 O g D₀ h₀).2.2.2.2.1 u
      have h_step_hyp_44134 := (val_fld_3660 O g D₀ E hg h₀).2.1 u Ψ h_le_hyp_11556 h_step_hyp_24132 hδ₀
      have hc : D'.combinatorics_graph_eq_of_finrank_lem co = Q.tensorLiouvilleDef_6 η z.2 := by
        rw [← hz2]
        funext p
        simp only [CoreArithmeticNs2430.combinatorics_graph_eq_of_finrank_lem, System.tensorLiouvilleDef_6, h_step_hyp_39126.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have h_step_hyp_36122 : ∀ p, D'.combinatorics_graph_eq_of_finrank_lem co p ∈ O := fun p => by
        rw [hc]
        refine O.mul_mem _ _ ((O.valuation_le_one_iff _).1 ?_) (hO p)
        rw [map_zpow₀, hη, one_zpow]
      obtain ⟨E', -, h_step_hyp_11792, h_step_hyp_62744⟩ :=
        (core_arithmetic_eq_lem_12134 g S₀ Q co cell hg hQ L).2.2 O D' z.1 hs h_step_hyp_22624 (hN' hD.2.1) (h_step_hyp_39126.1.trans hD.1.2.2.1) h_step_hyp_36122
      have h_step_hyp_3634 : E.map O.subtype = D' := by
        refine polynomial_rings_eq_lem_7082 ?_ fun j w => ?_
        · rw [h_step_hyp_39126.1, ← mvpoly_poly_coeff_eq_lem_106]
          exact h_card_le_hyp_70.1
        · rw [polynomial_rings_eq_lem_4618, h_card_le_hyp_70.2, map_mul, deriv_coeff_nat_deg_le_lem_6, ← polynomial_rings_eq_lem_4618, mvpoly_poly_coeff_eq_lem_106, h_step_hyp_39126.2, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have h_step_hyp_336 : E' = E := matrix_linear_eq_lem_104 (ρ := O.subtype) Subtype.val_injective (h_step_hyp_11792.trans h_step_hyp_3634.symm)
      rw [h_step_hyp_336] at h_step_hyp_62744
      rw [← hc]
      exact h_step_hyp_62744.2 h_step_hyp_44134
  · rintro L _ _ x O hx h_step_hyp_61046 ⟨z, hz, hO, hl⟩ z' hz'
    obtain ⟨C, hC, rfl⟩ := log_eventually_lem_42 hQ hx
    obtain ⟨b, D, hD, hz2⟩ := (hQ.forms L C hC z).1 hz
    obtain ⟨b', D', hD', h_log_hyp_204⟩ := (hQ.forms L C hC z').1 hz'
    have hs : IsUnit (small g : O) := polynomial_rings_prop_lem_260 h_step_hyp_61046
    have prop_fld_2140 : ∀ p, D.combinatorics_graph_eq_of_finrank_lem co p ∈ O := by rw [hz2]; exact hO
    obtain ⟨D₀, h₀, mvpoly_poly_coeff_eq_lem_106, hiff⟩ :=
      (core_arithmetic_eq_lem_12134 g S₀ Q co cell hg hQ L).2.2 O D z.1 hs hD.1.2.1 hD.2.1 hD.1.2.2.1 prop_fld_2140
    have hδ₀ := hiff.1 (by rw [hz2]; exact hl)
    obtain ⟨Φ, hΦ, -⟩ := hD.1.2.2.2
    obtain ⟨Ψ, hΨ, -⟩ := hD'.1.2.2.2
    obtain ⟨q, hq, hnot⟩ := val_exists_lem_100 maximal val_fld_3660 hg hs h₀ hδ₀ hD'.1.2.1 hD'.2.1
      (by rw [mvpoly_poly_coeff_eq_lem_106]; exact polynomial_rings_prop_lem_1974 cells hΦ hΨ)
    obtain ⟨p, hp, rfl⟩ := IdealPrimeNcardStruct hQ hq
    refine ⟨p, hp, ?_⟩
    rw [one_zpow, map_one, ← h_log_hyp_204]
    exact not_lt.1 hnot

end Arithmetic2.MilnorWood.Genus.WittSubspaceNs1120
