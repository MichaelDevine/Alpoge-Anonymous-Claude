import Proofs.General.AuxLemmas747

open scoped LaurentSeries
open MvPolynomial

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.aux_sym_10109
open AuxNs204 Cone

variable {g : ℕ}

private lemma aux_lem_5953 (L : Type) [Field L] [CharZero L] (g : ℕ) : IsUnit (small g : L) :=
  IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

private lemma aux_lem_5233 {L : Type} [Field L] {O : ValuationSubring L}
    (h : O.valuation (small g : L) = 1) : IsUnit (small g : O) :=
  (O.valuation_eq_one_iff _).2 (by simpa using h)

private lemma aux_lem_4293 {L : Type} [Field L] [CharZero L] {O : ValuationSubring L}
    (h : ∀ c : ℚ, (c : L) ∈ O) : IsUnit (small g : O) := by
  have aux_sym_8036 : (small g : L) ≠ 0 := (aux_lem_5953 L g).ne_zero
  refine isUnit_iff_exists_inv.2 ⟨⟨(small g : L)⁻¹, by simpa using h (small g : ℚ)⁻¹⟩, Subtype.ext ?_⟩
  simp [aux_sym_8036]

private lemma aux_eq_lem_10434 {R R' : Type} [CommRing R] [CommRing R'] (C : AuxStruct209 R g) (ρ : R →+* R') (j : ℕ) (w : ℤ) :
    (C.map ρ).c j w = ρ (C.c j w) :=
  rfl

private lemma aux_eq_lem_15839 {R : Type} [CommRing R] {C C' : AuxStruct209 R g} (hg : C.aux_sym_7455 = C'.aux_sym_7455)
    (hc : ∀ j w, C.c j w = C'.c j w) : C = C' := by
  cases C
  cases C'
  simp only at hg
  subst hg
  congr
  funext j
  ext n
  simpa [AuxStruct209.c] using hc j (n + j)

private lemma aux_lem_266 {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'} (hρ : Function.Injective ρ)
    {C C' : AuxStruct209 R g} (h : C.map ρ = C'.map ρ) : C = C' := by
  have hg : C.aux_sym_7455 = C'.aux_sym_7455 := by simpa [AuxStruct209.map] using congrArg AuxStruct209.aux_sym_7455 h
  exact aux_eq_lem_15839 hg fun j w => hρ (by rw [← aux_eq_lem_10434, ← aux_eq_lem_10434, h])

private lemma alg_hom_lem_196 (cells : AuxNs66) {R : Type} [CommRing R] (C : AuxStruct209 R g) : C.AuxNs199 C 1 AlgEquiv.refl :=
  ⟨(cells.aux_sym_10313.aux_sym_7914 R).1, by rw [AlgEquiv.refl_toAlgHom, Subalgebra.map_id]⟩

private lemma of_finset_lem_356 (cells : AuxNs66) {L : Type} [Field L] [CharZero L] {C : AuxStruct209 L g} {S : Finset ℕ}
    (hg : 0 < g) (hC : C.AuxNs2025 S) : C.AuxNs6072 S 0 C := by
  obtain ⟨hV, hE, hN, hS⟩ := hC
  refine ⟨⟨fun _ _ => rfl, hV, hS, AlgEquiv.refl, alg_hom_lem_196 cells C, ?_⟩, hN, ?_⟩
  · simp only [AuxStruct209.aux_sym_262, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    exact hN.1
  · exact (cells.normalForm L g C hg (aux_lem_5953 L g) hV hE).1

private lemma of_laurent_alg_hom_lem_25 (cells : AuxNs66) {R : Type} [CommRing R] {C D D' : AuxStruct209 R g} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h : C.AuxNs199 D 1 Φ) (h' : C.AuxNs199 D' 1 Ψ) : D.AuxNs199 D' 1 (Φ.symm.trans Ψ) := by
  have hc := ((cells.aux_sym_10313.aux_sym_7914 R).2 1).2 Φ h.1
  have hc' := ((cells.aux_sym_10313.aux_sym_7914 R).2 1⁻¹).2 Φ.symm hc.1
  refine ⟨by simpa using hc'.2.1 1 Ψ h'.1, ?_⟩
  rw [← h.2, ← h'.2, Subalgebra.map_map]
  congr 1
  ext y
  simp

private lemma aux_lem_6907 (cells : AuxNs66) (aux_sym_6109 : auxDef_1866) {L : Type} [Field L] {D : AuxStruct209 L g} (hg : 0 < g)
    (hD : D.AuxNs91) (hδ : D.AuxNs1743 fun _ : Unit => 1) : ¬ D.aux_sym_9380 := fun hb =>
  (aux_sym_6109 L g D D hg hD).2.2 hδ L (RingHom.id L) ((cells.aux_sym_7213 L g D hg hD).2.2.2 L (RingHom.id L) hb)

private lemma lt_of_laurent_alg_hom_lem_2 (maximal : auxDef_50) (aux_sym_6109 : auxDef_1866) {L : Type} [Field L]
    {O : ValuationSubring L} (hg : 0 < g) (hs : IsUnit (small g : O)) {D₀ : AuxStruct209 O g} {D' : AuxStruct209 L g}
    {Φ : L⸨X⸩ ≃ₐ[L] L⸨X⸩} (h₀ : D₀.AuxNs91) (hδ : D₀.AuxNs1743 fun _ : Unit => 1) (hV : D'.AuxNs91) (hN : D'.AuxNs285)
    (hiso : (D₀.map O.subtype).AuxNs199 D' 1 Φ) : ∃ q ∈ finsetDef_352 g, ¬ O.valuation (D'.c q.1 q.2) < 1 := by
  by_contra h
  push Not at h
  exact (aux_sym_6109 O g D₀ D₀ hg h₀).2.2 hδ _ (IsLocalRing.residue O) (maximal L O g D₀ D' Φ hg hs h₀ hV hN hiso h)

private lemma aux_lem_3393 {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → ℕ × ℤ} {cell : Fin Q.r → Finset ℕ}
    (hQ : AuxNs566 g S₀ Q co cell) {q : ℕ × ℤ} (hq : q ∈ finsetDef_352 g) : ∃ p ∈ Q.aux_sym_8326, co p = q := by
  have hq' : q ∈ (aux_sym_8337 g : Set (ℕ × ℤ)) := by
    simp only [finsetDef_352, aux_sym_8337, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_range] at hq ⊢
    omega
  obtain ⟨p, hp⟩ := hQ.box.1 ▸ hq'
  exact ⟨p, (hQ.box.2.2 p).2 (hp ▸ hq), hp⟩

private lemma aux_lem_32638 {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → ℕ × ℤ} {cell : Fin Q.r → Finset ℕ}
    (hQ : AuxNs566 g S₀ Q co cell) {L : Type} [Field L] [CharZero L] {x : Fin Q.N → L} (hx : Q.aux_decl_954 x) :
    ∃ C : AuxStruct209 L g, C.AuxNs2025 S₀ ∧ C.aux_sym_313 co = x :=
  (hQ.point L x).1 hx.1

theorem aux_lem_33475 : auxDef_4513 := by
  intro cells maximal aux_sym_6109 aux_sym_5357 g S₀ Q co cell hg hQ
  have hwt : ∀ p, Q.wt p = (co p).2 := hQ.box.2.1
  have hcell : ∀ p, co p ∈ aux_sym_8337 g := fun p => by
    have h : co p ∈ Set.range co := Set.mem_range_self p
    rw [hQ.box.1] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, fun p hp => ?_, fun p hp => ?_⟩
    · rw [hQ.aux_sym_9480.1]
      exact Nat.factorial_pos _
    · have hb := hcell p
      simp only [aux_sym_8337, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hb
      have h1 : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have h2 : 4 * g + 2 ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
      have h3 : (4 * (g : ℤ) + 2) ^ 2 = (((4 * g + 2) ^ 2 : ℕ) : ℤ) := by push_cast; ring
      rw [h3] at hb
      rw [hwt] at hp ⊢
      rw [hQ.aux_sym_9480.1, small, ← Int.natAbs_dvd]
      refine Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial (Int.natAbs_pos.mpr hp) ?_)
      generalize (4 * g + 2) ^ 2 = M at h1 h2 hb
      omega
    · rw [hwt]
      have h := (hQ.box.2.2 p).1 hp
      simp only [finsetDef_352, Finset.mem_product, Finset.mem_Icc] at h
      omega
  · intro L _ _ x hx
    obtain ⟨C, hC, rfl⟩ := aux_lem_32638 hQ hx
    have h_step_48070 : C.AuxNs1743 fun _ : Unit => 1 := ((aux_sym_5357 g S₀ Q co cell hg hQ L).1 C hC).1.1 hx
    refine ⟨?_, fun p hp => ?_, fun z hz => ?_, fun μ hμ => ?_⟩
    · refine (hQ.aux_sym_4531 L C hC (Q.base, C.aux_sym_313 co)).2 ⟨0, C, ?_, rfl⟩
      rw [hQ.cells.1]
      exact of_finset_lem_356 cells hg hC
    · rw [hwt] at hp
      rw [hwt]
      simp only [AuxStruct209.aux_sym_313]
      rcases hp.lt_or_eq with h | h
      · exact Or.inl (hC.2.1 _ _ h)
      · by_cases hj : (co p).1 ∈ C.aux_sym_7455
        · left
          simp [AuxStruct209.c, hC.1.zero _ hj]
        · right
          refine ⟨h, ?_⟩
          rw [AuxStruct209.c, h, zero_sub]
          simpa using hC.1.aux_sym_8234 _ hj _ hj
    · obtain ⟨b, D, hD, hz⟩ := (hQ.aux_sym_4531 L C hC z).1 hz
      have h_step_8360 := hD.1.2.1
      obtain ⟨Φ, hΦ, -⟩ := hD.1.2.2.2
      have h_step_17996 := (aux_sym_6109 L g C D hg hC.1).2.1 1 Φ h_step_8360 hΦ h_step_48070
      by_contra aux_sym_8036
      push Not at aux_sym_8036
      refine aux_lem_6907 cells aux_sym_6109 hg h_step_8360 h_step_17996 ((cells.aux_sym_7213 L g D hg h_step_8360).2.1 (aux_lem_5953 L g).ne_zero hD.2.1 ?_)
      intro q hq
      obtain ⟨p, hp, rfl⟩ := aux_lem_3393 hQ hq
      rw [← hz] at aux_sym_8036
      exact aux_sym_8036 p hp
    · obtain ⟨C', Φ, h_step_3594, aux_sym_9897, hiso, -, -, hN, hE⟩ :=
        (cells.aux_sym_10313.aux_sym_9134 L g C hC.1).2.2.2.2.1 (Units.mk0 μ hμ)
      have aux_sym_8282 : C'.aux_sym_313 co = Q.aux_sym_226 μ (C.aux_sym_313 co) := by
        funext p
        simp only [AuxStruct209.aux_sym_313, System.aux_sym_226, aux_sym_9897.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have h_step_42072 : C'.AuxNs2025 S₀ := ⟨h_step_3594, hE hC.2.1, hN hC.2.2.1, aux_sym_9897.1.trans hC.2.2.2⟩
      have h_step_16973 := (aux_sym_6109 L g C C' hg hC.1).2.1 _ Φ h_step_3594 hiso h_step_48070
      refine ⟨aux_sym_8282 ▸ ((aux_sym_5357 g S₀ Q co cell hg hQ L).1 C' h_step_42072).1.2 h_step_16973, fun z hz => ?_⟩
      obtain ⟨b, D, hD, hz⟩ := (hQ.aux_sym_4531 L C hC z).1 hz
      obtain ⟨D', Ψ, h_step_20008, h_step_34573, -⟩ := (cells.aux_sym_10313.aux_sym_9134 L g D hD.1.2.1).2.2.2.2.1 (Units.mk0 μ hμ)
      obtain ⟨b', hb'⟩ := (aux_sym_6109 L g C D hg hC.1).1 _ C' D' _ b aux_sym_9897 h_step_34573 hD
      rw [← aux_sym_8282]
      refine (hQ.aux_sym_4531 L C' h_step_42072 _).2 ⟨b', D', hb', ?_⟩
      rw [← hz]
      funext p
      simp only [AuxStruct209.aux_sym_313, System.aux_sym_226, h_step_34573.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  · intro L _ _ x S b hx hS v aux_sym_6589
    obtain ⟨C, hC, rfl⟩ := aux_lem_32638 hQ hx
    exact hQ.aux_sym_2534 L C S b hC hS v aux_sym_6589
  · intro L _ _ x O hx hW z hz hO hl
    obtain ⟨C, hC, rfl⟩ := aux_lem_32638 hQ hx
    obtain ⟨b, D, hD, hz2⟩ := (hQ.aux_sym_4531 L C hC z).1 hz
    rw [hQ.aux_sym_9480.1] at hW
    have hs : IsUnit (small g : O) := aux_lem_5233 hW
    have aux_sym_9857 : ∀ p, D.aux_sym_313 co p ∈ O := by rw [hz2]; exact hO
    obtain ⟨D₀, h₀, aux_sym_5060, hiff⟩ :=
      (aux_sym_5357 g S₀ Q co cell hg hQ L).2.2 O D z.1 hs hD.1.2.1 hD.2.1 hD.1.2.2.1 aux_sym_9857
    have hδ₀ := hiff.1 (by rw [hz2]; exact hl)
    refine ⟨?_, fun η hη => ?_⟩
    · obtain ⟨q, hq, hnot⟩ := lt_of_laurent_alg_hom_lem_2 maximal aux_sym_6109 hg hs h₀ hδ₀ hD.1.2.1 hD.2.1
        (by rw [aux_sym_5060]; exact alg_hom_lem_196 cells D)
      obtain ⟨p, hp, rfl⟩ := aux_lem_3393 hQ hq
      refine ⟨p, hp, ?_⟩
      rw [← hz2]
      exact le_antisymm ((O.valuation_le_one_iff _).2 (aux_sym_9857 p)) (not_lt.1 hnot)
    · have h_step_25833 : η ≠ 0 := by
        rintro rfl
        simp at hη
      have h_step_16440 : η ∈ O := (O.valuation_le_one_iff _).1 hη.le
      obtain ⟨u, hu⟩ := (O.valuation_eq_one_iff ⟨η, h_step_16440⟩).2 hη
      have aux_sym_5406 : ∀ w : ℤ, O.subtype ↑(u ^ w) = η ^ w := fun w => by
        have h : ((Units.map (O.subtype : O →* L) (u ^ w) : Lˣ) : L) = η ^ w := by
          rw [map_zpow, Units.val_zpow_eq_zpow_val, Units.coe_map, hu]
          rfl
        exact h
      obtain ⟨D', -, h_step_20008, h_step_34573, -, -, -, hN', -⟩ :=
        (cells.aux_sym_10313.aux_sym_9134 L g D hD.1.2.1).2.2.2.2.1 (Units.mk0 η h_step_25833)
      obtain ⟨E, Ψ, h_step_41553, h_step_10473, h_step_21380, -⟩ := (cells.aux_sym_10313.aux_sym_9134 O g D₀ h₀).2.2.2.2.1 u
      have h_step_38988 := (aux_sym_6109 O g D₀ E hg h₀).2.1 u Ψ h_step_41553 h_step_21380 hδ₀
      have hc : D'.aux_sym_313 co = Q.aux_sym_226 η z.2 := by
        rw [← hz2]
        funext p
        simp only [AuxStruct209.aux_sym_313, System.aux_sym_226, h_step_34573.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have h_step_31863 : ∀ p, D'.aux_sym_313 co p ∈ O := fun p => by
        rw [hc]
        refine O.mul_mem _ _ ((O.valuation_le_one_iff _).1 ?_) (hO p)
        rw [map_zpow₀, hη, one_zpow]
      obtain ⟨E', -, h_step_10379, h_step_55543⟩ :=
        (aux_sym_5357 g S₀ Q co cell hg hQ L).2.2 O D' z.1 hs h_step_20008 (hN' hD.2.1) (h_step_34573.1.trans hD.1.2.2.1) h_step_31863
      have h_step_3192 : E.map O.subtype = D' := by
        refine aux_eq_lem_15839 ?_ fun j w => ?_
        · rw [h_step_34573.1, ← aux_sym_5060]
          exact h_step_10473.1
        · rw [aux_eq_lem_10434, h_step_10473.2, map_mul, aux_sym_5406, ← aux_eq_lem_10434, aux_sym_5060, h_step_34573.2, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have h_step_266 : E' = E := aux_lem_266 (ρ := O.subtype) Subtype.val_injective (h_step_10379.trans h_step_3192.symm)
      rw [h_step_266] at h_step_55543
      rw [← hc]
      exact h_step_55543.2 h_step_38988
  · rintro L _ _ x O hx h_step_54020 ⟨z, hz, hO, hl⟩ z' hz'
    obtain ⟨C, hC, rfl⟩ := aux_lem_32638 hQ hx
    obtain ⟨b, D, hD, hz2⟩ := (hQ.aux_sym_4531 L C hC z).1 hz
    obtain ⟨b', D', hD', h_step_21560⟩ := (hQ.aux_sym_4531 L C hC z').1 hz'
    have hs : IsUnit (small g : O) := aux_lem_4293 h_step_54020
    have aux_sym_9857 : ∀ p, D.aux_sym_313 co p ∈ O := by rw [hz2]; exact hO
    obtain ⟨D₀, h₀, aux_sym_5060, hiff⟩ :=
      (aux_sym_5357 g S₀ Q co cell hg hQ L).2.2 O D z.1 hs hD.1.2.1 hD.2.1 hD.1.2.2.1 aux_sym_9857
    have hδ₀ := hiff.1 (by rw [hz2]; exact hl)
    obtain ⟨Φ, hΦ, -⟩ := hD.1.2.2.2
    obtain ⟨Ψ, hΨ, -⟩ := hD'.1.2.2.2
    obtain ⟨q, hq, hnot⟩ := lt_of_laurent_alg_hom_lem_2 maximal aux_sym_6109 hg hs h₀ hδ₀ hD'.1.2.1 hD'.2.1
      (by rw [aux_sym_5060]; exact of_laurent_alg_hom_lem_25 cells hΦ hΨ)
    obtain ⟨p, hp, rfl⟩ := aux_lem_3393 hQ hq
    refine ⟨p, hp, ?_⟩
    rw [one_zpow, map_one, ← h_step_21560]
    exact not_lt.1 hnot

end aux_sym_5167.aux_sym_7962.AuxNs3968.aux_sym_10109
