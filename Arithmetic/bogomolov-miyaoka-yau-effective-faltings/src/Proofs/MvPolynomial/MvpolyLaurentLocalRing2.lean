import Proofs.General.AuxLemmas744

open scoped LaurentSeries
open MvPolynomial

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109
open Cone

variable {g n : ℕ}

private lemma aux_lem_5953 (L : Type) [Field L] [CharZero L] (g : ℕ) : IsUnit (AuxNs3968.small g : L) :=
  IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

private lemma aux_lem_5233 {L : Type} [Field L] {O : ValuationSubring L}
    (h : O.valuation (AuxNs3968.small g : L) = 1) : IsUnit (AuxNs3968.small g : O) :=
  (O.valuation_eq_one_iff _).2 (by simpa using h)

private lemma aux_lem_4293 {L : Type} [Field L] [CharZero L] {O : ValuationSubring L}
    (h : ∀ c : ℚ, (c : L) ∈ O) : IsUnit (AuxNs3968.small g : O) := by
  have aux_sym_8036 : (AuxNs3968.small g : L) ≠ 0 := (aux_lem_5953 L g).ne_zero
  refine isUnit_iff_exists_inv.2 ⟨⟨(AuxNs3968.small g : L)⁻¹, by simpa using h (AuxNs3968.small g : ℚ)⁻¹⟩, Subtype.ext ?_⟩
  simp [aux_sym_8036]

private lemma aux_eq_lem_10434 {R R' : Type} [CommRing R] [CommRing R'] (C : AuxNs3968.AuxStruct209 R g) (ρ : R →+* R') (j : ℕ) (w : ℤ) :
    (C.map ρ).c j w = ρ (C.c j w) :=
  rfl

private lemma aux_eq_lem_15839 {R : Type} [CommRing R] {C C' : AuxNs3968.AuxStruct209 R g} (hg : C.aux_sym_7455 = C'.aux_sym_7455)
    (hc : ∀ j w, C.c j w = C'.c j w) : C = C' := by
  cases C
  cases C'
  simp only at hg
  subst hg
  congr
  funext j
  ext n
  simpa [AuxNs3968.AuxStruct209.c] using hc j (n + j)

private lemma eq_of_ring_hom_lem_233 {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'}
    (hρ : Function.Injective ρ) {C C' : AuxNs3968.AuxStruct209 R g} (h : C.map ρ = C'.map ρ) : C = C' := by
  have hg : C.aux_sym_7455 = C'.aux_sym_7455 := by simpa [AuxNs3968.AuxStruct209.map] using congrArg AuxNs3968.AuxStruct209.aux_sym_7455 h
  exact aux_eq_lem_15839 hg fun j w => hρ (by rw [← aux_eq_lem_10434, ← aux_eq_lem_10434, h])

private lemma aux_lem_266 {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'} (hρ : Function.Injective ρ)
    {M M' : aux_sym_126 R g n} (h : M.map ρ = M'.map ρ) : M = M' := by
  have hc : M.toAuxStruct209 = M'.toAuxStruct209 := eq_of_ring_hom_lem_233 hρ (congrArg aux_sym_126.toAuxStruct209 h)
  have aux_sym_6589 : M.val = M'.val := by
    funext i j
    exact hρ (congrFun (congrFun (congrArg aux_sym_126.val h) i) j)
  cases M
  cases M'
  simp only at hc aux_sym_6589
  subst hc aux_sym_6589
  rfl

private lemma eq_of_ring_hom_lem_424 {R R' : Type} [CommRing R] [CommRing R'] (M : aux_sym_126 R g n) (ρ : R →+* R') (p : AuxNs73 n) :
    (M.map ρ).aux_sym_201 p = ρ (M.aux_sym_201 p) := by
  rcases p with ⟨j, w⟩ | ⟨i, k⟩ <;> rfl

private lemma alg_hom_lem_196 (cells : AuxNs3968.AuxNs204.AuxNs66) {R : Type} [CommRing R] (C : AuxNs3968.AuxStruct209 R g) :
    C.AuxNs199 C 1 AlgEquiv.refl :=
  ⟨(cells.aux_sym_10313.aux_sym_7914 R).1, by rw [AlgEquiv.refl_toAlgHom, Subalgebra.map_id]⟩

private lemma of_laurent_alg_hom_lem_25 (cells : AuxNs3968.AuxNs204.AuxNs66) {R : Type} [CommRing R] {C D D' : AuxNs3968.AuxStruct209 R g}
    {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.AuxNs199 D 1 Φ) (h' : C.AuxNs199 D' 1 Ψ) : D.AuxNs199 D' 1 (Φ.symm.trans Ψ) := by
  have hc := ((cells.aux_sym_10313.aux_sym_7914 R).2 1).2 Φ h.1
  have hc' := ((cells.aux_sym_10313.aux_sym_7914 R).2 1⁻¹).2 Φ.symm hc.1
  refine ⟨by simpa using hc'.2.1 1 Ψ h'.1, ?_⟩
  rw [← h.2, ← h'.2, Subalgebra.map_map]
  congr 1
  ext y
  simp

private lemma aux_lem_18815 {R : Type} [CommRing R] {M : aux_sym_126 R g n} (h : M.AuxNs168) :
    M.toAuxStruct209.AuxNs1743 fun _ : Unit => 1 := fun L _ _ ρ =>
  ⟨fun _ => ((h L ρ).1 ⟨(), by simp⟩).1, fun _ => ⟨(), by simp⟩⟩

private lemma of_finset_lem_356 (cells : AuxNs3968.AuxNs204.AuxNs66) (aux_sym_3477 : ringHomAlgHomDef_10) {L : Type} [Field L] [CharZero L]
    {M : aux_sym_126 L g n} {S : Finset ℕ} (hg : 0 < g) (hM : M.AuxNs2025 S) : M.AuxNs6072 S 0 M := by
  obtain ⟨⟨hV, hE, hN, hS⟩, h_step_52978⟩ := hM
  have aux_sym_875 : M.aux_sym_262 (0 : Fin (2 * g) → L) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 := by
    simp only [AuxNs3968.AuxStruct209.aux_sym_262, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    exact hN.1
  refine ⟨⟨⟨fun _ _ => rfl, hV, hS, AlgEquiv.refl, alg_hom_lem_196 cells M.toAuxStruct209, aux_sym_875⟩, hN,
    (cells.normalForm L g M.toAuxStruct209 hg (aux_lem_5953 L g) hV hE).1⟩, h_step_52978, AlgEquiv.refl,
    (aux_sym_3477 L g n M hg h_step_52978).1, aux_sym_875⟩

private lemma aux_lem_6907 (cells : AuxNs3968.AuxNs204.AuxNs66) (aux_sym_6109 : AuxNs3968.auxDef_1866) {L : Type} [Field L]
    {D : AuxNs3968.AuxStruct209 L g} (hg : 0 < g) (hD : D.AuxNs91) (hδ : D.AuxNs1743 fun _ : Unit => 1) : ¬ D.aux_sym_9380 := fun hb =>
  (aux_sym_6109 L g D D hg hD).2.2 hδ L (RingHom.id L) ((cells.aux_sym_7213 L g D hg hD).2.2.2 L (RingHom.id L) hb)

private lemma lt_of_laurent_alg_hom_lem_2 (maximal : AuxNs3968.auxDef_50) (aux_sym_6109 : AuxNs3968.auxDef_1866) {L : Type} [Field L]
    {O : ValuationSubring L} (hg : 0 < g) (hs : IsUnit (AuxNs3968.small g : O)) {D₀ : AuxNs3968.AuxStruct209 O g}
    {D' : AuxNs3968.AuxStruct209 L g} {Φ : L⸨X⸩ ≃ₐ[L] L⸨X⸩} (h₀ : D₀.AuxNs91) (hδ : D₀.AuxNs1743 fun _ : Unit => 1)
    (hV : D'.AuxNs91) (hN : D'.AuxNs285) (hiso : (D₀.map O.subtype).AuxNs199 D' 1 Φ) :
    ∃ q ∈ AuxNs3968.finsetDef_352 g, ¬ O.valuation (D'.c q.1 q.2) < 1 := by
  by_contra h
  push Not at h
  exact (aux_sym_6109 O g D₀ D₀ hg h₀).2.2 hδ _ (IsLocalRing.residue O) (maximal L O g D₀ D' Φ hg hs h₀ hV hN hiso h)

private lemma aux_lem_27547 (cells : AuxNs3968.AuxNs204.AuxNs66) {R : Type} [CommRing R] {M M' : aux_sym_126 R g n} {μ : Rˣ}
    (hV : M.toAuxStruct209.AuxNs91) (hN : M.AuxNs285) (h : M.AuxNs4645 μ M') : M'.AuxNs285 := by
  obtain ⟨C', -, -, aux_sym_9897, -, -, -, hN', -⟩ := (cells.aux_sym_10313.aux_sym_9134 R g M.toAuxStruct209 hV).2.2.2.2.1 μ
  have hC : M'.toAuxStruct209 = C' := aux_eq_lem_15839 (h.1.trans aux_sym_9897.1.symm) fun j w => by
    have hj := h.2 (Sum.inl (j, w))
    simp only [aux_sym_126.aux_sym_201, Sum.elim_inl, AuxNs73.aux_sym_257] at hj
    rw [hj, aux_sym_9897.2]
  have hC' : C'.AuxNs285 := hN' hN
  rw [← hC] at hC'
  exact hC'

private lemma aux_le_lem_5616 {p : AuxNs73 n} (hp : p ∈ aux_sym_8337 g n) : p.aux_sym_257.natAbs ≤ (4 * g + 2) ^ 4 := by
  have h1 : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : 4 * g + 2 ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  rcases p with ⟨j, w⟩ | ⟨i, k⟩
  · rw [aux_sym_8337, Finset.inl_mem_disjSum] at hp
    simp only [AuxNs3968.aux_sym_8337, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp
    have h3 : (4 * (g : ℤ) + 2) ^ 2 = (((4 * g + 2) ^ 2 : ℕ) : ℤ) := by push_cast; ring
    rw [h3] at hp
    simp only [AuxNs73.aux_sym_257, Sum.elim_inl]
    generalize (4 * g + 2) ^ 2 = M at h1 h2 hp
    omega
  · rw [aux_sym_8337, Finset.inr_mem_disjSum] at hp
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc] at hp
    simp only [AuxNs73.aux_sym_257, Sum.elim_inr, Int.natAbs_natCast]
    omega

private lemma aux_lt_lem_10 (hg : 0 < g) {p : AuxNs73 n} (hp : p ∈ finsetDef_352 g n) : 0 < p.aux_sym_257 := by
  rcases p with ⟨j, w⟩ | ⟨i, k⟩
  · rw [finsetDef_352, Finset.inl_mem_disjSum] at hp
    simp only [AuxNs3968.finsetDef_352, Finset.mem_product, Finset.mem_Icc] at hp
    simp only [AuxNs73.aux_sym_257, Sum.elim_inl]
    omega
  · rw [finsetDef_352, Finset.inr_mem_disjSum] at hp
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc] at hp
    simp only [AuxNs73.aux_sym_257, Sum.elim_inr]
    omega

private lemma aux_lem_3393 {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → AuxNs73 n} {cell : Fin Q.r → Finset ℕ}
    (hQ : AuxNs566 g n S₀ Q co cell) {q : ℕ × ℤ} (hq : q ∈ AuxNs3968.finsetDef_352 g) : ∃ p ∈ Q.aux_sym_8326, co p = Sum.inl q := by
  have hq' : (Sum.inl q : AuxNs73 n) ∈ aux_sym_8337 g n := by
    rw [aux_sym_8337, Finset.inl_mem_disjSum]
    simp only [AuxNs3968.finsetDef_352, AuxNs3968.aux_sym_8337, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hq ⊢
    omega
  have hr : (Sum.inl q : AuxNs73 n) ∈ Set.range co := by
    rw [hQ.box.1]
    exact hq'
  obtain ⟨p, hp⟩ := hr
  refine ⟨p, (hQ.box.2.2 p).2 ?_, hp⟩
  rw [hp, finsetDef_352, Finset.inl_mem_disjSum]
  exact hq

theorem aux_lem_18137 : auxDef_11191 := by
  intro aux_sym_5141 aux_sym_3477 table g n S₀ Q co cell hg hQ
  have cells := aux_sym_5141.cells
  have hwt : ∀ p, Q.wt p = (co p).aux_sym_257 := hQ.box.2.1
  have hcell : ∀ p, co p ∈ aux_sym_8337 g n := fun p => by
    have h : co p ∈ Set.range co := Set.mem_range_self p
    rw [hQ.box.1] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, fun p hp => ?_, fun p hp => ?_⟩
    · rw [hQ.aux_sym_9480.1]
      exact Nat.factorial_pos _
    · rw [hwt] at hp ⊢
      rw [hQ.aux_sym_9480.1, AuxNs3968.small, ← Int.natAbs_dvd]
      exact Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial (Int.natAbs_pos.mpr hp) (aux_le_lem_5616 (hcell p)))
    · rw [hwt]
      exact aux_lt_lem_10 hg ((hQ.box.2.2 p).1 hp)
  · intro L _ _ x hx
    obtain ⟨M, hM, rfl⟩ := (hQ.point L x).1 hx.1
    have h_step_52168 : M.AuxNs168 := ((table g n S₀ Q co cell hg hQ L).1 M hM).1.1 hx
    have h_step_53332 := aux_sym_3477 L g n M hg hM.2
    refine ⟨?_, fun p hp => ?_, fun z hz => ?_, fun μ hμ => ?_⟩
    · refine (hQ.aux_sym_4531 L M hM (Q.base, M.aux_sym_201 ∘ co)).2 ⟨0, M, ?_, rfl⟩
      rw [hQ.cells.1]
      exact of_finset_lem_356 cells aux_sym_3477 hg hM
    · rw [hwt] at hp ⊢
      simp only [Function.comp_apply]
      rcases aux_sym_8282 : co p with ⟨j, w⟩ | ⟨i, k⟩
      · rw [aux_sym_8282] at hp
        simp only [AuxNs73.aux_sym_257, Sum.elim_inl, aux_sym_126.aux_sym_201] at hp ⊢
        rcases hp.lt_or_eq with h | h
        · exact Or.inl (hM.1.2.1 _ _ h)
        · by_cases hj : j ∈ M.aux_sym_7455
          · left
            simp [AuxNs3968.AuxStruct209.c, hM.1.1.zero _ hj]
          · right
            refine ⟨h, ?_⟩
            rw [AuxNs3968.AuxStruct209.c, h, zero_sub]
            simpa using hM.1.1.aux_sym_8234 _ hj _ hj
      · have hk := hcell p
        rw [aux_sym_8282, aux_sym_8337, Finset.inr_mem_disjSum] at hk
        simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc] at hk
        rw [aux_sym_8282] at hp
        simp only [AuxNs73.aux_sym_257, Sum.elim_inr] at hp
        omega
    · obtain ⟨b, D, hD, hz⟩ := (hQ.aux_sym_4531 L M hM z).1 hz
      obtain ⟨Φ, hΦ, -⟩ := hD.2.2
      have h_step_8360 : D.AuxNs91 := hD.2.1
      have h_step_17996 : D.toAuxStruct209.AuxNs1743 fun _ : Unit => 1 :=
        aux_lem_18815 ((h_step_53332.2.2.2.1 D 1 Φ h_step_8360 hΦ).2.1 h_step_52168)
      by_contra aux_sym_8036
      push Not at aux_sym_8036
      refine aux_lem_6907 cells aux_sym_5141.scale hg h_step_8360.1 h_step_17996
        ((cells.aux_sym_7213 L g D.toAuxStruct209 hg h_step_8360.1).2.1 (aux_lem_5953 L g).ne_zero hD.1.2.1 ?_)
      intro q hq
      obtain ⟨p, hp, hcop⟩ := aux_lem_3393 hQ hq
      have h0 := aux_sym_8036 p hp
      rw [← hz] at h0
      simpa [aux_sym_126.aux_sym_201, hcop] using h0
    · obtain ⟨M', Φ, h_step_48515, aux_sym_9897, hiso, aux_sym_4336⟩ := h_step_53332.2.1 (Units.mk0 μ hμ)
      have aux_sym_8282 : M'.aux_sym_201 ∘ co = Q.aux_sym_226 μ (M.aux_sym_201 ∘ co) := by
        funext p
        simp only [Function.comp_apply, System.aux_sym_226, aux_sym_9897.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have h_step_32640 : M'.AuxNs2025 S₀ := aux_sym_4336 S₀ hM
      have h_step_50580 : M'.AuxNs168 := (h_step_53332.2.2.2.1 M' _ Φ h_step_48515 hiso).2.1 h_step_52168
      refine ⟨aux_sym_8282 ▸ ((table g n S₀ Q co cell hg hQ L).1 M' h_step_32640).1.2 h_step_50580, fun z hz => ?_⟩
      obtain ⟨b, D, hD, hz⟩ := (hQ.aux_sym_4531 L M hM z).1 hz
      obtain ⟨D', -, -, h_step_34573, -⟩ := (aux_sym_3477 L g n D hg hD.2.1).2.1 (Units.mk0 μ hμ)
      obtain ⟨b', hb'⟩ := h_step_53332.2.2.2.2.1 _ M' D D' (cell z.1) b aux_sym_9897 h_step_34573 hD
      rw [← aux_sym_8282]
      refine (hQ.aux_sym_4531 L M' h_step_32640 _).2 ⟨b', D', hb', ?_⟩
      rw [← hz]
      funext p
      simp only [Function.comp_apply, System.aux_sym_226, h_step_34573.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  · intro L _ _ x S b hx hS v aux_sym_6589
    obtain ⟨M, hM, rfl⟩ := (hQ.point L x).1 hx.1
    exact hQ.aux_sym_2534 L M S b hM hS v aux_sym_6589
  · intro L _ _ x O hx hW z hz hO hl
    obtain ⟨M, hM, rfl⟩ := (hQ.point L x).1 hx.1
    obtain ⟨b, D, hD, hz2⟩ := (hQ.aux_sym_4531 L M hM z).1 hz
    rw [hQ.aux_sym_9480.1] at hW
    have hs : IsUnit (AuxNs3968.small g : O) := aux_lem_5233 hW
    have aux_sym_9857 : ∀ p, D.aux_sym_201 (co p) ∈ O := fun p => by
      have h := hO p
      rw [← hz2] at h
      exact h
    have h_step_24489 := table g n S₀ Q co cell hg hQ L
    obtain ⟨D₀, h₀, aux_sym_5060, hiff⟩ := h_step_24489.2.2 O D z.1 hs hD.2.1 hD.1.2.1 hD.1.1.2.2.1 aux_sym_9857
    have hδ₀ : D₀.AuxNs168 := hiff.1 (by rw [hz2]; exact hl)
    have h_step_2977 : D₀.toAuxStruct209.map O.subtype = D.toAuxStruct209 := congrArg aux_sym_126.toAuxStruct209 aux_sym_5060
    refine ⟨?_, fun η hη => ?_⟩
    · obtain ⟨q, hq, hnot⟩ := lt_of_laurent_alg_hom_lem_2 aux_sym_5141.maximal aux_sym_5141.scale hg hs h₀.1 (aux_lem_18815 hδ₀)
        hD.2.1.1 hD.1.2.1 (by rw [h_step_2977]; exact alg_hom_lem_196 cells D.toAuxStruct209)
      obtain ⟨p, hp, hcop⟩ := aux_lem_3393 hQ hq
      refine ⟨p, hp, ?_⟩
      have hmem : D.c q.1 q.2 ∈ O := by simpa [aux_sym_126.aux_sym_201, hcop] using aux_sym_9857 p
      rw [← hz2]
      simp only [Function.comp_apply, hcop, aux_sym_126.aux_sym_201, Sum.elim_inl]
      exact le_antisymm ((O.valuation_le_one_iff _).2 hmem) (not_lt.1 hnot)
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
      have h_step_51358 := aux_sym_3477 L g n D hg hD.2.1
      obtain ⟨D', -, h_step_20008, h_step_34573, -⟩ := h_step_51358.2.1 (Units.mk0 η h_step_25833)
      obtain ⟨E, Ψ, h_step_41553, h_step_10473, h_step_21380, -⟩ := (aux_sym_3477 O g n D₀ hg h₀).2.1 u
      have h_step_38988 : E.AuxNs168 := ((aux_sym_3477 O g n D₀ hg h₀).2.2.2.1 E u Ψ h_step_41553 h_step_21380).2.1 hδ₀
      have hc : D'.aux_sym_201 ∘ co = Q.aux_sym_226 η z.2 := by
        rw [← hz2]
        funext p
        simp only [Function.comp_apply, System.aux_sym_226, h_step_34573.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have h_step_31863 : ∀ p, D'.aux_sym_201 (co p) ∈ O := fun p => by
        have h : (D'.aux_sym_201 ∘ co) p ∈ O := by
          rw [hc]
          refine O.mul_mem _ _ ((O.valuation_le_one_iff _).1 ?_) (hO p)
          rw [map_zpow₀, hη, one_zpow]
        exact h
      obtain ⟨E', -, h_step_10379, h_step_55543⟩ := h_step_24489.2.2 O D' z.1 hs h_step_20008 (aux_lem_27547 cells hD.2.1.1 hD.1.2.1 h_step_34573)
        (h_step_34573.1.trans hD.1.1.2.2.1) h_step_31863
      have h_step_3192 : E.map O.subtype = D' := by
        refine h_step_51358.2.2.1 (Units.mk0 η h_step_25833) _ _ ⟨?_, fun p => ?_⟩ h_step_34573
        · rw [← aux_sym_5060]
          exact h_step_10473.1
        · rw [← aux_sym_5060, eq_of_ring_hom_lem_424, eq_of_ring_hom_lem_424, h_step_10473.2, map_mul, aux_sym_5406, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have h_step_266 : E' = E := aux_lem_266 (ρ := O.subtype) Subtype.val_injective (h_step_10379.trans h_step_3192.symm)
      rw [h_step_266] at h_step_55543
      rw [← hc]
      exact h_step_55543.2 h_step_38988
  · rintro L _ _ x O hx h_step_54020 ⟨z, hz, hO, hl⟩ z' hz'
    obtain ⟨M, hM, rfl⟩ := (hQ.point L x).1 hx.1
    obtain ⟨b, D, hD, hz2⟩ := (hQ.aux_sym_4531 L M hM z).1 hz
    obtain ⟨b', D', hD', h_step_21560⟩ := (hQ.aux_sym_4531 L M hM z').1 hz'
    have hs : IsUnit (AuxNs3968.small g : O) := aux_lem_4293 h_step_54020
    have aux_sym_9857 : ∀ p, D.aux_sym_201 (co p) ∈ O := fun p => by
      have h := hO p
      rw [← hz2] at h
      exact h
    obtain ⟨D₀, h₀, aux_sym_5060, hiff⟩ :=
      (table g n S₀ Q co cell hg hQ L).2.2 O D z.1 hs hD.2.1 hD.1.2.1 hD.1.1.2.2.1 aux_sym_9857
    have hδ₀ : D₀.AuxNs168 := hiff.1 (by rw [hz2]; exact hl)
    have h_step_2977 : D₀.toAuxStruct209.map O.subtype = D.toAuxStruct209 := congrArg aux_sym_126.toAuxStruct209 aux_sym_5060
    obtain ⟨Φ, hΦ, -⟩ := hD.1.1.2.2.2
    obtain ⟨Ψ, hΨ, -⟩ := hD'.1.1.2.2.2
    obtain ⟨q, hq, hnot⟩ := lt_of_laurent_alg_hom_lem_2 aux_sym_5141.maximal aux_sym_5141.scale hg hs h₀.1 (aux_lem_18815 hδ₀)
      hD'.2.1.1 hD'.1.2.1 (by rw [h_step_2977]; exact of_laurent_alg_hom_lem_25 cells hΦ hΨ)
    obtain ⟨p, hp, hcop⟩ := aux_lem_3393 hQ hq
    refine ⟨p, hp, ?_⟩
    rw [one_zpow, map_one, ← h_step_21560]
    simpa [aux_sym_126.aux_sym_201, hcop] using not_lt.1 hnot

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109
