import Proofs.IntermediateField.IntermediateFieldDerivationMatrixDefs
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18.AuxNs1722

open Module AuxNs6291
open scoped NNReal Classical

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [AuxNs699 Ω F]

theorem aux_eq_lem_2780 {ι : Type} [Fintype ι] (s : ι → F) (D : AuxNs84 Ω F)
    (aux_sym_1561 : ∀ (P : aux_sym_9762 Ω F) i, P.aux_decl_218 (-(D P)) (s i))
    (hex : ∀ P : aux_sym_9762 Ω F, ∃ i, s i ≠ 0 ∧ P.aux_sym_61 (s i) ≤ -(D P)) : aux_sym_6598 Ω s = D := by
  have aux_sym_8976 : ∀ P : aux_sym_9762 Ω F, low s P = -(D P) := by
    intro P
    apply IsLeast.csInf_eq
    refine ⟨?_, ?_⟩
    · obtain ⟨i, hi, hle⟩ := hex P
      rcases aux_sym_1561 P i with h | h
      · exact absurd h hi
      · exact ⟨i, hi, le_antisymm hle h⟩
    · rintro m ⟨i, hi, rfl⟩
      rcases aux_sym_1561 P i with h | h
      · exact absurd h hi
      · exact h
  have h_step_55675 : (fun P => -low s P) = ⇑D := by
    funext P
    rw [aux_sym_8976 P, neg_neg]
  unfold aux_sym_6598
  rw [h_step_55675]
  ext P
  exact AuxNs84.aux_eq_lem_7444 _ (D.support.finite_toSet.subset fun P hP => Finsupp.mem_support_iff.2 hP) P

theorem aux_lem_198 (hC : AuxNs2638) (P : aux_sym_9762 Ω F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : P.R.valuation a = P.R.valuation b) : P.aux_sym_61 a = P.aux_sym_61 b := by
  have h1 := (aux_iff_lem_1184 hC P hb).1 h.le
  have h2 := (aux_iff_lem_1184 hC P ha).1 h.ge
  rw [P.aux_iff_lem_967 ha] at h1
  rw [P.aux_iff_lem_967 hb] at h2
  omega

theorem aux_decl_373 (hC : AuxNs2638) (P : aux_sym_9762 Ω F) {ι : Type} (d : Finset ι) (g : ι → F) {w : F}
    (hw : w ≠ 0) (e : ℤ) (hwe : P.aux_sym_61 w = 3 * e)
    (h : (d.sup fun i => P.R.valuation (g i)) ^ 3 = P.R.valuation w) :
    (∃ i ∈ d, g i ≠ 0 ∧ P.aux_sym_61 (g i) = e) ∧ ∀ i ∈ d, P.aux_decl_218 e (g i) := by
  rcases d.eq_empty_or_nonempty with rfl | hd
  · rw [Finset.sup_empty, bot_eq_zero, zero_pow three_ne_zero] at h
    exact absurd ((Valuation.zero_iff _).1 h.symm) hw
  obtain ⟨j, hj, hsup⟩ := d.exists_mem_eq_sup hd fun i => P.R.valuation (g i)
  rw [hsup, ← map_pow] at h
  have hj0 : g j ≠ 0 := by
    intro h0
    rw [h0, zero_pow three_ne_zero, map_zero] at h
    exact hw ((Valuation.zero_iff _).1 h.symm)
  have h_step_26621 := aux_lem_198 hC P (pow_ne_zero 3 hj0) hw h
  rw [P.aux_lem_108 hC.aux_sym_7194 hj0, hwe] at h_step_26621
  have h_step_48618 : P.aux_sym_61 (g j) = e := by push_cast at h_step_26621; omega
  refine ⟨⟨j, hj, hj0, h_step_48618⟩, fun i hi => ?_⟩
  have hle : P.R.valuation (g i) ≤ P.R.valuation (g j) :=
    hsup ▸ Finset.le_sup (f := fun i => P.R.valuation (g i)) hi
  rw [← h_step_48618]
  exact (aux_iff_lem_1184 hC P hj0).1 hle

theorem aux_sym_425 (hC : AuxNs2638) {ι : Type} (s : ι → F) (d : Finset ι) (m : ℤ) (K : AuxNs84 Ω F)
    (hP : ∀ P : aux_sym_9762 Ω F, (∃ i ∈ d, s i ≠ 0 ∧ P.aux_sym_61 (s i) = -(m * K P)) ∧ ∀ i ∈ d, P.aux_decl_218 (-(m * K P)) (s i)) :
    ((fun i : d => s i.1) ≠ 0 ∧ aux_sym_6598 Ω (fun i : d => s i.1) = m • K) ∧ ∀ i ∈ d, s i ∈ aux_sym_2217 Ω (m • K + 0) := by
  have : Infinite (aux_sym_9762 Ω F) := hC.fld_2430 Ω F
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (aux_sym_9762 Ω F))
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨i, hi, aux_sym_8999, -⟩ := (hP P₀).1
    intro h
    exact aux_sym_8999 (congrFun h ⟨i, hi⟩)
  · apply aux_eq_lem_2780
    · intro P i
      simpa using (hP P).2 i.1 i.2
    · intro P
      obtain ⟨i, hi, aux_sym_8999, h_step_8510⟩ := (hP P).1
      exact ⟨⟨i, hi⟩, aux_sym_8999, by simp [h_step_8510]⟩
  · intro i hi
    rw [hC.aux_sym_3971]
    intro P
    simpa using (hP P).2 i hi

theorem aux_lem_6 {L : Type} [Field L] [Algebra L Ω] {t : Ω} (b : aux_sym_3292 L t) :
    ∃ u : Ω, u ≠ 0 ∧ b.1 u < 1 := by
  have key : ∀ a : Ω, aux_sym_6360 (b.1 a) ≠ 0 → ∃ u : Ω, u ≠ 0 ∧ b.1 u < 1 := by
    intro a ha
    have h0 : b.1 a ≠ 0 := fun h => ha (by simp [h, aux_sym_6360])
    have h1 : b.1 a ≠ 1 := fun h => ha (by simp [h, aux_sym_6360])
    have ha0 : a ≠ 0 := fun h => h0 (by simp [h])
    rcases lt_or_gt_of_ne h1 with h | h
    · exact ⟨a, ha0, h⟩
    · exact ⟨a⁻¹, inv_ne_zero ha0, by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h⟩
  rcases b.2.2 with h | ⟨c, h⟩
  · exact key t (by rw [h]; norm_num)
  · exact key _ (by rw [h]; norm_num)

omit [AuxNs699 Ω F] in
theorem aux_lem_443 (X : Frame Ω F) (n : ℤ) {L : Type} [Field L] [Algebra L Ω] {t : Ω} (b : aux_sym_3292 L t)
    (q : F) : ∃ c : Ω, c ≠ 0 ∧ aux_sym_5384 X n b.1 (c • q) ≤ 1 := by
  obtain ⟨u, hu0, hu1⟩ := aux_lem_6 b
  by_cases hB : BddAbove {s | ∃ w z, AuxNs4021 b.1 w z ∧ s = w (q / X.D z ^ n)}
  · obtain ⟨M, hM⟩ := hB
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ≥0) < (M + 1)⁻¹ by positivity) hu1
    refine ⟨u ^ N, pow_ne_zero N hu0, ?_⟩
    unfold aux_sym_5384
    apply csSup_le'
    rintro s ⟨w, z, hw, rfl⟩
    have hx : w (q / X.D z ^ n) ≤ M := hM ⟨w, z, hw, rfl⟩
    rw [Algebra.smul_def, mul_div_assoc, map_mul, (hw (u ^ N)).1, map_pow]
    calc b.1 u ^ N * w (q / X.D z ^ n) ≤ (M + 1)⁻¹ * M := mul_le_mul' hN.le hx
      _ ≤ 1 := by
        rw [inv_mul_le_iff₀ (by positivity)]
        simp
  · refine ⟨1, one_ne_zero, ?_⟩
    unfold aux_sym_5384
    simp only [one_smul]
    rw [csSup_of_not_bddAbove hB, csSup_empty]
    exact zero_le
theorem ne_zero_of_finset_lem_13 (k : AuxStruct41) {L : Type} [Field L] [Algebra L Ω] {t : Ω} (hb : AuxNs311 L t)
    (hg : 2 ≤ aux_sym_2928 Ω F) (X : Frame Ω F) (l : Finset F) (m : ℕ) (hl : AuxNs5102 L t X l m) (P : aux_sym_9762 Ω F) :
    (∃ q ∈ l, q ≠ 0 ∧ P.aux_sym_61 q = -(3 * X.K P)) ∧ ∀ q ∈ l, P.aux_decl_218 (-(3 * X.K P)) q := by
  have hC := k.aux_sym_5632
  obtain ⟨b, -⟩ := aux_exists_lem_222 k hb (p := fun _ => True) ⟨1, one_ne_zero, fun _ _ => trivial⟩
  have hE : ∀ Q : aux_sym_9762 Ω F, ((3 : ℤ) • X.K + 0) Q = 3 * X.K Q := fun Q => by simp
  have aux_sym_1561 : ∀ q ∈ l, P.aux_decl_218 (-(3 * X.K P)) q := by
    intro q hq
    have h := (hC.aux_sym_3971 Ω F _ q).1 ((hl b).1 q hq).1 P
    rwa [hE] at h
  refine ⟨?_, aux_sym_1561⟩
  set E : AuxNs84 Ω F := (3 : ℤ) • X.K + 0 with h_step_41183
  have aux_sym_8921 : 2 * (aux_sym_2928 Ω F : ℤ) ≤ E.aux_sym_377 := by
    have hK := hC.fld_1093 Ω F X
    have h0 : (0 : AuxNs84 Ω F).aux_sym_377 = 0 := by simp [AuxNs84.aux_sym_377]
    rw [h_step_41183, AuxNs84.aux_lem_25787, AuxNs84.aux_lem_9692, hK, h0]
    have : (2 : ℤ) ≤ aux_sym_2928 Ω F := by exact_mod_cast hg
    omega
  have hnb := hC.fld_2718 Ω F E P aux_sym_8921
  have hle : E - Finsupp.single P 1 ≤ E := fun Q => by
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have aux_sym_8036 : aux_sym_2217 Ω (E - Finsupp.single P 1) ≠ aux_sym_2217 Ω E := fun h => by
    rw [h] at hnb
    omega
  obtain ⟨v, h_step_20144, aux_sym_10432⟩ := SetLike.exists_of_lt (lt_of_le_of_ne (aux_le_lem_9854 hC.aux_sym_3971 hle) aux_sym_8036)
  have h_step_55901 : ¬ P.aux_decl_218 (-(E P) + 1) v := by
    intro h
    apply aux_sym_10432
    rw [hC.aux_sym_3971]
    intro Q
    by_cases hQ : Q = P
    · subst hQ
      have : (E - Finsupp.single Q 1 : AuxNs84 Ω F) Q = E Q - 1 := by simp
      rw [this]
      convert h using 1
      ring
    · have : (E - Finsupp.single P 1 : AuxNs84 Ω F) Q = E Q := by simp [hQ]
      rw [this]
      exact (hC.aux_sym_3971 Ω F E v).1 h_step_20144 Q
  have aux_sym_10642 : v ≠ 0 := fun h => h_step_55901 (Or.inl h)
  have h_step_49580 : P.aux_sym_61 v ≤ -(E P) := by
    rw [P.aux_iff_lem_967 aux_sym_10642] at h_step_55901
    omega
  obtain ⟨c, hc0, aux_sym_7077⟩ := aux_lem_443 X 3 b v
  have h_step_8070 : c • v ∈ X.R 3 0 := Submodule.smul_mem _ c h_step_20144
  obtain ⟨aux_sym_8218, -, hsum⟩ := (hl b).2 (c • v) h_step_8070 (aux_sym_7077.trans (one_le_pow₀ (le_max_left _ _)))
  by_contra hno
  simp only [not_exists, not_and] at hno
  have aux_sym_3246 : ∀ q ∈ l, P.aux_decl_218 (-(3 * X.K P) + 1) (aux_sym_8218 q • q) := by
    intro q hq
    have aux_sym_1386 : P.aux_decl_218 (-(3 * X.K P) + 1) q := by
      by_cases aux_sym_2439 : q = 0
      · exact Or.inl aux_sym_2439
      · have h1 := aux_sym_1561 q hq
        rw [P.aux_iff_lem_967 aux_sym_2439] at h1 ⊢
        have h2 := hno q hq aux_sym_2439
        omega
    rw [Algebra.smul_def]
    simpa using P.aux_sym_1014 hC.aux_sym_7194 (P.aux_sym_1816 hC.fld_124 (aux_sym_8218 q)) aux_sym_1386
  have hs := P.sum_mem_of_finset_lem_38 hC.aux_sym_3120 l _ _ aux_sym_3246
  rw [← hsum, Algebra.smul_def, P.aux_iff_lem_967 (mul_ne_zero ((map_ne_zero _).2 hc0) aux_sym_10642),
    P.alg_hom_eq_lem_51 hC.aux_sym_7194 hC.fld_124 hc0] at hs
  rw [hE] at h_step_49580
  omega

end aux_sym_5167.AuxNs6225.AuxNs18.AuxNs1722

namespace aux_sym_5167.AuxNs6225.AuxNs18

open AuxNs6291 AuxNs1722

theorem aux_sym_4004 : auxDef_2779 := by
  unfold auxDef_2779 AuxNs1722 auxDef_1259
  intro k L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE
  have hC := k.aux_sym_5632
  have hcan := ne_zero_of_finset_lem_13 k hb hg E.X E.l E.k hE.can
  obtain ⟨hl, -⟩ := aux_sym_425 hC (fun q : F => q) E.l 3 E.X.K fun P => by simpa using hcan P
  refine ⟨hl, fun n d hA => ?_⟩
  have h_step_12597 : ∀ P : aux_sym_9762 Ω F,
      ((∃ i ∈ d, i.s ≠ 0 ∧ P.aux_sym_61 i.s = -(n * E.X.K P)) ∧ ∀ i ∈ d, P.aux_decl_218 (-(n * E.X.K P)) i.s) ∧
      ((∃ i ∈ d, i.g.2 ≠ 0 ∧ P.aux_sym_61 i.g.2 = -((n + 1 : ℤ) * E.X.K P)) ∧
        ∀ i ∈ d, P.aux_decl_218 (-((n + 1 : ℤ) * E.X.K P)) i.g.2) := by
    intro P
    obtain ⟨⟨q, hq, aux_sym_2439, h_step_49821⟩, aux_sym_1561⟩ := hcan P
    have hsup : E.l.sup P.R.valuation = P.R.valuation q :=
      le_antisymm (Finset.sup_le fun q' hq' => (aux_iff_lem_1184 hC P aux_sym_2439).2 (by rw [h_step_49821]; exact aux_sym_1561 q' hq'))
        (Finset.le_sup (f := P.R.valuation) hq)
    obtain ⟨aux_sym_10045, hsg, -⟩ := hA.sec P.R P.alg_hom_fld_13
    rw [hsup, ← map_pow] at aux_sym_10045 hsg
    refine ⟨aux_decl_373 hC P d AuxNs5020.s (pow_ne_zero n aux_sym_2439) _ ?_ aux_sym_10045,
      aux_decl_373 hC P d (fun i => i.g.2) (pow_ne_zero (n + 1) aux_sym_2439) _ ?_ hsg⟩
    · rw [P.aux_lem_108 hC.aux_sym_7194 aux_sym_2439, h_step_49821]
      ring
    · rw [P.aux_lem_108 hC.aux_sym_7194 aux_sym_2439, h_step_49821]
      push_cast
      ring
  obtain ⟨hs1, aux_sym_4074⟩ := aux_sym_425 hC AuxNs5020.s d n E.X.K fun P => (h_step_12597 P).1
  obtain ⟨hg1, hg2⟩ := aux_sym_425 hC (fun i => i.g.2) d (n + 1) E.X.K fun P => (h_step_12597 P).2
  exact ⟨hs1, hg1, fun i hi => ⟨aux_sym_4074 i hi, hg2 i hi⟩⟩

end aux_sym_5167.AuxNs6225.AuxNs18
