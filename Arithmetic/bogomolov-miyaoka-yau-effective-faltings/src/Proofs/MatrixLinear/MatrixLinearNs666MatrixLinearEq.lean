import Proofs.ArtinGalois.ArtinGaloisNs2CoreArithmeticPred12
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2.MatrixLinearNs666

open Module CoreArithmeticNs3662
open scoped NNReal Classical

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [MatrixLinearNs232 Ω F]

theorem matrix_linear_eq_lem_2238 {ι : Type} [Fintype ι] (s : ι → F) (D : SchemesCurvesNs8 Ω F)
    (IsSumExistsPred28 : ∀ (P : Place Ω F) i, P.suppSumProdDef (-(D P)) (s i))
    (hex : ∀ P : Place Ω F, ∃ i, s i ≠ 0 ∧ P.nat_deg_exists_lem (s i) ≤ -(D P)) : matrix_eq_of_mvpoly_poly_lem_14 Ω s = D := by
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ P : Place Ω F, low s P = -(D P) := by
    intro P
    apply IsLeast.csInf_eq
    refine ⟨?_, ?_⟩
    · obtain ⟨i, hi, hle⟩ := hex P
      rcases IsSumExistsPred28 P i with h | h
      · exact absurd h hi
      · exact ⟨i, hi, le_antisymm hle h⟩
    · rintro m ⟨i, hi, rfl⟩
      rcases IsSumExistsPred28 P i with h | h
      · exact absurd h hi
      · exact h
  have h_eq_hyp_9734 : (fun P => -low s P) = ⇑D := by
    funext P
    rw [polynomial_rings_le_of_mvpoly_poly_lem_152 P, neg_neg]
  unfold matrix_eq_of_mvpoly_poly_lem_14
  rw [h_eq_hyp_9734]
  ext P
  exact SchemesCurvesNs8.matrix_linear_eq_of_supp_lem_20 _ (D.support.finite_toSet.subset fun P hP => Finsupp.mem_support_iff.2 hP) P

theorem card_eq_lem_2 (hC : LinearRecurrenceNs64) (P : Place Ω F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : P.R.valuation a = P.R.valuation b) : P.nat_deg_exists_lem a = P.nat_deg_exists_lem b := by
  have h1 := (val_iff_lem_288 hC P hb).1 h.le
  have h2 := (val_iff_lem_288 hC P ha).1 h.ge
  rw [P.matrix_linear_iff_lem_570 ha] at h1
  rw [P.matrix_linear_iff_lem_570 hb] at h2
  omega

theorem core_arithmetic_le_lem_104 (hC : LinearRecurrenceNs64) (P : Place Ω F) {ι : Type} (d : Finset ι) (g : ι → F) {w : F}
    (hw : w ≠ 0) (e : ℤ) (hwe : P.nat_deg_exists_lem w = 3 * e)
    (h : (d.sup fun i => P.R.valuation (g i)) ^ 3 = P.R.valuation w) :
    (∃ i ∈ d, g i ≠ 0 ∧ P.nat_deg_exists_lem (g i) = e) ∧ ∀ i ∈ d, P.suppSumProdDef e (g i) := by
  rcases d.eq_empty_or_nonempty with rfl | hd
  · rw [Finset.sup_empty, bot_eq_zero, zero_pow three_ne_zero] at h
    exact absurd ((Valuation.zero_iff _).1 h.symm) hw
  obtain ⟨j, hj, hsup⟩ := d.exists_mem_eq_sup hd fun i => P.R.valuation (g i)
  rw [hsup, ← map_pow] at h
  have hj0 : g j ≠ 0 := by
    intro h0
    rw [h0, zero_pow three_ne_zero, map_zero] at h
    exact hw ((Valuation.zero_iff _).1 h.symm)
  have h_step_hyp_30152 := card_eq_lem_2 hC P (pow_ne_zero 3 hj0) hw h
  rw [P.artin_galois_eq_lem_18 hC.val_eq_lem_308 hj0, hwe] at h_step_hyp_30152
  have h_le_hyp_13486 : P.nat_deg_exists_lem (g j) = e := by push_cast at h_step_hyp_30152; omega
  refine ⟨⟨j, hj, hj0, h_le_hyp_13486⟩, fun i hi => ?_⟩
  have hle : P.R.valuation (g i) ≤ P.R.valuation (g j) :=
    hsup ▸ Finset.le_sup (f := fun i => P.R.valuation (g i)) hi
  rw [← h_le_hyp_13486]
  exact (val_iff_lem_288 hC P hj0).1 hle

theorem lin_indep_exists_lem (hC : LinearRecurrenceNs64) {ι : Type} (s : ι → F) (d : Finset ι) (m : ℤ) (K : SchemesCurvesNs8 Ω F)
    (hP : ∀ P : Place Ω F, (∃ i ∈ d, s i ≠ 0 ∧ P.nat_deg_exists_lem (s i) = -(m * K P)) ∧ ∀ i ∈ d, P.suppSumProdDef (-(m * K P)) (s i)) :
    ((fun i : d => s i.1) ≠ 0 ∧ matrix_eq_of_mvpoly_poly_lem_14 Ω (fun i : d => s i.1) = m • K) ∧ ∀ i ∈ d, s i ∈ matrixDef_200 Ω (m • K + 0) := by
  have : Infinite (Place Ω F) := hC.val_fld_5518 Ω F
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (Place Ω F))
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨i, hi, matrix_linear_eq_zero_lem_1390, -⟩ := (hP P₀).1
    intro h
    exact matrix_linear_eq_zero_lem_1390 (congrFun h ⟨i, hi⟩)
  · apply matrix_linear_eq_lem_2238
    · intro P i
      simpa using (hP P).2 i.1 i.2
    · intro P
      obtain ⟨i, hi, matrix_linear_eq_zero_lem_1390, h_le_hyp_2316⟩ := (hP P).1
      exact ⟨⟨i, hi⟩, matrix_linear_eq_zero_lem_1390, by simp [h_le_hyp_2316]⟩
  · intro i hi
    rw [hC.val_fld_2362]
    intro P
    simpa using (hP P).2 i hi

theorem witt_subspace_exists_of_log_prime_lem {L : Type} [Field L] [Algebra L Ω] {t : Ω} (b : ArtinGaloisDefsNs6 L t) :
    ∃ u : Ω, u ≠ 0 ∧ b.1 u < 1 := by
  have key : ∀ a : Ω, matrixLinearDef_900 (b.1 a) ≠ 0 → ∃ u : Ω, u ≠ 0 ∧ b.1 u < 1 := by
    intro a ha
    have h0 : b.1 a ≠ 0 := fun h => ha (by simp [h, matrixLinearDef_900])
    have h1 : b.1 a ≠ 1 := fun h => ha (by simp [h, matrixLinearDef_900])
    have ha0 : a ≠ 0 := fun h => h0 (by simp [h])
    rcases lt_or_gt_of_ne h1 with h | h
    · exact ⟨a, ha0, h⟩
    · exact ⟨a⁻¹, inv_ne_zero ha0, by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h⟩
  rcases b.2.2 with h | ⟨c, h⟩
  · exact key t (by rw [h]; norm_num)
  · exact key _ (by rw [h]; norm_num)

omit [MatrixLinearNs232 Ω F] in
theorem norm_le_lem_12 (X : Frame Ω F) (n : ℤ) {L : Type} [Field L] [Algebra L Ω] {t : Ω} (b : ArtinGaloisDefsNs6 L t)
    (q : F) : ∃ c : Ω, c ≠ 0 ∧ IsAbsExistsPred188 X n b.1 (c • q) ≤ 1 := by
  obtain ⟨u, hu0, hu1⟩ := witt_subspace_exists_of_log_prime_lem b
  by_cases hB : BddAbove {s | ∃ w z, ArtinGaloisNs1820 b.1 w z ∧ s = w (q / X.D z ^ n)}
  · obtain ⟨M, hM⟩ := hB
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ≥0) < (M + 1)⁻¹ by positivity) hu1
    refine ⟨u ^ N, pow_ne_zero N hu0, ?_⟩
    unfold IsAbsExistsPred188
    apply csSup_le'
    rintro s ⟨w, z, hw, rfl⟩
    have hx : w (q / X.D z ^ n) ≤ M := hM ⟨w, z, hw, rfl⟩
    rw [Algebra.smul_def, mul_div_assoc, map_mul, (hw (u ^ N)).1, map_pow]
    calc b.1 u ^ N * w (q / X.D z ^ n) ≤ (M + 1)⁻¹ * M := mul_le_mul' hN.le hx
      _ ≤ 1 := by
        rw [inv_mul_le_iff₀ (by positivity)]
        simp
  · refine ⟨1, one_ne_zero, ?_⟩
    unfold IsAbsExistsPred188
    simp only [one_smul]
    rw [csSup_of_not_bddAbove hB, csSup_empty]
    exact zero_le
theorem matrix_linear_exists_lem_782 (k : ArtinGaloisNs206) {L : Type} [Field L] [Algebra L Ω] {t : Ω} (hb : CoreArithmeticValuesNs L t)
    (hg : 2 ≤ genus Ω F) (X : Frame Ω F) (l : Finset F) (m : ℕ) (hl : SchemesCurvesNs732 L t X l m) (P : Place Ω F) :
    (∃ q ∈ l, q ≠ 0 ∧ P.nat_deg_exists_lem q = -(3 * X.K P)) ∧ ∀ q ∈ l, P.suppSumProdDef (-(3 * X.K P)) q := by
  have hC := k.polynomial_rings_mem_of_has_deriv_deriv_lem
  obtain ⟨b, -⟩ := artin_galois_exists_lem_386 k hb (p := fun _ => True) ⟨1, one_ne_zero, fun _ _ => trivial⟩
  have hE : ∀ Q : Place Ω F, ((3 : ℤ) • X.K + 0) Q = 3 * X.K Q := fun Q => by simp
  have IsSumExistsPred28 : ∀ q ∈ l, P.suppSumProdDef (-(3 * X.K P)) q := by
    intro q hq
    have h := (hC.val_fld_2362 Ω F _ q).1 ((hl b).1 q hq).1 P
    rwa [hE] at h
  refine ⟨?_, IsSumExistsPred28⟩
  set E : SchemesCurvesNs8 Ω F := (3 : ℤ) • X.K + 0 with h_step_hyp_46612
  have IsPolyCoeffNatDegLePred6 : 2 * (genus Ω F : ℤ) ≤ E.deg_ne_lem := by
    have hK := hC.val_fld_2456 Ω F X
    have h0 : (0 : SchemesCurvesNs8 Ω F).deg_ne_lem = 0 := by simp [SchemesCurvesNs8.deg_ne_lem]
    rw [h_step_hyp_46612, SchemesCurvesNs8.witt_subspace_le_lem_1044, SchemesCurvesNs8.matrix_linear_le_lem_708, hK, h0]
    have : (2 : ℤ) ≤ genus Ω F := by exact_mod_cast hg
    omega
  have hnb := hC.val_fld_6142 Ω F E P IsPolyCoeffNatDegLePred6
  have hle : E - Finsupp.single P 1 ≤ E := fun Q => by
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have coeff_ne_zero_of_val_lem : matrixDef_200 Ω (E - Finsupp.single P 1) ≠ matrixDef_200 Ω E := fun h => by
    rw [h] at hnb
    omega
  obtain ⟨v, h_le_hyp_5604, mvpolyPolyMatrixDef_154⟩ := SetLike.exists_of_lt (lt_of_le_of_ne (artin_galois_le_lem_3462 hC.val_fld_2362 hle) coeff_ne_zero_of_val_lem)
  have h_not_hyp_206 : ¬ P.suppSumProdDef (-(E P) + 1) v := by
    intro h
    apply mvpolyPolyMatrixDef_154
    rw [hC.val_fld_2362]
    intro Q
    by_cases hQ : Q = P
    · subst hQ
      have : (E - Finsupp.single Q 1 : SchemesCurvesNs8 Ω F) Q = E Q - 1 := by simp
      rw [this]
      convert h using 1
      ring
    · have : (E - Finsupp.single P 1 : SchemesCurvesNs8 Ω F) Q = E Q := by simp [hQ]
      rw [this]
      exact (hC.val_fld_2362 Ω F E v).1 h_le_hyp_5604 Q
  have abs_sum_le_lem_246 : v ≠ 0 := fun h => h_not_hyp_206 (Or.inl h)
  have h_step_hyp_55986 : P.nat_deg_exists_lem v ≤ -(E P) := by
    rw [P.matrix_linear_iff_lem_570 abs_sum_le_lem_246] at h_not_hyp_206
    omega
  obtain ⟨c, hc0, core_arithmetic_mem_lem_832⟩ := norm_le_lem_12 X 3 b v
  have h_exp_le_hyp_16 : c • v ∈ X.R 3 0 := Submodule.smul_mem _ c h_le_hyp_5604
  obtain ⟨matrix_linear_prop_of_prime_lem_26, -, hsum⟩ := (hl b).2 (c • v) h_exp_le_hyp_16 (core_arithmetic_mem_lem_832.trans (one_le_pow₀ (le_max_left _ _)))
  by_contra hno
  simp only [not_exists, not_and] at hno
  have core_arithmetic_eq_lem_7230 : ∀ q ∈ l, P.suppSumProdDef (-(3 * X.K P) + 1) (matrix_linear_prop_of_prime_lem_26 q • q) := by
    intro q hq
    have polynomial_rings_eq_lem_774 : P.suppSumProdDef (-(3 * X.K P) + 1) q := by
      by_cases polynomial_rings_eq_lem_1442 : q = 0
      · exact Or.inl polynomial_rings_eq_lem_1442
      · have h1 := IsSumExistsPred28 q hq
        rw [P.matrix_linear_iff_lem_570 polynomial_rings_eq_lem_1442] at h1 ⊢
        have h2 := hno q hq polynomial_rings_eq_lem_1442
        omega
    rw [Algebra.smul_def]
    simpa using P.matrix_linear_le_lem_176 hC.val_eq_lem_308 (P.artin_galois_eq_lem_1500 hC.val_fld_270 (matrix_linear_prop_of_prime_lem_26 q)) polynomial_rings_eq_lem_774
  have hs := P.sum_mem_lem_1008 hC.artinGaloisDef_482 l _ _ core_arithmetic_eq_lem_7230
  rw [← hsum, Algebra.smul_def, P.matrix_linear_iff_lem_570 (mul_ne_zero ((map_ne_zero _).2 hc0) abs_sum_le_lem_246),
    P.matrix_linear_eq_lem_1704 hC.val_eq_lem_308 hC.val_fld_270 hc0] at hs
  rw [hE] at h_step_hyp_55986
  omega

end Arithmetic2.Parshin.ArtinGaloisNs2.MatrixLinearNs666

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open CoreArithmeticNs3662 MatrixLinearNs666

theorem matrix_linear_eq_lem_4924 : IsArtinGaloisEqPred428 := by
  unfold IsArtinGaloisEqPred428 MatrixLinearNs666 IsMatrixLinearPropPred8
  intro k L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE
  have hC := k.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hcan := matrix_linear_exists_lem_782 k hb hg E.X E.l E.k hE.can
  obtain ⟨hl, -⟩ := lin_indep_exists_lem hC (fun q : F => q) E.l 3 E.X.K fun P => by simpa using hcan P
  refine ⟨hl, fun n d hA => ?_⟩
  have h_step_hyp_14294 : ∀ P : Place Ω F,
      ((∃ i ∈ d, i.s ≠ 0 ∧ P.nat_deg_exists_lem i.s = -(n * E.X.K P)) ∧ ∀ i ∈ d, P.suppSumProdDef (-(n * E.X.K P)) i.s) ∧
      ((∃ i ∈ d, i.g.2 ≠ 0 ∧ P.nat_deg_exists_lem i.g.2 = -((n + 1 : ℤ) * E.X.K P)) ∧
        ∀ i ∈ d, P.suppSumProdDef (-((n + 1 : ℤ) * E.X.K P)) i.g.2) := by
    intro P
    obtain ⟨⟨q, hq, polynomial_rings_eq_lem_1442, h_step_hyp_56282⟩, IsSumExistsPred28⟩ := hcan P
    have hsup : E.l.sup P.R.valuation = P.R.valuation q :=
      le_antisymm (Finset.sup_le fun q' hq' => (val_iff_lem_288 hC P polynomial_rings_eq_lem_1442).2 (by rw [h_step_hyp_56282]; exact IsSumExistsPred28 q' hq'))
        (Finset.le_sup (f := P.R.valuation) hq)
    obtain ⟨artin_galois_eq_lem_9628, hsg, -⟩ := hA.sec P.R P.prop_fld_770
    rw [hsup, ← map_pow] at artin_galois_eq_lem_9628 hsg
    refine ⟨core_arithmetic_le_lem_104 hC P d MatrixLinearBaseNs.s (pow_ne_zero n polynomial_rings_eq_lem_1442) _ ?_ artin_galois_eq_lem_9628,
      core_arithmetic_le_lem_104 hC P d (fun i => i.g.2) (pow_ne_zero (n + 1) polynomial_rings_eq_lem_1442) _ ?_ hsg⟩
    · rw [P.artin_galois_eq_lem_18 hC.val_eq_lem_308 polynomial_rings_eq_lem_1442, h_step_hyp_56282]
      ring
    · rw [P.artin_galois_eq_lem_18 hC.val_eq_lem_308 polynomial_rings_eq_lem_1442, h_step_hyp_56282]
      push_cast
      ring
  obtain ⟨hs1, det_eq_lem_132⟩ := lin_indep_exists_lem hC MatrixLinearBaseNs.s d n E.X.K fun P => (h_step_hyp_14294 P).1
  obtain ⟨hg1, hg2⟩ := lin_indep_exists_lem hC (fun i => i.g.2) d (n + 1) E.X.K fun P => (h_step_hyp_14294 P).2
  exact ⟨hs1, hg1, fun i hi => ⟨det_eq_lem_132 i hi, hg2 i hi⟩⟩

end Arithmetic2.Parshin.ArtinGaloisNs2
