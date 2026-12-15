import Proofs.ArtinGalois.CoreArithmeticNs3662SubmoduleStruct8
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2
import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearLe

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662

open IntermediateField
open scoped NNReal

namespace ArtinGaloisNs768

theorem matrix_le_lem_220 {x : ℝ≥0} (h : x ≤ 1) : 0 ≤ matrixLinearDef_900 x := by
  simp only [matrixLinearDef_900, Left.nonneg_neg_iff]
  exact Real.log_nonpos (NNReal.coe_nonneg x) (by exact_mod_cast h)

theorem artin_galois_lt_lem_738 {x : ℝ≥0} (h : 1 < x) : matrixLinearDef_900 x < 0 := by
  have := Real.log_pos (by exact_mod_cast h : (1 : ℝ) < x)
  simp only [matrixLinearDef_900]
  linarith

theorem log_le_lem_1002 {x : ℝ≥0} (h : 0 < matrixLinearDef_900 x) : x < 1 := by
  by_contra h'
  have := Real.log_nonneg (by exact_mod_cast not_lt.mp h' : (1 : ℝ) ≤ x)
  simp only [matrixLinearDef_900] at h
  linarith

theorem artin_galois_ne_zero_lem_14 {x y : ℝ≥0} (hx : x ≠ 0) (hy : y ≠ 0) (h : matrixLinearDef_900 x = matrixLinearDef_900 y) : x = y := by
  simp only [matrixLinearDef_900, neg_inj] at h
  exact NNReal.coe_injective (Real.log_injOn_pos (Set.mem_Ioi.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx)))
    (Set.mem_Ioi.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hy))) h)

theorem log_iff_lem_4 (x : ℝ≥0) (n : ℤ) : matrixLinearDef_900 (x ^ n) = n * matrixLinearDef_900 x := by
  simp only [matrixLinearDef_900, NNReal.coe_zpow, Real.log_zpow]
  ring

theorem artin_galois_eq_zero_lem_4 {k F : Type} [Field k] [Field F] [Algebra k F] (P : Place k F) : P.nat_deg_exists_lem 0 = 0 := by
  unfold Place.nat_deg_exists_lem
  simp only [P.R.zero_mem, ↓reduceIte, Nat.cast_eq_zero]
  unfold Place.IsIdealAbsExistsPred6
  have hs : {n : ℕ | ∃ h : (0 : F) ∈ P.R, (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} =
      Set.univ := by
    ext n
    simp only [Set.mem_univ, iff_true]
    exact ⟨P.R.zero_mem, Submodule.zero_mem _⟩
  rw [hs]
  simp

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem artin_galois_mem_lem_1250 (N : CoreArithmeticNs172 L t) {a : Ω} (ha : a ∈ L⟮t⟯) : a ∈ N.1 :=
  N.1.algebraMap_mem ⟨a, ha⟩

theorem artin_galois_mem_lem_612 (N : CoreArithmeticNs172 L t) : t ∈ N.1 :=
  artin_galois_mem_lem_1250 N (mem_adjoin_simple_self L t)

theorem artin_galois_le_lem_1778 (N : CoreArithmeticNs172 L t) (c : L) : t - algebraMap L Ω c ∈ N.1 :=
  N.1.sub_mem (artin_galois_mem_lem_612 N) (artin_galois_mem_lem_1250 N (IntermediateField.algebraMap_mem L⟮t⟯ c))

theorem artin_galois_eq_zero_lem_26 (b : ArtinGaloisDefsNs6 L t) (c : L) : b.1 (algebraMap L Ω c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (b.2.1 c hc).le

theorem artin_galois_le_lem_3182 (b : ArtinGaloisDefsNs6 L t) (c : L) (h : 0 < matrixLinearDef_900 (b.1 (t - algebraMap L Ω c))) :
    0 ≤ matrixLinearDef_900 (b.1 t) := by
  apply matrix_le_lem_220
  calc b.1 t = b.1 ((t - algebraMap L Ω c) + algebraMap L Ω c) := by rw [sub_add_cancel]
    _ ≤ max (b.1 (t - algebraMap L Ω c)) (b.1 (algebraMap L Ω c)) := b.1.map_add _ _
    _ ≤ 1 := max_le (log_le_lem_1002 h).le (artin_galois_eq_zero_lem_26 b c)

theorem val_eq_lem_290 (b : ArtinGaloisDefsNs6 L t) {c c' : L} (h : 0 < matrixLinearDef_900 (b.1 (t - algebraMap L Ω c)))
    (h' : 0 < matrixLinearDef_900 (b.1 (t - algebraMap L Ω c'))) : c = c' := by
  by_contra coeff_ne_zero_of_val_lem
  have h1 : b.1 (algebraMap L Ω (c' - c)) = 1 := b.2.1 _ (sub_ne_zero.mpr (Ne.symm coeff_ne_zero_of_val_lem))
  have h2 : b.1 (algebraMap L Ω (c' - c)) < 1 := by
    calc b.1 (algebraMap L Ω (c' - c))
        = b.1 ((t - algebraMap L Ω c) - (t - algebraMap L Ω c')) := by rw [map_sub]; congr 1; ring
      _ ≤ max _ _ := b.1.map_sub _ _
      _ < 1 := max_lt (log_le_lem_1002 h) (log_le_lem_1002 h')
  exact h2.ne h1

theorem abs_exists_lem_412 (b : ArtinGaloisDefsNs6 L t) (N : CoreArithmeticNs172 L t) : ∃ w ∈ N.1, matrixLinearDef_900 (b.1 w) < 0 := by
  rcases b.2.2 with h | ⟨c, hc⟩
  · exact ⟨t, artin_galois_mem_lem_612 N, by rw [h]; norm_num⟩
  · refine ⟨(t - algebraMap L Ω c)⁻¹, N.1.inv_mem (artin_galois_le_lem_1778 N c), ?_⟩
    rw [map_inv₀, log_le_lem_40, hc]
    norm_num

def artin_galois_eq_lem_5252 (N : CoreArithmeticNs172 L t) (b : ArtinGaloisDefsNs6 L t) : Place L N.1 where
  R := (b.1.comap (algebraMap N.1 Ω)).valuationSubring
  prop_fld_770 c := artin_galois_eq_zero_lem_26 b c
  ne_top h := by
    obtain ⟨w, hw, hlt⟩ := abs_exists_lem_412 b N
    have hm : (⟨w, hw⟩ : N.1) ∈ (b.1.comap (algebraMap N.1 Ω)).valuationSubring :=
      h ▸ ValuationSubring.mem_top _
    have hle : b.1 w ≤ 1 := hm
    exact (matrix_le_lem_220 hle).not_gt hlt

theorem artin_galois_iff_lem_210 (N : CoreArithmeticNs172 L t) (b : ArtinGaloisDefsNs6 L t) (a : N.1) :
    a ∈ (artin_galois_eq_lem_5252 N b).R ↔ b.1 a ≤ 1 := Iff.rfl

theorem artin_galois_eq_lem_970 (cl : LinearRecurrenceNs64) (hb : CoreArithmeticValuesNs L t) (N : CoreArithmeticNs172 L t) : MatrixLinearNs232 L N.1 := by
  have hgen : L⟮AdjoinSimple.gen L t⟯ = ⊤ :=
    (lift_inj _ _).mp (by rw [lift_adjoin_simple, lift_top, AdjoinSimple.coe_gen])
  have : MatrixLinearNs232 L L⟮t⟯ := ⟨hb.val_fld_5836, hb.char, ⟨AdjoinSimple.gen L t,
    (transcendental_algebraMap_iff (algebraMap L⟮t⟯ Ω).injective).mp
      (by rw [AdjoinSimple.algebraMap_gen]; exact hb.trans),
    FiniteDimensional.of_finrank_pos (by rw [finrank_eq_one_iff_eq_top.mpr hgen]; norm_num)⟩⟩
  have := N.2
  exact cl.val_fld_6360 L L⟮t⟯ N.1

theorem artin_galois_eq_lem_9854 (cl : LinearRecurrenceNs64) (N : CoreArithmeticNs172 L t) [MatrixLinearNs232 L N.1] (b : ArtinGaloisDefsNs6 L t) (a : N.1)
    (ha : a ≠ 0) : matrixLinearDef_900 (b.1 a) = (artin_galois_eq_lem_5252 N b).nat_deg_exists_lem a * matrixLinearDef_900 (b.1 (artin_galois_eq_lem_5252 N b).polynomial_rings_exists_lem_18) := by
  set P := artin_galois_eq_lem_5252 N b
  have core_arithmetic_eq_lem_15176 : ∀ x : N.1, b.1 (x : Ω) = (b.1.comap (algebraMap N.1 Ω)) x := fun _ => rfl
  have hz := P.matrix_linear_exists_lem_1188 cl.val_fld_3306
  have h_step_hyp_21172 := P.matrix_linear_ne_zero_lem_230 cl.val_fld_3306
  set z := P.polynomial_rings_exists_lem_18
  set n := P.nat_deg_exists_lem a
  set u : N.1 := a * z ^ (-n) with hu
  have hu0 : u ≠ 0 := mul_ne_zero ha (zpow_ne_zero _ h_step_hyp_21172)
  have finrank_le_lem_38 : P.nat_deg_exists_lem u = 0 := by
    rw [hu, cl.val_eq_lem_308 L N.1 P _ _ ha (zpow_ne_zero _ h_step_hyp_21172), P.artin_galois_eq_zero_lem_668 cl.val_eq_lem_308 h_step_hyp_21172, hz]
    ring
  have hbu : matrixLinearDef_900 (b.1 u) = 0 := by
    have h1 : 0 ≤ matrixLinearDef_900 (b.1 u) := matrix_le_lem_220 ((artin_galois_iff_lem_210 N b u).mp
      ((cl.val_fld_892 L N.1 P u).mpr ((P.matrix_linear_iff_lem_570 hu0).mpr finrank_le_lem_38.ge)))
    have h2 : 0 ≤ matrixLinearDef_900 (b.1 (u⁻¹ : N.1)) := matrix_le_lem_220 ((artin_galois_iff_lem_210 N b u⁻¹).mp
      ((cl.val_fld_892 L N.1 P u⁻¹).mpr ((P.matrix_linear_iff_lem_570 (inv_ne_zero hu0)).mpr
        (by rw [P.artin_galois_eq_lem_9850 cl.val_eq_lem_308 hu0, finrank_le_lem_38, neg_zero]))))
    rw [core_arithmetic_eq_lem_15176, map_inv₀, ← core_arithmetic_eq_lem_15176, log_le_lem_40] at h2
    linarith
  have hau : a = u * z ^ n := by
    rw [hu, mul_assoc, ← zpow_add₀ h_step_hyp_21172, neg_add_cancel, zpow_zero, mul_one]
  have hu1 : b.1 u ≠ 0 := (Valuation.ne_zero_iff _).mpr (by exact_mod_cast hu0)
  have matrix_linear_eq_lem_13028 : b.1 z ≠ 0 := (Valuation.ne_zero_iff _).mpr (by exact_mod_cast h_step_hyp_21172)
  rw [hau, core_arithmetic_eq_lem_15176, map_mul, map_zpow₀, ← core_arithmetic_eq_lem_15176, ← core_arithmetic_eq_lem_15176, artin_galois_le_lem_1172 hu1 (zpow_ne_zero _ matrix_linear_eq_lem_13028), hbu, log_iff_lem_4]
  ring

theorem artin_galois_lt_lem_418 (cl : LinearRecurrenceNs64) (N : CoreArithmeticNs172 L t) [MatrixLinearNs232 L N.1] (b : ArtinGaloisDefsNs6 L t) :
    0 < matrixLinearDef_900 (b.1 (artin_galois_eq_lem_5252 N b).polynomial_rings_exists_lem_18) := by
  set P := artin_galois_eq_lem_5252 N b
  have core_arithmetic_eq_lem_15176 : ∀ x : N.1, b.1 (x : Ω) = (b.1.comap (algebraMap N.1 Ω)) x := fun _ => rfl
  have hz := P.matrix_linear_exists_lem_1188 cl.val_fld_3306
  have h_step_hyp_21172 := P.matrix_linear_ne_zero_lem_230 cl.val_fld_3306
  have hn : ¬P.suppSumProdDef 0 P.polynomial_rings_exists_lem_18⁻¹ := by
    rw [P.matrix_linear_iff_lem_570 (inv_ne_zero h_step_hyp_21172), P.artin_galois_eq_lem_9850 cl.val_eq_lem_308 h_step_hyp_21172, hz]
    norm_num
  have hlt : 1 < b.1 (P.polynomial_rings_exists_lem_18⁻¹ : N.1) := by
    by_contra h
    exact hn ((cl.val_fld_892 L N.1 P _).mp ((artin_galois_iff_lem_210 N b _).mpr (not_lt.mp h)))
  have h := artin_galois_lt_lem_738 hlt
  rw [core_arithmetic_eq_lem_15176, map_inv₀, ← core_arithmetic_eq_lem_15176, log_le_lem_40] at h
  linarith

theorem artin_galois_eq_lem_4382 (cl : LinearRecurrenceNs64) (N : CoreArithmeticNs172 L t) [MatrixLinearNs232 L N.1] (b : ArtinGaloisDefsNs6 L t) :
    b.tensor_liouville_prop_lem_2 N = matrixLinearDef_900 (b.1 (artin_galois_eq_lem_5252 N b).polynomial_rings_exists_lem_18) := by
  have hpos := artin_galois_lt_lem_418 cl N b
  apply IsLeast.csInf_eq
  refine ⟨⟨hpos, _, (artin_galois_eq_lem_5252 N b).polynomial_rings_exists_lem_18.2, rfl⟩, ?_⟩
  rintro s ⟨hs, w, hw, rfl⟩
  have hw0 : (⟨w, hw⟩ : N.1) ≠ 0 := by
    intro h0
    have : w = 0 := congrArg Subtype.val h0
    rw [this, map_zero, matrix_linear_eq_zero_lem_502] at hs
    exact lt_irrefl _ hs
  have e : matrixLinearDef_900 (b.1 w) = _ := artin_galois_eq_lem_9854 cl N b ⟨w, hw⟩ hw0
  rw [e] at hs ⊢
  have ho : 0 < (artin_galois_eq_lem_5252 N b).nat_deg_exists_lem ⟨w, hw⟩ := by
    by_contra h
    have : ((artin_galois_eq_lem_5252 N b).nat_deg_exists_lem ⟨w, hw⟩ : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp h
    nlinarith
  have h_le_hyp_1830 : (1 : ℝ) ≤ (artin_galois_eq_lem_5252 N b).nat_deg_exists_lem ⟨w, hw⟩ := by exact_mod_cast ho
  nlinarith

theorem artin_galois_lt_lem_380 (cl : LinearRecurrenceNs64) (N : CoreArithmeticNs172 L t) [MatrixLinearNs232 L N.1] (b : ArtinGaloisDefsNs6 L t) : 0 < b.tensor_liouville_prop_lem_2 N := by
  rw [artin_galois_eq_lem_4382 cl N b]
  exact artin_galois_lt_lem_418 cl N b

theorem artin_galois_eq_lem_9976 (cl : LinearRecurrenceNs64) (N : CoreArithmeticNs172 L t) [MatrixLinearNs232 L N.1] (b : ArtinGaloisDefsNs6 L t) (a : N.1) :
    matrixLinearDef_900 (b.1 a) = (artin_galois_eq_lem_5252 N b).nat_deg_exists_lem a * b.tensor_liouville_prop_lem_2 N := by
  rw [artin_galois_eq_lem_4382 cl N b]
  by_cases ha : a = 0
  · subst ha
    simp [artin_galois_eq_zero_lem_4, matrix_linear_eq_zero_lem_502]
  · exact artin_galois_eq_lem_9854 cl N b a ha

theorem artin_galois_lt_lem_530 (cl : LinearRecurrenceNs64) (N : CoreArithmeticNs172 L t) [MatrixLinearNs232 L N.1] {b b' : ArtinGaloisDefsNs6 L t}
    (h : artin_galois_eq_lem_5252 N b = artin_galois_eq_lem_5252 N b') {a : Ω} (ha : a ∈ N.1) (hp : 0 < matrixLinearDef_900 (b.1 a)) :
    0 < matrixLinearDef_900 (b'.1 a) := by
  have e : matrixLinearDef_900 (b.1 a) = _ := artin_galois_eq_lem_9976 cl N b ⟨a, ha⟩
  have e' : matrixLinearDef_900 (b'.1 a) = _ := artin_galois_eq_lem_9976 cl N b' ⟨a, ha⟩
  rw [← h] at e'
  have hu := artin_galois_lt_lem_380 cl N b
  rw [e] at hp
  rw [e']
  have ho : 0 < ((artin_galois_eq_lem_5252 N b).nat_deg_exists_lem ⟨a, ha⟩ : ℝ) := by
    by_contra hc
    have hc' := not_lt.mp hc
    nlinarith
  exact mul_pos ho (artin_galois_lt_lem_380 cl N b')

theorem artin_galois_eq_lem_9008 (cl : LinearRecurrenceNs64) (N : CoreArithmeticNs172 L t) [MatrixLinearNs232 L N.1] {b b' : ArtinGaloisDefsNs6 L t}
    (h : artin_galois_eq_lem_5252 N b = artin_galois_eq_lem_5252 N b') : b.tensor_liouville_prop_lem_2 N = b'.tensor_liouville_prop_lem_2 N := by
  obtain ⟨w, hw, hww, coeff_ne_zero_of_val_lem⟩ : ∃ w ∈ N.1, matrixLinearDef_900 (b.1 w) = matrixLinearDef_900 (b'.1 w) ∧ matrixLinearDef_900 (b.1 w) ≠ 0 := by
    rcases b.2.2 with h1 | ⟨c1, h1⟩ <;> rcases b'.2.2 with h2 | ⟨c2, h2⟩
    · exact ⟨t, artin_galois_mem_lem_612 N, h1.trans h2.symm, by rw [h1]; norm_num⟩
    · exfalso
      have := artin_galois_le_lem_3182 b c2 (artin_galois_lt_lem_530 cl N h.symm (artin_galois_le_lem_1778 N c2) (by rw [h2]; norm_num))
      rw [h1] at this
      norm_num at this
    · exfalso
      have := artin_galois_le_lem_3182 b' c1 (artin_galois_lt_lem_530 cl N h (artin_galois_le_lem_1778 N c1) (by rw [h1]; norm_num))
      rw [h2] at this
      norm_num at this
    · have hp := artin_galois_lt_lem_530 cl N h (artin_galois_le_lem_1778 N c1) (by rw [h1]; norm_num)
      have hc := val_eq_lem_290 b' hp (by rw [h2]; norm_num)
      subst hc
      exact ⟨_, artin_galois_le_lem_1778 N c1, h1.trans h2.symm, by rw [h1]; norm_num⟩
  have e : matrixLinearDef_900 (b.1 w) = _ := artin_galois_eq_lem_9976 cl N b ⟨w, hw⟩
  have e' : matrixLinearDef_900 (b'.1 w) = _ := artin_galois_eq_lem_9976 cl N b' ⟨w, hw⟩
  rw [← h] at e'
  have ho : ((artin_galois_eq_lem_5252 N b).nat_deg_exists_lem ⟨w, hw⟩ : ℝ) ≠ 0 := by
    intro h0
    rw [e, h0, zero_mul] at coeff_ne_zero_of_val_lem
    exact coeff_ne_zero_of_val_lem rfl
  exact mul_left_cancel₀ ho (e.symm.trans (hww.trans e'))

theorem artin_galois_prop_lem_3048 (cl : LinearRecurrenceNs64) (N : CoreArithmeticNs172 L t) [MatrixLinearNs232 L N.1] {b b' : ArtinGaloisDefsNs6 L t}
    (h : artin_galois_eq_lem_5252 N b = artin_galois_eq_lem_5252 N b') : ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b' := by
  intro a ha
  by_cases h0 : a = 0
  · subst h0
    simp
  · have e : matrixLinearDef_900 (b.1 a) = _ := artin_galois_eq_lem_9976 cl N b ⟨a, ha⟩
    have e' : matrixLinearDef_900 (b'.1 a) = _ := artin_galois_eq_lem_9976 cl N b' ⟨a, ha⟩
    rw [← h, ← artin_galois_eq_lem_9008 cl N h] at e'
    exact artin_galois_ne_zero_lem_14 ((Valuation.ne_zero_iff _).mpr h0) ((Valuation.ne_zero_iff _).mpr h0) (e.trans e'.symm)

theorem artin_galois_eq_lem_8182 (N : CoreArithmeticNs172 L t) [MatrixLinearNs232 L N.1] {b b' : ArtinGaloisDefsNs6 L t} (h : ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b') :
    artin_galois_eq_lem_5252 N b = artin_galois_eq_lem_5252 N b' :=
  Place.matrix_linear_eq_lem_12806 (ValuationSubring.ext _ _ fun a => by
    rw [artin_galois_iff_lem_210, artin_galois_iff_lem_210, h a a.2])

end ArtinGaloisNs768

open ArtinGaloisNs768 in
theorem artin_galois_eq_lem_7612 : IsArtinGaloisEqPred350 := by
  intro cl hE L Ω _ _ _ t hb N
  have := artin_galois_eq_lem_970 cl hb N
  refine ⟨this, artin_galois_eq_lem_5252 N, ?_, fun b b' => ⟨artin_galois_prop_lem_3048 cl N, artin_galois_eq_lem_8182 N⟩, artin_galois_eq_lem_9976 cl N⟩
  intro P
  obtain ⟨b, h_le_hyp_8214⟩ := hE L Ω t hb N P
  exact ⟨b, Place.matrix_linear_eq_lem_12806 (ValuationSubring.ext _ _ fun a => (artin_galois_iff_lem_210 N b a).trans (h_le_hyp_8214 a))⟩

end Arithmetic2.CoreArithmeticNs3662
