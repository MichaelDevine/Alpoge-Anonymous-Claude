module

public import Proofs.LinearRecurrence.AbelianHeightsNs156CoreArithmeticField
import Proofs.ArtinGalois.PolynomialRingsNs1300NatDegNorm
import Proofs.CombinatoricsGraph.PolynomialRingsNs1300NormEq386
import Proofs.CoreArithmetic.CorollariesDiscrCardLe
import Proofs.AbelianHeights.CorollariesLogHeightEq
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open NumberField Module Polynomial IntermediateField AbcStatement Arithmetic2.V.EffectiveForm Corollaries.PolynomialRingsNs1300

private theorem artin_galois_le_lem_122 (z : ℂ) : 0 ≤ artinGaloisDef_1076 z := by
  unfold artinGaloisDef_1076
  split_ifs with h
  · have : FiniteDimensional ℚ ℚ⟮z⟯ := adjoin.finiteDimensional h.isIntegral
    have : NumberField ℚ⟮z⟯ := ⟨⟩
    exact log_height_eq_lem_4 _ _
  · exact le_rfl

private theorem norm_le_lem_412 {p : ℂ[X]} {w : ℂ}
    (hw : p.IsRoot w) : ‖p.leadingCoeff‖ * ‖w‖ ≤ p.mahlerMeasure := by
  rw [← mul_divByMonic_eq_iff_isRoot.2 hw, mahlerMeasure_mul, mahlerMeasure_X_sub_C,
    leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul, mul_comm]
  exact mul_le_mul (le_max_right _ _) (leadingCoeff_le_mahlerMeasure _) (norm_nonneg _)
    (zero_le_one.trans (le_max_left _ _))

private theorem log_le_lem_872 {r n d h L e a C : ℝ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (hnr : n ≤ r) (hh : 0 ≤ h) (hL : 0 ≤ L) (h_step_hyp_63388 : L ≤ (r + 1) * r ^ 2 * h)
    (he : 3 * r * ((r + 1) * r ^ 2) + 1 ≤ e)
    (h_eq_hyp_1326 : e * h ≤ a + L + (n * (n - 1) * Real.log 2 + (2 * n - 2) * L) +
      (d - 1) * (Real.log 2 + L) + C) :
    L ≤ (r + 1) * r ^ 2 * (a + r ^ 2 * Real.log 2 + C) := by
  have hr : 0 ≤ r := by linarith
  have hK : 0 ≤ (r + 1) * r ^ 2 := by positivity
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have h₁ : (n * (n - 1) + (d - 1)) * Real.log 2 ≤ r ^ 2 * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) diff_on_diff_exists_lem_8
  have h₂ : (2 * n - 2 + d) * L ≤ 3 * r * L := mul_le_mul_of_nonneg_right (by linarith) hL
  have h₃ : 3 * r * L ≤ 3 * r * ((r + 1) * r ^ 2 * h) :=
    mul_le_mul_of_nonneg_left h_step_hyp_63388 (by positivity)
  have h₄ := mul_le_mul_of_nonneg_right he hh
  have hA : h ≤ a + r ^ 2 * Real.log 2 + C := by nlinarith
  exact h_step_hyp_63388.trans (mul_le_mul_of_nonneg_left hA hK)

private theorem artin_galois_le_lem_3412 {G G' : ℕ → ℕ} (hL : Lift G G') (r : ℕ) :
    6 * (r * ((r + 1) * r ^ 2)) + 6 ≤ G' r ∧
      3 ^ ((r + 1) * r ^ 2 * (r.factorial + r ^ 2 +
        G (6 * (r * ((r + 1) * r ^ 2)) + 6 + r))) ≤ G' r := by
  have h := hL.1
  have h_step_hyp_54196 := h.core_arithmetic_le_lem_2840 r
  have hr : r + 2 ≤ G^[2] r := h.artin_galois_le_lem_3310 2 r
  have norm_le_lem_480 : r ^ 2 ≤ G^[3] r := h.artin_galois_le_of_nat_deg_lem (by omega) (by omega)
  have hs : (r + 1) * r ^ 2 ≤ G^[4] r := h.tensor_liouville_le_lem_8 (h.up (i := 2) (by omega) (by norm_num)) norm_le_lem_480
  have hA : r * ((r + 1) * r ^ 2) ≤ G^[5] r := h.tensor_liouville_le_lem_8 (h.up (i := 2) (by omega) (by norm_num)) hs
  have core_arithmetic_eq_lem_23628 : 6 * (r * ((r + 1) * r ^ 2)) ≤ G^[6] r :=
    h.tensor_liouville_le_lem_8 (h.up (i := 2) (by omega) (by norm_num)) hA
  have matrix_eq_zero_lem_168 : 6 * (r * ((r + 1) * r ^ 2)) + 6 ≤ G^[7] r :=
    h.log_le_lem_14 core_arithmetic_eq_lem_23628 (h.up (i := 2) (by omega) (by norm_num))
  have hg : 6 * (r * ((r + 1) * r ^ 2)) + 6 + r ≤ G^[8] r :=
    h.log_le_lem_14 matrix_eq_zero_lem_168 (h.up (i := 2) (by omega) (by norm_num))
  have hC := h.abelian_heights_le_lem_2 hg
  have hf : r.factorial + r ^ 2 ≤ G^[4] r :=
    h.log_le_lem_14 (h.core_arithmetic_le_lem_62 (by omega)) norm_le_lem_480
  have hS := h.log_le_lem_14 (h.up hf (by norm_num)) hC
  have hN := h.tensor_liouville_le_lem_8 (h.up hs (by norm_num)) hS
  exact ⟨hL.le matrix_eq_zero_lem_168 (by norm_num),
    hL.le (h.artin_galois_le_of_nat_deg_lem (h.up (i := 2) (by omega) (by norm_num)) hN) (by norm_num)⟩

theorem artin_galois_eq_lem_6032 : IsLinearRecurrenceEqPred80 := by
  intro G G' hL h_step_hyp_3308 r f c hf IsPolyCoeffNatDegLePred6 hdisc hc h_step_hyp_41694 h_step_hyp_57742
  obtain ⟨h_le_hyp_9440, h_dvd_hyp_186⟩ := artin_galois_le_lem_3412 hL r
  set J := 6 * (r * ((r + 1) * r ^ 2)) + 6 with matrix_eq_zero_lem_168
  set N := (r + 1) * r ^ 2 * (r.factorial + r ^ 2 + G (J + r)) with hN
  have h_le_hyp_9454 : (1 : ℝ) ≤ G' r := by
    exact_mod_cast hL.le (le_trans (by norm_num) (hL.1.core_arithmetic_le_lem_2840 r)) (by norm_num)
  set p := f.map (Int.castRingHom ℂ) with hp
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := hf.ne_zero
  have hp0 : p ≠ 0 := (Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int).2 core_arithmetic_eq_zero_lem_46
  have prop_fld_1538 : 0 < p.mahlerMeasure := mahlerMeasure_pos_of_ne_zero hp0
  have h_eq_hyp_7518 := artin_galois_eq_lem_800 f hf core_arithmetic_eq_zero_lem_46
  rcases p.roots.empty_or_exists_mem with hr0 | ⟨z₀, hz₀⟩
  · rw [← hp, hr0, Multiset.map_zero, Multiset.sum_zero, mul_zero,
      Real.log_nonpos_iff prop_fld_1538.le] at h_eq_hyp_7518
    exact h_eq_hyp_7518.trans h_le_hyp_9454
  have witt_subspace_prop_of_mvpoly_poly_lem_138 (w : ℂ) : w ∈ p.roots ↔ aeval w f = 0 := by
    rw [mem_roots hp0, IsRoot, ← eval_map_algebraMap, algebraMap_int_eq]
  have halg (w : ℂ) (hw : aeval w f = 0) : IsAlgebraic ℚ w :=
    ⟨f.map (algebraMap ℤ ℚ), (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 core_arithmetic_eq_zero_lem_46,
      by rwa [aeval_map_algebraMap]⟩
  have h_nat_deg_eq_zero_hyp_4 (w : ℂ) (hw : aeval w f = 0) : (minpoly ℚ w).natDegree ≤ f.natDegree := by
    rw [← natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int f]
    refine natDegree_le_of_dvd (minpoly.dvd ℚ w ?_)
      ((Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 core_arithmetic_eq_zero_lem_46)
    rwa [aeval_map_algebraMap]
  obtain ⟨β, hβ, hmax⟩ := p.roots.toFinset.exists_max_image artinGaloisDef_1076
    ⟨z₀, Multiset.mem_toFinset.2 hz₀⟩
  have h_eq_hyp_4084 : aeval β f = 0 := (witt_subspace_prop_of_mvpoly_poly_lem_138 β).1 (Multiset.mem_toFinset.1 hβ)
  have h_step_hyp_29306 : IsIntegral ℚ β := (halg β h_eq_hyp_4084).isIntegral
  have : FiniteDimensional ℚ ℚ⟮β⟯ := adjoin.finiteDimensional h_step_hyp_29306
  have : NumberField ℚ⟮β⟯ := ⟨⟩
  set x := AdjoinSimple.gen ℚ β with hx
  have h_eq_hyp_7622 : ht x = artinGaloisDef_1076 β := by simp only [hx, artinGaloisDef_1076, halg β h_eq_hyp_4084, ↓reduceDIte]
  have key (φ : ℚ⟮β⟯ →+* ℂ) (y : ℚ⟮β⟯) : aeval (φ y) f = φ (aeval y f) :=
    aeval_algHom_apply φ.toIntAlgHom y f
  have hxf : aeval x f = 0 := by
    apply FaithfulSMul.algebraMap_injective ℚ⟮β⟯ ℂ
    rw [← key, hx, AdjoinSimple.algebraMap_gen ℚ β, h_eq_hyp_4084, map_zero]
  have core_arithmetic_eq_lem_3242 : 1 ≤ finrank ℚ ℚ⟮β⟯ := finrank_pos
  have hdn : finrank ℚ ℚ⟮β⟯ ≤ f.natDegree := by
    rw [adjoin.finrank h_step_hyp_29306]
    exact h_nat_deg_eq_zero_hyp_4 β h_eq_hyp_4084
  have hlc : p.leadingCoeff = (f.leadingCoeff : ℂ) :=
    leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int f
  have h_norm_hyp_144 : ‖p.leadingCoeff‖ = |(f.leadingCoeff : ℝ)| := by
    rw [hlc, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  have h_step_hyp_15938 : 1 ≤ |(f.leadingCoeff : ℝ)| := by
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.2 core_arithmetic_eq_zero_lem_46)
  have hM1 : 1 ≤ p.mahlerMeasure :=
    h_step_hyp_15938.trans (h_norm_hyp_144 ▸ leadingCoeff_le_mahlerMeasure p)
  have hD0 : c * f.leadingCoeff * f.discr ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc (leadingCoeff_ne_zero.2 core_arithmetic_eq_zero_lem_46)) hdisc
  have hH := h_step_hyp_3308 (J + r) J ℚ⟮β⟯ (by omega) (by omega) f x (c * f.leadingCoeff * f.discr) hD0
    (Dvd.intro_left c (mul_assoc _ _ _).symm) hxf fun i hi => h_step_hyp_57742 i (hi.trans_le h_le_hyp_9440)
  have h_step_hyp_60118 : adjoin ℚ {f.leadingCoeff • x} = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    have hxy : x ∈ adjoin ℚ {f.leadingCoeff • x} := by
      have hx' : x = ((f.leadingCoeff : ℚ⟮β⟯))⁻¹ * (f.leadingCoeff • x) := by
        rw [zsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀
          (Int.cast_ne_zero.2 (leadingCoeff_ne_zero.2 core_arithmetic_eq_zero_lem_46)), one_mul]
      have h := mul_mem (inv_mem (intCast_mem (adjoin ℚ {f.leadingCoeff • x}) f.leadingCoeff))
        (mem_adjoin_simple_self ℚ (f.leadingCoeff • x))
      rwa [← hx'] at h
    refine adjoin_simple_le_iff.2 hxy (algebra_adjoin_le_adjoin ℚ _ ?_)
    rw [hx, ← adjoin.powerBasis_gen h_step_hyp_29306, (adjoin.powerBasis h_step_hyp_29306).adjoin_gen_eq_top]
    trivial
  have hF := core_arithmetic_eq_lem_13104 ℚ⟮β⟯ (f.leadingCoeff • x) p.mahlerMeasure hM1
    (isIntegral_leadingCoeff_smul f x hxf) h_step_hyp_60118 fun φ => by
      rw [map_zsmul, zsmul_eq_mul, norm_mul, Complex.norm_intCast, ← h_norm_hyp_144]
      exact norm_le_lem_412
        ((mem_roots hp0).1 ((witt_subspace_prop_of_mvpoly_poly_lem_138 _).2 (by rw [key, hxf, map_zero])))
  have hh : 0 ≤ artinGaloisDef_1076 β := artin_galois_le_lem_122 β
  have hS : ∀ w ∈ p.roots, ((minpoly ℚ w).natDegree : ℝ) * artinGaloisDef_1076 w ≤ r * artinGaloisDef_1076 β :=
    fun w hw => mul_le_mul (by exact_mod_cast (h_nat_deg_eq_zero_hyp_4 w ((witt_subspace_prop_of_mvpoly_poly_lem_138 w).1 hw)).trans IsPolyCoeffNatDegLePred6)
      (hmax w (Multiset.mem_toFinset.2 hw)) (artin_galois_le_lem_122 w) (Nat.cast_nonneg _)
  have hsum := Multiset.sum_le_card_nsmul _ _ (Multiset.forall_mem_map_iff.2 hS)
  have hcard : ((p.roots.map fun z => ((minpoly ℚ z).natDegree : ℝ) * artinGaloisDef_1076 z).card : ℝ) ≤
      r := by
    rw [Multiset.card_map]
    exact_mod_cast (card_roots' p).trans (natDegree_map_le.trans IsPolyCoeffNatDegLePred6)
  have h_step_hyp_63388 : Real.log p.mahlerMeasure ≤ (r + 1) * r ^ 2 * ht x := by
    rw [h_eq_hyp_7622]
    calc Real.log p.mahlerMeasure ≤ ((f.natDegree : ℝ) + 1) * (_ • (r * artinGaloisDef_1076 β)) :=
          h_eq_hyp_7518.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ ≤ (r + 1) * (r * (r * artinGaloisDef_1076 β)) := by
        rw [nsmul_eq_mul]
        exact mul_le_mul (by exact_mod_cast Nat.add_le_add_right IsPolyCoeffNatDegLePred6 1)
          (mul_le_mul_of_nonneg_right hcard (by positivity)) (by positivity) (by positivity)
      _ = (r + 1) * r ^ 2 * artinGaloisDef_1076 β := by ring
  have hcle : |(c : ℝ)| ≤ r.factorial := by
    exact_mod_cast Int.le_of_dvd (by exact_mod_cast r.factorial_pos) ((abs_dvd c _).2 h_step_hyp_41694)
  have h_log_abs_le_hyp_14 : Real.log |((c * f.leadingCoeff * f.discr : ℤ) : ℝ)| =
      Real.log |(c : ℝ)| + Real.log |(f.leadingCoeff : ℝ)| + Real.log |(f.discr : ℝ)| := by
    push_cast
    rw [abs_mul, abs_mul, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  have h_log_hyp_482 : Real.log |(c : ℝ)| ≤ Real.log r.factorial :=
    Real.log_le_log (by positivity) hcle
  have h_log_abs_hyp_22 : Real.log |(f.leadingCoeff : ℝ)| ≤ Real.log p.mahlerMeasure :=
    Real.log_le_log (by positivity) (h_norm_hyp_144 ▸ leadingCoeff_le_mahlerMeasure p)
  have h_le_hyp_5180 := combinatorics_graph_eq_lem_3846 f (core_arithmetic_eq_lem_3242.trans hdn)
  have hd : (0 : ℝ) < finrank ℚ ℚ⟮β⟯ := by exact_mod_cast core_arithmetic_eq_lem_3242
  rw [Real.log_mul two_ne_zero prop_fld_1538.ne'] at hF
  have hF' : Real.log |(NumberField.discr ℚ⟮β⟯ : ℝ)| / finrank ℚ ℚ⟮β⟯ ≤
      (finrank ℚ ℚ⟮β⟯ - 1) * (Real.log 2 + Real.log p.mahlerMeasure) := by
    rw [div_le_iff₀ hd]
    linarith
  rw [← hp] at h_le_hyp_5180
  rw [h_log_abs_le_hyp_14] at hH
  have h_eq_hyp_9294 := log_le_lem_872 (r := r) (n := f.natDegree) (d := finrank ℚ ℚ⟮β⟯)
    (e := (J : ℝ) / 2 - 2) (a := Real.log r.factorial) (C := (G (J + r) : ℝ))
    (by exact_mod_cast core_arithmetic_eq_lem_3242) (by exact_mod_cast hdn) (by exact_mod_cast IsPolyCoeffNatDegLePred6)
    (log_height_eq_lem_4 _ x) (Real.log_nonneg hM1) h_step_hyp_63388
    (le_of_eq (by rw [matrix_eq_zero_lem_168]; push_cast; ring)) (by linarith)
  have hfac : Real.log r.factorial ≤ r.factorial := Real.log_le_self (by positivity)
  have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h_step_hyp_54414 : Real.log p.mahlerMeasure ≤ N := by
    rw [hN]
    push_cast
    refine h_eq_hyp_9294.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    nlinarith [sq_nonneg (r : ℝ)]
  have h3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  calc p.mahlerMeasure = Real.exp (Real.log p.mahlerMeasure) := (Real.exp_log prop_fld_1538).symm
    _ ≤ Real.exp N := Real.exp_le_exp.2 h_step_hyp_54414
    _ = Real.exp 1 ^ N := by rw [← Real.exp_one_pow]
    _ ≤ 3 ^ N := pow_le_pow_left₀ (Real.exp_pos 1).le h3 N
    _ ≤ G' r := by exact_mod_cast h_dvd_hyp_186

end Corollaries.AbelianHeightsNs156
