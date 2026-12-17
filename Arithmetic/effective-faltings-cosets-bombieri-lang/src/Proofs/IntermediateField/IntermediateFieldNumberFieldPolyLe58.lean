module

public import Proofs.NumberField.NumberFieldPolyFinrank25
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe60
import Proofs.Polynomial.PolyRingHomComplexEq5
import Proofs.NumberField.NumberFieldMatrixDetEq9
import Proofs.General.AuxLemmas1140
import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs1893

open NumberField Module Polynomial IntermediateField aux_sym_4157 aux_sym_5167.V.aux_sym_7037 AuxNs3019.AuxNs3808

private theorem le_of_complex_lem_3 (z : ℂ) : 0 ≤ aux_sym_7231 z := by
  unfold aux_sym_7231
  split_ifs with h
  · have : FiniteDimensional ℚ ℚ⟮z⟯ := adjoin.finiteDimensional h.isIntegral
    have : NumberField ℚ⟮z⟯ := ⟨⟩
    exact aux_lem_2153 _ _
  · exact le_rfl

private theorem norm_le_of_poly_complex_lem_2 {p : ℂ[X]} {w : ℂ}
    (hw : p.IsRoot w) : ‖p.leadingCoeff‖ * ‖w‖ ≤ p.mahlerMeasure := by
  rw [← mul_divByMonic_eq_iff_isRoot.2 hw, mahlerMeasure_mul, mahlerMeasure_X_sub_C,
    leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul, mul_comm]
  exact mul_le_mul (le_max_right _ _) (leadingCoeff_le_mahlerMeasure _) (norm_nonneg _)
    (zero_le_one.trans (le_max_left _ _))

private theorem log_le_lem_456 {r n d h L e a C : ℝ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (hnr : n ≤ r) (hh : 0 ≤ h) (hL : 0 ≤ L) (h_step_56133 : L ≤ (r + 1) * r ^ 2 * h)
    (he : 3 * r * ((r + 1) * r ^ 2) + 1 ≤ e)
    (h_step_7688 : e * h ≤ a + L + (n * (n - 1) * Real.log 2 + (2 * n - 2) * L) +
      (d - 1) * (Real.log 2 + L) + C) :
    L ≤ (r + 1) * r ^ 2 * (a + r ^ 2 * Real.log 2 + C) := by
  have hr : 0 ≤ r := by linarith
  have hK : 0 ≤ (r + 1) * r ^ 2 := by positivity
  have aux_sym_5417 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have h₁ : (n * (n - 1) + (d - 1)) * Real.log 2 ≤ r ^ 2 * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) aux_sym_5417
  have h₂ : (2 * n - 2 + d) * L ≤ 3 * r * L := mul_le_mul_of_nonneg_right (by linarith) hL
  have h₃ : 3 * r * L ≤ 3 * r * ((r + 1) * r ^ 2 * h) :=
    mul_le_mul_of_nonneg_left h_step_56133 (by positivity)
  have h₄ := mul_le_mul_of_nonneg_right he hh
  have hA : h ≤ a + r ^ 2 * Real.log 2 + C := by nlinarith
  exact h_step_56133.trans (mul_le_mul_of_nonneg_left hA hK)

private theorem aux_le_lem_9715 {G G' : ℕ → ℕ} (hL : Lift G G') (r : ℕ) :
    6 * (r * ((r + 1) * r ^ 2)) + 6 ≤ G' r ∧
      3 ^ ((r + 1) * r ^ 2 * (r.factorial + r ^ 2 +
        G (6 * (r * ((r + 1) * r ^ 2)) + 6 + r))) ≤ G' r := by
  have h := hL.1
  have h_step_47979 := h.aux_le_lem_4309 r
  have hr : r + 2 ≤ G^[2] r := h.aux_le_lem_9459 2 r
  have aux_sym_4352 : r ^ 2 ≤ G^[3] r := h.aux_sym_32 (by omega) (by omega)
  have hs : (r + 1) * r ^ 2 ≤ G^[4] r := h.aux_sym_351 (h.up (i := 2) (by omega) (by norm_num)) aux_sym_4352
  have hA : r * ((r + 1) * r ^ 2) ≤ G^[5] r := h.aux_sym_351 (h.up (i := 2) (by omega) (by norm_num)) hs
  have aux_sym_10106 : 6 * (r * ((r + 1) * r ^ 2)) ≤ G^[6] r :=
    h.aux_sym_351 (h.up (i := 2) (by omega) (by norm_num)) hA
  have aux_sym_5952 : 6 * (r * ((r + 1) * r ^ 2)) + 6 ≤ G^[7] r :=
    h.aux_sym_266 aux_sym_10106 (h.up (i := 2) (by omega) (by norm_num))
  have hg : 6 * (r * ((r + 1) * r ^ 2)) + 6 + r ≤ G^[8] r :=
    h.aux_sym_266 aux_sym_5952 (h.up (i := 2) (by omega) (by norm_num))
  have hC := h.aux_le_lem_6 hg
  have hf : r.factorial + r ^ 2 ≤ G^[4] r :=
    h.aux_sym_266 (h.aux_le_lem_55 (by omega)) aux_sym_4352
  have hS := h.aux_sym_266 (h.up hf (by norm_num)) hC
  have hN := h.aux_sym_351 (h.up hs (by norm_num)) hS
  exact ⟨hL.le aux_sym_5952 (by norm_num),
    hL.le (h.aux_sym_32 (h.up (i := 2) (by omega) (by norm_num)) hN) (by norm_num)⟩

theorem aux_lem_19357 : auxDef_5097 := by
  intro G G' hL h_step_2868 r f c hf aux_sym_8921 hdisc hc h_step_36781 h_step_51110
  obtain ⟨h_step_33590, h_step_41074⟩ := aux_le_lem_9715 hL r
  set J := 6 * (r * ((r + 1) * r ^ 2)) + 6 with aux_sym_5952
  set N := (r + 1) * r ^ 2 * (r.factorial + r ^ 2 + G (J + r)) with hN
  have h_step_33630 : (1 : ℝ) ≤ G' r := by
    exact_mod_cast hL.le (le_trans (by norm_num) (hL.1.aux_le_lem_4309 r)) (by norm_num)
  set p := f.map (Int.castRingHom ℂ) with hp
  have aux_sym_706 : f ≠ 0 := hf.ne_zero
  have hp0 : p ≠ 0 := (Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int).2 aux_sym_706
  have aux_sym_7333 : 0 < p.mahlerMeasure := mahlerMeasure_pos_of_ne_zero hp0
  have h_step_43100 := aux_lem_2697 f hf aux_sym_706
  rcases p.roots.empty_or_exists_mem with hr0 | ⟨z₀, hz₀⟩
  · rw [← hp, hr0, Multiset.map_zero, Multiset.sum_zero, mul_zero,
      Real.log_nonpos_iff aux_sym_7333.le] at h_step_43100
    exact h_step_43100.trans h_step_33630
  have aux_sym_5102 (w : ℂ) : w ∈ p.roots ↔ aeval w f = 0 := by
    rw [mem_roots hp0, IsRoot, ← eval_map_algebraMap, algebraMap_int_eq]
  have halg (w : ℂ) (hw : aeval w f = 0) : IsAlgebraic ℚ w :=
    ⟨f.map (algebraMap ℤ ℚ), (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 aux_sym_706,
      by rwa [aeval_map_algebraMap]⟩
  have h_step_50269 (w : ℂ) (hw : aeval w f = 0) : (minpoly ℚ w).natDegree ≤ f.natDegree := by
    rw [← natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int f]
    refine natDegree_le_of_dvd (minpoly.dvd ℚ w ?_)
      ((Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 aux_sym_706)
    rwa [aeval_map_algebraMap]
  obtain ⟨β, hβ, hmax⟩ := p.roots.toFinset.exists_max_image aux_sym_7231
    ⟨z₀, Multiset.mem_toFinset.2 hz₀⟩
  have h_step_23073 : aeval β f = 0 := (aux_sym_5102 β).1 (Multiset.mem_toFinset.1 hβ)
  have h_step_25885 : IsIntegral ℚ β := (halg β h_step_23073).isIntegral
  have : FiniteDimensional ℚ ℚ⟮β⟯ := adjoin.finiteDimensional h_step_25885
  have : NumberField ℚ⟮β⟯ := ⟨⟩
  set x := AdjoinSimple.gen ℚ β with hx
  have h_step_43670 : ht x = aux_sym_7231 β := by simp only [hx, aux_sym_7231, halg β h_step_23073, ↓reduceDIte]
  have key (φ : ℚ⟮β⟯ →+* ℂ) (y : ℚ⟮β⟯) : aeval (φ y) f = φ (aeval y f) :=
    aeval_algHom_apply φ.toIntAlgHom y f
  have hxf : aeval x f = 0 := by
    apply FaithfulSMul.algebraMap_injective ℚ⟮β⟯ ℂ
    rw [← key, hx, AdjoinSimple.algebraMap_gen ℚ β, h_step_23073, map_zero]
  have aux_sym_1538 : 1 ≤ finrank ℚ ℚ⟮β⟯ := finrank_pos
  have hdn : finrank ℚ ℚ⟮β⟯ ≤ f.natDegree := by
    rw [adjoin.finrank h_step_25885]
    exact h_step_50269 β h_step_23073
  have hlc : p.leadingCoeff = (f.leadingCoeff : ℂ) :=
    leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int f
  have h_step_47907 : ‖p.leadingCoeff‖ = |(f.leadingCoeff : ℝ)| := by
    rw [hlc, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  have h_step_14055 : 1 ≤ |(f.leadingCoeff : ℝ)| := by
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.2 aux_sym_706)
  have hM1 : 1 ≤ p.mahlerMeasure :=
    h_step_14055.trans (h_step_47907 ▸ leadingCoeff_le_mahlerMeasure p)
  have hD0 : c * f.leadingCoeff * f.discr ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc (leadingCoeff_ne_zero.2 aux_sym_706)) hdisc
  have hH := h_step_2868 (J + r) J ℚ⟮β⟯ (by omega) (by omega) f x (c * f.leadingCoeff * f.discr) hD0
    (Dvd.intro_left c (mul_assoc _ _ _).symm) hxf fun i hi => h_step_51110 i (hi.trans_le h_step_33590)
  have h_step_53221 : adjoin ℚ {f.leadingCoeff • x} = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    have hxy : x ∈ adjoin ℚ {f.leadingCoeff • x} := by
      have hx' : x = ((f.leadingCoeff : ℚ⟮β⟯))⁻¹ * (f.leadingCoeff • x) := by
        rw [zsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀
          (Int.cast_ne_zero.2 (leadingCoeff_ne_zero.2 aux_sym_706)), one_mul]
      have h := mul_mem (inv_mem (intCast_mem (adjoin ℚ {f.leadingCoeff • x}) f.leadingCoeff))
        (mem_adjoin_simple_self ℚ (f.leadingCoeff • x))
      rwa [← hx'] at h
    refine adjoin_simple_le_iff.2 hxy (algebra_adjoin_le_adjoin ℚ _ ?_)
    rw [hx, ← adjoin.powerBasis_gen h_step_25885, (adjoin.powerBasis h_step_25885).adjoin_gen_eq_top]
    trivial
  have hF := aux_lem_16943 ℚ⟮β⟯ (f.leadingCoeff • x) p.mahlerMeasure hM1
    (isIntegral_leadingCoeff_smul f x hxf) h_step_53221 fun φ => by
      rw [map_zsmul, zsmul_eq_mul, norm_mul, Complex.norm_intCast, ← h_step_47907]
      exact norm_le_of_poly_complex_lem_2
        ((mem_roots hp0).1 ((aux_sym_5102 _).2 (by rw [key, hxf, map_zero])))
  have hh : 0 ≤ aux_sym_7231 β := le_of_complex_lem_3 β
  have hS : ∀ w ∈ p.roots, ((minpoly ℚ w).natDegree : ℝ) * aux_sym_7231 w ≤ r * aux_sym_7231 β :=
    fun w hw => mul_le_mul (by exact_mod_cast (h_step_50269 w ((aux_sym_5102 w).1 hw)).trans aux_sym_8921)
      (hmax w (Multiset.mem_toFinset.2 hw)) (le_of_complex_lem_3 w) (Nat.cast_nonneg _)
  have hsum := Multiset.sum_le_card_nsmul _ _ (Multiset.forall_mem_map_iff.2 hS)
  have hcard : ((p.roots.map fun z => ((minpoly ℚ z).natDegree : ℝ) * aux_sym_7231 z).card : ℝ) ≤
      r := by
    rw [Multiset.card_map]
    exact_mod_cast (card_roots' p).trans (natDegree_map_le.trans aux_sym_8921)
  have h_step_56133 : Real.log p.mahlerMeasure ≤ (r + 1) * r ^ 2 * ht x := by
    rw [h_step_43670]
    calc Real.log p.mahlerMeasure ≤ ((f.natDegree : ℝ) + 1) * (_ • (r * aux_sym_7231 β)) :=
          h_step_43100.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ ≤ (r + 1) * (r * (r * aux_sym_7231 β)) := by
        rw [nsmul_eq_mul]
        exact mul_le_mul (by exact_mod_cast Nat.add_le_add_right aux_sym_8921 1)
          (mul_le_mul_of_nonneg_right hcard (by positivity)) (by positivity) (by positivity)
      _ = (r + 1) * r ^ 2 * aux_sym_7231 β := by ring
  have hcle : |(c : ℝ)| ≤ r.factorial := by
    exact_mod_cast Int.le_of_dvd (by exact_mod_cast r.factorial_pos) ((abs_dvd c _).2 h_step_36781)
  have h_step_41001 : Real.log |((c * f.leadingCoeff * f.discr : ℤ) : ℝ)| =
      Real.log |(c : ℝ)| + Real.log |(f.leadingCoeff : ℝ)| + Real.log |(f.discr : ℝ)| := by
    push_cast
    rw [abs_mul, abs_mul, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  have h_step_47768 : Real.log |(c : ℝ)| ≤ Real.log r.factorial :=
    Real.log_le_log (by positivity) hcle
  have h_step_48290 : Real.log |(f.leadingCoeff : ℝ)| ≤ Real.log p.mahlerMeasure :=
    Real.log_le_log (by positivity) (h_step_47907 ▸ leadingCoeff_le_mahlerMeasure p)
  have h_step_18584 := aux_lem_20588 f (aux_sym_1538.trans hdn)
  have hd : (0 : ℝ) < finrank ℚ ℚ⟮β⟯ := by exact_mod_cast aux_sym_1538
  rw [Real.log_mul two_ne_zero aux_sym_7333.ne'] at hF
  have hF' : Real.log |(NumberField.discr ℚ⟮β⟯ : ℝ)| / finrank ℚ ℚ⟮β⟯ ≤
      (finrank ℚ ℚ⟮β⟯ - 1) * (Real.log 2 + Real.log p.mahlerMeasure) := by
    rw [div_le_iff₀ hd]
    linarith
  rw [← hp] at h_step_18584
  rw [h_step_41001] at hH
  have h_step_53199 := log_le_lem_456 (r := r) (n := f.natDegree) (d := finrank ℚ ℚ⟮β⟯)
    (e := (J : ℝ) / 2 - 2) (a := Real.log r.factorial) (C := (G (J + r) : ℝ))
    (by exact_mod_cast aux_sym_1538) (by exact_mod_cast hdn) (by exact_mod_cast aux_sym_8921)
    (aux_lem_2153 _ x) (Real.log_nonneg hM1) h_step_56133
    (le_of_eq (by rw [aux_sym_5952]; push_cast; ring)) (by linarith)
  have hfac : Real.log r.factorial ≤ r.factorial := Real.log_le_self (by positivity)
  have h_step_11388 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h_step_48183 : Real.log p.mahlerMeasure ≤ N := by
    rw [hN]
    push_cast
    refine h_step_53199.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    nlinarith [sq_nonneg (r : ℝ)]
  have h3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  calc p.mahlerMeasure = Real.exp (Real.log p.mahlerMeasure) := (Real.exp_log aux_sym_7333).symm
    _ ≤ Real.exp N := Real.exp_le_exp.2 h_step_48183
    _ = Real.exp 1 ^ N := by rw [← Real.exp_one_pow]
    _ ≤ 3 ^ N := pow_le_pow_left₀ (Real.exp_pos 1).le h3 N
    _ ≤ G' r := by exact_mod_cast h_step_41074

end AuxNs3019.AuxNs1893
