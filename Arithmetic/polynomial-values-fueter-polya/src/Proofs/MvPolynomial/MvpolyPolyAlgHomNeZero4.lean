module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom51

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs4518
open MvPolynomial
open scoped Polynomial

namespace MvpolyPolyNs10

theorem aux_ne_zero_lem_486 {f : aux_sym_3199} {lam μ : ℚ} (h : AuxNs103 f lam μ) : aux_decl_391 f lam μ ≠ 0 := by
  obtain ⟨m, hm, hw⟩ := h.2
  intro h0
  have hc : (aux_decl_391 f lam μ).coeff (m 0) = f.coeff m := by
    unfold aux_decl_391
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
    · simp
    · intro m' hm' aux_sym_8036
      rw [Polynomial.coeff_monomial, ite_eq_right_iff]
      intro h_step_51736
      refine absurd ?_ aux_sym_8036
      have h1 : m' 1 = m 1 := by
        have hw' := (Finset.mem_filter.1 hm').2.trans hw.symm
        unfold wt at hw'
        rw [h_step_51736] at hw'
        exact_mod_cast add_left_cancel hw'
      ext i
      fin_cases i
      · exact h_step_51736
      · exact h1
    · intro hnot
      exact absurd (Finset.mem_filter.2 ⟨hm, hw⟩) hnot
  rw [h0, Polynomial.coeff_zero] at hc
  exact (MvPolynomial.mem_support_iff.1 hm) hc.symm

theorem aux_lem_3010 (f : aux_sym_3199) (z : ℚ × ℚ) :
    ((ev f z : ℚ) : ℝ) = aeval ![(z.1 : ℝ), (z.2 : ℝ)] f := by
  have hx : (![(z.1 : ℝ), (z.2 : ℝ)] : Fin 2 → ℝ) = algebraMap ℚ ℝ ∘ ![z.1, z.2] := by
    ext i
    fin_cases i <;> simp
  rw [hx, MvPolynomial.aeval_algebraMap_apply, eq_ratCast, ev, MvPolynomial.aeval_eq_eval₂Hom,
    Algebra.algebraMap_self]
  rfl

theorem poly_alg_hom_le_lem (E : ℚ[X]) (hE : E ≠ 0) (κ A : ℝ) (hκ : 0 < κ) :
    ∃ e : ℝ, 0 < e ∧ ∀ w : ℝ, κ ≤ w → w ≤ A →
      (∀ a : ℝ, 0 < a → 0 < (E.map (algebraMap ℚ ℝ)).rootMultiplicity a → κ ≤ |w - a|) →
        e ≤ |Polynomial.aeval w E| := by
  set T : Set ℝ := ⋂ a : ℝ, ⋂ (_ : 0 < a),
    ⋂ (_ : 0 < (E.map (algebraMap ℚ ℝ)).rootMultiplicity a), {w | κ ≤ |w - a|} with hT
  have h_step_13241 : IsClosed T :=
    isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.sub continuous_const).abs
  have hK : IsCompact (Set.Icc κ A ∩ T) := isCompact_Icc.inter_right h_step_13241
  have hmem : ∀ w : ℝ, κ ≤ w → w ≤ A →
      (∀ a : ℝ, 0 < a → 0 < (E.map (algebraMap ℚ ℝ)).rootMultiplicity a → κ ≤ |w - a|) →
        w ∈ Set.Icc κ A ∩ T := fun w h1 h2 h3 =>
    ⟨⟨h1, h2⟩, Set.mem_iInter.2 fun a => Set.mem_iInter.2 fun ha => Set.mem_iInter.2 fun hm =>
      h3 a ha hm⟩
  have aux_sym_8036 : ∀ w ∈ Set.Icc κ A ∩ T, Polynomial.aeval w E ≠ 0 := by
    intro w hw h0
    have aux_sym_5102 : (E.map (algebraMap ℚ ℝ)).IsRoot w := by
      rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
      exact h0
    have hpos : 0 < (E.map (algebraMap ℚ ℝ)).rootMultiplicity w :=
      (Polynomial.rootMultiplicity_pos (Polynomial.map_ne_zero hE)).2 aux_sym_5102
    have hd := Set.mem_iInter.1 (Set.mem_iInter.1 (Set.mem_iInter.1 hw.2 w)
      (hκ.trans_le hw.1.1)) hpos
    simp only [sub_self, abs_zero, Set.mem_ofPred_eq] at hd
    linarith
  rcases (Set.Icc κ A ∩ T).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun w h1 h2 h3 => ?_⟩
    have := hmem w h1 h2 h3
    rw [h] at this
    exact absurd this (Set.notMem_empty w)
  · have hcont : Continuous fun w : ℝ => |Polynomial.aeval w E| :=
      (Polynomial.continuous_aeval E).abs
    obtain ⟨w₀, hw₀, aux_sym_2099⟩ := hK.exists_isMinOn h hcont.continuousOn
    refine ⟨|Polynomial.aeval w₀ E|, abs_pos.2 (aux_sym_8036 w₀ hw₀), fun w h1 h2 h3 => ?_⟩
    exact isMinOn_iff.1 aux_sym_2099 w (hmem w h1 h2 h3)

theorem aux_sym_8920 {lam μ A u v : ℝ} {i j : ℕ} (hw : i * lam + j ≤ μ) (aux_sym_6589 : 1 ≤ v) (hu0 : 0 ≤ u)
    (hu : u ≤ A * v ^ lam) : u ^ i * v ^ j ≤ max 1 A ^ i * v ^ μ := by
  have aux_sym_10642 : 0 < v := one_pos.trans_le aux_sym_6589
  have h_step_756 : 0 ≤ v ^ lam := Real.rpow_nonneg aux_sym_10642.le _
  have hu' : u ≤ max 1 A * v ^ lam := hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h_step_756)
  have hM : 0 ≤ max 1 A ^ i := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  calc u ^ i * v ^ j ≤ (max 1 A * v ^ lam) ^ i * v ^ j :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu0 hu' i) (pow_nonneg aux_sym_10642.le _)
    _ = max 1 A ^ i * v ^ (lam * i + j) := by
        rw [mul_pow, ← Real.rpow_mul_natCast aux_sym_10642.le, Real.rpow_add aux_sym_10642, Real.rpow_natCast]
        ring
    _ ≤ max 1 A ^ i * v ^ μ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le aux_sym_6589 (by linarith)) hM

end MvpolyPolyNs10

open MvpolyPolyNs10 in
theorem aux_sym_5540 : auxDef_1368 := by
  intro h_step_1048 f lam μ κ A htop aux_sym_6910 hκ
  obtain ⟨e, he, hE⟩ := poly_alg_hom_le_lem (aux_decl_391 f lam μ) (aux_ne_zero_lem_486 htop) κ A hκ
  obtain ⟨c, hc1, hc⟩ := h_step_1048 f lam μ A (e / 2) htop.1 (by positivity)
  set M : ℝ := max 1 A ^ f.degreeOf 0 with hM
  have hM1 : 1 ≤ M := one_le_pow₀ (le_max_left _ _)
  obtain ⟨q, aux_sym_2439, hq⟩ := exists_rat_btwn (show (0 : ℝ) < e / (2 * M) by positivity)
  refine ⟨c, by linarith, q, by exact_mod_cast aux_sym_2439, ?_⟩
  intro z hz m hm
  suffices h : (q : ℝ) * (|(z.1 : ℝ)| ^ m 0 * |(z.2 : ℝ)| ^ m 1) ≤ |((ev f z : ℚ) : ℝ)| by
    exact_mod_cast h
  obtain ⟨⟨hu0, h_step_33724, h_step_8070⟩, hnot⟩ := hz
  set U : ℝ := (z.1 : ℝ) with hU
  set V : ℝ := (z.2 : ℝ) with hV
  have h_step_23455 : 0 < U := by rw [hU]; exact_mod_cast hu0
  have hV1 : 1 ≤ V := by linarith
  have hV0 : 0 < V := by linarith
  have hVl : 0 < V ^ (lam : ℝ) := Real.rpow_pos_of_pos hV0 _
  have h_step_16996 : 0 < V ^ (μ : ℝ) := Real.rpow_pos_of_pos hV0 _
  have h_step_42448 : κ * V ^ (lam : ℝ) < U := by
    by_contra h
    exact hnot (Or.inl ⟨hu0, not_lt.1 h, h_step_8070⟩)
  have h_step_12642 : ∀ a : ℝ, 0 < a → 0 < aux_sym_199 f lam μ a →
      κ * V ^ (lam : ℝ) < |U - a * V ^ (lam : ℝ)| := by
    intro a ha aux_sym_10627
    by_contra h
    exact hnot (Or.inr ⟨a, ha, aux_sym_10627, not_lt.1 h, h_step_8070⟩)
  set w : ℝ := U / V ^ (lam : ℝ) with hw
  have hw1 : κ ≤ w := (le_div_iff₀ hVl).2 h_step_42448.le
  have aux_sym_5848 : w ≤ A := (div_le_iff₀ hVl).2 h_step_33724
  have h_step_26305 : ∀ a : ℝ, 0 < a →
      0 < ((aux_decl_391 f lam μ).map (algebraMap ℚ ℝ)).rootMultiplicity a → κ ≤ |w - a| := by
    intro a ha aux_sym_10627
    have heq : w - a = (U - a * V ^ (lam : ℝ)) / V ^ (lam : ℝ) := by
      rw [hw]
      field_simp
    rw [heq, abs_div, abs_of_pos hVl, le_div_iff₀ hVl]
    exact (h_step_12642 a ha aux_sym_10627).le
  have h_step_53491 := hE w hw1 aux_sym_5848 h_step_26305
  have happ := hc U V (by rw [abs_of_pos h_step_23455]; exact h_step_33724) h_step_8070
  have aux_sym_8976 : e / 2 * V ^ (μ : ℝ) ≤ |aeval ![U, V] f| := by
    have h1 : V ^ (μ : ℝ) * e ≤ |V ^ (μ : ℝ) * Polynomial.aeval w (aux_decl_391 f lam μ)| := by
      rw [abs_mul, abs_of_pos h_step_16996]
      exact mul_le_mul_of_nonneg_left h_step_53491 h_step_16996.le
    have h2 := abs_sub_abs_le_abs_sub (V ^ (μ : ℝ) * Polynomial.aeval w (aux_decl_391 f lam μ))
      (aeval ![U, V] f)
    rw [abs_sub_comm] at h2
    linarith
  have hwt : (m 0 : ℝ) * lam + m 1 ≤ μ := by
    have h := (Rat.cast_le (K := ℝ)).2 (htop.1 m hm)
    push_cast [wt] at h
    exact h
  have h_step_16576 : U ^ m 0 * V ^ m 1 ≤ M * V ^ (μ : ℝ) :=
    (aux_sym_8920 hwt hV1 h_step_23455.le h_step_33724).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (le_max_left _ _) (monomial_le_degreeOf 0 hm)) h_step_16996.le)
  have hq' : (q : ℝ) * M ≤ e / 2 := by
    have := mul_le_mul_of_nonneg_right hq.le (zero_le_one.trans hM1)
    rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ (by positivity : M ≠ 0)] at this
  rw [aux_lem_3010, abs_of_pos h_step_23455, abs_of_pos hV0]
  calc (q : ℝ) * (U ^ m 0 * V ^ m 1) ≤ q * (M * V ^ (μ : ℝ)) :=
        mul_le_mul_of_nonneg_left h_step_16576 (by exact_mod_cast aux_sym_2439.le)
    _ = (q * M) * V ^ (μ : ℝ) := by ring
    _ ≤ e / 2 * V ^ (μ : ℝ) := mul_le_mul_of_nonneg_right hq' h_step_16996.le
    _ ≤ |aeval ![U, V] f| := aux_sym_8976

end aux_sym_5167.AuxNs288.AuxNs4518
