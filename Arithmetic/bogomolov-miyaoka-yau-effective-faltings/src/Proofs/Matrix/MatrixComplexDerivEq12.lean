import Proofs.Matrix.MatrixDetLinearMap15
import Proofs.Matrix.MatrixDetComplexLe12
import Proofs.Matrix.MatrixDetLinearMapEq17

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Complex aux_sym_5167.aux_sym_6953

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : matrixComplexDef_67 g}

private theorem norm_eq_lem_102 (b : auxDef_246 (Fin g) M) : ‖complexDef_561 b‖ = 1 := by
  rw [complexDef_561, complex_eq_lem_435, norm_eq_lem_106]

private theorem norm_exp_lem (b : auxDef_5114 (Fin g)) (l : Fin g → ℤ) :
    ‖complexExpDef_7 (2 * (aux_sym_4232 b l ⬝ᵥ P.2)) * term P.1 b l‖ =
    Real.exp (-(Real.pi * sumDef_36 P fun i => l i + b.1 i)) := by
  rw [norm_mul, norm_lem_20, norm_exp_eq_of_complex_lem_7, ← Real.exp_add, sumDef_36, matrixComplexDef_105]
  simp [aux_sym_4232, dotProduct, im_sum, mul_add, add_comm]

private theorem norm_exp_le_lem_10 (e : Bool) (x : Fin g → ℝ) (t : auxDef_6132 g) :
    ‖aux_sym_5662 e (complexDef_592 x) t‖ ≤ Real.exp (2 * ∑ i, |x i|) := by
  have h0 : 0 ≤ ∑ i, |x i| := by positivity
  have h1 : 1 ≤ Real.exp (∑ i, |x i|) := Real.one_le_exp h0
  have h2 (j) : ‖complexDef_592 x j‖ ≤ Real.exp (∑ i, |x i|) := complex_of_option_lem_3 (some j) x
  rw [two_mul, Real.exp_add]
  rcases t with (e' | j) | p
  · simp only [aux_sym_5662]
    split_ifs
    · simpa using one_le_mul_of_one_le_of_one_le h1 h1
    · rw [norm_zero]
      positivity
  · simp only [aux_sym_5662]
    split_ifs
    · exact (h2 j).trans (le_mul_of_one_le_right (by positivity) h1)
    · rw [norm_zero]
      positivity
  · exact (norm_mul_le _ _).trans (mul_le_mul (h2 _) (h2 _) (norm_nonneg _) (by positivity))

private theorem AuxNs4463.norm_exp_le_lem_40 {R : ℕ} (hM : M ≠ 0) (hR : R ≠ 0) (h : AuxNs4463 M R P)
    (e : Bool)
    (b : auxDef_246 (Fin g) M) (t : auxDef_6132 g) :
    ‖matrixComplexSumDef_10 e P.1 P.2 (auxDef_9866 b) t‖ ≤ Real.exp ((g + 4) * R) * 4 ^ g := by
  obtain ⟨h1, h2⟩ := exp_card_le_lem_8 (auxDef_9866 b).1
  rw [Fintype.card_fin] at h2
  refine (tsum_of_norm_bounded (h1.hasSum.mul_left (Real.exp ((g + 4) * R))) fun l => ?_).trans (by
    gcongr)
  have aux_sym_6612 : (0 : ℝ) < R := by positivity
  have k := h.le fun i => M * l i + (b.1 i : ℕ)
  have e1 (i) : ((M * l i + (b.1 i : ℕ) : ℤ) : ℝ) / M = l i + (auxDef_9866 b).1 i := by
    simp only [auxDef_9866]
    push_cast
    field_simp
  have e2 : aux_sym_4232 (auxDef_9866 b) l = complexDef_592 fun i =>
    l i + (auxDef_9866 b).1 i := by
    funext i
    simp [aux_sym_4232, complexDef_592]
  rw [norm_mul, norm_exp_lem, e2]
  refine (mul_le_mul_of_nonneg_right (norm_exp_le_lem_10 e _ t) (by positivity)).trans ?_
  simp only [e1] at k
  simp only [add_comm ((auxDef_9866 b).1 _)]
  have h3 : 3 * ∑ i, |l i + (auxDef_9866 b).1 i| ≤ 3 * ((∑ i,
    (l i + (auxDef_9866 b).1 i) ^ 2) / R) + g * R := by
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, show (g : ℝ) * R = ∑ _ : Fin g, (R : ℝ) by
      simp,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sq_abs, ← mul_div_assoc, ← sub_le_iff_le_add, le_div_iff₀ aux_sym_6612]
    nlinarith [sq_nonneg (2 * |l i + (auxDef_9866 b).1 i| - R)]
  have h4 : 0 ≤ (∑ i, (l i + (auxDef_9866 b).1 i) ^ 2) / R := by positivity
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left k Real.pi_pos.le,
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le h4,
    mul_le_mul_of_nonneg_right Real.pi_lt_four.le aux_sym_6612.le]

theorem norm_le_lem_316 (g : ℕ) (hM : M ≠ 0) {R : ℕ} (hR : R ≠ 0) :
    ∀ P : matrixComplexDef_67 g, AuxNs628 P.1 →
    AuxNs4463 M R P → ∀ r t, ‖complexDerivDef_40 M P r t‖ ≤ (3 ^ ((g + 4) * R) * 4 ^ g : ℕ) := by
  refine fun P hP h r t => le_trans (b := Real.exp ((g + 4) * R) * 4 ^ g) ?_ ?_
  swap
  · rw [show ((g + 4) * R : ℝ) = ((g + 4) * R : ℕ) by push_cast; ring, ← Real.exp_one_pow]
    push_cast
    gcongr
    exact Real.exp_one_lt_three.le
  cases r with
  | inl b =>
    rw [aux_eq_lem_1515 hP, Pi.smul_apply, norm_smul, norm_eq_lem_102, one_mul]
    refine AuxNs4463.norm_exp_le_lem_40 (P := (P.1, 0)) hM hR ⟨h.fld_801, fun l => ?_⟩ _ _ _
    have := h.fld_801 fun i => l i / M
    simp only [sumDef_36, matrixComplexDef_105, Pi.zero_apply, zero_im, mul_zero, Finset.sum_const_zero,
      add_zero, sq]
    rw [one_div_mul_eq_div] at this
    exact (sub_le_self _ R.cast_nonneg).trans this
  | inr b =>
    rw [aux_eq_lem_3299 hP, Pi.smul_apply, norm_smul, norm_eq_lem_102, one_mul]
    exact h.norm_exp_le_lem_40 hM hR _ _ _

private theorem of_option_lem_11 (h : AuxNs628 Ω) (a c : auxDef_5114 (Fin g))
    (j : Option (Fin g)) : complexExpDef_7 (auxDef_850 c a) * matrixComplexOptionDef_12 Ω (a + c) j =
    complexExpDef_7 (complexDef_592 a.1 ⬝ᵥ matrixComplexDef_131 Ω a) * (j.elim 0 (fun i =>
      matrixComplexSumDef_10 true Ω (matrixComplexDef_131 Ω a) c (.inl (.inr i))) +
      j.elim 1 (complexDef_592 a.1) * matrixComplexSumDef_10 true Ω (matrixComplexDef_131 Ω a) c (.inl (.inl true))) := by
  have hs t := (norm_of_complex_lem_15 h.2 true (matrixComplexDef_131 Ω a) c t).of_norm
  rw [sum_eq_of_option_lem_3, ← tsum_mul_left]
  simp only [mul_left_comm (complexExpDef_7 (auxDef_850 c a)), aux_lem_29864 h.1,
    mul_left_comm _ (complexExpDef_7 (complexDef_592 a.1 ⬝ᵥ matrixComplexDef_131 Ω a)), tsum_mul_left]
  congr 1
  cases j with
  | none => simp [matrixComplexSumDef_10, aux_sym_5662]
  | some i =>
    simp only [Option.elim_some, matrixComplexSumDef_10]
    rw [← tsum_mul_left, ← (hs _).tsum_add ((hs _).mul_left _)]
    refine tsum_congr fun l => ?_
    simp only [aux_sym_5662, aux_sym_4232, complexDef_592, Prod.fst_add, Pi.add_apply, ofReal_add,
      ite_true]
    ring

private theorem aux_lem_18598 (h : AuxNs628 P.1) (b : auxDef_246 (Fin g) M) :
    aux_sym_3667 M P.1 P.2 b = complexDef_561 b * matrixComplexSumDef_10 true P.1 P.2 (auxDef_9866 b)
      (.inl (.inl true)) :=
  congrFun (aux_eq_lem_3299 h b) (.inl (.inl true))

private theorem aux_eq_lem_12991 (h : Ω.IsSymm) (a : auxDef_5114 (Fin g)) (x : Fin g → ℝ) :
    (matrixComplexDef_105 Ω fun i => a.1 i + x i) = matrixComplexDef_105 Ω a.1 + sumDef_36 (Ω, matrixComplexDef_131 Ω a) x := by
  have e (i) : (matrixComplexDef_131 Ω a i).im = (Ω.map im *ᵥ a.1) i := by
    simp [matrixComplexDef_131, complexDef_592, mulVec, dotProduct, im_sum]
  have s : a.1 ⬝ᵥ Ω.map im *ᵥ x = x ⬝ᵥ Ω.map im *ᵥ a.1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.map im).eq, dotProduct_comm]
  change matrixComplexDef_105 Ω (a.1 + x) = _
  simp only [sumDef_36, matrixComplexDef_105, e, mulVec_add, add_dotProduct, dotProduct_add, s]
  rw [two_mul, ← dotProduct]
  ring

private theorem AuxNs5380.sum_le_lem_355 (h : AuxNs5380 M P) (hM : aux_sym_5756 g ≤ M)
    (n : Fin g → ℤ) :
    (2 * g + 2) * ∑ i, |(n i : ℝ)| ≤ sumDef_36 P fun i => M * n i := by
  have f1 : (1 : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have m : 16 * ((g + 2) * (g + 1).factorial : ℝ) ≤ M := by
    have : 2 ^ 4 ≤ 2 ^ (g + 4) := Nat.pow_le_pow_right two_pos (Nat.le_add_left 4 g)
    exact_mod_cast (Nat.mul_le_mul_right _ this).trans hM
  have aux_sym_6713 : (0 : ℝ) ≤ g := g.cast_nonneg
  have aux_sym_1112 : (2 : ℝ) ≤ M := by nlinarith
  have k := h.nonneg n
  have e (c : ℝ) : (sumDef_36 P fun i => c * n i) =
      c ^ 2 * matrixComplexDef_105 P.1 (fun i => n i) + 2 * (c * ∑ i, n i * (P.2 i).im) := by
    change sumDef_36 P (c • fun i => (n i : ℝ)) = _
    simp only [sumDef_36, matrixComplexDef_105, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Pi.smul_apply, mul_assoc,
      ← Finset.mul_sum, sq]
  simp only [div_eq_inv_mul, e] at k ⊢
  have a := h.reduced.aux_sym_325 fun i => n i
  have b : ∑ i, |(n i : ℝ)| ≤ ∑ i, (n i : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => by
    exact_mod_cast (Int.le_self_sq _).trans (sq_abs _).le
  have s : 0 ≤ ∑ i, |(n i : ℝ)| := by positivity
  push_cast at a
  generalize matrixComplexDef_105 P.1 (fun i => n i) = y at k a ⊢
  have aux_sym_3129 : 0 ≤ y := nonneg_of_mul_nonneg_right (s.trans (b.trans a)) (by positivity)
  have aux_sym_5555 := mul_nonneg (sq_nonneg (M : ℝ)) k
  rw [mul_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by
    positivity), one_pow, one_mul, mul_left_comm, sq,
    mul_assoc, mul_inv_cancel_left₀ (by positivity)] at aux_sym_5555
  have aux_sym_3657 := mul_le_mul_of_nonneg_left (b.trans a) (show (0 : ℝ) ≤ 2 * g + 2 by positivity)
  have aux_sym_9236 : (2 * g + 2) * (2 * (g + 1).factorial) ≤ (M : ℝ) ^ 2 - 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right aux_sym_9236 aux_sym_3129]

theorem AuxNs5380.norm_le_lem_257 (h : AuxNs5380 M P) (hM : aux_sym_5756 g ≤ M) :
    ∃ b, 1 / 2 ≤ ‖aux_sym_3667 M P.1 P.2 b‖ := by
  obtain ⟨Ω, z⟩ := P
  have h_step_54887 : AuxNs628 Ω := h.reduced.aux_sym_5808
  have aux_sym_7333 : M ≠ 0 := ((show 0 < aux_sym_5756 g by unfold aux_sym_5756; positivity).trans_le hM).ne'
  obtain ⟨E, hE⟩ := h_step_54887.complex_eq_lem_496
  obtain ⟨a, rfl⟩ : ∃ a, matrixComplexDef_131 Ω a = z := hE ▸ E.surjective z
  have := NeZero.mk aux_sym_7333
  obtain ⟨b, hb⟩ :=
    Finite.exists_max fun b : auxDef_246 (Fin g) M => ‖aux_sym_3667 M Ω (matrixComplexDef_131 Ω a) b‖
  refine ⟨b, ?_⟩
  obtain ⟨u, u1, hu⟩ := matrix_complex_le_lem_12 aux_sym_7333 a 0
  have one : AuxNs4801 fun _ : Fin g → ℝ => 1 := complex_of_option_lem_3 none
  have e := hu Ω _ _ h.reduced.aux_sym_325 one
  have hs := h.reduced.aux_sym_325.aux_lem_247 one aux_sym_7333 a.2 a.1
  simp only [matrixComplexSumDef_6, Pi.zero_apply, Int.cast_zero, zero_div, add_zero, one_mul] at e hs
  set G := Real.exp (-(Real.pi * matrixComplexDef_105 Ω a.1)) with hG
  have aux_sym_4746 : 0 < G := Real.exp_pos _
  have up (c : auxDef_246 (Fin g) M) :
    ‖auxDef_249 Ω (a + auxDef_9866 c) fun _ =>
    1‖ = G * ‖aux_sym_3667 M Ω (matrixComplexDef_131 Ω a) c‖ := by
    have k := congrArg norm (of_option_lem_11 h_step_54887 a (auxDef_9866 c) none)
    rw [complex_eq_of_option_lem, norm_mul, norm_eq_lem_106, one_mul] at k
    rw [aux_lem_18598 (P := (Ω, matrixComplexDef_131 Ω a)) h_step_54887, norm_mul, norm_eq_lem_102, one_mul]
    refine k.trans ?_
    simp [norm_exp_eq_of_complex_lem_7, hG, matrixComplexDef_131, matrixComplexDef_105, complexDef_592, dotProduct, mulVec, im_sum]
  have aux_sym_8753 : ‖∑' n :
    Fin g → ℤ, matrixComplexDef_50 Ω a.2 fun i =>
    a.1 i + M * n i‖ ≤ G * ‖aux_sym_3667 M Ω (matrixComplexDef_131 Ω a) b‖ := by
    rw [← e]
    refine (norm_sum_le_of_le _ fun c _ => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      ((up c).trans_le (mul_le_mul_of_nonneg_left (hb c) aux_sym_4746.le)) (norm_nonneg _))).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (by positivity) u1
  obtain ⟨h1, h2⟩ := exp_card_le_lem_8 (0 : Fin g → ℝ)
  simp only [Pi.zero_apply, zero_add, Fintype.card_fin] at h1 h2
  have aux_sym_10939 := tsum_of_norm_bounded (h1.hasSum.mul_left (G * Real.exp (-(2 * g + 1))))
    (f := fun n => if n = 0 then 0 else matrixComplexDef_50 Ω a.2 fun i => a.1 i + M * n i) fun n => by
      split_ifs with hn
      · rw [norm_zero]
        positivity
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
      have aux_sym_5336 : 1 ≤ ∑ i, |(n i : ℝ)| := le_trans (by exact_mod_cast Int.one_le_abs hi)
        (Finset.single_le_sum (fun j _ => abs_nonneg (n j : ℝ)) (Finset.mem_univ i))
      have aux_sym_5555 := h.sum_le_lem_355 hM n
      have aux_sym_3657 := mul_le_mul_of_nonneg_left aux_sym_5336 (show (0 : ℝ) ≤ 2 * g + 1 by positivity)
      rw [norm_exp_eq_lem_2, aux_eq_lem_12991 h_step_54887.1, hG, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ Real.pi by linarith [Real.pi_gt_three])
        (le_trans (by positivity) aux_sym_5555)]
  have u4 : Real.exp (-(2 * g + 1)) * 4 ^ g ≤ 1 / 2 := by
    have k : (2 : ℝ) ^ (2 * g + 1) ≤ Real.exp 1 ^ (2 * g + 1) :=
      pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) _
    rw [Real.exp_one_pow, pow_succ, pow_mul] at k
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    norm_num at k ⊢
    linarith
  rw [hs.tsum_eq_add_tsum_ite 0] at aux_sym_8753
  simp only [Pi.zero_apply, Int.cast_zero, mul_zero, add_zero] at aux_sym_8753
  have h_step_45198 := (norm_le_add_norm_add _ _).trans (add_le_add aux_sym_8753 (aux_sym_10939.trans
    (mul_le_mul_of_nonneg_left h2 (by positivity))))
  rw [norm_exp_eq_lem_2, ← hG, mul_assoc] at h_step_45198
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left u4 aux_sym_4746.le]) aux_sym_4746

theorem AuxNs143.eq_zero_of_complex_deriv_lem_8 (h : AuxNs143 P.1) (hM : aux_sym_5756 g ≤ M)
    (hQ : Q.1.IsSymm) {c d : ℂ}
    (hc : ∀ b, HasDerivAt (fun t : ℂ => complexDef_294 M (P + t • Q) (.inl b))
      (c * complexDef_294 M P (.inl b)) 0)
    (hd : ∀ b, HasDerivAt (fun t : ℂ => complexDef_294 M (P + t • Q) (.inr b))
      (d * complexDef_294 M P (.inr b)) 0) :
    Q = 0 := by
  obtain ⟨Ω, z⟩ := P
  obtain ⟨D, w⟩ := Q
  have h_step_54887 : AuxNs628 Ω := h.aux_sym_5808
  have phase (b : auxDef_246 (Fin g) M) : complexDef_561 b ≠ 0 := ne_zero_of_complex_lem_14 _
  obtain rfl : D = 0 := h.eq_zero_of_complex_deriv_lem_16 hM hQ (c := c) fun b => by
    have k : HasDerivAt (fun t : ℂ => matrixComplexDef_138 M (Ω + t • D) b) (c * matrixComplexDef_138 M Ω b) 0 :=
      hc b
    simp only [fun t : ℂ => aux_eq_lem_6215 (h_step_54887.1.add (hQ.smul t)) b,
      aux_eq_lem_6215 h_step_54887.1] at k
    simpa only [mul_left_comm c, inv_mul_cancel_left₀ (phase b)] using k.const_mul (complexDef_561 b)⁻¹
  obtain ⟨E, hE⟩ := h_step_54887.complex_eq_lem_496
  obtain ⟨a, rfl⟩ : ∃ a, matrixComplexDef_131 Ω a = z := hE ▸ E.surjective z
  obtain ⟨J, aux_sym_5952⟩ := h.norm_exp_le_lem_3 hM a
  have hW : (aux_decl_280 Ω fun i => a + auxDef_9866 (J i)) ≠ 0 := fun e => by
    rw [e, norm_zero, mul_zero] at aux_sym_5952
    exact aux_sym_5952.not_gt (Real.exp_pos _)
  have zero := eq_zero_of_mulVec_eq_zero hW (v := fun j =>
    j.elim (-(d / (2 * Real.pi * I) + complexDef_592 a.1 ⬝ᵥ w)) w)
    (funext fun i => mul_left_cancel₀ (ne_zero_of_complex_lem_14 (auxDef_850 (auxDef_9866 (J i)) a))
      <| by
      have k := hd (J i)
      simp only [complexDef_294, Sum.elim_inr, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_zero,
        add_zero] at k
      have e := k.unique (complex_deriv_lem_203 (P := (Ω, matrixComplexDef_131 Ω a)) h_step_54887 (J i) w)
      simp only [aux_lem_18598 (P := (Ω, matrixComplexDef_131 Ω a)) h_step_54887,
        aux_eq_lem_3299 (P := (Ω, matrixComplexDef_131 Ω a)) h_step_54887, Pi.smul_apply,
        smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_left_comm _ (complexDef_561 (J i)),
          mul_right_inj' (phase _)] at e
      rw [mulVec, dotProduct, Finset.mul_sum]
      simp only [of_apply, ← mul_assoc, of_option_lem_11 h_step_54887]
      simp only [mul_assoc, ← Finset.mul_sum, Fintype.sum_option, Option.elim_none,
        Option.elim_some, add_mul,
        Finset.sum_add_distrib, mul_left_comm (complexDef_592 a.1 _), Pi.zero_apply, mul_zero]
      refine mul_eq_zero_of_right _ ?_
      rw [dotProduct]
      field_simp
      linear_combination -e)
  exact Prod.ext rfl (funext fun j => congrFun zero (some j))

end AuxNs4304

end

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Complex aux_sym_5167.aux_sym_6953

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : matrixComplexDef_67 g}

theorem AuxNs6727.aux_sym_62 : AuxNs6727 1 (1 : Matrix (auxDef_6132 g) (auxDef_6132 g) ℂ) := by
  exact ⟨0, 1, 0, 1, by rw [fromBlocks_one, fromBlocks_one], by simp, by simp⟩

theorem AuxNs6727.mul {c d : ℂ} {A B : Matrix (auxDef_6132 g) (auxDef_6132 g) ℂ}
    (hA : AuxNs6727 c A)
    (hB : AuxNs6727 d B) : AuxNs6727 (c * d) (A * B) := by
  obtain ⟨X, A, Y, Z, rfl, hA, aux_sym_5944⟩ := hA
  obtain ⟨X', A', Y', Z', rfl, hA', hZ'⟩ := hB
  refine ⟨X' + X * A', A * A', fromBlocks 1 X 0 A * Y' + Y * Z', Z * Z', ?_, ?_, ?_⟩
  · rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul]
    rfl
  · rw [det_mul, mul_pow, mul_pow, hA, hA']
  · rw [det_mul, mul_pow, mul_pow, aux_sym_5944, hZ']

private theorem sum_of_matrix_complex_lem_2 (h : AuxNs628 Ω) (e : Bool) (z : Fin g →
    ℂ) (b : auxDef_5114 (Fin g))
    (B : Matrix (auxDef_6132 g) (auxDef_6132 g) ℂ) (t : auxDef_6132 g) :
      (matrixComplexSumDef_10 e Ω z b ᵥ* B) t =
      ∑' l, (aux_sym_5662 e (aux_sym_4232 b l) ᵥ* B) t *
        (complexExpDef_7 (2 * (aux_sym_4232 b l ⬝ᵥ z)) * term Ω b l) := by
  rw [vecMul, dotProduct]
  simp only [matrixComplexSumDef_10, ← tsum_mul_right]
  rw [← Summable.tsum_finsetSum fun s _ =>
    (norm_of_complex_lem_15 h.2 e z b s).of_norm.mul_right _]
  refine tsum_congr fun l => ?_
  change _ = (∑ s, aux_sym_5662 e (aux_sym_4232 b l) s * B s t) * _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => mul_right_comm _ _ _

theorem matrix_complex_ne_zero_lem_3 (h : AuxNs628 Ω) (z : Fin g → ℂ) (a : auxDef_5114 (Fin g)) :
    ∃ (d : ℂ) (B : Matrix _ _ ℂ), d ≠ 0 ∧
    AuxNs6727 1 B ∧ ∀ b, matrixComplexSumDef_10 false Ω 0 b = matrixComplexSumDef_10 false Ω 0 b ᵥ* B ∧
      matrixComplexSumDef_10 true Ω (z + matrixComplexDef_131 Ω a) b = (d * complexExpDef_7 (auxDef_850 b a)) • matrixComplexSumDef_10 true
        Ω z (a + b) ᵥ* B := by
  let α := complexDef_592 a.1
  let B : Matrix (auxDef_6132 g) (auxDef_6132 g) ℂ := fromBlocks
    (fromBlocks 1 (of fun e j => if e then -α j else 0) 0 1)
    (of fun r p => r.elim (fun e => if e then α p.1.1 * α p.1.2 else 0) fun j =>
      -(if j = p.1.1 then α p.1.2 else 0) - if j = p.1.2 then α p.1.1 else 0) 0 1
  have h₁ : ∀ x, aux_sym_5662 false x ᵥ* B = aux_sym_5662 false x := fun x => by
    funext t
    rcases t with (_ | _) | j | p <;> simp [B, vecMul, dotProduct, aux_sym_5662, one_apply]
  have h₂ : ∀ x, aux_sym_5662 true (α + x) ᵥ* B = aux_sym_5662 true x := fun x => by
    funext t
    rcases t with (e | j) | p
    · cases e <;> simp [B, vecMul, dotProduct, aux_sym_5662]
    · simp [B, vecMul, dotProduct, aux_sym_5662, one_apply]
    · simp [B, vecMul, dotProduct, aux_sym_5662, one_apply, mul_sub]
      ring
  refine ⟨complexExpDef_7 (-(α ⬝ᵥ matrixComplexDef_131 Ω a) - 2 * (α ⬝ᵥ z)), B, ne_zero_of_complex_lem_14 _, ⟨_, _, _, _, rfl, by
    simp, by simp⟩,
    fun b => ⟨funext fun t => ?_, funext fun t => ?_⟩⟩
  · simp only [sum_of_matrix_complex_lem_2 h, h₁, matrixComplexSumDef_10]
  · rw [Pi.smul_apply, sum_of_matrix_complex_lem_2 h, smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    have e₁ : aux_sym_4232 (a + b) l = α + aux_sym_4232 b l :=
      funext fun i => by simp [aux_sym_4232, complexDef_592, α]; ring
    have e₂ : complexExpDef_7 (2 * (aux_sym_4232 b l ⬝ᵥ (z + matrixComplexDef_131 Ω a))) = complexExpDef_7
      (-(α ⬝ᵥ matrixComplexDef_131 Ω a) - 2 * (α ⬝ᵥ z)) *
        complexExpDef_7 (2 * ((α + aux_sym_4232 b l) ⬝ᵥ z)) * (complexExpDef_7 (α ⬝ᵥ matrixComplexDef_131 Ω a) * complexExpDef_7
          (2 * (aux_sym_4232 b l ⬝ᵥ matrixComplexDef_131 Ω a))) := by
      simp only [← eq_of_complex_lem_1045, add_dotProduct, dotProduct_add]
      congr 1
      ring
    rw [e₁, h₂, e₂]
    linear_combination (-(aux_sym_5662 true (aux_sym_4232 b l) t * complexExpDef_7 (-(α ⬝ᵥ matrixComplexDef_131 Ω a) - 2 *
      (α ⬝ᵥ z)) *
      complexExpDef_7 (2 * ((α + aux_sym_4232 b l) ⬝ᵥ z)))) * aux_lem_29864 h.1 b a l

theorem AuxNs393.AuxNs4634.exists_of_matrix_complex_lem_10 {W : Matrix (Fin g) (Fin g) ℂ} {T : AuxNs393 (Fin g)} {κ : ℂ}
    (h : T.AuxNs4634 Ω W κ) (h_step_54887 : AuxNs628 Ω) (hW : AuxNs628 W) :
      ∃ B, AuxNs6727 κ B ∧ ∀ e c, matrixComplexSumDef_10 e Ω 0 c =
      (κ * complexExpDef_7 (auxDef_850 (aux_decl_185 2 T.aux_sym_8482) (T.map c))) • matrixComplexSumDef_10 e W 0
        (T.map c + aux_decl_185 2 T.aux_sym_8482) ᵥ* B := by
  obtain ⟨A, hA, hper⟩ := h.2.1
  obtain ⟨Z, aux_sym_5944, hq⟩ := matrix_det_eq_lem_72 A
  choose δ hδ using h.sum_eq_lem_465 h_step_54887 hW hper
  refine ⟨_, ⟨0, A, of fun r p => r.elim (fun _ => δ p.1.1 p.1.2) fun _ => 0, Z, rfl, hA, ?_⟩,
    fun e c => funext fun t => ?_⟩
  · rw [aux_sym_5944, pow_right_comm, hA, pow_mul]
  have null : ∀ {U : Matrix (Fin g) (Fin g) ℂ}, AuxNs628 U → ∀ b, ∑' l,
    term U b l = matrixComplexDef_110 U b := fun hU b => by
    simp [← aux_eq_lem_12859 hU.1, sum_eq_of_option_lem_3]
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e' | j) | p
  · cases e <;> cases e' <;>
      simp [vecMul, dotProduct, matrixComplexSumDef_10, aux_sym_5662, aux_eq_lem_15405, null h_step_54887, null hW, h.2.2 c,
        aux_decl_655, mul_assoc]
  · cases e
    · simp [vecMul, dotProduct, matrixComplexSumDef_10, aux_sym_5662]
    · simpa [vecMul, dotProduct, matrixComplexSumDef_10, aux_sym_5662, aux_eq_lem_15405,
        sum_eq_of_option_lem_3] using h.sum_lem_22 h_step_54887 hW hper c j
  · have s₁ := (norm_prod_of_list_lem hW.2 (T.map c + aux_decl_185 2 T.aux_sym_8482) []).of_norm.mul_left
      (δ p.1.1 p.1.2)
    have s₂ := summable_sum (s := Finset.univ) fun (q : auxDef_8359 g) _ =>
      (norm_prod_of_list_lem hW.2 (T.map c + aux_decl_185 2 T.aux_sym_8482) [q.1.1, q.1.2]).of_norm.mul_left
        (Z q p)
    have e₁ := hδ p.1.1 p.1.2 c _ rfl
    rw [← null hW, mul_comm _ (δ _ _), ← tsum_mul_left, ← Summable.tsum_add (by simpa using s₁)
      (s₂.congr fun l => by
        rw [hq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun q _ => by
          simp only [List.map, List.prod_cons, List.prod_nil]; ring)] at e₁
    rw [sum_of_matrix_complex_lem_2 hW]
    simp only [matrixComplexSumDef_10, aux_sym_5662, dotProduct_zero, mul_zero, aux_eq_lem_15405, one_mul, e₁,
      ← add_mul, hq]
    congr 1
    refine tsum_congr fun l => ?_
    cases e <;> simp [vecMul, dotProduct, aux_sym_5662]

end AuxNs4304

end
