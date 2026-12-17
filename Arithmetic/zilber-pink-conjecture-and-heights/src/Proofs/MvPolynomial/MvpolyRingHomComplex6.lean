import Proofs.MvPolynomial.MvpolyPolyMatrix

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091
open Metric

namespace MvpolyRingHomNs2

variable {d : Type}

def aux_sym_4713 (m : Option d →₀ ℕ) : d →₀ ℕ := Finsupp.comapDomain some m (Option.some_injective d).injOn

theorem eq_of_option_lem_64 (m : Option d →₀ ℕ) (i : d) : aux_sym_4713 m i = m (some i) := by
  simp [aux_sym_4713, Finsupp.comapDomain_apply]

theorem mvpoly_complex_eq_lem_18 [Fintype d] (p : MvPolynomial d ℤ) (x : d → ℂ) :
    MvPolynomial.eval x (mvpolyComplexDef_27 p) = ∑ m ∈ p.support, ((p.coeff m : ℤ) : ℂ) * ∏ i, x i ^ m i := by
  rw [mvpolyComplexDef_27, MvPolynomial.eval_eq', MvPolynomial.support_map_of_injective _ (RingHom.injective_int _)]
  simp [MvPolynomial.coeff_map]

theorem mvpoly_complex_eq_lem_6 [Fintype d] (p : MvPolynomial d ℤ) (a : d → ℤ) :
    MvPolynomial.eval (fun i => (a i : ℂ)) (mvpolyComplexDef_27 p) = ((MvPolynomial.eval a p : ℤ) : ℂ) := by
  rw [mvpoly_complex_eq_lem_18, MvPolynomial.eval_eq']
  push_cast
  rfl

theorem aux_sym_7229 [Fintype d] (h : MvPolynomial (Option d) ℤ) (X : ℝ) (hX : 2 ≤ X) (hS : AuxNs32 X h) (h0 : h ≠ 0) :
    ∃ (a : d → ℤ) (ε : ℝ), 0 < ε ∧ (∀ i, |(a i : ℝ)| ≤ X) ∧ ∀ y ∈ ball (fun i => (a i : ℂ)) ε, ∀ z : ℂ, z ≠ 0 →
      ‖z‖ ≤ Real.exp (-X ^ 3) → MvPolynomial.eval (fun i => Option.elim i z y) (mvpolyComplexDef_27 h) ≠ 0 := by
  classical
  obtain ⟨aux_sym_8921, hsum⟩ := hS
  set S := h.support with h_step_38171
  have hSn : S.Nonempty := Finset.nonempty_iff_ne_empty.2 (fun e => h0 (MvPolynomial.support_eq_empty.1 e))
  set aux_sym_5270 := S.inf' hSn (fun m => m none) with aux_sym_6142
  obtain ⟨m0, h_step_42575, hm0⟩ := Finset.exists_mem_eq_inf' hSn (fun m => m none)
  set S0 := S.filter (fun m => m none = aux_sym_5270) with hS0
  have h_step_11168 : m0 ∈ S0 := Finset.mem_filter.2 ⟨h_step_42575, hm0.symm⟩
  set J : MvPolynomial d ℤ := ∑ m ∈ S0, MvPolynomial.monomial (aux_sym_4713 m) (h.coeff m) with aux_sym_5952
  have h_step_25388 : ∀ m ∈ S0, ∀ m' ∈ S0, aux_sym_4713 m = aux_sym_4713 m' → m = m' := by
    intro m hm m' hm' e
    ext i
    cases i with
    | none => rw [(Finset.mem_filter.1 hm).2, (Finset.mem_filter.1 hm').2]
    | some i =>
      have := DFunLike.congr_fun e i
      rwa [eq_of_option_lem_64, eq_of_option_lem_64] at this
  have h_step_21458 : J.coeff (aux_sym_4713 m0) = h.coeff m0 := by
    rw [aux_sym_5952, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single m0]
    · simp
    · intro m hm aux_sym_8036
      rw [if_neg]
      intro e
      exact aux_sym_8036 (h_step_25388 m hm m0 h_step_11168 e)
    · intro hn
      exact absurd h_step_11168 hn
  have h_step_35628 : J ≠ 0 := by
    intro e
    have k := h_step_21458
    rw [e, MvPolynomial.coeff_zero] at k
    exact (MvPolynomial.mem_support_iff.1 h_step_42575) k.symm
  set N := ⌊X⌋₊ with hN
  have h_step_27621 : h.totalDegree ≤ N := Nat.le_floor aux_sym_8921
  have h_step_14490 : ∀ m ∈ S, ∑ i : d, m (some i) ≤ N := by
    intro m hm
    have k := MvPolynomial.le_totalDegree hm
    have aux_sym_5555 : ∑ i : d, m (some i) ≤ m.sum fun _ e => e := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_option]
      omega
    exact aux_sym_5555.trans ((le_of_eq_of_le (by rfl) k).trans h_step_27621)
  have h_step_53473 : ∀ i, J.degreeOf i < ((Finset.range (N + 1)).image (Nat.cast : ℕ → ℤ)).card := by
    intro i
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range, Nat.lt_succ_iff]
    rw [MvPolynomial.degreeOf_le_iff]
    intro s hs
    have aux_sym_4074 := MvPolynomial.support_sum hs
    rw [Finset.mem_biUnion] at aux_sym_4074
    obtain ⟨m, hm, aux_sym_4595⟩ := aux_sym_4074
    have := MvPolynomial.support_monomial_subset aux_sym_4595
    rw [Finset.mem_singleton] at this
    subst this
    rw [eq_of_option_lem_64]
    have k := h_step_14490 m (Finset.mem_filter.1 hm).1
    exact (Finset.single_le_sum (f := fun i : d => m (some i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans k
  obtain ⟨a, ha, h_step_6214⟩ : ∃ a : d → ℤ, (∀ i, a i ∈ (Finset.range (N + 1)).image (Nat.cast : ℕ → ℤ)) ∧
      MvPolynomial.eval a J ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact h_step_35628 (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset J _ h_step_53473 hc)
  have h_step_51493 : ∀ i, |(a i : ℝ)| ≤ X := by
    intro i
    obtain ⟨n, hn, e⟩ := Finset.mem_image.1 (ha i)
    rw [← e, Finset.mem_range] at *
    have : (n : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 hn
    push_cast
    rw [abs_of_nonneg (by positivity)]
    exact this.trans (Nat.floor_le (by linarith))
  set aux_sym_905 : d → ℂ := fun i => (a i : ℂ) with aux_sym_10452
  have h_step_16089 : 1 ≤ ‖MvPolynomial.eval aux_sym_905 (mvpolyComplexDef_27 J)‖ := by
    rw [aux_sym_10452, mvpoly_complex_eq_lem_6, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs h_step_6214
  have hcont : Continuous fun y : d → ℂ => MvPolynomial.eval y (mvpolyComplexDef_27 J) := MvPolynomial.continuous_eval _
  obtain ⟨δ, hδ, aux_sym_5513⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := aux_sym_905)) (1 / 2) (by norm_num)
  refine ⟨a, min δ 1, lt_min hδ one_pos, h_step_51493, fun y hy z h_step_18726 hz => ?_⟩
  have h_step_9283 : dist y aux_sym_905 < δ := lt_of_lt_of_le hy (min_le_left _ _)
  have hy1 : dist y aux_sym_905 < 1 := lt_of_lt_of_le hy (min_le_right _ _)
  have h_step_51342 : 1 / 2 ≤ ‖MvPolynomial.eval y (mvpolyComplexDef_27 J)‖ := by
    have k := aux_sym_5513 h_step_9283
    rw [dist_eq_norm] at k
    have aux_sym_5555 := norm_sub_norm_le (MvPolynomial.eval aux_sym_905 (mvpolyComplexDef_27 J)) (MvPolynomial.eval y (mvpolyComplexDef_27 J))
    rw [norm_sub_rev] at aux_sym_5555
    linarith
  have hyb : ∀ i, ‖y i‖ ≤ Real.exp X := by
    intro i
    have aux_sym_5336 : ‖y i - aux_sym_905 i‖ < 1 := lt_of_le_of_lt (norm_le_pi_norm (y - aux_sym_905) i) (by rwa [← dist_eq_norm])
    have aux_sym_5555 : ‖aux_sym_905 i‖ ≤ X := by
      rw [aux_sym_10452]
      simp only [Complex.norm_intCast]
      exact h_step_51493 i
    have aux_sym_3657 : ‖y i‖ ≤ ‖y i - aux_sym_905 i‖ + ‖aux_sym_905 i‖ := by
      have := norm_add_le (y i - aux_sym_905 i) (aux_sym_905 i)
      rwa [sub_add_cancel] at this
    have aux_sym_9236 := Real.add_one_le_exp X
    linarith
  have aux_sym_10234 : ‖z‖ ≤ 1 := hz.trans (by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ X ^ 3 := pow_nonneg (by linarith) 3
    linarith)
  set F : (Option d →₀ ℕ) → ℂ := fun m => ((h.coeff m : ℤ) : ℂ) * (z ^ m none * ∏ i, y i ^ m (some i)) with hF
  have aux_sym_4735 : MvPolynomial.eval (fun i => Option.elim i z y) (mvpolyComplexDef_27 h) = ∑ m ∈ S, F m := by
    rw [mvpoly_complex_eq_lem_18]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hF, Fintype.prod_option]
    simp
  have h_step_42711 : MvPolynomial.eval y (mvpolyComplexDef_27 J) = ∑ m ∈ S0, ((h.coeff m : ℤ) : ℂ) * ∏ i, y i ^ m (some i) := by
    rw [aux_sym_5952, mvpolyComplexDef_27, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.map_monomial, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [eq_of_option_lem_64]
  have hsplit := (Finset.sum_filter_add_sum_filter_not S (fun m => m none = aux_sym_5270) F).symm
  set T := ∑ m ∈ S.filter (fun m => ¬ m none = aux_sym_5270), F m with hT
  have hE : MvPolynomial.eval (fun i => Option.elim i z y) (mvpolyComplexDef_27 h) = z ^ aux_sym_5270 * MvPolynomial.eval y (mvpolyComplexDef_27 J) + T := by
    rw [aux_sym_4735, hsplit, h_step_42711, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [hF]
    rw [(Finset.mem_filter.1 hm).2]
    ring
  set B : ℝ := Real.exp X ^ N with hB
  have hB1 : 1 ≤ B := one_le_pow₀ (Real.one_le_exp (by linarith))
  have hT : ‖T‖ ≤ ‖z‖ ^ (aux_sym_5270 + 1) * B * Real.exp X := by
    rw [hT]
    refine (norm_sum_le _ _).trans ?_
    have k : ∀ m ∈ S.filter (fun m => ¬ m none = aux_sym_5270), ‖F m‖ ≤ |((h.coeff m : ℤ) : ℝ)| * (‖z‖ ^ (aux_sym_5270 + 1) * B) := by
      intro m hm
      obtain ⟨h_step_19773, aux_sym_8036⟩ := Finset.mem_filter.1 hm
      have aux_sym_1561 : aux_sym_5270 ≤ m none := Finset.inf'_le _ h_step_19773
      have hgt : aux_sym_5270 + 1 ≤ m none := by omega
      rw [hF, norm_mul, norm_mul, norm_pow, norm_prod, Complex.norm_intCast]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) aux_sym_10234 hgt) ?_ (by positivity) (by positivity)
      calc ∏ i, ‖y i ^ m (some i)‖ = ∏ i, ‖y i‖ ^ m (some i) := by simp [norm_pow]
        _ ≤ ∏ i, Real.exp X ^ m (some i) := by
          gcongr with i
          exact hyb i
        _ = Real.exp X ^ ∑ i, m (some i) := Finset.prod_pow_eq_pow_sum _ _ _
        _ ≤ B := pow_le_pow_right₀ (Real.one_le_exp (by linarith)) (h_step_14490 m h_step_19773)
    refine (Finset.sum_le_sum k).trans ?_
    rw [← Finset.sum_mul]
    have aux_sym_5555 : ∑ m ∈ S.filter (fun m => ¬ m none = aux_sym_5270), |((h.coeff m : ℤ) : ℝ)| ≤ Real.exp X :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)).trans hsum
    calc (∑ m ∈ S.filter (fun m => ¬ m none = aux_sym_5270), |((h.coeff m : ℤ) : ℝ)|) * (‖z‖ ^ (aux_sym_5270 + 1) * B)
        ≤ Real.exp X * (‖z‖ ^ (aux_sym_5270 + 1) * B) := mul_le_mul_of_nonneg_right aux_sym_5555 (by positivity)
      _ = ‖z‖ ^ (aux_sym_5270 + 1) * B * Real.exp X := by ring
  have h_step_41736 : ‖z‖ * B * Real.exp X < 1 / 2 := by
    have aux_sym_5336 : B ≤ Real.exp (X * X) := by
      rw [hB, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.2
      have : (N : ℝ) ≤ X := Nat.floor_le (by linarith)
      nlinarith
    have aux_sym_5555 : ‖z‖ * B * Real.exp X ≤ Real.exp (-X ^ 3) * Real.exp (X * X) * Real.exp X :=
      mul_le_mul_of_nonneg_right (mul_le_mul hz aux_sym_5336 (by positivity) (by positivity)) (by positivity)
    have aux_sym_3657 : Real.exp (-X ^ 3) * Real.exp (X * X) * Real.exp X ≤ Real.exp (-2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith [sq_nonneg X, mul_nonneg (by linarith : (0 : ℝ) ≤ X - 2) (by positivity : (0 : ℝ) ≤ X ^ 2 + X + 1)]
    have aux_sym_9236 : Real.exp (-2) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp (2 : ℝ)
      linarith
    linarith
  rw [hE]
  intro e
  have aux_sym_5336 : ‖z ^ aux_sym_5270 * MvPolynomial.eval y (mvpolyComplexDef_27 J)‖ = ‖T‖ := by
    rw [eq_neg_of_add_eq_zero_left e, norm_neg]
  rw [norm_mul, norm_pow] at aux_sym_5336
  have h_step_2415 : 0 < ‖z‖ ^ aux_sym_5270 := pow_pos (norm_pos_iff.2 h_step_18726) _
  have aux_sym_5555 : ‖z‖ ^ aux_sym_5270 * (1 / 2) ≤ ‖z‖ ^ aux_sym_5270 * ‖MvPolynomial.eval y (mvpolyComplexDef_27 J)‖ :=
    mul_le_mul_of_nonneg_left h_step_51342 h_step_2415.le
  have aux_sym_3657 : ‖z‖ ^ (aux_sym_5270 + 1) * B * Real.exp X = ‖z‖ ^ aux_sym_5270 * (‖z‖ * B * Real.exp X) := by ring
  have aux_sym_9236 : ‖z‖ ^ aux_sym_5270 * (‖z‖ * B * Real.exp X) < ‖z‖ ^ aux_sym_5270 * (1 / 2) := mul_lt_mul_of_pos_left h_step_41736 h_step_2415
  linarith


end MvpolyRingHomNs2

theorem aux_lem_25747 : mvpolyComplexDistDef_3 := fun d _ h X hX hS h0 => MvpolyRingHomNs2.aux_sym_7229 h X hX hS h0

end aux_sym_9078.aux_sym_6091
