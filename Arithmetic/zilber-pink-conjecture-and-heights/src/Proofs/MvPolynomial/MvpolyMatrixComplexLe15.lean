import Proofs.MvPolynomial.MvpolyMatrixComplexLe8
import Proofs.MvPolynomial.MvpolyMatrixSubgroup26
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_6091
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14)
open MvPolynomial (eval)

theorem norm_exp_le_of_complex_lem_6 {d : Type} [Fintype d] {Z : ℝ} {w : d → ℂ} (h : complexExpDef_3 Z w) : ‖w‖ ≤ Real.exp Z := by
  obtain ⟨q, a, hq, -, ha⟩ := h
  refine (pi_norm_le_iff_of_nonneg (Real.exp_pos Z).le).2 fun i => ?_
  rw [(ha i).2, norm_div, Complex.norm_intCast, Complex.norm_natCast]
  exact (div_le_self (abs_nonneg _) (by exact_mod_cast hq)).trans (ha i).1
theorem aux_lem_32701 {d : Type} {Z Z' : ℝ} {w : d → ℂ} (h : complexExpDef_3 Z w) (aux_sym_5944 : Z ≤ Z') : complexExpDef_3 Z' w := by
  obtain ⟨q, a, hq, h1, ha⟩ := h
  have := Real.exp_le_exp.2 aux_sym_5944
  exact ⟨q, a, hq, h1.trans this, fun i => ⟨(ha i).1.trans this, (ha i).2⟩⟩
theorem aux_lem_1349 (u : ℂ) : ‖ex u‖ = Real.exp (-(2 * Real.pi * u.im)) := by
  rw [ex, Complex.norm_exp]; simp

theorem aux_sym_7003 (h_step_14905 : aux_sym_5475.complexAnalyticDef_5) (aux_sym_3181 : aux_sym_5475.auxDef_1825) (aux_sym_10084 : aux_sym_5475.mvpolySubgroupComplexDef_12) (aux_sym_7749 : aux_sym_5475.mvpolySubgroupComplexDef_14) (uniq : mvpolySubgroupComplexDef_8) (aux_sym_7063 : auxDef_13956)
    (move : auxDef_899) (two : aux_sym_7009) (aux_sym_10448 : aux_sym_5618) (h_step_25615 : mvpolyComplexEvalDef_7) (h_step_23970 : mvpolyComplexDistDef_7) (h_step_14660 : mvpolyComplexEventuallyDef_9) (aux_sym_2090 : distNormDef) (aux_sym_2347 : aux_sym_2883) (ch : aux_sym_8136)
    (ind : auxDef_3543) (bp : aux_sym_4503) : mvpolySubgroupSubmonoidDef := by
  classical
  obtain ⟨c₁, bp⟩ := bp
  obtain ⟨C, short⟩ := mvpoly_subgroup_eq_zero_lem h_step_14905 aux_sym_10084 uniq aux_sym_7063 move two aux_sym_10448 ch
  obtain ⟨c, hc⟩ := aux_le_lem_7719 c₁ C 0
  refine ⟨c, fun G G' d e _ _ X h S Γ f π hX aux_sym_2965 hz hS hcon hO hf => ?_⟩
  obtain ⟨n1, -⟩ := hc X hX
  obtain ⟨r, ε, a, o, D, hr, hε, aux_sym_8036, hD, ho, hfin, hnon, hcard, hsep, aux_sym_8683⟩ :=
    bp d h X hX aux_sym_2965 (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := aux_sym_8036 a (mem_ball_self hε) I aux_mem_lem_199
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have h_step_40752 : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  have h_step_35208 : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have aux_sym_2909 : 0 ≤ (C : ℝ) * (X ^ (c₁ + 1)) ^ 3 := by positivity
  generalize X ^ (c₁ + 1) = Y at hXY h_step_40752 h_step_35208 aux_sym_2909 n1
  generalize X ^ c = W at n1 hf ⊢
  have nb : ‖aux_sym_7026 r a I‖ ≤ Real.exp Y := by
    have := norm_exp_le_of_complex_lem_6 (aux_sym_8683 0 1 one_pos zero_le_one)
    simp only [Nat.cast_zero, zero_div, zero_smul, add_zero, Nat.cast_one, Real.log_one] at this
    exact this.trans (Real.exp_le_exp.2 h_step_40752)
  have no : ‖o‖ ≤ 2 * Real.exp Y := by
    have := norm_exp_le_of_complex_lem_6 (aux_sym_8683 1 1 one_pos le_rfl)
    simp only [Nat.cast_one, div_one, one_smul, add_zero, Real.log_one] at this
    have a1 := norm_sub_le (aux_sym_7026 r a I + o) (aux_sym_7026 r a I)
    rw [add_sub_cancel_left] at a1
    linarith [Real.exp_le_exp.2 h_step_40752]
  have aux_sym_2778 : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  have y2 : 1 ≤ Real.exp (C * Y ^ 3) := Real.one_le_exp aux_sym_2909
  have h_step_28263 : 3 * (Real.exp (C * Y ^ 3) * Real.exp Y) ≤ Real.exp W := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show 2 + (C * Y ^ 3 + Y) ≤ W by linarith))
    rw [Real.exp_add, Real.exp_add]
    gcongr
    linarith [Real.add_one_le_exp 2]
  have aux_sym_9215 : Real.exp Y ≤ Real.exp (C * Y ^ 3) * Real.exp Y := le_mul_of_one_le_left (by linarith) y2
  have h_step_20990 : ‖aux_sym_7026 r a I‖ + 1 ≤ Real.exp W := by linarith
  obtain ⟨σ, a₀, k, h_step_6258, hc0, hR, hk, h_step_16590, h_step_39849, hgen, hrep⟩ := short _ _ _ e _ S Γ _ o _ Y _ f π hS hf
    (by nlinarith [mul_le_mul_of_nonneg_left no (zero_le_one.trans y2)]) hfin hnon hsep
    (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg h_step_40752))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (aux_sym_3181 _ _ e _ S Γ hS hcon.nonempty _ hb)
    (of_mvpoly_complex_lem_59 h_step_14905 hS aux_sym_10084 h_step_25615 h_step_23970 h_step_14660 hcon.isPreconnected hD ho)
  have h_step_10441 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have aux_sym_9068 := (exp_le_lem_339 k 0 W (by linarith) (by simp; linarith)).1
  have h₀ : a₀.β 0 ∈ aux_sym_7103 G' := h_step_6258.2.2 (by rw [hc0]; exact mem_ball_self h_step_6258.1)
  obtain ⟨ε', hε', h_step_42453⟩ := aux_sym_5040 h_step_14905 hS aux_sym_2090 hf hb h_step_20990
  obtain ⟨y, hy, hind⟩ := ind d a (min ε (min ε' 1)) (lt_min hε (lt_min hε' one_pos))
  have h_step_26692 := aux_sym_8036 y (ball_subset_ball (min_le_left _ _) hy)
  have hya : dist y a < min ε' 1 := lt_of_lt_of_le hy (min_le_right _ _)
  have hyb : aux_sym_7026 r y I ∈ ball (aux_sym_7026 r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hya (min_le_left _ _))
  have h_step_45986 : ∀ u ∈ AuxNs14, ‖aux_sym_7026 r y u‖ ≤ Real.exp W := by
    intro u hu
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos W).le).2 ?_
    rintro (_ | i)
    · have a1 : ‖(r : ℂ) * ex I‖ ≤ Real.exp Y := (norm_le_pi_norm (aux_sym_7026 r a I) none).trans nb
      show ‖(r : ℂ) * ex u‖ ≤ _
      rw [norm_mul, aux_lem_1349, Complex.norm_real, Real.norm_of_nonneg hr.le] at a1 ⊢
      have hu' : 0 < u.im := hu
      have a2 : Real.exp (-(2 * Real.pi * u.im)) ≤ Real.exp (-(2 * Real.pi * I.im)) * Real.exp 8 := by
        rw [← Real.exp_add, I_im]
        exact Real.exp_le_exp.2 (by nlinarith [Real.pi_le_four, Real.pi_pos])
      calc _ ≤ r * (Real.exp (-(2 * Real.pi * I.im)) * Real.exp 8) := by gcongr
        _ ≤ Real.exp Y * Real.exp 8 := by rw [← mul_assoc]; gcongr
        _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    · have a1 : ‖a i‖ ≤ ‖aux_sym_7026 r a I‖ := norm_le_pi_norm (aux_sym_7026 r a I) (some i)
      have a2 := (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hya (min_le_right _ _))
      rw [dist_eq_norm] at a2
      show ‖y i‖ ≤ _
      linarith [norm_sub_norm_le (y i) (a i)]
  obtain ⟨h_step_16030, h_step_42392⟩ := aux_sym_2103 h_step_14905 aux_sym_7749 uniq hS hO h_step_26692
  obtain ⟨T₀, hT₀, hTS, h_step_44808⟩ := hO (aux_sym_7026 r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, AuxNs364 S r y β ∧ β I = aux_sym_5466 γ (T₀.equivFin.symm i).1 ∧
      ∀ (G'' : ℕ) (F : complexDef_360 G' → complexDef_360 G''), AnalyticOnNhd ℂ F (aux_sym_7103 G') → Set.MapsTo F (aux_sym_7103 G') (aux_sym_7103 G'') →
        Eqv (Real.exp W) (sym (F (a₀.β 0))) (sym (F (f (β I).1))) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', hq', aux_sym_7858⟩ := h_step_42453 _ hyb _ hq
    obtain ⟨γ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := h_step_16030 I aux_mem_lem_199 _ (hS.aux_sym_940 γ.1 γ.2 _ hq)
    refine ⟨β, γ.1, γ.2, hβ, e1, fun G'' F hF hF' => ?_⟩
    obtain ⟨_, -, E2⟩ := aux_sym_2347 G''
    have m1 : f (aux_sym_5466 γ.1 q').1 ∈ aux_sym_7103 G' :=
      hf.mem (aux_sym_7026 r a I, aux_sym_5466 γ.1 q') (hS.aux_sym_940 γ.1 γ.2 _ hq') (show ‖aux_sym_7026 r a I‖ ≤ _ by linarith)
    have aux_sym_1112 : f (β I).1 ∈ aux_sym_7103 G' := hf.mem _ (hβ.2 I aux_mem_lem_199) (h_step_45986 I aux_mem_lem_199)
    obtain ⟨aux_sym_9003, aux_sym_6212⟩ := ((ch _ k a₀ h_step_6258).1 a' hst).2.2 G'' F hF hF'
    have e2 : Eqv (2 ^ k) (sym (F (a₀.β a₀.c))) (sym (F (a'.β a'.c))) := ((ch _ k _ aux_sym_9003).1 _ aux_sym_6212).2.1
    have aux_sym_8197 : f (aux_sym_5466 γ.1 q').1 = auxDef_2809 (π γ) (f q'.1) := hf.aux_sym_2144 γ (aux_sym_7026 r a I, q') hq'
    rw [hc0, e0, ← aux_sym_8197] at e2
    have aux_sym_755 := aux_sym_7858 γ.1 γ.2 G'' F hF hF'
    rw [← e1] at aux_sym_755
    have aux_sym_6595 := (((E2 _ (hF' h₀)).2.2.2 _ (hF' m1)).2 _ h_step_10441 e2).2.2.1 3 _ zero_le_three aux_sym_755
    exact (((E2 _ (hF' h₀)).2.2.2 _ (hF' aux_sym_1112)).2 _ (by linarith) aux_sym_6595).2.1 _ aux_sym_9068
  choose β γ hγ hβ h_step_45110 h_step_8540 using h1
  have h2 := fun i => (h_step_42392 _ (hβ i)).2
  choose aux_sym_5201 T hT hp0 hpX hper using h2
  refine ⟨r, y, T₀.card, β, aux_sym_5201, fun i => ⟨T i, hT i⟩, _, _, o, σ, a₀, k,
    ⟨hind, hr, h_step_26692, hT₀, hβ, fun β' hβ' => ?_, h_step_16030, fun i => ⟨hp0 i, hpX i, hper i⟩⟩, h_step_45986, by linarith, h_step_6258, hc0,
    le_trans (Real.exp_le_exp.2 (by linarith)) hR, h_step_16590, h_step_39849,
    fun m Q hQ hm => aux_lem_32701 (aux_sym_8683 m Q hQ hm) (by linarith), hgen, by linarith, fun _ h => h, h_step_8540⟩
  have hq := hβ'.2 I aux_mem_lem_199
  obtain ⟨δ, hδ, hmem⟩ := h_step_44808 _ hq
  refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
    (h_step_42392 _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
  rw [h_step_45110, Equiv.symm_apply_apply, ← eq_of_complex_lem_116 h_step_14905 hS _ hδ hq, eq_of_complex_lem_419 h_step_14905 hS (Γ.mul_mem (hγ _) hδ) hq]

end aux_sym_2832.aux_sym_7288
