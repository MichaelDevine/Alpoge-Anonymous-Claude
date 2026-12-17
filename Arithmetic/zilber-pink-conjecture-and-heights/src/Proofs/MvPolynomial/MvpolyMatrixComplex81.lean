import Proofs.MvPolynomial.MvpolyMatrixDetLe46

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.AuxNs399
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671.S MvPolynomial
open AuxNs1671 hiding aux_sym_6119
open aux_sym_9078 (aux_sym_3628 aux_sym_6119 aux_sym_6975 aux_sym_5808 aux_sym_9136 AuxNs5727 aux_sym_1465)
open aux_sym_2832 (co aux_sym_10858 aux_sym_9323 aux_sym_358 aux_sym_3063 aux_sym_6554)
open aux_sym_3620 (E Le aux_sym_6058 aux_sym_302 aux_sym_10407 aux_sym_8093)
open aux_sym_4729.B
variable {g M R : ℕ} {𝒯 : Finset (Finset (aux_sym_6119 g M))}

theorem aux_decl_90 (a : AuxStruct182) (go : AuxNs893.auxDef_9242) (mu : cardDef_82) : auxDef_1705 := fun g M r R lv aux_sym_8806 => by
  classical
  have G := go g M (lv.mono (by norm_num) le_rfl)
  have l := G.good.aux_sym_5190
  have H : aux_sym_2832.aux_sym_220.AuxNs165 := ⟨a.G.f.fld_1768, a.G.f.fld_1605, a.l.aux_sym_1008, a.l.fld_164, a.l.fld_558, a.l.aux_sym_8447⟩
  have aux_sym_9404 := a.b.aux_sym_9596 g r M _ _ G.good
  have c0 := fun (T : aux_sym_3628 (g + r)) t => aux_sym_2832.aux_sym_220.aux_eq_lem_8891 (M := M) a.b.hB1 (T := T) t
  have m : M ≤ R := (aux_sym_3620.aux_le_lem_6896 95 M).trans aux_sym_8806.1
  have h_step_33566 : aux_sym_6058 R := lv.aux_decl_868.mono m
  have g1 : g ≤ R := le_self_add.trans aux_sym_8806.2
  have r1 : r ≤ R := le_add_self.trans aux_sym_8806.2
  have M0 := lv.1
  have d0 : ∀ T ∈ aux_sym_10858 g r, 0 < aux_sym_5730 T := fun T t => t.2.2.det_pos
  refine ⟨_, aux_sym_10407 h_step_33566 (aux_sym_2622 g1 m).mono, ⟨by positivity, fun β h => ?_⟩, ?_, fun T₁ t₁ => ?_, fun T₁ t₁ => ?_⟩
  · obtain ⟨aux_sym_6129, p⟩ := (aux_sym_9404.mem β).1 h
    obtain ⟨γ₀, b, c, d⟩ := H.aux_decl_456 aux_sym_6129
    have k : ∀ T ∈ aux_sym_10858 g r, ∀ s : ℂ, co M (aux_sym_9078.aux_sym_47 β.1 T) = s • co M T → aux_sym_9136 M (aux_sym_9078.aux_sym_47 γ₀.1 (aux_sym_358 T)) = s • aux_sym_9136 M (aux_sym_358 T) :=
      fun T t s hs => funext fun x => by rw [← H.aux_eq_lem_10667 d t, ← c0 _ (H.aux_sym_7798 aux_sym_6129 t), hs, Pi.smul_apply, c0 T t]; rfl
    refine ⟨aux_sym_6129, fun T t => (p T t).imp fun s u => ⟨u.2, ?_⟩⟩
    rw [(H.aux_sym_9946 g r).2.2.1 β aux_sym_6129, H.aux_eq_lem_10275 d]
    refine (mu g M _ l).1 γ₀ s _ t.2 (((H.a2 g M _ l).1 γ₀).2 fun τ hτ => ?_) (k T t s u.2)
    obtain ⟨s, x, y⟩ := p _ (H.aux_sym_208 hτ 0 isSymm_zero)
    have := k _ (H.aux_sym_208 hτ 0 isSymm_zero) s y
    rw [H.aux_eq_lem_6941 hτ 0 isSymm_zero] at this
    exact ⟨s, x, this⟩
  · obtain ⟨C, _, _, _, p, -, -, -, s⟩ := aux_decl_373 l
    exact ⟨C, fun T t => (s _ t.2).1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (congrArg _ (c0 T t i)).ge.trans (norm_le_pi_norm _ _)) 4) (d0 T t).le) p)⟩
  · obtain ⟨⟨U, hU, u⟩, w⟩ := aux_sym_9404.off T₁ t₁
    choose c hc using w
    have aux_sym_8744 := aux_sym_2832.B.aux_sym_190.aux_lem_10573 (r := r) ⟨a.G.f.fld_1768, a.G.f.fld_1605, a.G.f.fld_268, a.l.aux_sym_1008, a.l.fld_164, a.l.fld_558, a.l.aux_sym_8447, a.b.aux_sym_5275, a.b.hB1,
      a.b.fld_2458⟩ G
    have cd := G.good.base.card U hU
    obtain ⟨aux_sym_3759, aux_sym_10678⟩ := aux_ne_zero_lem_41 g1 aux_sym_8806.1
    generalize aux_sym_2832.aux_sym_1874.aux_sym_3824 g (E 95 M) = N at aux_sym_8744 aux_sym_3759 aux_sym_10678
    refine ⟨(4 ^ g + Fintype.card (aux_sym_6554 r)) * N, aux_sym_10407 h_step_33566 (.mul (.add (.pow .aux_sym_373 (.aux_decl_256 g1)) (.aux_sym_224 (b := r * r + 1) ?_
      (.add (.mul (.aux_decl_256 r1) (.aux_decl_256 r1)) .aux_sym_373))) aux_sym_10678.mono), ((∏ x ∈ U, X (none, x)) * ∏ o, X (o, c o)) ^ N, .pow (.mul ?_ ?_) N, ?_,
      2 ^ N, fun T t i j => ?_⟩
    · rw [Fintype.card_option]
      exact Nat.succ_le_succ ((Fintype.card_subtype_le _).trans_eq (by simp))
    · simpa [cd] using IsHomogeneous.prod U _ (fun _ => 1) fun x _ => isHomogeneous_X ℂ ((none, x) : aux_sym_3063 g r M)
    · simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun o _ => isHomogeneous_X ℂ ((o, c o) : aux_sym_3063 g r M)
    · simpa only [map_pow, map_mul, map_prod, eval_X] using pow_ne_zero N (mul_ne_zero u (Finset.prod_ne_zero_iff.2 fun o _ => hc o))
    simp only [map_pow, map_mul, map_prod, eval_X, norm_pow, norm_mul]
    rw [norm_prod Finset.univ]
    have p1 : ‖∏ x ∈ U, co M T (none, x)‖ ≤ ‖co M T‖ ^ 4 ^ g := by
      rw [norm_prod, ← cd, ← Finset.prod_const]
      gcongr
      exact norm_le_pi_norm _ _
    have p0 := norm_nonneg (∏ x ∈ U, co M T (none, x))
    replace aux_sym_8744 := fun Y y k k' => aux_sym_8744 T t U hU Y y k k' i j
    generalize ‖∏ x ∈ U, co M T (none, x)‖ = p at *
    by_cases z : p * ∏ o, ‖co M T (o, c o)‖ = 0
    · rw [z, zero_pow aux_sym_3759, mul_zero]; positivity
    replace p0 := p0.lt_of_ne' (left_ne_zero_of_mul z)
    have z0 := fun o => (norm_nonneg _).lt_of_ne' (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul z) o (Finset.mem_univ o))
    have A := (one_le_div p0).2 p1
    have B := fun o => (one_le_div (z0 o)).2 (norm_le_pi_norm (co M T) (o, c o))
    have aux_sym_10729 := prod_le_of_finset_lem_13 Finset.univ B
    have y2 : 2 ≤ 2 * (‖co M T‖ ^ 4 ^ g / p) * ∏ o, ‖co M T‖ / ‖co M T (o, c o)‖ := by nlinarith
    refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (aux_sym_8744 _ y2 ((div_le_iff₀ p0).1 (by nlinarith)) fun o =>
      ((div_le_iff₀ (z0 o)).1 ?_).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun c => co M T (o, c)) _) (by linarith))))
      (by positivity)).trans_eq ?_
    · refine le_trans ?_ (le_mul_of_one_le_left (by linarith) (by linarith))
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ o)]
      exact le_mul_of_one_le_right (by linarith [B o]) (prod_le_of_finset_lem_13 _ B)
    · rw [Real.exp_nat_mul, Real.exp_log (by linarith), ← mul_pow, pow_mul, ← mul_pow, mul_mul_mul_comm, ← Finset.prod_mul_distrib,
        mul_assoc 2, div_mul_cancel₀ _ p0.ne', Finset.prod_congr rfl fun o _ => div_mul_cancel₀ _ (z0 o).ne', Finset.prod_const, pow_add,
        mul_assoc, Finset.card_univ]
  · obtain ⟨⟨U, hU, u⟩, -⟩ := aux_sym_9404.off T₁ t₁
    have cd := G.good.base.card U hU
    refine ⟨U, cd.trans_le (aux_sym_10407 h_step_33566 (.pow .aux_sym_373 (.aux_decl_256 g1))), u, fun k A => ?_⟩
    obtain ⟨K, hK⟩ := aux_sym_722 l hU k
    choose C C0 hC using fun x => (aux_sym_2832.aux_sym_220.aux_lem_5727 H a.b.hB1 G.good aux_sym_9404 x).aux_sym_2926
    obtain ⟨K', aux_sym_5270, aux_sym_5336⟩ : ∃ K' : ℝ, 0 ≤ K' ∧ ∀ x, C x * Real.exp (2 * Real.pi * (∑ i, ∑ j, |(aux_sym_2832.aux_sym_220.aux_sym_255 x.1 i j : ℝ)|) * A) ≤ K' :=
      have := fun x (_ : x ∈ Finset.univ) => mul_nonneg (C0 x) (Real.exp_pos (2 * Real.pi * (∑ i, ∑ j, |(aux_sym_2832.aux_sym_220.aux_sym_255 x.1 i j : ℝ)|) * A)).le
      ⟨_, Finset.sum_nonneg this, fun x => Finset.single_le_sum this (Finset.mem_univ x)⟩
    refine ⟨(K' ^ k) ^ 4 * K, fun T t b => le_trans ?_ (mul_le_mul_of_nonneg_left (hK _ t.2) (by positivity))⟩
    have : ‖co M T‖ ≤ K' * ‖aux_sym_9136 M (aux_sym_358 T)‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => (hC x T t).trans (by
      rw [pow_one, mul_right_comm]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (aux_sym_2832.aux_sym_220.norm_exp_le_lem_43 _ _ b) (C0 x)).trans (aux_sym_5336 x)) (norm_nonneg _))
    rw [← mul_assoc, ← mul_pow, mul_left_comm, ← mul_pow, cd]
    simp only [c0 T t]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) this _) (norm_nonneg _)) 4) (pow_pos (d0 T t) _).le

end AuxNs5875.AuxNs399
