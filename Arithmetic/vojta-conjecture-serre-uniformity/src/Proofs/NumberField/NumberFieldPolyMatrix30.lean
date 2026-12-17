module
public import Proofs.Matrix.MatrixDetTraceExists
public import Proofs.Matrix.MatrixDetRingHomEq18

@[expose] public section

open AuxNs3019 UpperHalfPlane Matrix Module Real
open scoped MatrixGroups Classical

namespace AuxNs3512.H
noncomputable section

variable {p : ℕ} [Fact p.Prime] {φ : matrixZmodDef_42 p}

theorem of_det_trace_lem {h : matrixZmodDef_42 p} {t : ZMod p} (tr : φ.trace = 0) (d : h.det ≠ 0) (e : h * φ = t • φ) : AuxStruct196 φ h := by
  have a : φ.adjugate = -φ := by
    rw [trace_fin_two] at tr
    simp [aux_sym_6188, adjugate_fin_two, eq_neg_of_add_eq_zero_left tr]
  have b := congrArg (adjugate · * h) e
  simp only [adjugate_mul_distrib, adjugate_smul, a, mul_assoc, adjugate_mul, Fintype.card_fin, mul_smul_one,
    smul_mul_assoc, neg_mul, smul_neg, neg_inj, Nat.add_one_sub_one, pow_one] at b
  exact ⟨t / h.det * t, by rw [mul_smul, ← b, smul_smul, div_mul_cancel₀ _ d, e]⟩

theorem eq_of_det_trace_lem {P Q Q' : aux_sym_2504} {σ σ' : ℂ ≃+* ℂ} {M M' : matrixZmodDef_42 p} {X X' : aux_sym_10380} (cm : auxDef_3070 P.τ) (n0 : φ ≠ 0)
    (tr : φ.trace = 0) (c : auxDef_1821 p P.τ) (r : AuxNs297 σ P Q p M) (r' : AuxNs297 σ' P Q' p M') (a : AuxNs369 X) (a' : AuxNs369 X')
    (b : aux_sym_9908 X P.τ Q.τ) (b' : aux_sym_9908 X' P.τ Q'.τ) (t : AuxNs414 φ (M⁻¹ * aux_sym_27 p X) X.det)
    (t' : AuxNs414 φ (M'⁻¹ * aux_sym_27 p X') X'.det) (e : X'.det = X.det) :
    aux_sym_10519 Q'.τ = aux_sym_10519 Q.τ ∧ (Q'.c₄ = Q.c₄ → Q'.c₆ = Q.c₆ → AuxNs5938 (σ'.trans σ.symm) P.τ φ ∧
      σ'.trans σ.symm P.c₄ = P.c₄ ∧ σ'.trans σ.symm P.c₆ = P.c₆) := by
  have hp := (Fact.out : p.Prime)
  have u := r.2.2.1
  have u' := r'.2.2.1
  rw [e] at t'
  obtain ⟨g, g1, g2⟩ := aux_sym_105 hp c (t := ![Q.τ, P.τ, Q'.τ]) (Fin.forall_fin_succ.2 ⟨⟨σ, aux_sym_1468 r⟩,
    Fin.forall_fin_two.2 ⟨⟨.refl _, rfl⟩, σ', aux_sym_1468 r'⟩⟩) (D.aux_sym_8849 a) a' (aux_sym_7197 b) b' (e.trans D.matrix_det_eq_lem_23.symm) (by
      rw [D.matrix_det_eq_lem_23]
      rcases t with t | ⟨z, d, d2, k, hk⟩
      · exact .inl t.1
      obtain ⟨-, -, -, k', hk'⟩ := t'.resolve_left (·.1 d)
      refine .inr ⟨d2, ?_⟩
      rw [aux_sym_6601, matrix_eq_lem_332, ← mul_nonsing_inv_cancel_left M (aux_sym_27 p X) u, ← mul_nonsing_inv_cancel_left M' (aux_sym_27 p X') u',
        hk, hk', adjugate_mul_distrib, adjugate_smul, mul_assoc, ← mul_assoc (k' • φ), smul_mul_smul_comm,
        mul_adjugate, z]
      simp)
  replace g2 : Q'.τ = g • Q.τ := g2
  refine ⟨(D.aux_eq_lem_175 (g2 ▸ aux_lem_30797 g Q.τ) g.2).symm, fun h4 aux_sym_10106 => ?_⟩
  have x : X' = g.1 * X := smul_right_injective _ b.1.ne' (by
    have := congrArg (· * X) g1
    simpa only [mul_assoc, adjugate_mul, mul_smul_one, D.matrix_det_eq_lem_23, smul_mul_assoc] using this)
  obtain ⟨R, aux_sym_6736, aux_sym_9861, aux_sym_5882, hR⟩ := aux_decl_16 hp.one_lt r' g2
  obtain rfl := aux_eq_lem_618 (D.aux_sym_7545 cm b) aux_sym_6736 (aux_sym_9861.trans h4) (aux_sym_5882.trans aux_sym_10106)
  have k := aux_lem_2665 (hR p M' hp.one_lt r') (aux_lem_9454 r)
  have y : M⁻¹ * (aux_sym_27 p g.1.adjugate * M') * (M'⁻¹ * aux_sym_27 p X') = M⁻¹ * aux_sym_27 p X := by
    rw [mul_assoc, mul_assoc, mul_nonsing_inv_cancel_left _ _ u', ← aux_sym_6601, x, ← mul_assoc, adjugate_mul, g.2,
      one_smul, one_mul]
  have n : M'⁻¹ * aux_sym_27 p X' ≠ 0 := fun z => D.aux_ne_zero_lem_928 (l := p) a' (by
    rw [← mul_nonsing_inv_cancel_left M' (aux_sym_27 p X') u', z, mul_zero])
  have dt : (M'⁻¹ * aux_sym_27 p X').det = M'⁻¹.det * X.det := by rw [det_mul, aux_sym_615, e]
  generalize M⁻¹ * (aux_sym_27 p g.1.adjugate * M') = h at k y
  generalize M'⁻¹ * aux_sym_27 p X' = A' at y n dt t'
  obtain ⟨s, hs⟩ : AuxStruct196 φ h := by
    rcases t with t | ⟨z, d, d2, l, hl⟩
    · have d : A'.det ≠ 0 := dt ▸ mul_ne_zero (isUnit_nonsing_inv_det _ u').ne_zero
        (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 t.1)
      have := t.2.mul ((t'.resolve_right (t.1 ·.2.1)).2.aux_decl_76 n0 d)
      rw [← y, mul_assoc, mul_adjugate, mul_smul_one] at this
      exact this.aux_lem_287 d
    · obtain ⟨-, -, -, l', rfl⟩ := t'.resolve_left (·.1 d)
      refine of_det_trace_lem (t := l'⁻¹ * l) tr k.2.2.1.ne_zero ?_
      rw [mul_smul, ← hl, ← y, mul_smul_comm, inv_smul_smul₀ (left_ne_zero_of_smul n)]
  exact ⟨⟨P, P, h, s, rfl, rfl, k, hs⟩, k.1, k.2.1⟩

theorem det_exp_le_of_number_field_lem (I : detRingHomComplexDef_2) (aux_sym_8837 : expLogFinsetDef) {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ} {P : aux_sym_2504} {j : K}
    (hj : ι j = aux_sym_10519 P.τ) (st : AuxNs3011 ι P.τ φ) (c : auxDef_1821 p P.τ) (hd : finrank ℚ K ≤ p)
    (hf : ∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) ↔ AuxNs5938 σ P.τ φ ∧ σ P.c₄ = P.c₄ ∧ σ P.c₆ = P.c₆)
    (σ : (K →+* ℂ) → ℂ ≃+* ℂ) (Q : (K →+* ℂ) → aux_sym_2504) (M : (K →+* ℂ) → matrixZmodDef_42 p) (X : (K →+* ℂ) → aux_sym_10380)
    (hσ : ∀ e x, σ e (ι x) = e x) (hr : ∀ e, AuxNs297 (σ e) P (Q e) p (M e))
    (hX : ∀ e, (∀ Y, ¬aux_sym_9908 Y P.τ (Q e).τ) ∨ AuxNs369 (X e) ∧ aux_sym_9908 (X e) P.τ (Q e).τ) :
    ∑ e, (if aux_sym_9908 (X e) P.τ (Q e).τ ∧ AuxNs414 φ ((M e)⁻¹ * aux_sym_27 p (X e)) (X e).det then
      (aux_sym_92 p (X e) : ℝ) ^ (-1 / 4 : ℝ) else 0) ≤ 12 * exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) := by
  have pr : ∀ e Y, aux_sym_9908 Y P.τ (Q e).τ → AuxNs369 (X e) ∧ aux_sym_9908 (X e) P.τ (Q e).τ := fun e Y h =>
    (hX e).resolve_left (· Y h)
  have aux_sym_641 : ∀ e, aux_sym_10519 (Q e).τ = e j := fun e => by rw [← aux_sym_1468 (hr e), ← hj, hσ]
  let s := (Finset.univ.filter fun e => aux_sym_9908 (X e) P.τ (Q e).τ).image fun e => aux_sym_92 p (X e)
  have aux_sym_572 : ∀ Y : aux_sym_10380, aux_sym_92 p Y.adjugate = aux_sym_92 p Y := fun Y => by rw [aux_sym_92, aux_sym_92, D.matrix_det_eq_lem_23]
  have cl : ∀ e e', aux_sym_9908 (X e) P.τ (Q e).τ → aux_sym_9908 (X e') P.τ (Q e').τ → Squarefree (aux_sym_92 p (X e)) ∧
      aux_sym_92 p (X e) * aux_sym_92 p (X e') / (aux_sym_92 p (X e)).gcd (aux_sym_92 p (X e')) ^ 2 ∈ s := fun e e' b b' => by
    obtain ⟨Z, aux_sym_7014, aux_sym_619⟩ := D.aux_exists_lem_453 (aux_lem_18088 b' (aux_sym_7197 b))
    obtain ⟨aux_sym_1323, aux_sym_1492⟩ := c ![(Q e).τ, P.τ, (Q e').τ] _ _ Z (Fin.forall_fin_succ.2 ⟨⟨_, aux_sym_1468 (hr e)⟩,
      Fin.forall_fin_two.2 ⟨⟨.refl _, rfl⟩, _, aux_sym_1468 (hr e')⟩⟩) (D.aux_sym_8849 (pr e _ b).1) (pr e' _ b').1 aux_sym_7014
      (aux_sym_7197 b) b' aux_sym_619
    rw [aux_sym_572] at aux_sym_1323 aux_sym_1492
    refine ⟨aux_sym_1323, ?_⟩
    rw [← aux_sym_1492, Nat.mul_div_cancel _ (pow_pos (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero aux_sym_1323.ne_zero)) 2)]
    obtain ⟨Y, aux_sym_2778, y2, h_step_28263⟩ := D.move (σ := (σ e).symm) (t' := (Q ((σ e).symm.toRingHom.comp e')).τ) I
      (D.aux_sym_7545 st.cm b) aux_sym_619 (aux_sym_1468 (aux_lem_9454 (hr e))) (by rw [aux_sym_641, aux_sym_641]; rfl)
    obtain ⟨x1, aux_sym_9368⟩ := pr _ _ aux_sym_2778
    refine Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, aux_sym_9368⟩, ?_⟩
    rw [aux_sym_92, aux_sym_92, ← y2, Int.dvd_antisymm aux_sym_9368.1.le aux_sym_2778.1.le (D.det_lem_2 st.cm x1 aux_sym_9368 aux_sym_2778) (D.det_lem_2 st.cm (h_step_28263 aux_sym_7014) aux_sym_2778 aux_sym_9368)]
  have h1 := aux_sym_8837 s (Finset.forall_mem_image.2 fun e he => ⟨(cl e e (Finset.mem_filter.1 he).2
    (Finset.mem_filter.1 he).2).1, Finset.forall_mem_image.2 fun e' aux_sym_7719 =>
      (cl e e' (Finset.mem_filter.1 he).2 (Finset.mem_filter.1 aux_sym_7719).2).2⟩)
  have h2 : s.card ≤ p := Finset.card_image_le.trans ((Finset.card_le_univ _).trans
    ((NumberField.Embeddings.card K ℂ).trans_le hd))
  have h3 : log s.card ≤ log p := by
    rcases Nat.eq_zero_or_pos s.card with z | z
    · simpa [z] using log_natCast_nonneg p
    · exact log_le_log (Nat.cast_pos.2 z) (Nat.cast_le.2 h2)
  have aux_sym_843 : ∀ (F : Finset (K →+* ℂ)) (D : ℤ), (∀ e ∈ F, (aux_sym_9908 (X e) P.τ (Q e).τ ∧
      AuxNs414 φ ((M e)⁻¹ * aux_sym_27 p (X e)) (X e).det) ∧ (X e).det = D) → F.card ≤ 6 := fun F D h => by
    have k := fun e (he : e ∈ F) e' (aux_sym_7719 : e' ∈ F) => eq_of_det_trace_lem st.cm st.ne st.tr c (hr e) (hr e')
      (pr _ _ (h e he).1.1).1 (pr _ _ (h e' aux_sym_7719).1.1).1 (h e he).1.1 (h e' aux_sym_7719).1.1 (h e he).1.2 (h e' aux_sym_7719).1.2
      ((h e' aux_sym_7719).2.trans (h e he).2.symm)
    rcases F.eq_empty_or_nonempty with rfl | ⟨e₀, h0⟩
    · simp
    refine (Finset.card_le_card_of_injOn (t := (Polynomial.nthRoots 3 (aux_sym_10519 (Q e₀).τ)).toFinset ×ˢ
      (Polynomial.nthRoots 2 (aux_sym_10519 (Q e₀).τ - 1728)).toFinset) (fun e => ((Q e).c₄, (Q e).c₆))
      (fun e he => ?_) fun e' aux_sym_7719 e he w => ?_).trans ?_
    · rw [← (k e₀ h0 e he).1]
      simp [← aux_eq_lem_175, ← aux_eq_lem_10285]
    · ext x
      have := (hf _).2 ((k e he e' aux_sym_7719).2 (Prod.ext_iff.1 w).1 (Prod.ext_iff.1 w).2) x
      rwa [RingEquiv.trans_apply, RingEquiv.symm_apply_eq, hσ, hσ] at this
    · rw [Finset.card_product]
      exact Nat.mul_le_mul ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 3 _))
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 2 _))
  rw [← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to (t := s) (g := fun e => aux_sym_92 p (X e)) fun e he =>
    Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 he).2.1⟩)]
  refine (Finset.sum_le_sum (g := fun a : ℕ => 12 * (a : ℝ) ^ (-1 / 4 : ℝ)) fun a _ => ?_).trans ?_
  · rw [Finset.sum_congr rfl (g := fun _ => (a : ℝ) ^ (-1 / 4 : ℝ)) fun e he => by rw [(Finset.mem_filter.1 he).2],
      Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← Finset.card_filter_add_card_filter_not fun e => (p : ℤ) ∣ (X e).det]
    refine mod_cast Nat.add_le_add (aux_sym_843 _ (p * a) fun e he => ?_) (aux_sym_843 _ a fun e he => ?_) <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he <;>
      refine ⟨he.1.1, (he.1.1.2.det he.1.1.1.1).trans ?_⟩ <;> simp [he.2, he.1.2]
  · rw [← Finset.mul_sum]
    have := log_natCast_nonneg s.card
    refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by norm_num)
    gcongr

end
end AuxNs3512.H
