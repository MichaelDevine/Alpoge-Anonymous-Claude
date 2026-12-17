import Proofs.Integration.IntegralIntermediateFieldNumberField
import Proofs.MvPolynomial.MvpolyFinsetCoeff17
import Proofs.NumberField.NumberFieldDerivationMvpoly38

noncomputable section

namespace aux_sym_5167.aux_sym_7037

open AuxNs6225 AuxNs6225.AuxNs9 Module NumberField AuxNs5946 MvPolynomial Height AuxNs5302
open scoped Classical

theorem aux_sym_4846 : auxDef_5073 := by
  rintro ⟨c₀, aux_sym_6077, hD⟩
  have h_step_23069 : AuxNs5212 fun p : ℕ × ℕ × ℕ × AuxNs4607 => Fintype.card (aux_sym_6119 p.2.1) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    fun_prop
  have hc1 : ∀ d s : ℕ, (1 : ℝ) ≤ (Fintype.card (aux_sym_6119 s) + 1) * (2 * d + 4) := fun d s =>
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _))
      (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
  have aux_sym_7413 : AuxNs5212 fun p : ℕ × ℕ × ℕ × AuxNs4607 => aux_decl_401 (p.2.2.2.val / ((Fintype.card (aux_sym_6119 p.2.1) + 1) * (2 * p.1 + 4))) :=
    AuxNs5212.aux_lem_29364 (by fun_prop) ((h_step_23069.aux_decl_221.aux_lem_30031 (.const 1)).aux_lem_9962 (by fun_prop)) fun p => hc1 p.1 p.2.1
  refine ⟨fun p => c₀ (Fintype.card (aux_sym_6119 p.2.1), max p.1 p.2.1, p.2.2.1 + 6,
    aux_decl_401 (p.2.2.2.val / ((Fintype.card (aux_sym_6119 p.2.1) + 1) * (2 * p.1 + 4)))),
    aux_sym_6077.comp (h_step_23069.aux_sym_352 (AuxNs5212.aux_sym_352 (by fun_prop) (AuxNs5212.aux_sym_352 (by fun_prop) aux_sym_7413))), fun d s A ε hε a₀ hA => ?_⟩
  have hc : (0 : ℝ) < (Fintype.card (aux_sym_6119 s) + 1) * (2 * d + 4) := by positivity
  obtain ⟨Z, aux_sym_5944, hZc, H⟩ := hD (aux_sym_6119 s) (A.image (rename .inl) ∪
    Finset.univ.image (fun π : Fin s × Fin s => X (.inr (.inl π)) - (X (.inl π.1) - X (.inl π.2))) ∪
    Finset.univ.image fun τ : Fin s × Fin s × Fin s =>
      X (.inr (.inr τ)) * X (.inr (.inl (τ.1, τ.2.2))) - X (.inr (.inl (τ.1, τ.2.1)))) (max d s) _ (div_pos hε hc)
      (a₀ + 6) (fun p hp => by
        simp only [Finset.mem_union, Finset.mem_image] at hp
        rcases hp with (⟨q, hq, rfl⟩ | ⟨π, -, rfl⟩) | ⟨τ, -, rfl⟩
        · exact (MvpolyFinsetNs2.le_of_mvpoly_lem_114 _ q).trans ((hA q hq).trans (Nat.le_add_right _ _))
        · refine (MvpolyFinsetNs2.le_of_mvpoly_lem_167 _ _).trans ((Nat.add_le_add_left (MvpolyFinsetNs2.le_of_mvpoly_lem_167 _ _) _).trans ?_)
          rw [MvpolyFinsetNs2.mvpoly_eq_lem_115, MvpolyFinsetNs2.mvpoly_eq_lem_115, MvpolyFinsetNs2.mvpoly_eq_lem_115]
          omega
        · refine (MvpolyFinsetNs2.le_of_mvpoly_lem_167 _ _).trans ((Nat.add_le_add_right (MvpolyFinsetNs2.mvpoly_le_lem_85 _ _) _).trans ?_)
          rw [MvpolyFinsetNs2.mvpoly_eq_lem_115]
          omega)
  refine ⟨Z, aux_sym_5944, hZc, fun E _ _ b hd hb aux_sym_989 => ?_⟩
  have aux_sym_7270 := aux_ne_zero_lem_575 b hb
  obtain ⟨r, U, h1, h2, h3, h4, h5⟩ := H E (aux_sym_283 b) (hd.trans (le_max_left _ _)) (by
    rintro (i | π | τ)
    exacts [aux_sym_989 i, aux_sym_7270 π, div_ne_zero (aux_sym_7270 _) (aux_sym_7270 _)])
  have e1 : ∀ a (π : Fin s × Fin s), π.1 ≠ π.2 →
      aux_sym_326 b (fun i => U a (.inl i)) π = U a (.inr (.inl π)) / aux_sym_283 b (.inr (.inl π)) := fun a π hπ => by
    have := h1 a _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ π))))
      (by simp [aux_sym_283, aux_sym_3635, hπ])
    change aux_decl_102 _ _ _ = 0 at this
    rw [aux_lem_4985, aux_lem_4985, aux_eq_lem_11152, aux_eq_lem_11152, aux_eq_lem_11152, sub_eq_zero] at this
    simp [aux_sym_326, this, aux_sym_283, aux_sym_3635, hπ]
  have e0 : ∀ a (π : Fin s × Fin s), π.1 = π.2 → aux_sym_326 b (fun i => U a (.inl i)) π = 0 := fun a π hπ => by
    simp [aux_sym_326, hπ]
  have e2 : ∀ a i j l, j ≠ i → l ≠ i → aux_sym_326 b (fun i => U a (.inl i)) (i, j) - aux_sym_326 b (fun i => U a (.inl i)) (i, l) =
      U a (.inr (.inr (i, j, l))) / aux_sym_283 b (.inr (.inr (i, j, l))) := fun a i j l hj hl => by
    have := h1 a _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j, l))))
      (by simp [aux_sym_283, aux_sym_7270])
    change aux_decl_102 _ _ _ = 0 at this
    rw [aux_lem_4985, aux_lem_21298, aux_eq_lem_11152, aux_eq_lem_11152, aux_eq_lem_11152, sub_eq_zero, aeval_X, aeval_X] at this
    rw [e1 a (i, j) hj.symm, e1 a (i, l) hl.symm, ← this]
    have := aux_sym_7270 (i, j)
    have := aux_sym_7270 (i, l)
    simp only [aux_sym_283, Sum.elim_inr, Sum.elim_inl]
    field_simp
    ring
  refine ⟨r, fun a i => U a (.inl i), ⟨fun a p hp h => ?_, fun n hn T => ?_⟩, fun φ i j h a => h3 φ (.inl i) (.inl j) h a,
    fun v a => ?_, fun w p hp hw => ?_⟩
  · have := h1 a _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)))
      (by rw [aeval_rename]; exact h)
    change aux_decl_102 _ _ _ = 0 at this
    rwa [eq_of_mvpoly_lem_74] at this
  · exact h2 n (hn.trans (le_max_right _ _)) (.inl ∘ T)
  · have h0 : 0 ≤ ∑ i, logHeight₁ (b i) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
    have aux_sym_10106 : ∀ l, v (U a l / aux_sym_283 b l) ≤ Real.exp (ε * (∑ i, logHeight₁ (b i) + 1)) := fun l => by
      refine (h4 v a l).trans (Real.exp_le_exp.2 ?_)
      have := Finset.sum_le_card_nsmul Finset.univ _ _ fun l _ => aux_sym_3047 b d hd l
      rw [nsmul_eq_mul, Finset.card_univ] at this
      rw [div_mul_eq_mul_div, div_le_iff₀ hc, mul_assoc]
      refine mul_le_mul_of_nonneg_left (this.trans ?_) hε.le
      have : (0 : ℝ) ≤ (2 * d + 4) * (∑ i, logHeight₁ (b i) + 1) := by positivity
      nlinarith
    refine ⟨fun i => aux_sym_10106 (.inl i), fun π => ?_⟩
    by_cases hπ : π.1 = π.2
    · rw [e0 a π hπ, map_zero]; positivity
    · rw [e1 a π hπ]; exact aux_sym_10106 _
  · obtain ⟨ρ, hρ, aux_sym_10106⟩ := h5 ⟨p, hp⟩
    clear H h1 h2 h3 h4 h5
    choose c hc1 aux_sym_514 hc3 using aux_sym_10106 w hw
    have aux_sym_6589 : IsNonarchimedean w.1 := w.add_le
    have h7 : ∀ a, w.1 (p * ρ a) ≤ 1 := fun a => aux_sym_5152 w.1 aux_sym_6589 p hp hw (ρ a) (hρ a)
    have h_step_21241 := fun a l => aux_sym_351 w.1 aux_sym_6589 hw (h7 a) (hc3 l a)
    have h_step_256 : ∀ a i, w.1 (p * U a (.inl i)) = w.1 (p * (U a (.inl i) / aux_sym_283 b (.inl i))) * w.1 (b i) := fun a i => by
      rw [← map_mul, mul_assoc]
      exact congrArg (fun y => w.1 (p * y)) (div_mul_cancel₀ _ (aux_sym_989 i)).symm
    refine ⟨⟨fun a => ρ a, fun π => if π.1 = π.2 then 0 else c (.inr (.inl π)), h7, fun π => ?_, fun a π => ?_⟩,
      fun a i => ?_, fun a i hi => ?_, fun a i j l hj hl h => ?_⟩
    · dsimp only
      split_ifs
      exacts [by simp, hc1 _]
    · dsimp only
      split_ifs with hπ
      · rw [e0 a π hπ]; simp
      · rw [e1 a π hπ]; exact hc3 _ a
    · exact (h_step_256 a i).trans_le (mul_le_of_le_one_left (w.1.nonneg _) ((h_step_21241 a _).1 (hc1 _)))
    · refine (h_step_256 a i).trans_lt ?_
      rw [show w.1 (b i) = 1 from hi, mul_one]
      exact (h_step_21241 a _).2 (aux_sym_514 (.inl i) hi)
    · rw [e2 a i j l hj hl]
      refine (h_step_21241 a _).2 (aux_sym_514 _ ?_)
      have := aux_sym_7270 (i, l)
      simp only [aux_sym_3635, hl.symm, if_false] at this
      simp only [aux_sym_283, Sum.elim_inr, aux_sym_3635, hj.symm, hl.symm, if_false, map_div₀, h]
      exact div_self (w.pos_iff.2 this).ne'

end aux_sym_5167.aux_sym_7037
