import Proofs.Integration.IntegralIntermediateFieldNumberField

noncomputable section

namespace aux_sym_5167.aux_sym_7037

open AuxNs6225 AuxNs6225.AuxNs9
open Module AuxNs6291 NumberField AuxNs5946 Polynomial Val
open scoped NNReal Classical

theorem aux_sym_4808 : auxDef_12704 := by
  intro pl V hF cg aux_sym_8675 lm ⟨c₁, aux_sym_6077, hc₁⟩
  refine ⟨fun p => c₁ p.1 * (p.2 + 2), by fun_prop, fun d J => ?_⟩
  obtain ⟨A, eA, hA, hp⟩ := hc₁ d
  refine ⟨A * (J + 2), by rw [eA], by positivity, ?_⟩
  clear eA hc₁
  intro F K _ _ _ _ _ _ n C hd P X s r N g n₀ n₁ b u η B e S ν h_step_52623 hmo hgen hg h₀ h₁ hodd aux_sym_8683 ⟨κ, hκ, h_step_24110, h_step_34571⟩ hS
  have hL := (pl.plain F).2.2.2.1
  have hB : 0 ≤ B := by simpa using h_step_24110 ∅
  have hn : 0 ≤ ∑ l ∈ S, aux_sym_225 l := Finset.sum_nonneg fun l _ => (P.aux_lem_9971 l).le
  have aux_sym_5952 : 0 ≤ (J : ℝ) * (B + aux_decl_142 F + 1) := by positivity
  have hJ' : 0 ≤ (J : ℝ) * ∑ l ∈ S, aux_sym_225 l := by positivity
  have h4 : ∃ q : F, q ≠ 0 ∧ ht (fun _ : Fin g => up q) ≤ A * (J + 2) * (B + ∑ l ∈ S, aux_sym_225 l + aux_decl_142 F + 1) ∧
      ∀ l ∈ S, l q = l (P.π l) := by
    obtain ⟨z, hz, hz'⟩ := hp F hd Unit S (fun l _ => P.π l) aux_sym_225 fun l _ =>
      ⟨(P.aux_lem_9971 l).le, fun _ => (P.aux_lem_32747 l).le.trans (Real.one_le_exp (P.aux_lem_9971 l).le)⟩
    have h_step_27525 : ht (fun x => up (z x)) ≤ A * (J + 2) * (B + ∑ l ∈ S, aux_sym_225 l + aux_decl_142 F + 1) := by
      refine hz'.trans ?_
      rw [Finset.sum_add_distrib, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hA
    have h5 : ∀ l ∈ S, l (z ()) = l (P.π l) := fun l hl => by
      have aux_sym_2778 := hz l hl ()
      rw [← P.size] at aux_sym_2778
      have y2 := l.add_le (z () - P.π l) (P.π l)
      have h_step_28263 := l.add_le (z ()) (P.π l - z ())
      have aux_sym_9215 : l (P.π l - z ()) = l (z () - P.π l) := l.1.map_sub _ _
      rw [sub_add_cancel, max_eq_right aux_sym_2778.le] at y2
      rw [add_sub_cancel, aux_sym_9215] at h_step_28263
      exact le_antisymm y2 ((le_max_iff.1 h_step_28263).resolve_right aux_sym_2778.not_ge)
    by_cases h0 : z () = 0
    · refine ⟨1, one_ne_zero, (pl.part.1 _ _ _ _ fun j => by simp).2.trans h_step_27525, fun l hl => ?_⟩
      have := h5 l hl
      rw [h0, map_zero] at this
      exact (this.not_lt (P.aux_sym_233 l)).elim
    · exact ⟨z (), h0, (pl.part.1 Unit (Fin g) (fun x => up (z x)) (fun _ => up (z ()))
        fun j => .inr (.inr ⟨(), rfl⟩)).2.trans h_step_27525, h5⟩
  obtain ⟨q, hq, hq', hq''⟩ := h4
  have h1 : ∀ l, ∃ c₀ : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F, l ∈ S → (∀ w i j, l (c₀ w i j) ≤ Real.exp (κ l)) ∧
      ∀ c : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F,
        (∀ w i j, l (c w i j - c₀ w i j) < Real.exp (-(κ l + (J + 1 : ℕ) * aux_sym_225 l))) →
          (∀ w ∈ aux_decl_303 n₀ n₁, (c w).det ≠ 0) ∧ ∀ v β, AuxNs4698 v l → ⇑v = Val.aux_decl_53 β →
            aux_sym_8606 β X b (aux_decl_303 n₀ n₁) (aux_sym_192 e c) (ν l).ν ∧ AuxNs5263 v X n₀ n₁ (aux_sym_192 e c) (up q) (ν l).ν (ν l).m 0 := fun l => by
    by_cases hl : l ∈ S
    swap
    · exact ⟨0, fun h => (hl h).elim⟩
    obtain ⟨v, t, aux_sym_6589, ht, ev, h_step_42453⟩ := h_step_34571 l (hS l hl).1
    obtain ⟨G, g1, g2⟩ := (hS l hl).2
    have aux_sym_8244 := aux_sym_8675 F K n C X s N g _ b l _ G h_step_52623 hgen hg (fun w => aux_lem_21222 h₀ h₁) (hS l hl).1 g1
    obtain ⟨T, g1, -⟩ := g1
    obtain ⟨c₀, h, h'⟩ := lm F K n C X s g _ b l _ e G v t (κ l) h_step_52623.branch hgen hg (fun w => aux_lem_21222 h₀ h₁)
      (by simp [aux_decl_303]) aux_sym_8683 (fun w hw => (g1 w (aux_lem_21222 h₀ h₁ hw)).2) aux_sym_8244 aux_sym_6589 ht ev h_step_42453
    have lq : l q < 1 := hq'' l hl ▸ P.aux_lem_32747 l
    refine ⟨c₀, fun _ => ⟨h, fun c hc => ?_⟩⟩
    obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := h' c (q ^ (J + 1)) (by rw [map_pow]; exact pow_lt_one₀ (apply_nonneg _ _) lq J.succ_ne_zero)
      fun w _ i j => (mul_le_mul_of_nonneg_right (hc w i j).le (Real.exp_pos _).le).trans_eq (by
        rw [map_pow, hq'' l hl, P.size, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring)
    refine ⟨aux_sym_5336, fun v β aux_sym_6589 hβ => ⟨aux_sym_5555 v β aux_sym_6589 hβ, of_matrix_lin_indep_lem_2 aux_sym_6589.1 (b := b) ((aux_sym_6589.aux_lem_166 q).2 lq).le (ν l).aux_sym_2600
      (((hF K X).1 g _ hgen hg (by omega)).2 _ (g1 _ (by omega)).1) (hβ ▸ (aux_sym_8244 v β aux_sym_6589 hβ).aux_sym_3679 _ (by simp [aux_decl_303]))
      (hβ ▸ (aux_sym_5555 v β aux_sym_6589 hβ).aux_sym_3679 _ (by simp [aux_decl_303])) (by simpa only [map_pow] using aux_sym_3657 v aux_sym_6589)
      (g2 n₀ n₁ h₀ h₁ hodd q v aux_sym_6589 lq (hq'' l hl ▸ P.top l))⟩⟩
  choose c₀ hc₀ using h1
  choose z hz hz' using fun w => hp F hd (Fin (dim g w) × Fin (dim g w)) S (fun l x => c₀ l w x.1 x.2)
    (fun l => κ l + (J + 1 : ℕ) * aux_sym_225 l) fun l hl => by
      have := mul_nonneg (J + 1).cast_nonneg (P.aux_lem_9971 l).le
      exact ⟨add_nonneg (hκ l) this, fun x => ((hc₀ l hl).1 w _ _).trans (Real.exp_le_exp.2 (by linarith))⟩
  have h_step_27525 : ∀ w, ht (fun x => up (z w x)) ≤ A * (J + 2) * (B + ∑ l ∈ S, aux_sym_225 l + aux_decl_142 F + 1) := fun w => by
    have aux_sym_2778 := h_step_24110 S
    refine (hz' w).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
    push_cast
    exact mul_le_mul_of_nonneg_left (by nlinarith) hA
  rcases S.eq_empty_or_nonempty with rfl | ⟨l₀, hl₀⟩
  · exact ⟨fun _ _ => 1, q, ⟨hq, hq', fun _ w _ => ⟨by simp, fun i => (pl.part.1 _ _ _ _ fun j => by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]).2.trans (h_step_27525 w)⟩⟩, by simp⟩
  have h3 := fun l hl => (hc₀ l hl).2 (fun w => .of fun i j => z w (i, j)) fun w i j => hz w l hl (i, j)
  refine ⟨fun _ w => .of fun i j => z w (i, j), q, ⟨hq, hq', fun _ w hw => ⟨(h3 l₀ hl₀).1 w hw, fun i =>
    (pl.part.1 _ _ _ _ fun j => .inr (.inr ⟨(i, j), rfl⟩)).2.trans (h_step_27525 w)⟩⟩,
    fun l hl => ⟨hq'' l hl, fun v aux_sym_6589 k => ?_⟩⟩
  obtain ⟨β, hβ⟩ := V.aux_sym_8556 aux_sym_7787 v (aux_le_lem_4886 aux_sym_6589.1)
  refine ⟨cg F K n C P X s r N g _ n₀ n₁ b u η _ q v β l h_step_52623 hmo (by omega) hodd aux_sym_6589 hβ hq
    (hq'' l hl ▸ P.aux_lem_32747 l) (fun w hw j γ hγ => ?_) ((h3 l hl).2 v β aux_sym_6589 hβ).1, ((h3 l hl).2 v β aux_sym_6589 hβ).2⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_mul, C.aux_sym_1933, hγ, aux_sym_8683 w hw i γ hγ]

end aux_sym_5167.aux_sym_7037
