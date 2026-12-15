import Proofs.PolynomialRings.SearchHeightsMatrixDetDeriv

noncomputable section

namespace Arithmetic2.SearchHeights

open MvPolynomial NumberField V.SchemeSetting V.EffectiveForm Computable

namespace LinearRecurrenceNs56

def matrix_linear_eq_lem_192 (G : ℕ → ℕ) (a t : ℕ) : ℕ := a * a + a + 1 + (G t + t)

def core_arithmetic_eq_of_matrix_lem_476 (G : ℕ → ℕ) (L : List ℕ) : ℕ → ℕ
  | 0 => 2
  | k + 1 => matrix_linear_eq_lem_192 G (core_arithmetic_eq_of_matrix_lem_476 G L k) (L.getD k 0)

lemma convex_measure_prop_lem_1456 (G : ℕ → ℕ) (a t : ℕ) : a ≤ matrix_linear_eq_lem_192 G a t ∧ a * a + a + 1 ≤ matrix_linear_eq_lem_192 G a t ∧ G t + t ≤ matrix_linear_eq_lem_192 G a t := by
  unfold matrix_linear_eq_lem_192; generalize a * a = p; generalize G t = q; omega

lemma supp_le_lem_24 (G : ℕ → ℕ) (L : List ℕ) : Monotone (core_arithmetic_eq_of_matrix_lem_476 G L) :=
  monotone_nat_of_le_succ fun _ => (convex_measure_prop_lem_1456 G _ _).1

lemma linear_recurrence_le_lem_102 (G : ℕ → ℕ) (L : List ℕ) (k : ℕ) : L.getD k 0 ≤ core_arithmetic_eq_of_matrix_lem_476 G L (k + 1) := by
  have := (convex_measure_prop_lem_1456 G (core_arithmetic_eq_of_matrix_lem_476 G L k) (L.getD k 0)).2.2
  simp only [core_arithmetic_eq_of_matrix_lem_476]; omega

lemma computable_eq_of_abs_lem (G : ℕ → ℕ) (L M : List ℕ) : ∀ k ≤ L.length, core_arithmetic_eq_of_matrix_lem_476 G (L ++ M) k = core_arithmetic_eq_of_matrix_lem_476 G L k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [core_arithmetic_eq_of_matrix_lem_476]
    rw [computable_eq_of_abs_lem G L M k (by omega), List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      ← List.getD_eq_getElem?_getD]

lemma computable_eq_lem_486 {α : Type} [Primcodable α] {f : α → List ℕ} {g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a => (f a).getD (g a) 0 :=
  (option_getD (list_getElem?.comp hf hg) (const 0)).of_eq fun a => by simp [List.getD_eq_getElem?_getD]

lemma computable_eq_lem_1072 : Computable₂ (· + · : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp

lemma computable_eq_lem_988 : Computable₂ (· * · : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp

lemma computable_eq_lem_488 {G : ℕ → ℕ} (hG : Computable G) : Computable₂ (matrix_linear_eq_lem_192 G) :=
  computable_eq_lem_1072.comp (computable_eq_lem_1072.comp (computable_eq_lem_1072.comp (computable_eq_lem_988.comp fst fst) fst) (const 1))
    (computable_eq_lem_1072.comp (hG.comp snd) snd)

lemma computable_eq_lem_490 {G : ℕ → ℕ} (hG : Computable G) : Computable₂ (core_arithmetic_eq_of_matrix_lem_476 G) := by
  refine (nat_rec snd (const 2) (h := fun p q => matrix_linear_eq_lem_192 G q.2 (p.1.getD q.1 0))
    ((computable_eq_lem_488 hG).comp (snd.comp snd) (computable_eq_lem_486 (fst.comp fst) (fst.comp snd)))).of_eq fun p => ?_
  obtain ⟨L, k⟩ := p
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun a => matrix_linear_eq_lem_192 G a (L.getD k 0)) ih

lemma linear_recurrence_prop_lem_110 (hB : CombinatoricsGraphNs518) {s s' : ℕ} {T : List ℕ} {x : ℕ → ℂ} (h : s ≤ s') (hr : PolynomialRingsNs958 s T x) :
    PolynomialRingsNs958 s' T x := by
  obtain ⟨H, h0, hb, hz⟩ := hr
  exact ⟨H, h0, (hB _ Unit s s' H 0).1 h hb, hz⟩

lemma disjoint_supp_le_lem {c c' : ℕ → ℕ} (h : ∀ d, c d ≤ c' d) {N : ℕ} {x : ℕ → ℂ} (hl : AbelianHeightsNs112 c N x) : AbelianHeightsNs112 c' N x := by
  intro F _ _ i y hy
  refine (hl F i y hy).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h _) ?_)
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h1
  linarith

lemma linear_recurrence_eq_lem_162 (hB : CombinatoricsGraphNs518) (N : ℕ) (x : ℕ → ℂ) : WittSubspaceStruct6 2 N (N + 1) x := by
  intro T hT hlt
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun l : Fin T.length => (⟨T.get l, hlt _ (List.get_mem _ _)⟩ : Fin N)) (by simp [hT])
  have matrix_linear_eq_zero_lem_1192 : T.get i = T.get j := congrArg Fin.val he
  have hX := (hB (Fin T.length) Unit 1 1 0 0).2.2.1
  refine ⟨X i - X j, sub_ne_zero.mpr ((X_injective (R := ℤ)).ne hij), ?_, ?_⟩
  · rw [sub_eq_add_neg]
    exact (hB (Fin T.length) Unit 1 1 (X i) (-X j)).2.2.2.2.2.1 (hX i) ((hB _ Unit 1 1 (X j) 0).2.2.2.2.1 (hX j))
  · simp only [map_sub, aeval_X, matrix_linear_eq_zero_lem_1192, sub_self]

lemma MvpolyPolyStruct6 {γ : Type} (S : List γ) (R : γ → ℕ → Prop) (h : ∀ g ∈ S, ∃ s₀, ∀ s, s₀ ≤ s → R g s) :
    ∃ s₀, ∀ s, s₀ ≤ s → ∀ g ∈ S, R g s := by
  induction S with
  | nil => exact ⟨0, fun _ _ g hg => by simp at hg⟩
  | cons a S ih =>
    obtain ⟨s₁, h₁⟩ := h a (List.mem_cons_self ..)
    obtain ⟨s₂, h₂⟩ := ih fun g hg => h g (List.mem_cons_of_mem _ hg)
    refine ⟨max s₁ s₂, fun s hs g hg => ?_⟩
    rcases List.mem_cons.1 hg with rfl | hg
    · exact h₁ s (le_of_max_le_left hs)
    · exact h₂ s (le_of_max_le_right hs) g hg

end LinearRecurrenceNs56

open LinearRecurrenceNs56 in
theorem linear_recurrence_eq_lem_58 : LinearRecurrenceNs56 := by
  rintro ⟨G, h_cont_hyp_150, h_measurable_hyp_90, hG⟩ hB hE ⟨l, hl, hsep⟩ h_le_hyp_11758 ⟨MatrixLinearNs2128, hPp, h_step_hyp_22144⟩
  obtain ⟨mvpoly_poly_log_height_le_lem_8, h_step_hyp_59196, h_step_hyp_32818⟩ := hE.IsLinearRecurrenceIffPred (β := ℕ)
  have hsub : Computable₂ (· - · : ℕ → ℕ → ℕ) := Primrec.nat_sub.to_comp
  have h_step_hyp_24042 := computable_eq_lem_490 h_cont_hyp_150
  refine ⟨fun s d => d * G (s + d) + d * (s * (s + 1)), ?_, fun z => ∃ L : List ℕ,
    z.1.1 + core_arithmetic_eq_of_matrix_lem_476 G L z.1.1 ≤ z.2 ∧ ∀ k < z.1.1, ∀ T ∈ mvpoly_poly_log_height_le_lem_8 (List.range z.1.1, z.1.1 - k),
      ∀ Q ∈ l ((z.1.1, z.1.1 - k), core_arithmetic_eq_of_matrix_lem_476 G L k), MatrixLinearNs2128 (((z.1.1, z.1.2), T, Q), L.getD k 0), ?_, ?_⟩
  · exact computable_eq_lem_1072.comp (computable_eq_lem_988.comp snd (h_cont_hyp_150.comp (computable_eq_lem_1072.comp fst snd)))
      (computable_eq_lem_988.comp snd (computable_eq_lem_988.comp fst (computable_eq_lem_1072.comp fst (const 1))))
  · have h5 := hE.comp hPp (f := fun y : ((((((ℕ × List SearchProcedure) × ℕ) × List ℕ) × ℕ) × List ℕ) × List SearchProcedure) =>
        (((y.1.1.1.1.1.1, y.1.1.1.1.1.2), y.1.2, y.2), y.1.1.1.2.getD y.1.1.2 0))
      (pair (pair (pair (fst.comp (fst.comp (fst.comp (fst.comp (fst.comp fst)))))
        (snd.comp (fst.comp (fst.comp (fst.comp (fst.comp fst))))))
        (pair (snd.comp fst) snd)) (computable_eq_lem_486 (snd.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst))))
    have h4 := hE.all h5 (l := fun u : ((((ℕ × List SearchProcedure) × ℕ) × List ℕ) × ℕ) × List ℕ =>
        l ((u.1.1.1.1.1, u.1.1.1.1.1 - u.1.2), core_arithmetic_eq_of_matrix_lem_476 G u.1.1.2 u.1.2))
      (hl.comp (pair (pair (fst.comp (fst.comp (fst.comp (fst.comp fst))))
        (hsub.comp (fst.comp (fst.comp (fst.comp (fst.comp fst)))) (snd.comp fst)))
        (h_step_hyp_24042.comp (snd.comp (fst.comp fst)) (snd.comp fst))))
    have h3 := hE.all h4 (l := fun v : (((ℕ × List SearchProcedure) × ℕ) × List ℕ) × ℕ =>
        mvpoly_poly_log_height_le_lem_8 (List.range v.1.1.1.1, v.1.1.1.1 - v.2))
      (h_step_hyp_59196.comp (pair (Primrec.list_range.to_comp.comp (fst.comp (fst.comp (fst.comp fst))))
        (hsub.comp (fst.comp (fst.comp (fst.comp fst))) snd)))
    have h2 := hE.computable_fld h3 (n := fun w : ((ℕ × List SearchProcedure) × ℕ) × List ℕ => w.1.1.1) (fst.comp (fst.comp fst))
    obtain ⟨_, hle⟩ := Primrec.nat_le
    have hA : Computable fun w : ((ℕ × List SearchProcedure) × ℕ) × List ℕ => w.1.1.1 + core_arithmetic_eq_of_matrix_lem_476 G w.2 w.1.1.1 :=
      computable_eq_lem_1072.comp (fst.comp (fst.comp fst)) (h_step_hyp_24042.comp snd (fst.comp (fst.comp fst)))
    have h_exists_hyp_268 : Computable fun w : ((ℕ × List SearchProcedure) × ℕ) × List ℕ => decide (w.1.1.1 + core_arithmetic_eq_of_matrix_lem_476 G w.2 w.1.1.1 ≤ w.1.2) :=
      (hle.to_comp.comp (hA.pair (snd.comp fst))).of_eq fun _ => decide_eq_decide.2 Iff.rfl
    have h1 := hE.and (ComputablePred.to_re (p := fun w : ((ℕ × List SearchProcedure) × ℕ) × List ℕ =>
        w.1.1.1 + core_arithmetic_eq_of_matrix_lem_476 G w.2 w.1.1.1 ≤ w.1.2) ⟨inferInstance, h_exists_hyp_268⟩) h2
    exact hE.ex h1
  intro N E
  constructor
  · rintro s ⟨L, supp_coeff_le_of_mvpoly_poly_lem_80, h_step_hyp_58940⟩ x hx
    dsimp only at supp_coeff_le_of_mvpoly_poly_lem_80 h_step_hyp_58940
    by_contra polynomial_rings_le_of_mvpoly_poly_lem_152
    have h_le_hyp_284 : ∀ k ≤ N, core_arithmetic_eq_of_matrix_lem_476 G L k ≤ s := fun k hk => (supp_le_lem_24 G L hk).trans (by omega)
    have key : ∀ k ≤ N, WittSubspaceStruct6 (core_arithmetic_eq_of_matrix_lem_476 G L k) N (N - k + 1) x := by
      intro k
      induction k with
      | zero => intro _; simpa [core_arithmetic_eq_of_matrix_lem_476] using linear_recurrence_eq_lem_162 hB N x
      | succ k ih =>
        intro hk T hT h_le_hyp_10528
        have h_mem_hyp_2734 : T.length = N - k := by omega
        have h_lin_indep_not_hyp := ih (by omega)
        rw [show N - k + 1 = T.length + 1 by omega] at h_lin_indep_not_hyp
        have core_arithmetic_exists_lem_630 := convex_measure_prop_lem_1456 G (core_arithmetic_eq_of_matrix_lem_476 G L k) (L.getD k 0)
        rcases hsep _ N T x h_le_hyp_10528 h_lin_indep_not_hyp with hr | ⟨hnd, Q, hQ, hroots⟩
        · exact linear_recurrence_prop_lem_110 hB core_arithmetic_exists_lem_630.2.1 hr
        · rw [h_mem_hyp_2734] at hQ
          have hp := h_step_hyp_58940 k (by omega) T ((h_step_hyp_32818 _ _ _).2 ⟨h_mem_hyp_2734, fun i hi => List.mem_range.2 (h_le_hyp_10528 i hi)⟩) Q hQ
          rcases (h_step_hyp_22144 N E T Q h_le_hyp_10528).1 _ hp G hG hnd x hx hroots with hr | hl'
          · exact linear_recurrence_prop_lem_110 hB core_arithmetic_exists_lem_630.2.2 hr
          · refine absurd (disjoint_supp_le_lem (fun d => ?_) hl') polynomial_rings_le_of_mvpoly_poly_lem_152
            have ht : L.getD k 0 ≤ s := (linear_recurrence_le_lem_102 G L k).trans (h_le_hyp_284 _ hk)
            exact Nat.le_add_right_of_le (Nat.mul_le_mul_left d (h_measurable_hyp_90 (by omega)))
    have matrix_linear_ne_zero_lem_686 := h_le_hyp_11758 _ N x (by simpa using key N le_rfl)
    refine polynomial_rings_le_of_mvpoly_poly_lem_152 (disjoint_supp_le_lem (fun d => ?_) matrix_linear_ne_zero_lem_686)
    have h1 := h_le_hyp_284 N le_rfl
    exact Nat.le_add_left_of_le (Nat.mul_le_mul_left d (Nat.mul_le_mul (by omega) (by omega)))
  · intro hgen
    have build : ∀ m ≤ N, ∃ L : List ℕ, L.length = m ∧ ∀ k < m, ∀ T ∈ mvpoly_poly_log_height_le_lem_8 (List.range N, N - k),
        ∀ Q ∈ l ((N, N - k), core_arithmetic_eq_of_matrix_lem_476 G L k), MatrixLinearNs2128 (((N, E), T, Q), L.getD k 0) := by
      intro m
      induction m with
      | zero => exact fun _ => ⟨[], rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
      | succ m ih =>
        intro hm
        obtain ⟨L, h_le_hyp_606, hL⟩ := ih (by omega)
        obtain ⟨t, ht⟩ := MvpolyPolyStruct6 (mvpoly_poly_log_height_le_lem_8 (List.range N, N - m))
          (fun T s => ∀ Q ∈ l ((N, N - m), core_arithmetic_eq_of_matrix_lem_476 G L m), MatrixLinearNs2128 (((N, E), T, Q), s)) fun T hT =>
            MvpolyPolyStruct6 _ (fun Q s => MatrixLinearNs2128 (((N, E), T, Q), s)) fun Q _ =>
              (h_step_hyp_22144 N E T Q fun i hi => List.mem_range.1 (((h_step_hyp_32818 _ _ _).1 hT).2 i hi)).2
                (List.ne_nil_of_length_pos (by rw [((h_step_hyp_32818 _ _ _).1 hT).1]; omega)) hgen
        refine ⟨L ++ [t], by simp [h_le_hyp_606], fun k hk => ?_⟩
        rw [computable_eq_of_abs_lem G L [t] k (by omega)]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
          exact hL k hk
        · subst hk
          have : (L ++ [t]).getD k 0 = t := by rw [← h_le_hyp_606]; simp
          rw [this]; exact ht t le_rfl
    obtain ⟨L, -, hL⟩ := build N le_rfl
    exact ⟨N + core_arithmetic_eq_of_matrix_lem_476 G L N, L, le_rfl, hL⟩

end Arithmetic2.SearchHeights
