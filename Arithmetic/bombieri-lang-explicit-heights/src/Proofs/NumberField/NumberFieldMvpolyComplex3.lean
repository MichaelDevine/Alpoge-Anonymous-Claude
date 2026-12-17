import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation77

noncomputable section

namespace aux_sym_5167.AuxNs5782

open MvPolynomial NumberField V.aux_sym_956 V.aux_sym_7037 Computable

namespace AuxNs2313

def aux_sym_302 (G : ℕ → ℕ) (a t : ℕ) : ℕ := a * a + a + 1 + (G t + t)

def aux_sym_5807 (G : ℕ → ℕ) (L : List ℕ) : ℕ → ℕ
  | 0 => 2
  | k + 1 => aux_sym_302 G (aux_sym_5807 G L k) (L.getD k 0)

lemma aux_lem_27545 (G : ℕ → ℕ) (a t : ℕ) : a ≤ aux_sym_302 G a t ∧ a * a + a + 1 ≤ aux_sym_302 G a t ∧ G t + t ≤ aux_sym_302 G a t := by
  unfold aux_sym_302; generalize a * a = p; generalize G t = q; omega

lemma aux_sym_6693 (G : ℕ → ℕ) (L : List ℕ) : Monotone (aux_sym_5807 G L) :=
  monotone_nat_of_le_succ fun _ => (aux_lem_27545 G _ _).1

lemma le_of_list_lem_17 (G : ℕ → ℕ) (L : List ℕ) (k : ℕ) : L.getD k 0 ≤ aux_sym_5807 G L (k + 1) := by
  have := (aux_lem_27545 G (aux_sym_5807 G L k) (L.getD k 0)).2.2
  simp only [aux_sym_5807]; omega

lemma list_le_lem (G : ℕ → ℕ) (L M : List ℕ) : ∀ k ≤ L.length, aux_sym_5807 G (L ++ M) k = aux_sym_5807 G L k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [aux_sym_5807]
    rw [list_le_lem G L M k (by omega), List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      ← List.getD_eq_getElem?_getD]

lemma computable_of_list_lem_17 {α : Type} [Primcodable α] {f : α → List ℕ} {g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a => (f a).getD (g a) 0 :=
  (option_getD (list_getElem?.comp hf hg) (const 0)).of_eq fun a => by simp [List.getD_eq_getElem?_getD]

lemma computable_lem_696 : Computable₂ (· + · : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp

lemma computable_lem_634 : Computable₂ (· * · : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp

lemma computable_lem_301 {G : ℕ → ℕ} (hG : Computable G) : Computable₂ (aux_sym_302 G) :=
  computable_lem_696.comp (computable_lem_696.comp (computable_lem_696.comp (computable_lem_634.comp fst fst) fst) (const 1))
    (computable_lem_696.comp (hG.comp snd) snd)

lemma computable_lem_303 {G : ℕ → ℕ} (hG : Computable G) : Computable₂ (aux_sym_5807 G) := by
  refine (nat_rec snd (const 2) (h := fun p q => aux_sym_302 G q.2 (p.1.getD q.1 0))
    ((computable_lem_301 hG).comp (snd.comp snd) (computable_of_list_lem_17 (fst.comp fst) (fst.comp snd)))).of_eq fun p => ?_
  obtain ⟨L, k⟩ := p
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun a => aux_sym_302 G a (L.getD k 0)) ih

lemma of_complex_list_lem_3 (hB : AuxNs3435) {s s' : ℕ} {T : List ℕ} {x : ℕ → ℂ} (h : s ≤ s') (hr : AuxNs2918 s T x) :
    AuxNs2918 s' T x := by
  obtain ⟨H, h0, hb, hz⟩ := hr
  exact ⟨H, h0, (hB _ Unit s s' H 0).1 h hb, hz⟩

lemma aux_lem_16883 {c c' : ℕ → ℕ} (h : ∀ d, c d ≤ c' d) {N : ℕ} {x : ℕ → ℂ} (hl : AuxNs1402 c N x) : AuxNs1402 c' N x := by
  intro F _ _ i y hy
  refine (hl F i y hy).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h _) ?_)
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h1
  linarith

lemma aux_sym_2055 (hB : AuxNs3435) (N : ℕ) (x : ℕ → ℂ) : auxDef_230 2 N (N + 1) x := by
  intro T hT hlt
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun l : Fin T.length => (⟨T.get l, hlt _ (List.get_mem _ _)⟩ : Fin N)) (by simp [hT])
  have aux_sym_7719 : T.get i = T.get j := congrArg Fin.val he
  have hX := (hB (Fin T.length) Unit 1 1 0 0).2.2.1
  refine ⟨X i - X j, sub_ne_zero.mpr ((X_injective (R := ℤ)).ne hij), ?_, ?_⟩
  · rw [sub_eq_add_neg]
    exact (hB (Fin T.length) Unit 1 1 (X i) (-X j)).2.2.2.2.2.1 (hX i) ((hB _ Unit 1 1 (X j) 0).2.2.2.2.1 (hX j))
  · simp only [map_sub, aeval_X, aux_sym_7719, sub_self]

lemma aux_decl_428 {γ : Type} (S : List γ) (R : γ → ℕ → Prop) (h : ∀ g ∈ S, ∃ s₀, ∀ s, s₀ ≤ s → R g s) :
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

end AuxNs2313

open AuxNs2313 in
theorem aux_lem_2245 : AuxNs2313 := by
  rintro ⟨G, h_step_32086, h_step_40784, hG⟩ hB hE ⟨l, hl, hsep⟩ h_step_42221 ⟨aux_sym_8204, hPp, h_step_19583⟩
  obtain ⟨aux_sym_6351, h_step_52380, h_step_28922⟩ := hE.aux_sym_6779 (β := ℕ)
  have hsub : Computable₂ (· - · : ℕ → ℕ → ℕ) := Primrec.nat_sub.to_comp
  have h_step_21305 := computable_lem_303 h_step_32086
  refine ⟨fun s d => d * G (s + d) + d * (s * (s + 1)), ?_, fun z => ∃ L : List ℕ,
    z.1.1 + aux_sym_5807 G L z.1.1 ≤ z.2 ∧ ∀ k < z.1.1, ∀ T ∈ aux_sym_6351 (List.range z.1.1, z.1.1 - k),
      ∀ Q ∈ l ((z.1.1, z.1.1 - k), aux_sym_5807 G L k), aux_sym_8204 (((z.1.1, z.1.2), T, Q), L.getD k 0), ?_, ?_⟩
  · exact computable_lem_696.comp (computable_lem_634.comp snd (h_step_32086.comp (computable_lem_696.comp fst snd)))
      (computable_lem_634.comp snd (computable_lem_634.comp fst (computable_lem_696.comp fst (const 1))))
  · have h5 := hE.comp hPp (f := fun y : ((((((ℕ × List AuxNs44) × ℕ) × List ℕ) × ℕ) × List ℕ) × List AuxNs44) =>
        (((y.1.1.1.1.1.1, y.1.1.1.1.1.2), y.1.2, y.2), y.1.1.1.2.getD y.1.1.2 0))
      (pair (pair (pair (fst.comp (fst.comp (fst.comp (fst.comp (fst.comp fst)))))
        (snd.comp (fst.comp (fst.comp (fst.comp (fst.comp fst))))))
        (pair (snd.comp fst) snd)) (computable_of_list_lem_17 (snd.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst))))
    have h4 := hE.all h5 (l := fun u : ((((ℕ × List AuxNs44) × ℕ) × List ℕ) × ℕ) × List ℕ =>
        l ((u.1.1.1.1.1, u.1.1.1.1.1 - u.1.2), aux_sym_5807 G u.1.1.2 u.1.2))
      (hl.comp (pair (pair (fst.comp (fst.comp (fst.comp (fst.comp fst))))
        (hsub.comp (fst.comp (fst.comp (fst.comp (fst.comp fst)))) (snd.comp fst)))
        (h_step_21305.comp (snd.comp (fst.comp fst)) (snd.comp fst))))
    have h3 := hE.all h4 (l := fun v : (((ℕ × List AuxNs44) × ℕ) × List ℕ) × ℕ =>
        aux_sym_6351 (List.range v.1.1.1.1, v.1.1.1.1 - v.2))
      (h_step_52380.comp (pair (Primrec.list_range.to_comp.comp (fst.comp (fst.comp (fst.comp fst))))
        (hsub.comp (fst.comp (fst.comp (fst.comp fst))) snd)))
    have h2 := hE.computable_fld h3 (n := fun w : ((ℕ × List AuxNs44) × ℕ) × List ℕ => w.1.1.1) (fst.comp (fst.comp fst))
    obtain ⟨_, hle⟩ := Primrec.nat_le
    have hA : Computable fun w : ((ℕ × List AuxNs44) × ℕ) × List ℕ => w.1.1.1 + aux_sym_5807 G w.2 w.1.1.1 :=
      computable_lem_696.comp (fst.comp (fst.comp fst)) (h_step_21305.comp snd (fst.comp (fst.comp fst)))
    have h_step_31253 : Computable fun w : ((ℕ × List AuxNs44) × ℕ) × List ℕ => decide (w.1.1.1 + aux_sym_5807 G w.2 w.1.1.1 ≤ w.1.2) :=
      (hle.to_comp.comp (hA.pair (snd.comp fst))).of_eq fun _ => decide_eq_decide.2 Iff.rfl
    have h1 := hE.and (ComputablePred.to_re (p := fun w : ((ℕ × List AuxNs44) × ℕ) × List ℕ =>
        w.1.1.1 + aux_sym_5807 G w.2 w.1.1.1 ≤ w.1.2) ⟨inferInstance, h_step_31253⟩) h2
    exact hE.ex h1
  intro N E
  constructor
  · rintro s ⟨L, aux_sym_7917, h_step_52168⟩ x hx
    dsimp only at aux_sym_7917 h_step_52168
    by_contra aux_sym_8976
    have h_step_998 : ∀ k ≤ N, aux_sym_5807 G L k ≤ s := fun k hk => (aux_sym_6693 G L hk).trans (by omega)
    have key : ∀ k ≤ N, auxDef_230 (aux_sym_5807 G L k) N (N - k + 1) x := by
      intro k
      induction k with
      | zero => intro _; simpa [aux_sym_5807] using aux_sym_2055 hB N x
      | succ k ih =>
        intro hk T hT h_step_37502
        have h_step_35489 : T.length = N - k := by omega
        have h_step_32633 := ih (by omega)
        rw [show N - k + 1 = T.length + 1 by omega] at h_step_32633
        have aux_sym_5024 := aux_lem_27545 G (aux_sym_5807 G L k) (L.getD k 0)
        rcases hsep _ N T x h_step_37502 h_step_32633 with hr | ⟨hnd, Q, hQ, hroots⟩
        · exact of_complex_list_lem_3 hB aux_sym_5024.2.1 hr
        · rw [h_step_35489] at hQ
          have hp := h_step_52168 k (by omega) T ((h_step_28922 _ _ _).2 ⟨h_step_35489, fun i hi => List.mem_range.2 (h_step_37502 i hi)⟩) Q hQ
          rcases (h_step_19583 N E T Q h_step_37502).1 _ hp G hG hnd x hx hroots with hr | hl'
          · exact of_complex_list_lem_3 hB aux_sym_5024.2.2 hr
          · refine absurd (aux_lem_16883 (fun d => ?_) hl') aux_sym_8976
            have ht : L.getD k 0 ≤ s := (le_of_list_lem_17 G L k).trans (h_step_998 _ hk)
            exact Nat.le_add_right_of_le (Nat.mul_le_mul_left d (h_step_40784 (by omega)))
    have aux_sym_8854 := h_step_42221 _ N x (by simpa using key N le_rfl)
    refine aux_sym_8976 (aux_lem_16883 (fun d => ?_) aux_sym_8854)
    have h1 := h_step_998 N le_rfl
    exact Nat.le_add_left_of_le (Nat.mul_le_mul_left d (Nat.mul_le_mul (by omega) (by omega)))
  · intro hgen
    have build : ∀ m ≤ N, ∃ L : List ℕ, L.length = m ∧ ∀ k < m, ∀ T ∈ aux_sym_6351 (List.range N, N - k),
        ∀ Q ∈ l ((N, N - k), aux_sym_5807 G L k), aux_sym_8204 (((N, E), T, Q), L.getD k 0) := by
      intro m
      induction m with
      | zero => exact fun _ => ⟨[], rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
      | succ m ih =>
        intro hm
        obtain ⟨L, h_step_2181, hL⟩ := ih (by omega)
        obtain ⟨t, ht⟩ := aux_decl_428 (aux_sym_6351 (List.range N, N - m))
          (fun T s => ∀ Q ∈ l ((N, N - m), aux_sym_5807 G L m), aux_sym_8204 (((N, E), T, Q), s)) fun T hT =>
            aux_decl_428 _ (fun Q s => aux_sym_8204 (((N, E), T, Q), s)) fun Q _ =>
              (h_step_19583 N E T Q fun i hi => List.mem_range.1 (((h_step_28922 _ _ _).1 hT).2 i hi)).2
                (List.ne_nil_of_length_pos (by rw [((h_step_28922 _ _ _).1 hT).1]; omega)) hgen
        refine ⟨L ++ [t], by simp [h_step_2181], fun k hk => ?_⟩
        rw [list_le_lem G L [t] k (by omega)]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
          exact hL k hk
        · subst hk
          have : (L ++ [t]).getD k 0 = t := by rw [← h_step_2181]; simp
          rw [this]; exact ht t le_rfl
    obtain ⟨L, -, hL⟩ := build N le_rfl
    exact ⟨N + aux_sym_5807 G L N, L, le_rfl, hL⟩

end aux_sym_5167.AuxNs5782
