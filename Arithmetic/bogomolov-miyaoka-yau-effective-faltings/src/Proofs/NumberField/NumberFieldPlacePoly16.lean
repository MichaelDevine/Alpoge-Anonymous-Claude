import Proofs.NumberField.NumberFieldPlacePoly20

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs9

open Module AuxNs6291 NumberField AuxNs5946 Polynomial Val
open scoped NNReal Classical

def placeMatrixFinrankDef_5 : Prop := ∀ d J : ℕ, ∃ A : ℝ, 0 ≤ A ∧ numberFieldDef_40 fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d →
  ∀ (P : AuxNs72 F) (X : Frame aux_sym_7787 K) (s r N g n₀ n₁ : ℕ) (b : Fin s → aux_sym_7787) (u : Fin r → Fin s → aux_sym_7787) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (S : Finset (FinitePlace F)) (κ : FinitePlace F → AuxNs75 g J), AuxStruct207 C X b N →
  AuxNs6129 F b u η → aux_sym_2928 aux_sym_7787 K = g → 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ aux_decl_303 n₀ n₁, ∀ j, C.AuxNs243 F (e w j)) →
  AuxNs458 F X b (aux_decl_303 n₀ n₁) e N B → (∀ l ∈ S, l N.factorial = 1 ∧ auxDef_4647 C X g l (κ l).ν (κ l).m) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F),
    AuxNs1833 g n₀ n₁ c q (A * (B + ∑ l ∈ S, aux_sym_225 l + aux_decl_142 F + 1)) ∧ ∀ l ∈ S, l q = l (P.π l) ∧ ∀ v, AuxNs4698 v l → ∀ k,
      AuxNs306 v X b n₀ n₁ (aux_sym_192 e (c k)) (up q) (κ l).ν u 0 (Real.log (v (up (P.π l / P.p l)))) ∧
        AuxNs5263 v X n₀ n₁ (aux_sym_192 e (c k)) (up q) (κ l).ν (κ l).m 0

def placeMatrixFinrankDef_3 : Prop := ∀ d N₀ J : ℕ, ∃ A : ℝ, 0 ≤ A ∧ numberFieldDef_40 fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d →
  ∀ (P : AuxNs72 F) (X : Frame aux_sym_7787 K) (s r g n₀ n₁ : ℕ) (b : Fin s → aux_sym_7787) (u : Fin r → Fin s → aux_sym_7787) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F → ℝ), AuxStruct207 C X b N₀ → AuxNs6129 F b u η → aux_sym_2928 aux_sym_7787 K = g →
  2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ aux_decl_303 n₀ n₁, ∀ j, C.AuxNs243 F (e w j)) →
  AuxNs458 F X b (aux_decl_303 n₀ n₁) e N₀ B → (∀ l, AuxNs1701 C X g l J (R l)) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F),
    AuxNs1833 g n₀ n₁ c q (A * (B + ht b + aux_decl_142 F + 1)) ∧ ∀ (v : AbsoluteValue aux_sym_7787 ℝ) (l : FinitePlace F) (t : ℝ),
      IsNonarchimedean v → 0 < t → (∀ a : F, v (up a) = l a ^ t) →
        (2 * g - 2) * aux_sym_308 v b u r ≤ t * (R l * aux_sym_225 l + (2 * g - 2) * (P.aux_sym_5212 l - Real.log (l N₀.factorial))) ∨
        v (N₀.factorial : aux_sym_7787) = 1 ∧ ∃ k, auxDef_643 v X b n₀ n₁ (aux_sym_192 e (c k)) (up q) J u
          (t * (R l * aux_sym_225 l + (2 * g - 2) * (P.aux_sym_5212 l - Real.log (l N₀.factorial))))

theorem aux_lem_32434 (pl : AuxNs1230) (V : Val.AuxNs263) (hF : aux_decl_748) (cg : placeValuationLogDef) (aux_sym_8675 : placeFinsetDef_3) (lm : placeMatrixDetDef_3) :
    placeMatrixFinrankDef_5 := by
  intro d J
  obtain ⟨A, hA, hp⟩ := pl.patch d
  refine ⟨A * (J + 2), by positivity, ?_⟩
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
          (∀ w ∈ aux_decl_303 n₀ n₁, (c w).det ≠ 0) ∧ ∀ v β, AuxNs4698 v l → ⇑v = aux_decl_53 β →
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

theorem aux_lem_20834 (pl : AuxNs1230) (aux_sym_1403 : AuxStruct317) (ce : placeMatrixFinrankDef_5) : placeMatrixFinrankDef_3 := by
  intro d N₀ J
  obtain ⟨A, hA, hce⟩ := ce d J
  choose Cb h_step_8670 h_step_21078 using fun s => aux_sym_1403.aux_sym_8494 d s
  have hS : 0 ≤ ∑ s ∈ Finset.range (N₀ + 1), Cb s := Finset.sum_nonneg fun s _ => h_step_8670 s
  refine ⟨A * (∑ s ∈ Finset.range (N₀ + 1), Cb s + 1), by positivity, ?_⟩
  intro F K _ _ _ _ _ _ n C hd P X s r g n₀ n₁ b u η B e R h_step_52623 hmo hgen hg h₀ h₁ hodd aux_sym_8683 h_step_55425 hR
  obtain ⟨S₀, h_step_11691, h_step_51652⟩ := h_step_21078 s F hd b h_step_52623.points
  have hν : ∀ l, ∃ κ : AuxNs75 g J, R l < 2 * g - 2 → auxDef_4647 C X g l κ.ν κ.m ∧ κ.aux_sym_2102 ≤ R l := fun l =>
    (hR l).elim (fun h => ⟨0, fun h' => (h'.not_ge h).elim⟩) fun ⟨κ, h⟩ => ⟨κ, fun _ => h⟩
  choose ν hν using hν
  obtain ⟨c, q, ⟨hq, hq', hc⟩, h_step_35614⟩ := hce F K n C hd P X s r N₀ g n₀ n₁ b u η B e
    (S₀.filter fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1) ν h_step_52623 hmo hgen hg h₀ h₁ hodd aux_sym_8683 h_step_55425
    fun l hl => ⟨(Finset.mem_filter.1 hl).2.2, (hν l (Finset.mem_filter.1 hl).2.1).1⟩
  have hh : A * (B + ∑ l ∈ S₀.filter fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1, aux_sym_225 l + aux_decl_142 F + 1) ≤
      A * (∑ s ∈ Finset.range (N₀ + 1), Cb s + 1) * (B + ht b + aux_decl_142 F + 1) := by
    have aux_sym_989 : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
    have hL := (pl.plain F).2.2.2.1
    have hB : 0 ≤ B := by obtain ⟨κ, _, h, _⟩ := h_step_55425; simpa using h ∅
    have aux_sym_2778 : Cb s ≤ ∑ s ∈ Finset.range (N₀ + 1), Cb s :=
      Finset.single_le_sum (fun s _ => h_step_8670 s) (Finset.mem_range.2 (by have := h_step_52623.le; omega))
    have y2 := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset
      (fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1) S₀) fun l _ _ => (P.aux_lem_9971 l).le).trans h_step_11691
    have h_step_28263 : Cb s * (ht b + 1) ≤ (∑ s ∈ Finset.range (N₀ + 1), Cb s) * (B + ht b + aux_decl_142 F + 1) :=
      mul_le_mul aux_sym_2778 (by linarith) (by positivity) hS
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hA
  refine ⟨c, q, ⟨hq, hq'.trans hh, fun k w hw => ⟨(hc k w hw).1, fun i => ((hc k w hw).2 i).trans hh⟩⟩, ?_⟩
  clear hh hc hq' hce h_step_21078
  intro v l t aux_sym_6589 ht e
  have ha : AuxNs4698 v l := ⟨aux_sym_6589, t, ht, e⟩
  have hχ : (0 : ℝ) ≤ 2 * g - 2 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  obtain ⟨-, p1, p2⟩ := aux_sym_1403.pole v s r b u
  obtain ⟨p2, aux_sym_838⟩ := p2 aux_sym_6589 _ (P.prime l).ne_zero (hmo.fin v aux_sym_6589 _ (P.prime l) (ha.aux_lt_lem_25 (P.lt l)))
  have hn := P.aux_lem_9971 l
  have hr := P.le_of_place_lem_34 l
  have aux_sym_6804 : 0 < l (N₀.factorial : F) := FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 N₀.factorial_ne_zero)
  have hN1 : l (N₀.factorial : F) ≤ 1 := (ha.aux_lem_507 _).1 (by simpa using aux_le_lem_4886 aux_sym_6589 N₀.factorial)
  have hN := Real.log_nonpos aux_sym_6804.le hN1
  have h_step_12408 : 0 ≤ R l * aux_sym_225 l := mul_nonneg ((hR l).elim hχ.trans fun ⟨κ, _, h⟩ => le_trans (add_nonneg
    (mul_nonneg hχ (sub_nonneg.2 κ.aux_sym_2839)) (mul_nonneg zero_le_three κ.aux_le_lem_7300)) h) hn.le
  have e1 : v (up (P.π l / P.p l)) = Real.exp (t * P.aux_sym_5212 l) := by
    rw [e, AuxNs72.aux_sym_5212, Real.rpow_def_of_pos (by rw [map_div₀]; exact div_pos (P.aux_sym_233 l) (P.aux_lt_lem_18 l)), mul_comm]
  have all : aux_sym_308 v b u 1 ≤ t * (P.aux_sym_5212 l + aux_sym_225 l) := by
    refine p1 _ (by positivity) fun a π => ?_
    have e2 : v (P.p l) = Real.exp (-(t * (P.aux_sym_5212 l + aux_sym_225 l))) := by
      have := e (P.p l)
      rw [Real.rpow_def_of_pos (P.aux_lt_lem_18 l), up, map_natCast (algebraMap F aux_sym_7787)] at this
      rw [this, P.aux_eq_lem_11458]; congr 1; ring
    have := aux_sym_838 a π
    rw [map_mul, e2, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one] at this
    exact this
  have all' := mul_le_mul_of_nonneg_left (p2.trans all) hχ
  have aux_sym_7014 := mul_nonneg ht.le (mul_nonneg hχ (neg_nonneg.2 hN))
  have aux_sym_619 := mul_nonneg ht.le h_step_12408
  by_cases c1 : R l < 2 * g - 2
  swap
  · have := not_lt.1 c1
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hn.le) ht.le
    exact .inl (by nlinarith)
  by_cases c2 : l (N₀.factorial : F) = 1
  swap
  · have h1 := Real.log_le_log aux_sym_6804 (P.top l _ (hN1.lt_of_ne c2))
    rw [P.size, Real.log_exp] at h1
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hχ) ht.le
    exact .inl (by nlinarith)
  by_cases aux_sym_10146 : l ∈ S₀
  swap
  · have h1 := h_step_51652 l aux_sym_10146 v ha
    have h2 := aux_sym_1403.unit F P s r b u η v l h_step_52623.points hmo ha h1
    have h3 : aux_sym_308 v b u r ≤ t * P.aux_sym_5212 l := p2.trans (p1 _ (by positivity) fun a π => by
      by_cases hπ : π.1 = π.2
      · simp [aux_sym_326, hπ, (Real.exp_pos _).le]
      · rw [aux_sym_326, map_div₀, h1.2 _ _ hπ, div_one, ← e1, sub_eq_add_neg]
        exact (aux_sym_6589 _ _).trans (max_le (h2 a _) (by rw [v.map_neg]; exact h2 a _)))
    have := mul_le_mul_of_nonneg_left h3 hχ
    exact .inl (by nlinarith)
  obtain ⟨h1, h2⟩ := h_step_35614 l (Finset.mem_filter.2 ⟨aux_sym_10146, c1, c2⟩)
  obtain ⟨h3, h_step_54981⟩ := h2 v ha ⟨0, by omega⟩
  rw [e1, Real.log_exp] at h3
  refine .inr ⟨ha.aux_eq_lem_14 c2, _, ν l, _, by positivity, h3, h_step_54981, ?_⟩
  have h4 : aux_sym_358 v (up q) = t * aux_sym_225 l := by
    rw [aux_sym_358, e, h1, P.size, Real.log_rpow (Real.exp_pos _), Real.log_exp, mul_neg, neg_neg]
    exact max_eq_right (by positivity)
  have h5 := mul_le_mul_of_nonneg_right (hν l c1).2 (mul_pos ht hn).le
  have aux_sym_10106 := mul_nonneg (sub_nonneg.2 (ν l).aux_sym_2839) (mul_pos ht hn).le
  have h7 := mul_le_mul_of_nonneg_left p2 hχ
  have h_step_21241 : max (t * P.aux_sym_5212 l) (aux_sym_308 v b u 1 - (ν l).α * (t * aux_sym_225 l)) ≤ t * P.aux_sym_5212 l + (1 - (ν l).α) * (t * aux_sym_225 l) :=
    max_le (by linarith) (by linarith)
  have h_step_256 := mul_le_mul_of_nonneg_left h_step_21241 hχ
  rw [AuxNs75.aux_sym_2102] at h5
  rw [h4]
  linarith

end aux_sym_5167.AuxNs6225.AuxNs9
