module
public import Foundations.Finset.FinsetEqZero

@[expose] public section

namespace aux_sym_6343
open Finset
set_option linter.unusedSectionVars false

variable {K V W X Y : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype W]
  [DecidableEq W] [Inhabited W] [Fintype X] [Fintype Y] {φ : aux_decl_822 K V → ℝ}

def up (f : V → W) (T : (V → X) → K) (z : W → X) : K := T fun v => z (f v)

lemma aux_sym_5458.ext' (h : aux_sym_5458 φ) (f : V → W) (σ : W → V) (hσ : ∀ v, σ (f v) = v) (B : aux_decl_822 K W → ℝ)
    (aux_sym_10729 : B 1 = 1) (aux_sym_1872 : ∀ S T, B (S * T) = B S * B T)
    (aux_sym_9057 : ∀ (T : aux_decl_822 K V) S, AuxNs451 (up f T.f) S.f → φ T ≤ B S) :
    ∃ φ' : aux_decl_822 K W → ℝ, aux_sym_5458 φ' ∧ (∀ S, 0 < B S → φ' S ≤ B S) ∧
      ∀ T : aux_decl_822 K V, φ T ≤ φ' (aux_sym_5630 (up f T.f)) := by
  let E : aux_decl_822 K W → Set ℝ := fun U =>
    {r | ∃ (T : aux_decl_822 K V) (S : aux_decl_822 K W), 0 < B S ∧ AuxNs451 (up f T.f) (aux_sym_6806 U.f S.f) ∧ r = φ T / B S}
  have hi : ∀ U (T : aux_decl_822 K V) S, 0 < B S → AuxNs451 (up f T.f) (aux_sym_6806 U.f S.f) → φ T ≤ sSup (E U) * B S :=
    fun U T S hS R => by
      rw [← div_le_iff₀ hS]
      refine le_csSup ⟨B U, ?_⟩ ⟨T, S, hS, R, rfl⟩
      rintro _ ⟨T, S, hS, R, rfl⟩
      rw [div_le_iff₀ hS, ← aux_sym_1872]; exact aux_sym_9057 T (U * S) R
  have z0 : ∀ U : aux_decl_822 K W, AuxNs451 (up f (0 : (V → Empty) → K)) (aux_sym_6806 U.f (1 : aux_decl_822 K W).f) := fun U =>
    ⟨0, fun x => (x default).elim⟩
  have lo : ∀ U b, (∀ (T : aux_decl_822 K V) S, 0 < B S → AuxNs451 (up f T.f) (aux_sym_6806 U.f S.f) → φ T ≤ b * B S) →
      sSup (E U) ≤ b := fun U b H => csSup_le ⟨_, aux_sym_5630 _, 1, by simp [aux_sym_10729], z0 U, rfl⟩ (by
    rintro _ ⟨T, S, hS, R, rfl⟩; rw [div_le_iff₀ hS]; exact H T S hS R)
  have nn : ∀ U, 0 ≤ sSup (E U) := fun U => by
    simpa [aux_sym_10729, h.zero] using hi U (aux_sym_5630 _) 1 (by simp [aux_sym_10729]) (z0 U)
  have hψ : AuxStruct2 fun U => sSup (E U) := ⟨fun S T H => lo _ _ fun T' S' hS R =>
      hi T T' S' hS (R.trans (H.mul (AuxNs451.aux_sym_169 _))),
    fun X _ F G => lo _ _ fun T S hS ⟨A, hA⟩ => by
      rcases isEmpty_or_nonempty T.X with e | ⟨⟨x0⟩⟩
      · have : T = aux_sym_5630 (0 : (V → T.X) → K) := congrArg aux_sym_5630 (Subsingleton.elim T.f 0)
        rw [this, h.zero]; exact mul_nonneg (add_nonneg (nn _) (nn _)) hS.le
      let c : ((W → X) → K) → (V → T.X) → K := fun F x => ∑ y : W → X × S.X,
        (∏ v, A v (if f (σ v) = v then x (σ v) else x0) (y v)) * aux_sym_6806 F S.f y
      have hc : ∀ F, AuxNs451 (up f (c F)) (aux_sym_6806 F S.f) := fun F =>
        ⟨fun v s => A v (if f (σ v) = v then s else x0), fun x => sum_congr rfl fun y _ => by
          congr 1; refine prod_congr rfl fun v _ => ?_
          by_cases q : f (σ v) = v <;> simp [q]⟩
      have : T = aux_sym_5630 (c F + c G) := congrArg aux_sym_5630 (funext fun x => by
        have := hA fun v => if f (σ v) = v then x (σ v) else x0
        simp only [up, hσ, if_true] at this
        rw [this]; simp [c, aux_sym_6806, add_mul, mul_add, sum_add_distrib])
      have a := h.add _ (c F) (c G)
      rw [← this] at a
      linarith [hi (aux_sym_5630 F) (aux_sym_5630 (c F)) S hS (hc F), hi (aux_sym_5630 G) (aux_sym_5630 (c G)) S hS (hc G)],
    fun X _ => le_antisymm (lo _ _ fun T S hS ⟨A, hA⟩ => by
      have : T = aux_sym_5630 (0 : (V → T.X) → K) := congrArg aux_sym_5630 (funext fun x => by
        simpa [up, hσ, aux_sym_6806] using hA fun v => x (σ v))
      rw [this, h.zero, zero_mul]) (nn _)⟩
  obtain ⟨φ', h', H⟩ := hψ.aux_sym_251 (le_antisymm (lo _ _ fun T S hS R => by
      simpa [aux_sym_1872, aux_sym_10729] using aux_sym_9057 T (1 * S) R) (by
      simpa [aux_sym_10729, h.one] using hi 1 1 1 (by simp [aux_sym_10729])
        (AuxNs451.sub' (fun _ _ => ((), ())) fun _ => (mul_one _).symm)))
    ({r | ∃ S, 0 < B S ∧ r = (1, S, B S, 1)} ∪ {r | ∃ T, r = (φ T, 1, 1, aux_sym_5630 (up f T.f))}) (by
      rintro _ (⟨S, hS, rfl⟩ | ⟨T, rfl⟩) U
      · rw [one_mul]
        refine lo _ _ fun T S' hS' R => (hi (1 * U) T (S * S') (by rw [aux_sym_1872]; positivity) (R.trans
          (AuxNs451.sub' (S := aux_sym_6806 (aux_sym_6806 S.f U.f) S'.f) (T := aux_sym_6806 (aux_sym_6806 (1 : aux_decl_822 K W).f U.f) (aux_sym_6806 S.f S'.f))
          (fun _ s => (((), s.1.2), s.1.1, s.2)) fun x => by
            show _ * _ * _ = 1 * _ * (_ * _); ring))).trans (le_of_eq ?_)
        rw [aux_sym_1872]; ring
      · rw [one_mul]
        rcases (h.aux_sym_189 T).eq_or_lt with h0 | h0
        · simpa [← h0] using nn _
        simp only
        rw [← le_div_iff₀' h0]
        refine lo _ _ fun T' S hS R => ?_
        rw [div_mul_eq_mul_div, le_div_iff₀' h0, ← h.mul]
        exact hi (aux_sym_5630 (up f T.f) * U) (T * T') S hS (((AuxNs451.aux_sym_169 (up f T.f)).mul R).trans
          (AuxNs451.sub' (S := aux_sym_6806 (up f T.f) (aux_sym_6806 (aux_sym_6806 (1 : aux_decl_822 K W).f U.f) S.f))
          (T := aux_sym_6806 (aux_sym_6806 (up f T.f) U.f) S.f) (fun _ s => ((s.1, s.2.1.2), s.2.2)) fun x => by
            show _ * (1 * _ * _) = _ * _ * _; ring)))
  exact ⟨φ', h', fun S hS => by simpa [h'.one] using H _ (Or.inl ⟨S, hS, rfl⟩),
    fun T => by simpa [h'.one] using H _ (Or.inr ⟨T, rfl⟩)⟩

def push (σ : W → V) (T : (W → X) → K) (z : V → W → X) : K := T fun w => z (σ w) w

lemma AuxNs451.push (σ : W → V) {S : (W → X) → K} {T : (W → Y) → K} (h : AuxNs451 S T) :
    AuxNs451 (push σ S) (push σ T) := by
  obtain ⟨A, hA⟩ := h
  rcases isEmpty_or_nonempty Y with e | ⟨⟨aux_sym_3129⟩⟩
  · exact ⟨0, fun x => by simp [aux_sym_6343.push, hA]⟩
  refine ⟨fun v s t => ∏ w, if σ w = v then A w (s w) (t w) else aux_sym_294 (t w = aux_sym_3129), fun x => ?_⟩
  simp only [aux_sym_6343.push, hA]
  refine Fintype.sum_of_injective (fun η v w => if σ w = v then η w else aux_sym_3129)
    (fun a b e => funext fun w => by simpa using congrFun (congrFun e (σ w)) w) _ _
    (fun y hy => by_contra fun hc => hy ⟨fun w => y (σ w) w, funext fun v => funext fun w => ?_⟩)
    fun η => ?_
  · have := prod_ne_zero_iff.1 (prod_ne_zero_iff.1 (left_ne_zero_of_mul hc) v (mem_univ _)) w
      (mem_univ _)
    by_cases q : σ w = v
    · simp [q]
    · simp only [q, if_false] at this ⊢
      exact (by_contra fun e => this (aux_sym_7818 e) : y v w = aux_sym_3129).symm
  · rw [prod_comm]
    simp only [if_true]
    congr 1
    refine prod_congr rfl fun w _ => ?_
    rw [Fintype.prod_eq_single (σ w) fun v aux_sym_6589 => by simp [aux_sym_6589.symm]]; simp

theorem aux_sym_5458.aux_sym_4646 (h : aux_sym_5458 φ) (f : V → W) {n : ℕ} (hn : 0 < n) (σ : ℕ → W → V)
    (hσ : ∀ ω v, σ ω (f v) = v) : ∃ φ' : aux_decl_822 K W → ℝ, aux_sym_5458 φ' ∧
      (∀ T : aux_decl_822 K V, φ T ≤ φ' (aux_sym_5630 fun z : W → T.X => T.f fun v => z (f v))) ∧
      (∀ u v, d φ' (f u) (f v) = d φ u v) ∧
      ∀ a b, n * d φ' a b ≤ ∑ ω ∈ range n, d φ (σ ω a) (σ ω b) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨φ', h', H1, H2⟩ := h.ext' f (σ 0) (hσ 0)
    (fun S => (∏ ω ∈ range n, φ (aux_sym_5630 (push (σ ω) S.f))) ^ (n:ℝ)⁻¹)
    (by rw [prod_eq_one (f := fun ω => φ (aux_sym_5630 (push (σ ω) (1 : aux_decl_822 K W).f))) fun ω _ =>
          le_antisymm (h.aux_lem_1651 default fun _ => 1)
          (h.aux_sym_95 _ (fun _ _ => ()) one_ne_zero), Real.one_rpow])
    (fun S T => by
      rw [← Real.mul_rpow (prod_nonneg fun _ _ => h.aux_sym_189 _) (prod_nonneg fun _ _ => h.aux_sym_189 _),
        ← prod_mul_distrib]
      congr 1
      refine prod_congr rfl fun ω _ => ?_
      rw [← h.mul']
      exact le_antisymm (h.aux_sym_60 (S := push _ (aux_sym_6806 S.f T.f))
        (fun _ s => (fun w => (s w).1, fun w => (s w).2)) fun _ => rfl)
        (h.aux_sym_60 (T := push _ (aux_sym_6806 S.f T.f)) (fun _ s w => (s.1 w, s.2 w)) fun _ => rfl))
    fun T S R => by
      rw [Real.le_rpow_inv_iff_of_pos (h.aux_sym_189 _) (prod_nonneg fun _ _ => h.aux_sym_189 _) n0,
        Real.rpow_natCast]
      refine le_trans (by simp) (prod_le_prod₀ (f := fun _ => φ T) (fun _ _ => h.aux_sym_189 _)
        fun ω _ => le_trans ?_ (h.aux_sym_81 (R.push (σ ω))))
      exact h.aux_sym_60 (S := T.f) (fun _ s _ => s) fun x => by simp [push, up, hσ]
  have key : ∀ a b, n * d φ' a b ≤ ∑ ω ∈ range n, d φ (σ ω a) (σ ω b) := fun a b => by
    have := H1 (aux_sym_5630 (aux_sym_3790 K Bool a b b)) (Real.rpow_pos_of_pos (prod_pos fun ω _ => one_pos.trans_le
      (h.aux_sym_95 _ (fun _ _ => true) (by simp [push, aux_sym_3790]))) _)
    rw [Real.le_rpow_inv_iff_of_pos (h'.aux_sym_189 _) (prod_nonneg fun _ _ => h.aux_sym_189 _) n0,
      h'.tripleEqualityIndicator_value_bool, ← Real.rpow_mul two_pos.le, mul_comm] at this
    refine aux_lem_30150 (this.trans ?_)
    rw [Real.rpow_sum_of_pos two_pos]
    refine prod_le_prod₀ (fun _ _ => h.aux_sym_189 _) fun ω _ => ?_
    have := h.aux_decl_128 (X := Bool) (r := 1) (by simp) (σ ω a) (σ ω b)
      (fun (s : W → Bool) i => aux_sym_294 (s a = i)) fun s i => aux_sym_294 (i = s b)
    simp only [sum_eq_lem_914, one_mul] at this
    exact le_trans (h.aux_sym_60 (fun _ s => s) fun x => by simp [push, aux_sym_3790]) this
  refine ⟨φ', h', H2, fun u v => le_antisymm (le_of_mul_le_mul_left ((key ..).trans ?_) n0)
    (aux_lem_30150 ?_), key⟩
  · simp [hσ]
  · rw [d, d, ← h.tripleEqualityIndicator_value_bool, ← h'.tripleEqualityIndicator_value_bool]; exact H2 (aux_sym_5630 (aux_sym_3790 K Bool u v v))

lemma aux_sym_5458.sum_lt_lem_32 (h : aux_sym_5458 φ) {k k' n : ℕ} (h1 : k ≤ k') (h2 : k' ≤ n) (a b x : V) :
    ∑ ω ∈ range n, d φ (if ω < k then a else x) (if ω < k' then b else x) =
      k * d φ a b + (k' - k) * d φ x b := by
  have c : ∀ k ≤ n, ∑ ω ∈ range n, (if ω < k then (1:ℝ) else 0) = k := fun k hk => by
    rw [sum_boole, show (range n).filter (· < k) = range k by ext; simp; omega, card_range]
  rw [← c k (h1.trans h2), ← c k' h2, ← sum_sub_distrib, sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  split_ifs <;> simp [h.aux_sym_5506]; omega

end aux_sym_6343
