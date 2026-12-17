module
public import Foundations.Finset.FinsetEqZero2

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
  obtain ⟨ψ, hψ⟩ : ∃ ψ : aux_decl_822 K W → ℝ, ∀ U, ψ U = sSup {r | ∃ (T : aux_decl_822 K V) (S : aux_decl_822 K W),
      0 < B S ∧ AuxNs451 (up f T.f) (U * S).f ∧ r = φ T / B S} := ⟨_, fun _ => rfl⟩
  have aux_sym_2417 : ∀ U S : aux_decl_822 K W, (U * S).f = aux_sym_6806 U.f S.f := fun _ _ => rfl
  have of : ∀ z, (1 : aux_decl_822 K W).f z = 1 := fun _ => rfl
  have aux_sym_9577 : 0 < B 1 := aux_sym_10729 ▸ one_pos
  have e0 : ∀ U : aux_decl_822 K W, AuxNs451 (up f (aux_sym_5630 (0 : (V → Empty) → K)).f) (U * 1).f :=
    fun _ => ⟨0, fun x => (x default).elim⟩
  have hi : ∀ U (T : aux_decl_822 K V) S, 0 < B S → AuxNs451 (up f T.f) (U * S).f → φ T / B S ≤ ψ U := by
    intro U T S hS hT
    rw [hψ]
    refine le_csSup ⟨B U, ?_⟩ ⟨T, S, hS, hT, rfl⟩
    rintro _ ⟨T, S, hS, hT, rfl⟩
    rw [div_le_iff₀ hS, ← aux_sym_1872]
    exact aux_sym_9057 T _ hT
  have lo : ∀ U c, (∀ (T : aux_decl_822 K V) S, 0 < B S → AuxNs451 (up f T.f) (U * S).f → φ T / B S ≤ c) →
      ψ U ≤ c := by
    intro U c H
    rw [hψ]
    exact csSup_le ⟨_, _, 1, aux_sym_9577, e0 U, rfl⟩ fun _ ⟨T, S, hS, hT, e⟩ => e ▸ H T S hS hT
  have nn : ∀ U, 0 ≤ ψ U := fun U => (div_nonneg (h.aux_sym_189 _) aux_sym_9577.le).trans (hi U _ 1 aux_sym_9577 (e0 U))
  have z0 : ∀ T : aux_decl_822 K V, (∀ x, T.f x = 0) → φ T = 0 := by
    rintro ⟨X, F⟩ hF
    obtain rfl : F = 0 := funext hF
    exact h.zero X
  have hG : AuxStruct2 ψ := by
    refine ⟨fun U U' hU => lo _ _ fun T S hS hT =>
        hi _ T S hS (hT.trans (AuxNs451.mul hU (AuxNs451.aux_sym_169 S.f))),
      fun X _ F G => lo _ _ fun T S hS hT => ?_,
      fun X _ => le_antisymm (lo _ _ fun T S hS hT => ?_) (nn _)⟩
    · obtain ⟨A, hA⟩ := hT
      rcases isEmpty_or_nonempty T.X with hX | ⟨⟨x0⟩⟩
      · rw [z0 T fun x => isEmptyElim (x default), zero_div]
        exact add_nonneg (nn _) (nn _)
      let c := fun F' (x : V → T.X) =>
        ∑ y, (∏ w, A w (if f (σ w) = w then x (σ w) else x0) (y w)) * aux_sym_6806 F' S.f y
      have cr : ∀ F', AuxNs451 (up f (aux_sym_5630 (c F')).f) (aux_sym_5630 F' * S).f := fun F' =>
        ⟨fun w t => A w (if f (σ w) = w then t else x0), fun z => by
          simp only [up, c]
          exact sum_congr rfl fun y _ => congrArg (· * _) (prod_congr rfl fun w _ => by
            split_ifs with hw <;> simp [hw])⟩
      have eT : T.f = c F + c G := funext fun x => by
        have := hA fun w => if f (σ w) = w then x (σ w) else x0
        simp [up, hσ, c, aux_sym_2417, aux_sym_6806, add_mul, mul_add, sum_add_distrib] at this ⊢
        exact this
      have := div_le_div_of_nonneg_right (h.add T.X (c F) (c G)) hS.le
      rw [← eT, add_div] at this
      exact this.trans (add_le_add (hi _ _ S hS (cr F)) (hi _ _ S hS (cr G)))
    · obtain ⟨A, hA⟩ := hT
      rw [z0 T fun x => by simpa [up, hσ, aux_sym_2417, aux_sym_5630, aux_sym_6806] using hA fun w => x (σ w), zero_div]
  obtain ⟨φ', hφ', hR⟩ := hG.aux_sym_251 (le_antisymm
      (lo 1 1 fun T S hS hT => by
        rw [div_le_iff₀ hS, one_mul]; simpa [aux_sym_1872, aux_sym_10729] using aux_sym_9057 T _ hT)
      (by simpa [h.one, aux_sym_10729] using
        hi 1 1 1 aux_sym_9577 (AuxNs451.sub' (fun _ _ => ((), ())) fun _ => (mul_one _).symm)))
    {r | (∃ S, 0 < B S ∧ r = (1, S, B S, 1)) ∨ ∃ T : aux_decl_822 K V, r = (φ T, 1, 1, aux_sym_5630 (up f T.f))} (by
      rintro _ (⟨S, hS, rfl⟩ | ⟨T, rfl⟩) U <;> dsimp only <;> rw [one_mul (ψ _)]
      · refine lo _ _ fun T S' hS' hT => ?_
        have := hi (1 * U) T (S' * S) (aux_sym_1872 S' S ▸ mul_pos hS' hS)
          (hT.trans (AuxNs451.sub' (fun _ p => (((), p.1.2), p.2, p.1.1)) fun x => by
            simp only [aux_sym_2417, of, aux_sym_6806]; ring))
        rwa [aux_sym_1872, ← div_div, div_le_iff₀' hS] at this
      · rcases (h.aux_sym_189 T).eq_or_lt with h0 | h0
        · simp [← h0, nn]
        rw [← le_div_iff₀' h0]
        refine lo _ _ fun T' S hS hT => ?_
        rw [le_div_iff₀' h0, mul_div_assoc', ← h.mul]
        exact hi _ (T * T') S hS ((AuxNs451.mul (AuxNs451.aux_sym_169 (up f T.f)) hT).trans
          (AuxNs451.sub' (fun _ p => ((p.1, p.2.1.2), p.2.2)) fun x => by
            simp only [aux_sym_2417, of, aux_sym_5630, aux_sym_6806]; ring)))
  exact ⟨φ', hφ', fun S hS => by simpa [hφ'.one] using hR _ (.inl ⟨S, hS, rfl⟩),
    fun T => by simpa [hφ'.one] using hR _ (.inr ⟨T, rfl⟩)⟩

def push (σ : W → V) (T : (W → X) → K) (z : V → W → X) : K := T fun w => z (σ w) w

lemma AuxNs451.push (σ : W → V) {S : (W → X) → K} {T : (W → Y) → K} (h : AuxNs451 S T) :
    AuxNs451 (push σ S) (push σ T) := by
  classical
  obtain ⟨A, hA⟩ := h
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨aux_sym_3129⟩⟩
  · exact ⟨0, fun z => by simp [aux_sym_6343.push, hA]⟩
  refine ⟨fun v ξ t => ∏ w, if σ w = v then A w (ξ w) (t w) else aux_sym_294 (t w = aux_sym_3129), fun z => ?_⟩
  rw [aux_sym_6343.push, hA]
  refine Fintype.sum_of_injective (fun y v w => if σ w = v then y w else aux_sym_3129)
    (fun y y' e => funext fun w => by simpa using congr_fun (congr_fun e (σ w)) w) _ _
    (fun η hη => ?_) fun y => ?_
  · obtain ⟨v, w, aux_sym_6589, hw⟩ : ∃ v w, σ w ≠ v ∧ η v w ≠ aux_sym_3129 := by
      by_contra! hc
      exact hη ⟨fun w => η (σ w) w, by ext v w; by_cases aux_sym_6589 : σ w = v <;> simp_all⟩
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ v)
      (prod_eq_zero (mem_univ w) (by simp [aux_sym_6589, hw]))) _
  · beta_reduce
    rw [prod_comm]
    congr 1
    · refine prod_congr rfl fun w _ =>
        ((Fintype.prod_eq_single (σ w) fun v aux_sym_6589 => ?_).trans (by simp)).symm
      simp [Ne.symm aux_sym_6589]
    · simp [aux_sym_6343.push]

theorem aux_sym_5458.aux_sym_4646 (h : aux_sym_5458 φ) (f : V → W) {n : ℕ} (hn : 0 < n) (σ : ℕ → W → V)
    (hσ : ∀ ω v, σ ω (f v) = v) : ∃ φ' : aux_decl_822 K W → ℝ, aux_sym_5458 φ' ∧
      (∀ T : aux_decl_822 K V, φ T ≤ φ' (aux_sym_5630 fun z : W → T.X => T.f fun v => z (f v))) ∧
      (∀ u v, d φ' (f u) (f v) = d φ u v) ∧
      ∀ a b, n * d φ' a b ≤ ∑ ω ∈ range n, d φ (σ ω a) (σ ω b) := by
  obtain ⟨B, hB⟩ : ∃ B : aux_decl_822 K W → ℝ, ∀ S, B S =
      (∏ ω ∈ range n, φ (aux_sym_5630 (push (σ ω) S.f))) ^ (n : ℝ)⁻¹ := ⟨_, fun _ => rfl⟩
  have p1 : ∀ s : W → V, φ (aux_sym_5630 (push s (1 : aux_decl_822 K W).f)) = 1 := fun s =>
    le_antisymm (h.aux_lem_1651 default fun _ => 1) (h.aux_sym_95 _ (fun _ _ => ()) one_ne_zero)
  obtain ⟨φ', hφ', hle, hT⟩ := h.ext' f (σ 0) (hσ 0) B (by simp [hB, p1])
    (fun S T => by
      rw [hB, hB, hB, ← Real.mul_rpow (prod_nonneg fun _ _ => h.aux_sym_189 _)
        (prod_nonneg fun _ _ => h.aux_sym_189 _), ← prod_mul_distrib]
      refine congrArg (· ^ _) (prod_congr rfl fun ω _ => ?_)
      rw [← h.mul']
      exact le_antisymm (h.aux_sym_60 (fun _ z => (fun w => (z w).1, fun w => (z w).2)) fun _ => rfl)
        (h.aux_sym_60 (fun _ z w => (z.1 w, z.2 w)) fun _ => rfl))
    fun T S hT => by
      rw [hB, Real.le_rpow_inv_iff_of_pos (h.aux_sym_189 _) (prod_nonneg fun _ _ => h.aux_sym_189 _)
        (Nat.cast_pos.2 hn), Real.rpow_natCast]
      simpa using prod_le_prod₀ (s := range n) (fun _ _ => h.aux_sym_189 T) fun ω _ =>
          (h.aux_sym_60 (fun _ t _ => t) fun x => by
            simp [push, up, hσ]).trans (h.aux_sym_81 (AuxNs451.push (σ ω) hT))
  refine ⟨φ', hφ', hT, (and_iff_right_of_imp fun aux_sym_9404 u v => le_antisymm ?_ ?_).2 fun a b => ?_⟩
  · simpa [hσ, hn] using aux_sym_9404 (f u) (f v)
  · exact aux_lem_30150 ((h.tripleEqualityIndicator_value_bool u v v).symm.trans_le
      ((hT _).trans_eq (hφ'.tripleEqualityIndicator_value_bool (f u) (f v) (f v))))
  have pos : 0 < B (aux_sym_5630 (aux_sym_3790 K Bool a b b)) := hB _ ▸ Real.rpow_pos_of_pos (prod_pos fun ω _ =>
    one_pos.trans_le (h.aux_sym_95 _ default (by simp [push, aux_sym_3790]))) _
  have := ((hle _ pos).trans_eq (hB _)).trans
    (Real.rpow_le_rpow (prod_nonneg fun _ _ => h.aux_sym_189 _)
      (prod_le_prod₀ (fun _ _ => h.aux_sym_189 _) fun ω _ =>
        (congrArg (φ ∘ aux_sym_5630) (by ext z; simp only [push, aux_sym_3790, and_self, sum_eq_lem_914])).trans_le
          (h.aux_decl_128 (X := Bool) (r := 1) (by simp) (σ ω a) (σ ω b)
            (fun (y : W → Bool) i => aux_sym_294 (y a = i)) fun y i => aux_sym_294 (i = y b))) (by positivity))
  simp only [one_mul, hφ'.tripleEqualityIndicator_value_bool, ← Real.rpow_sum_of_pos two_pos,
    ← Real.rpow_mul two_pos.le] at this
  rw [← le_div_iff₀' (Nat.cast_pos.2 hn), div_eq_mul_inv]
  exact aux_lem_30150 this

lemma aux_sym_5458.sum_lt_lem_32 (h : aux_sym_5458 φ) {k k' n : ℕ} (h1 : k ≤ k') (h2 : k' ≤ n) (a b x : V) :
    ∑ ω ∈ range n, d φ (if ω < k then a else x) (if ω < k' then b else x) =
      k * d φ a b + (k' - k) * d φ x b := by
  have e : ∀ ω, d φ (if ω < k then a else x) (if ω < k' then b else x) =
      (if ω < k then d φ a b else 0) + (if k ≤ ω ∧ ω < k' then d φ x b else 0) := fun ω => by
    split_ifs <;> simp_all [h.aux_sym_5506] <;> omega
  simp only [e, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  rw [show (range n).filter (· < k) = range k by ext; simp; omega,
    show (range n).filter (fun ω => k ≤ ω ∧ ω < k') = Ico k k' by ext; simp; omega]
  simp [Nat.cast_sub h1]

end aux_sym_6343
