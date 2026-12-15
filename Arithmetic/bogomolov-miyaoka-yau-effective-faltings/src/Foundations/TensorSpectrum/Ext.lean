module
public import Foundations.TensorSpectrum.CoreArithmeticEqPart2

@[expose] public section

namespace TensorSpectrum
open Finset
set_option linter.unusedSectionVars false

variable {K V W X Y : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype W]
  [DecidableEq W] [Inhabited W] [Fintype X] [Fintype Y] {φ : PlacedSiteTensor K V → ℝ}

def up (f : V → W) (T : (V → X) → K) (z : W → X) : K := T fun v => z (f v)

lemma IsMultiplicativeSpectrumPoint.ext' (h : IsMultiplicativeSpectrumPoint φ) (f : V → W) (σ : W → V) (hσ : ∀ v, σ (f v) = v) (B : PlacedSiteTensor K W → ℝ)
    (WittSubspaceNs1172 : B 1 = 1) (MatrixLinearNs540 : ∀ S T, B (S * T) = B S * B T)
    (matrixDetMatrixDef_18 : ∀ (T : PlacedSiteTensor K V) S, TensorRestricts (up f T.f) S.f → φ T ≤ B S) :
    ∃ φ' : PlacedSiteTensor K W → ℝ, IsMultiplicativeSpectrumPoint φ' ∧ (∀ S, 0 < B S → φ' S ≤ B S) ∧
      ∀ T : PlacedSiteTensor K V, φ T ≤ φ' (mkPlacedTensor (up f T.f)) := by
  let E : PlacedSiteTensor K W → Set ℝ := fun U =>
    {r | ∃ (T : PlacedSiteTensor K V) (S : PlacedSiteTensor K W), 0 < B S ∧ TensorRestricts (up f T.f) (tensorKronecker U.f S.f) ∧ r = φ T / B S}
  have hi : ∀ U (T : PlacedSiteTensor K V) S, 0 < B S → TensorRestricts (up f T.f) (tensorKronecker U.f S.f) → φ T ≤ sSup (E U) * B S :=
    fun U T S hS R => by
      rw [← div_le_iff₀ hS]
      refine le_csSup ⟨B U, ?_⟩ ⟨T, S, hS, R, rfl⟩
      rintro _ ⟨T, S, hS, R, rfl⟩
      rw [div_le_iff₀ hS, ← MatrixLinearNs540]; exact matrixDetMatrixDef_18 T (U * S) R
  have z0 : ∀ U : PlacedSiteTensor K W, TensorRestricts (up f (0 : (V → Empty) → K)) (tensorKronecker U.f (1 : PlacedSiteTensor K W).f) := fun U =>
    ⟨0, fun x => (x default).elim⟩
  have lo : ∀ U b, (∀ (T : PlacedSiteTensor K V) S, 0 < B S → TensorRestricts (up f T.f) (tensorKronecker U.f S.f) → φ T ≤ b * B S) →
      sSup (E U) ≤ b := fun U b H => csSup_le ⟨_, mkPlacedTensor _, 1, by simp [WittSubspaceNs1172], z0 U, rfl⟩ (by
    rintro _ ⟨T, S, hS, R, rfl⟩; rw [div_le_iff₀ hS]; exact H T S hS R)
  have nn : ∀ U, 0 ≤ sSup (E U) := fun U => by
    simpa [WittSubspaceNs1172, h.zero] using hi U (mkPlacedTensor _) 1 (by simp [WittSubspaceNs1172]) (z0 U)
  have hψ : IsSubadditiveTensorNorm fun U => sSup (E U) := ⟨fun S T H => lo _ _ fun T' S' hS R =>
      hi T T' S' hS (R.trans (H.mul (TensorRestricts.core_arithmetic_eq_lem_114 _))),
    fun X _ F G => lo _ _ fun T S hS ⟨A, hA⟩ => by
      rcases isEmpty_or_nonempty T.X with e | ⟨⟨x0⟩⟩
      · have : T = mkPlacedTensor (0 : (V → T.X) → K) := congrArg mkPlacedTensor (Subsingleton.elim T.f 0)
        rw [this, h.zero]; exact mul_nonneg (add_nonneg (nn _) (nn _)) hS.le
      let c : ((W → X) → K) → (V → T.X) → K := fun F x => ∑ y : W → X × S.X,
        (∏ v, A v (if f (σ v) = v then x (σ v) else x0) (y v)) * tensorKronecker F S.f y
      have hc : ∀ F, TensorRestricts (up f (c F)) (tensorKronecker F S.f) := fun F =>
        ⟨fun v s => A v (if f (σ v) = v then s else x0), fun x => sum_congr rfl fun y _ => by
          congr 1; refine prod_congr rfl fun v _ => ?_
          by_cases q : f (σ v) = v <;> simp [q]⟩
      have : T = mkPlacedTensor (c F + c G) := congrArg mkPlacedTensor (funext fun x => by
        have := hA fun v => if f (σ v) = v then x (σ v) else x0
        simp only [up, hσ, if_true] at this
        rw [this]; simp [c, tensorKronecker, add_mul, mul_add, sum_add_distrib])
      have a := h.add _ (c F) (c G)
      rw [← this] at a
      linarith [hi (mkPlacedTensor F) (mkPlacedTensor (c F)) S hS (hc F), hi (mkPlacedTensor G) (mkPlacedTensor (c G)) S hS (hc G)],
    fun X _ => le_antisymm (lo _ _ fun T S hS ⟨A, hA⟩ => by
      have : T = mkPlacedTensor (0 : (V → T.X) → K) := congrArg mkPlacedTensor (funext fun x => by
        simpa [up, hσ, tensorKronecker] using hA fun v => x (σ v))
      rw [this, h.zero, zero_mul]) (nn _)⟩
  obtain ⟨φ', h', H⟩ := hψ.coreArithmeticDef_62 (le_antisymm (lo _ _ fun T S hS R => by
      simpa [MatrixLinearNs540, WittSubspaceNs1172] using matrixDetMatrixDef_18 T (1 * S) R) (by
      simpa [WittSubspaceNs1172, h.one] using hi 1 1 1 (by simp [WittSubspaceNs1172])
        (TensorRestricts.sub' (fun _ _ => ((), ())) fun _ => (mul_one _).symm)))
    ({r | ∃ S, 0 < B S ∧ r = (1, S, B S, 1)} ∪ {r | ∃ T, r = (φ T, 1, 1, mkPlacedTensor (up f T.f))}) (by
      rintro _ (⟨S, hS, rfl⟩ | ⟨T, rfl⟩) U
      · rw [one_mul]
        refine lo _ _ fun T S' hS' R => (hi (1 * U) T (S * S') (by rw [MatrixLinearNs540]; positivity) (R.trans
          (TensorRestricts.sub' (S := tensorKronecker (tensorKronecker S.f U.f) S'.f) (T := tensorKronecker (tensorKronecker (1 : PlacedSiteTensor K W).f U.f) (tensorKronecker S.f S'.f))
          (fun _ s => (((), s.1.2), s.1.1, s.2)) fun x => by
            show _ * _ * _ = 1 * _ * (_ * _); ring))).trans (le_of_eq ?_)
        rw [MatrixLinearNs540]; ring
      · rw [one_mul]
        rcases (h.tensor_liouville_le_lem_6 T).eq_or_lt with h0 | h0
        · simpa [← h0] using nn _
        simp only
        rw [← le_div_iff₀' h0]
        refine lo _ _ fun T' S hS R => ?_
        rw [div_mul_eq_mul_div, le_div_iff₀' h0, ← h.mul]
        exact hi (mkPlacedTensor (up f T.f) * U) (T * T') S hS (((TensorRestricts.core_arithmetic_eq_lem_114 (up f T.f)).mul R).trans
          (TensorRestricts.sub' (S := tensorKronecker (up f T.f) (tensorKronecker (tensorKronecker (1 : PlacedSiteTensor K W).f U.f) S.f))
          (T := tensorKronecker (tensorKronecker (up f T.f) U.f) S.f) (fun _ s => ((s.1, s.2.1.2), s.2.2)) fun x => by
            show _ * (1 * _ * _) = _ * _ * _; ring)))
  exact ⟨φ', h', fun S hS => by simpa [h'.one] using H _ (Or.inl ⟨S, hS, rfl⟩),
    fun T => by simpa [h'.one] using H _ (Or.inr ⟨T, rfl⟩)⟩

def push (σ : W → V) (T : (W → X) → K) (z : V → W → X) : K := T fun w => z (σ w) w

lemma TensorRestricts.push (σ : W → V) {S : (W → X) → K} {T : (W → Y) → K} (h : TensorRestricts S T) :
    TensorRestricts (push σ S) (push σ T) := by
  obtain ⟨A, hA⟩ := h
  rcases isEmpty_or_nonempty Y with e | ⟨⟨sumDef_200⟩⟩
  · exact ⟨0, fun x => by simp [TensorSpectrum.push, hA]⟩
  refine ⟨fun v s t => ∏ w, if σ w = v then A w (s w) (t w) else propIndicator (t w = sumDef_200), fun x => ?_⟩
  simp only [TensorSpectrum.push, hA]
  refine Fintype.sum_of_injective (fun η v w => if σ w = v then η w else sumDef_200)
    (fun a b e => funext fun w => by simpa using congrFun (congrFun e (σ w)) w) _ _
    (fun y hy => by_contra fun hc => hy ⟨fun w => y (σ w) w, funext fun v => funext fun w => ?_⟩)
    fun η => ?_
  · have := prod_ne_zero_iff.1 (prod_ne_zero_iff.1 (left_ne_zero_of_mul hc) v (mem_univ _)) w
      (mem_univ _)
    by_cases q : σ w = v
    · simp [q]
    · simp only [q, if_false] at this ⊢
      exact (by_contra fun e => this (core_arithmetic_eq_zero_lem_742 e) : y v w = sumDef_200).symm
  · rw [prod_comm]
    simp only [if_true]
    congr 1
    refine prod_congr rfl fun w _ => ?_
    rw [Fintype.prod_eq_single (σ w) fun v core_arithmetic_eq_lem_15176 => by simp [core_arithmetic_eq_lem_15176.symm]]; simp

theorem IsMultiplicativeSpectrumPoint.coreArithmeticDef_1216 (h : IsMultiplicativeSpectrumPoint φ) (f : V → W) {n : ℕ} (hn : 0 < n) (σ : ℕ → W → V)
    (hσ : ∀ ω v, σ ω (f v) = v) : ∃ φ' : PlacedSiteTensor K W → ℝ, IsMultiplicativeSpectrumPoint φ' ∧
      (∀ T : PlacedSiteTensor K V, φ T ≤ φ' (mkPlacedTensor fun z : W → T.X => T.f fun v => z (f v))) ∧
      (∀ u v, d φ' (f u) (f v) = d φ u v) ∧
      ∀ a b, n * d φ' a b ≤ ∑ ω ∈ range n, d φ (σ ω a) (σ ω b) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨φ', h', H1, H2⟩ := h.ext' f (σ 0) (hσ 0)
    (fun S => (∏ ω ∈ range n, φ (mkPlacedTensor (push (σ ω) S.f))) ^ (n:ℝ)⁻¹)
    (by rw [prod_eq_one (f := fun ω => φ (mkPlacedTensor (push (σ ω) (1 : PlacedSiteTensor K W).f))) fun ω _ =>
          le_antisymm (h.log_height_finrank_log_le_lem default fun _ => 1)
          (h.matrix_linear_le_lem_14 _ (fun _ _ => ()) one_ne_zero), Real.one_rpow])
    (fun S T => by
      rw [← Real.mul_rpow (prod_nonneg fun _ _ => h.tensor_liouville_le_lem_6 _) (prod_nonneg fun _ _ => h.tensor_liouville_le_lem_6 _),
        ← prod_mul_distrib]
      congr 1
      refine prod_congr rfl fun ω _ => ?_
      rw [← h.mul']
      exact le_antisymm (h.core_arithmetic_prop_lem_12 (S := push _ (tensorKronecker S.f T.f))
        (fun _ s => (fun w => (s w).1, fun w => (s w).2)) fun _ => rfl)
        (h.core_arithmetic_prop_lem_12 (T := push _ (tensorKronecker S.f T.f)) (fun _ s w => (s.1 w, s.2 w)) fun _ => rfl))
    fun T S R => by
      rw [Real.le_rpow_inv_iff_of_pos (h.tensor_liouville_le_lem_6 _) (prod_nonneg fun _ _ => h.tensor_liouville_le_lem_6 _) n0,
        Real.rpow_natCast]
      refine le_trans (by simp) (prod_le_prod₀ (f := fun _ => φ T) (fun _ _ => h.tensor_liouville_le_lem_6 _)
        fun ω _ => le_trans ?_ (h.tensor_liouville_le_lem_2 (R.push (σ ω))))
      exact h.core_arithmetic_prop_lem_12 (S := T.f) (fun _ s _ => s) fun x => by simp [push, up, hσ]
  have key : ∀ a b, n * d φ' a b ≤ ∑ ω ∈ range n, d φ (σ ω a) (σ ω b) := fun a b => by
    have := H1 (mkPlacedTensor (threeSiteGhzOrWittVar K Bool a b b)) (Real.rpow_pos_of_pos (prod_pos fun ω _ => one_pos.trans_le
      (h.matrix_linear_le_lem_14 _ (fun _ _ => true) (by simp [push, threeSiteGhzOrWittVar]))) _)
    rw [Real.le_rpow_inv_iff_of_pos (h'.tensor_liouville_le_lem_6 _) (prod_nonneg fun _ _ => h.tensor_liouville_le_lem_6 _) n0,
      h'.log_exp_card_eq_lem_12, ← Real.rpow_mul two_pos.le, mul_comm] at this
    refine core_arithmetic_prop_lem_3542 (this.trans ?_)
    rw [Real.rpow_sum_of_pos two_pos]
    refine prod_le_prod₀ (fun _ _ => h.tensor_liouville_le_lem_6 _) fun ω _ => ?_
    have := h.inj_exists_of_matrix_lem (X := Bool) (r := 1) (by simp) (σ ω a) (σ ω b)
      (fun (s : W → Bool) i => propIndicator (s a = i)) fun s i => propIndicator (i = s b)
    simp only [sum_eq_lem_2570, one_mul] at this
    exact le_trans (h.core_arithmetic_prop_lem_12 (fun _ s => s) fun x => by simp [push, threeSiteGhzOrWittVar]) this
  refine ⟨φ', h', H2, fun u v => le_antisymm (le_of_mul_le_mul_left ((key ..).trans ?_) n0)
    (core_arithmetic_prop_lem_3542 ?_), key⟩
  · simp [hσ]
  · rw [d, d, ← h.log_exp_card_eq_lem_12, ← h'.log_exp_card_eq_lem_12]; exact H2 (mkPlacedTensor (threeSiteGhzOrWittVar K Bool u v v))

lemma IsMultiplicativeSpectrumPoint.sum_lt_lem_174 (h : IsMultiplicativeSpectrumPoint φ) {k k' n : ℕ} (h1 : k ≤ k') (h2 : k' ≤ n) (a b x : V) :
    ∑ ω ∈ range n, d φ (if ω < k then a else x) (if ω < k' then b else x) =
      k * d φ a b + (k' - k) * d φ x b := by
  have c : ∀ k ≤ n, ∑ ω ∈ range n, (if ω < k then (1:ℝ) else 0) = k := fun k hk => by
    rw [sum_boole, show (range n).filter (· < k) = range k by ext; simp; omega, card_range]
  rw [← c k (h1.trans h2), ← c k' h2, ← sum_sub_distrib, sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  split_ifs <;> simp [h.tensor_liouville_eq_zero_lem_36]; omega

end TensorSpectrum
