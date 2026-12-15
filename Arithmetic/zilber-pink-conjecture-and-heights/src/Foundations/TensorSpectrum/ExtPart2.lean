module
public import Foundations.TensorSpectrum.CoreArithmeticEqPart4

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
  obtain ⟨ψ, hψ⟩ : ∃ ψ : PlacedSiteTensor K W → ℝ, ∀ U, ψ U = sSup {r | ∃ (T : PlacedSiteTensor K V) (S : PlacedSiteTensor K W),
      0 < B S ∧ TensorRestricts (up f T.f) (U * S).f ∧ r = φ T / B S} := ⟨_, fun _ => rfl⟩
  have supp_coeff_eq_lem_2 : ∀ U S : PlacedSiteTensor K W, (U * S).f = tensorKronecker U.f S.f := fun _ _ => rfl
  have of : ∀ z, (1 : PlacedSiteTensor K W).f z = 1 := fun _ => rfl
  have constantZero : 0 < B 1 := WittSubspaceNs1172 ▸ one_pos
  have e0 : ∀ U : PlacedSiteTensor K W, TensorRestricts (up f (mkPlacedTensor (0 : (V → Empty) → K)).f) (U * 1).f :=
    fun _ => ⟨0, fun x => (x default).elim⟩
  have hi : ∀ U (T : PlacedSiteTensor K V) S, 0 < B S → TensorRestricts (up f T.f) (U * S).f → φ T / B S ≤ ψ U := by
    intro U T S hS hT
    rw [hψ]
    refine le_csSup ⟨B U, ?_⟩ ⟨T, S, hS, hT, rfl⟩
    rintro _ ⟨T, S, hS, hT, rfl⟩
    rw [div_le_iff₀ hS, ← MatrixLinearNs540]
    exact matrixDetMatrixDef_18 T _ hT
  have lo : ∀ U c, (∀ (T : PlacedSiteTensor K V) S, 0 < B S → TensorRestricts (up f T.f) (U * S).f → φ T / B S ≤ c) →
      ψ U ≤ c := by
    intro U c H
    rw [hψ]
    exact csSup_le ⟨_, _, 1, constantZero, e0 U, rfl⟩ fun _ ⟨T, S, hS, hT, e⟩ => e ▸ H T S hS hT
  have nn : ∀ U, 0 ≤ ψ U := fun U => (div_nonneg (h.tensor_liouville_le_lem_6 _) constantZero.le).trans (hi U _ 1 constantZero (e0 U))
  have z0 : ∀ T : PlacedSiteTensor K V, (∀ x, T.f x = 0) → φ T = 0 := by
    rintro ⟨X, F⟩ hF
    obtain rfl : F = 0 := funext hF
    exact h.zero X
  have hG : IsSubadditiveTensorNorm ψ := by
    refine ⟨fun U U' hU => lo _ _ fun T S hS hT =>
        hi _ T S hS (hT.trans (TensorRestricts.mul hU (TensorRestricts.core_arithmetic_eq_lem_114 S.f))),
      fun X _ F G => lo _ _ fun T S hS hT => ?_,
      fun X _ => le_antisymm (lo _ _ fun T S hS hT => ?_) (nn _)⟩
    · obtain ⟨A, hA⟩ := hT
      rcases isEmpty_or_nonempty T.X with hX | ⟨⟨x0⟩⟩
      · rw [z0 T fun x => isEmptyElim (x default), zero_div]
        exact add_nonneg (nn _) (nn _)
      let c := fun F' (x : V → T.X) =>
        ∑ y, (∏ w, A w (if f (σ w) = w then x (σ w) else x0) (y w)) * tensorKronecker F' S.f y
      have cr : ∀ F', TensorRestricts (up f (mkPlacedTensor (c F')).f) (mkPlacedTensor F' * S).f := fun F' =>
        ⟨fun w t => A w (if f (σ w) = w then t else x0), fun z => by
          simp only [up, c]
          exact sum_congr rfl fun y _ => congrArg (· * _) (prod_congr rfl fun w _ => by
            split_ifs with hw <;> simp [hw])⟩
      have eT : T.f = c F + c G := funext fun x => by
        have := hA fun w => if f (σ w) = w then x (σ w) else x0
        simp [up, hσ, c, supp_coeff_eq_lem_2, tensorKronecker, add_mul, mul_add, sum_add_distrib] at this ⊢
        exact this
      have := div_le_div_of_nonneg_right (h.add T.X (c F) (c G)) hS.le
      rw [← eT, add_div] at this
      exact this.trans (add_le_add (hi _ _ S hS (cr F)) (hi _ _ S hS (cr G)))
    · obtain ⟨A, hA⟩ := hT
      rw [z0 T fun x => by simpa [up, hσ, supp_coeff_eq_lem_2, mkPlacedTensor, tensorKronecker] using hA fun w => x (σ w), zero_div]
  obtain ⟨φ', hφ', hR⟩ := hG.coreArithmeticDef_62 (le_antisymm
      (lo 1 1 fun T S hS hT => by
        rw [div_le_iff₀ hS, one_mul]; simpa [MatrixLinearNs540, WittSubspaceNs1172] using matrixDetMatrixDef_18 T _ hT)
      (by simpa [h.one, WittSubspaceNs1172] using
        hi 1 1 1 constantZero (TensorRestricts.sub' (fun _ _ => ((), ())) fun _ => (mul_one _).symm)))
    {r | (∃ S, 0 < B S ∧ r = (1, S, B S, 1)) ∨ ∃ T : PlacedSiteTensor K V, r = (φ T, 1, 1, mkPlacedTensor (up f T.f))} (by
      rintro _ (⟨S, hS, rfl⟩ | ⟨T, rfl⟩) U <;> dsimp only <;> rw [one_mul (ψ _)]
      · refine lo _ _ fun T S' hS' hT => ?_
        have := hi (1 * U) T (S' * S) (MatrixLinearNs540 S' S ▸ mul_pos hS' hS)
          (hT.trans (TensorRestricts.sub' (fun _ p => (((), p.1.2), p.2, p.1.1)) fun x => by
            simp only [supp_coeff_eq_lem_2, of, tensorKronecker]; ring))
        rwa [MatrixLinearNs540, ← div_div, div_le_iff₀' hS] at this
      · rcases (h.tensor_liouville_le_lem_6 T).eq_or_lt with h0 | h0
        · simp [← h0, nn]
        rw [← le_div_iff₀' h0]
        refine lo _ _ fun T' S hS hT => ?_
        rw [le_div_iff₀' h0, mul_div_assoc', ← h.mul]
        exact hi _ (T * T') S hS ((TensorRestricts.mul (TensorRestricts.core_arithmetic_eq_lem_114 (up f T.f)) hT).trans
          (TensorRestricts.sub' (fun _ p => ((p.1, p.2.1.2), p.2.2)) fun x => by
            simp only [supp_coeff_eq_lem_2, of, mkPlacedTensor, tensorKronecker]; ring)))
  exact ⟨φ', hφ', fun S hS => by simpa [hφ'.one] using hR _ (.inl ⟨S, hS, rfl⟩),
    fun T => by simpa [hφ'.one] using hR _ (.inr ⟨T, rfl⟩)⟩

def push (σ : W → V) (T : (W → X) → K) (z : V → W → X) : K := T fun w => z (σ w) w

lemma TensorRestricts.push (σ : W → V) {S : (W → X) → K} {T : (W → Y) → K} (h : TensorRestricts S T) :
    TensorRestricts (push σ S) (push σ T) := by
  classical
  obtain ⟨A, hA⟩ := h
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨sumDef_200⟩⟩
  · exact ⟨0, fun z => by simp [TensorSpectrum.push, hA]⟩
  refine ⟨fun v ξ t => ∏ w, if σ w = v then A w (ξ w) (t w) else propIndicator (t w = sumDef_200), fun z => ?_⟩
  rw [TensorSpectrum.push, hA]
  refine Fintype.sum_of_injective (fun y v w => if σ w = v then y w else sumDef_200)
    (fun y y' e => funext fun w => by simpa using congr_fun (congr_fun e (σ w)) w) _ _
    (fun η hη => ?_) fun y => ?_
  · obtain ⟨v, w, core_arithmetic_eq_lem_15176, hw⟩ : ∃ v w, σ w ≠ v ∧ η v w ≠ sumDef_200 := by
      by_contra! hc
      exact hη ⟨fun w => η (σ w) w, by ext v w; by_cases core_arithmetic_eq_lem_15176 : σ w = v <;> simp_all⟩
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ v)
      (prod_eq_zero (mem_univ w) (by simp [core_arithmetic_eq_lem_15176, hw]))) _
  · beta_reduce
    rw [prod_comm]
    congr 1
    · refine prod_congr rfl fun w _ =>
        ((Fintype.prod_eq_single (σ w) fun v core_arithmetic_eq_lem_15176 => ?_).trans (by simp)).symm
      simp [Ne.symm core_arithmetic_eq_lem_15176]
    · simp [TensorSpectrum.push]

theorem IsMultiplicativeSpectrumPoint.coreArithmeticDef_1216 (h : IsMultiplicativeSpectrumPoint φ) (f : V → W) {n : ℕ} (hn : 0 < n) (σ : ℕ → W → V)
    (hσ : ∀ ω v, σ ω (f v) = v) : ∃ φ' : PlacedSiteTensor K W → ℝ, IsMultiplicativeSpectrumPoint φ' ∧
      (∀ T : PlacedSiteTensor K V, φ T ≤ φ' (mkPlacedTensor fun z : W → T.X => T.f fun v => z (f v))) ∧
      (∀ u v, d φ' (f u) (f v) = d φ u v) ∧
      ∀ a b, n * d φ' a b ≤ ∑ ω ∈ range n, d φ (σ ω a) (σ ω b) := by
  obtain ⟨B, hB⟩ : ∃ B : PlacedSiteTensor K W → ℝ, ∀ S, B S =
      (∏ ω ∈ range n, φ (mkPlacedTensor (push (σ ω) S.f))) ^ (n : ℝ)⁻¹ := ⟨_, fun _ => rfl⟩
  have p1 : ∀ s : W → V, φ (mkPlacedTensor (push s (1 : PlacedSiteTensor K W).f)) = 1 := fun s =>
    le_antisymm (h.log_height_finrank_log_le_lem default fun _ => 1) (h.matrix_linear_le_lem_14 _ (fun _ _ => ()) one_ne_zero)
  obtain ⟨φ', hφ', hle, hT⟩ := h.ext' f (σ 0) (hσ 0) B (by simp [hB, p1])
    (fun S T => by
      rw [hB, hB, hB, ← Real.mul_rpow (prod_nonneg fun _ _ => h.tensor_liouville_le_lem_6 _)
        (prod_nonneg fun _ _ => h.tensor_liouville_le_lem_6 _), ← prod_mul_distrib]
      refine congrArg (· ^ _) (prod_congr rfl fun ω _ => ?_)
      rw [← h.mul']
      exact le_antisymm (h.core_arithmetic_prop_lem_12 (fun _ z => (fun w => (z w).1, fun w => (z w).2)) fun _ => rfl)
        (h.core_arithmetic_prop_lem_12 (fun _ z w => (z.1 w, z.2 w)) fun _ => rfl))
    fun T S hT => by
      rw [hB, Real.le_rpow_inv_iff_of_pos (h.tensor_liouville_le_lem_6 _) (prod_nonneg fun _ _ => h.tensor_liouville_le_lem_6 _)
        (Nat.cast_pos.2 hn), Real.rpow_natCast]
      simpa using prod_le_prod₀ (s := range n) (fun _ _ => h.tensor_liouville_le_lem_6 T) fun ω _ =>
          (h.core_arithmetic_prop_lem_12 (fun _ t _ => t) fun x => by
            simp [push, up, hσ]).trans (h.tensor_liouville_le_lem_2 (TensorRestricts.push (σ ω) hT))
  refine ⟨φ', hφ', hT, (and_iff_right_of_imp fun coreArithmeticDef_2492 u v => le_antisymm ?_ ?_).2 fun a b => ?_⟩
  · simpa [hσ, hn] using coreArithmeticDef_2492 (f u) (f v)
  · exact core_arithmetic_prop_lem_3542 ((h.log_exp_card_eq_lem_12 u v v).symm.trans_le
      ((hT _).trans_eq (hφ'.log_exp_card_eq_lem_12 (f u) (f v) (f v))))
  have pos : 0 < B (mkPlacedTensor (threeSiteGhzOrWittVar K Bool a b b)) := hB _ ▸ Real.rpow_pos_of_pos (prod_pos fun ω _ =>
    one_pos.trans_le (h.matrix_linear_le_lem_14 _ default (by simp [push, threeSiteGhzOrWittVar]))) _
  have := ((hle _ pos).trans_eq (hB _)).trans
    (Real.rpow_le_rpow (prod_nonneg fun _ _ => h.tensor_liouville_le_lem_6 _)
      (prod_le_prod₀ (fun _ _ => h.tensor_liouville_le_lem_6 _) fun ω _ =>
        (congrArg (φ ∘ mkPlacedTensor) (by ext z; simp only [push, threeSiteGhzOrWittVar, and_self, sum_eq_lem_2570])).trans_le
          (h.inj_exists_of_matrix_lem (X := Bool) (r := 1) (by simp) (σ ω a) (σ ω b)
            (fun (y : W → Bool) i => propIndicator (y a = i)) fun y i => propIndicator (i = y b))) (by positivity))
  simp only [one_mul, hφ'.log_exp_card_eq_lem_12, ← Real.rpow_sum_of_pos two_pos,
    ← Real.rpow_mul two_pos.le] at this
  rw [← le_div_iff₀' (Nat.cast_pos.2 hn), div_eq_mul_inv]
  exact core_arithmetic_prop_lem_3542 this

lemma IsMultiplicativeSpectrumPoint.sum_lt_lem_174 (h : IsMultiplicativeSpectrumPoint φ) {k k' n : ℕ} (h1 : k ≤ k') (h2 : k' ≤ n) (a b x : V) :
    ∑ ω ∈ range n, d φ (if ω < k then a else x) (if ω < k' then b else x) =
      k * d φ a b + (k' - k) * d φ x b := by
  have e : ∀ ω, d φ (if ω < k then a else x) (if ω < k' then b else x) =
      (if ω < k then d φ a b else 0) + (if k ≤ ω ∧ ω < k' then d φ x b else 0) := fun ω => by
    split_ifs <;> simp_all [h.tensor_liouville_eq_zero_lem_36] <;> omega
  simp only [e, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  rw [show (range n).filter (· < k) = range k by ext; simp; omega,
    show (range n).filter (fun ω => k ≤ ω ∧ ω < k') = Ico k k' by ext; simp; omega]
  simp [Nat.cast_sub h1]

end TensorSpectrum
