module

public import Foundations.TensorSpectrum.CoreArithmeticNs226Lt128

@[expose] public section

open Finset TensorSpectrum CoreArithmeticNs226

namespace PlacedTensorLiouville.CoreArithmeticNs144

set_option linter.unusedSectionVars false

variable {K V J : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype J] [DecidableEq J]

structure CoreArithmeticNs190 (φ : PlacedSiteTensor K V → ℝ) (𝒲 : Set (PlacedSiteTensor K (V ⊕ J) × ℝ)) : Prop where
  one : (1, 1) ∈ 𝒲
  mul : ∀ w ∈ 𝒲, ∀ w' ∈ 𝒲, (w.1 * w'.1, w.2 * w'.2) ∈ 𝒲
  pos : ∀ w ∈ 𝒲, 0 < w.2
  le : ∀ w ∈ 𝒲, ∀ f, φ (mkPlacedTensor (val_lt_lem_128 f w.1.f)) ≤ w.2

noncomputable def lift (φ : PlacedSiteTensor K V → ℝ) (𝒲 : Set (PlacedSiteTensor K (V ⊕ J) × ℝ)) (U : PlacedSiteTensor K (V ⊕ J)) : ℝ :=
  sSup {r | ∃ w ∈ 𝒲, ∃ f, r = φ (mkPlacedTensor (val_lt_lem_128 f (tensorKronecker U.f w.1.f))) / w.2}

variable {φ : PlacedSiteTensor K V → ℝ} {𝒲 : Set (PlacedSiteTensor K (V ⊕ J) × ℝ)}

theorem CoreArithmeticNs190.small (hw : CoreArithmeticNs190 φ 𝒲) (h : IsMultiplicativeSpectrumPoint φ) (U : PlacedSiteTensor K (V ⊕ J)) (hU : U ≼ 1) {w} (hm : w ∈ 𝒲) (f) :
    φ (mkPlacedTensor (val_lt_lem_128 f (tensorKronecker U.f w.1.f))) ≤ w.2 := by
  obtain ⟨f', hf⟩ := schemes_curves_exists_lem_64 ((hU.mul (TensorRestricts.core_arithmetic_eq_lem_114 w.1.f)).trans (TensorRestricts.sub' (fun _ s => s.2) fun x => one_mul _)) f
  exact (h.tensor_liouville_le_lem_2 hf).trans (hw.le w hm f')

theorem CoreArithmeticNs190.core_arithmetic_le_lem_76 (hw : CoreArithmeticNs190 φ 𝒲) (h : IsMultiplicativeSpectrumPoint φ) (U : PlacedSiteTensor K (V ⊕ J)) {w} (hm : w ∈ 𝒲) (f) :
    φ (mkPlacedTensor (val_lt_lem_128 f (tensorKronecker U.f w.1.f))) ≤ lift φ 𝒲 U * w.2 := by
  classical
  rw [← div_le_iff₀ (hw.pos w hm)]
  refine le_csSup ⟨Fintype.card (V ⊕ J → U.X), ?_⟩ ⟨w, hm, f, rfl⟩
  rintro _ ⟨w, hm, f, rfl⟩
  rw [div_le_iff₀ (hw.pos w hm)]
  refine h.log_card_sum_le_lem_2 (fun y => val_lt_lem_128 f (tensorKronecker (fun x => if x = y then U.f y else 0) w.1.f)) (fun x => ?_)
    fun y => hw.small h (mkPlacedTensor fun x => if x = y then U.f y else 0) ?_ hm f
  · simp only [val_lt_lem_128, tensorKronecker]
    rw [sum_comm]
    simp
  · convert core_arithmetic_eq_lem_25676 U.f y (1 : PlacedSiteTensor K (V ⊕ J)).f (fun _ => ()) one_ne_zero

theorem CoreArithmeticNs190.inj_iff_lem (hw : CoreArithmeticNs190 φ 𝒲) (U : PlacedSiteTensor K (V ⊕ J)) {b : ℝ}
    (H : ∀ w ∈ 𝒲, ∀ f, φ (mkPlacedTensor (val_lt_lem_128 f (tensorKronecker U.f w.1.f))) ≤ b * w.2) : lift φ 𝒲 U ≤ b := by
  refine csSup_le ⟨_, _, hw.one, 0, rfl⟩ ?_
  rintro _ ⟨w, hm, f, rfl⟩
  rw [div_le_iff₀ (hw.pos w hm)]
  exact H w hm f

theorem CoreArithmeticNs190.expDef_2 (hw : CoreArithmeticNs190 φ 𝒲) (h : IsMultiplicativeSpectrumPoint φ) : IsSubadditiveTensorNorm (lift φ 𝒲) where
  mono S T H := hw.inj_iff_lem _ fun w hm f => by
    obtain ⟨f', hf⟩ := schemes_curves_exists_lem_64 (H.mul (TensorRestricts.core_arithmetic_eq_lem_114 w.1.f)) f
    exact (h.tensor_liouville_le_lem_2 hf).trans (hw.core_arithmetic_le_lem_76 h T hm f')
  add X _ F G := hw.inj_iff_lem _ fun w hm f => by
    have : val_lt_lem_128 f (tensorKronecker (F + G) w.1.f) = val_lt_lem_128 f (tensorKronecker F w.1.f) + val_lt_lem_128 f (tensorKronecker G w.1.f) :=
      funext fun x => by simp [val_lt_lem_128, tensorKronecker, add_mul, mul_add, sum_add_distrib]
    refine le_trans (le_of_eq (congrArg (fun t => φ (mkPlacedTensor t)) this)) ((h.add _ _ _).trans ?_)
    linarith [hw.core_arithmetic_le_lem_76 h (mkPlacedTensor F) hm f, hw.core_arithmetic_le_lem_76 h (mkPlacedTensor G) hm f]
  zero X _ := by
    refine le_antisymm (hw.inj_iff_lem _ fun w hm f => ?_) ?_
    · have : val_lt_lem_128 f (tensorKronecker (0 : (V ⊕ J → X) → K) w.1.f) = 0 := funext fun x => by simp [val_lt_lem_128, tensorKronecker]
      exact le_trans (le_of_eq (congrArg (fun t => φ (mkPlacedTensor t)) this)) (by simp [h.zero])
    · simpa using (h.tensor_liouville_le_lem_6 _).trans (hw.core_arithmetic_le_lem_76 h _ hw.one 0)

theorem CoreArithmeticNs190.core_arithmetic_eq_lem_198 (hw : CoreArithmeticNs190 φ 𝒲) (h : IsMultiplicativeSpectrumPoint φ) : lift φ 𝒲 1 = 1 := by
  refine le_antisymm (hw.inj_iff_lem _ fun w hm f => by simpa using hw.small h 1 (TensorRestricts.core_arithmetic_eq_lem_114 _) hm f) ?_
  have := hw.core_arithmetic_le_lem_76 h 1 hw.one fun _ _ => 1
  rw [mul_one] at this
  refine (h.matrix_linear_le_lem_14 _ (fun _ => ((), ())) ?_).trans this
  show (∑ t : J → Unit × Unit, (∏ j, 1 : K) * (1 * 1)) ≠ 0
  simp

theorem CoreArithmeticNs190.core_arithmetic_le_lem_1622 (hw : CoreArithmeticNs190 φ 𝒲) (h : IsMultiplicativeSpectrumPoint φ) {w} (hm : w ∈ 𝒲) (U : PlacedSiteTensor K (V ⊕ J)) :
    lift φ 𝒲 (w.1 * U) ≤ w.2 * lift φ 𝒲 (1 * U) := by
  refine hw.inj_iff_lem _ fun w' hm' f => ?_
  obtain ⟨f', hf⟩ := schemes_curves_exists_lem_64 (S := tensorKronecker (tensorKronecker w.1.f U.f) w'.1.f)
    (T := tensorKronecker (tensorKronecker (1 : PlacedSiteTensor K (V ⊕ J)).f U.f) (tensorKronecker w.1.f w'.1.f))
    (TensorRestricts.sub' (fun _ s => (((), s.1.2), s.1.1, s.2)) fun x => by
      show _ * _ * _ = 1 * _ * (_ * _)
      ring) f
  refine (h.tensor_liouville_le_lem_2 hf).trans ((hw.core_arithmetic_le_lem_76 h (1 * U) (hw.mul w hm w' hm') f').trans (le_of_eq ?_))
  ring

theorem CoreArithmeticNs190.core_arithmetic_le_lem_3492 (hw : CoreArithmeticNs190 φ 𝒲) (h : IsMultiplicativeSpectrumPoint φ) (T : PlacedSiteTensor K V) (U : PlacedSiteTensor K (V ⊕ J)) :
    lift φ 𝒲 (mkPlacedTensor (mvpoly_poly_le_of_submodule_lem J T.f) * U) ≤ φ T * lift φ 𝒲 (1 * U) := by
  refine hw.inj_iff_lem _ fun w hm f => ?_
  obtain ⟨f', hf⟩ := schemes_curves_exists_lem_64 (T := tensorKronecker (mvpoly_poly_le_of_submodule_lem J T.f) (tensorKronecker (1 * U).f w.1.f)) (S := tensorKronecker (tensorKronecker (mvpoly_poly_le_of_submodule_lem J T.f) U.f) w.1.f)
    (TensorRestricts.sub' (fun _ s => (s.1.1, ((), s.1.2), s.2)) fun x => by
      show _ * _ * _ = _ * (1 * _ * _)
      rw [one_mul, mul_assoc]) f
  refine (h.tensor_liouville_le_lem_2 hf).trans ?_
  rw [sum_eq_lem_2070, h.mul', mul_assoc]
  exact mul_le_mul_of_nonneg_left (hw.core_arithmetic_le_lem_76 h _ hm _) (h.tensor_liouville_le_lem_6 _)

theorem CoreArithmeticNs190.core_arithmetic_le_lem_5264 (hw : CoreArithmeticNs190 φ 𝒲) (h : IsMultiplicativeSpectrumPoint φ) (T : PlacedSiteTensor K V) (U : PlacedSiteTensor K (V ⊕ J)) :
    φ T * lift φ 𝒲 (1 * U) ≤ lift φ 𝒲 (mkPlacedTensor (mvpoly_poly_le_of_submodule_lem J T.f) * U) := by
  classical
  rcases (h.tensor_liouville_le_lem_6 T).eq_or_lt with h0 | h0
  · simpa [← h0] using (hw.expDef_2 h).tensor_liouville_le_lem_6 _
  have hT : T.f ≠ 0 := fun e => by
    have : φ T = 0 := (congrArg (fun t => φ (mkPlacedTensor t)) e).trans (h.zero _)
    exact h0.ne' this
  obtain ⟨t, -⟩ := Function.ne_iff.1 hT
  rw [← le_div_iff₀' h0]
  refine hw.inj_iff_lem _ fun w hm f => ?_
  obtain ⟨f', hf⟩ := schemes_curves_exists_lem_64 (S := tensorKronecker (mvpoly_poly_le_of_submodule_lem J T.f) (tensorKronecker (1 * U).f w.1.f)) (T := tensorKronecker (tensorKronecker (mvpoly_poly_le_of_submodule_lem J T.f) U.f) w.1.f)
    (TensorRestricts.sub' (fun _ s => ((s.1, s.2.1.2), s.2.2)) fun x => by
      show _ * (1 * _ * _) = _ * _ * _
      rw [one_mul, mul_assoc]) fun j s => if s.1 = t default then f j s.2 else 0
  have := (h.tensor_liouville_le_lem_2 hf).trans (hw.core_arithmetic_le_lem_76 h (mkPlacedTensor (mvpoly_poly_le_of_submodule_lem J T.f) * U) hm f')
  rw [sum_eq_lem_2070, h.mul'] at this
  rw [div_mul_eq_mul_div, le_div_iff₀' h0]
  simpa using this

theorem CoreArithmeticNs190.core_arithmetic_eq_lem_21352 (hw : CoreArithmeticNs190 φ 𝒲) (h : IsMultiplicativeSpectrumPoint φ) : ∃ φ' : PlacedSiteTensor K (V ⊕ J) → ℝ, IsMultiplicativeSpectrumPoint φ' ∧
    (∀ w ∈ 𝒲, φ' w.1 ≤ w.2) ∧ ∀ T : PlacedSiteTensor K V, φ' (mkPlacedTensor (mvpoly_poly_le_of_submodule_lem J T.f)) = φ T := by
  obtain ⟨φ', h', H⟩ := (hw.expDef_2 h).coreArithmeticDef_62 (hw.core_arithmetic_eq_lem_198 h)
    {r | (∃ w ∈ 𝒲, r = (1, w.1, w.2, 1)) ∨ ∃ T : PlacedSiteTensor K V, r = (φ T, 1, 1, mkPlacedTensor (mvpoly_poly_le_of_submodule_lem J T.f)) ∨
      r = (1, mkPlacedTensor (mvpoly_poly_le_of_submodule_lem J T.f), φ T, 1)} (by
      rintro _ (⟨w, hm, rfl⟩ | ⟨T, rfl | rfl⟩) U <;> rw [one_mul]
      exacts [hw.core_arithmetic_le_lem_1622 h hm U, hw.core_arithmetic_le_lem_5264 h T U, hw.core_arithmetic_le_lem_3492 h T U])
  refine ⟨φ', h', fun w hm => by simpa [h'.one] using H _ (.inl ⟨w, hm, rfl⟩), fun T => le_antisymm ?_ ?_⟩
  · simpa [h'.one] using H _ (.inr ⟨T, .inr rfl⟩)
  · simpa [h'.one] using H _ (.inr ⟨T, .inl rfl⟩)

theorem prod_eq_lem_318 {X : Type} [Fintype X] (f : J → X → K) (W : (V ⊕ J → X) → K) : TensorRestricts (mvpoly_poly_le_of_submodule_lem J (val_lt_lem_128 f W)) W := by
  classical
  refine ⟨fun v a b => v.elim (fun _ => if b = a then 1 else 0) fun j => f j b, fun x => ?_⟩
  rw [← (Equiv.sumArrowEquivProdArrow V J X).symm.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_eq_single fun v => x (.inl v)]
  · refine sum_congr rfl fun t _ => ?_
    rw [Fintype.prod_sum_type]
    show _ = (∏ v, if x (.inl v) = x (.inl v) then 1 else 0) * (∏ j, f j (t j)) *
      W (Sum.elim (fun v => x (.inl v)) t)
    simp
  · intro y hy
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := Function.ne_iff.1 hy
    refine sum_eq_zero fun t _ => ?_
    rw [prod_eq_zero (mem_univ (Sum.inl v)) (ite_eq_right core_arithmetic_eq_lem_15176), zero_mul]

end PlacedTensorLiouville.CoreArithmeticNs144
