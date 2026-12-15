module

public import Foundations.TensorSpectrum.CoreArithmeticNs226Lt128Part2

@[expose] public section

open Finset TensorSpectrum CoreArithmeticNs226

namespace PlacedTensorLiouville.CoreArithmeticNs144

set_option linter.unusedSectionVars false

variable {K V J : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype J]
  [DecidableEq J]

structure CoreArithmeticNs190 (φ : PlacedSiteTensor K V → ℝ) (𝒲 : Set (PlacedSiteTensor K (V ⊕ J) × ℝ)) : Prop where
  one : (1, 1) ∈ 𝒲
  mul : ∀ w ∈ 𝒲, ∀ w' ∈ 𝒲, (w.1 * w'.1, w.2 * w'.2) ∈ 𝒲
  pos : ∀ w ∈ 𝒲, 0 < w.2
  le : ∀ w ∈ 𝒲, ∀ f, φ (mkPlacedTensor (val_lt_lem_128 f w.1.f)) ≤ w.2

noncomputable def lift (φ : PlacedSiteTensor K V → ℝ) (𝒲 : Set (PlacedSiteTensor K (V ⊕ J) × ℝ)) (U : PlacedSiteTensor K (V ⊕ J)) : ℝ :=
  sSup {r | ∃ w ∈ 𝒲, ∃ f, r = φ (mkPlacedTensor (val_lt_lem_128 f (tensorKronecker U.f w.1.f))) / w.2}

variable {φ : PlacedSiteTensor K V → ℝ} {𝒲 : Set (PlacedSiteTensor K (V ⊕ J) × ℝ)}

private lemma core_arithmetic_eq_lem_24212 (y : V ⊕ J → Unit) : (1 : PlacedSiteTensor K (V ⊕ J)).f y = 1 := rfl

private lemma core_arithmetic_le_lem_1004 (S T : PlacedSiteTensor K (V ⊕ J)) : (S * T).f = tensorKronecker S.f T.f := rfl

theorem CoreArithmeticNs190.small (hw : CoreArithmeticNs190 φ 𝒲) (h : IsMultiplicativeSpectrumPoint φ) (U : PlacedSiteTensor K (V ⊕ J)) (hU : U ≼ 1) {w}
    (hm : w ∈ 𝒲) (f) : φ (mkPlacedTensor (val_lt_lem_128 f (tensorKronecker U.f w.1.f))) ≤ w.2 :=
  let ⟨f', hf⟩ := schemes_curves_exists_lem_64 ((hU.mul (TensorRestricts.core_arithmetic_eq_lem_114 w.1.f)).trans
    (TensorRestricts.sub' (fun _ z => z.2) fun x => one_mul _)) f
  (h.tensor_liouville_le_lem_2 hf).trans (hw.le w hm f')

theorem CoreArithmeticNs190.core_arithmetic_le_lem_76 (hw : CoreArithmeticNs190 φ 𝒲) (h : IsMultiplicativeSpectrumPoint φ) (U : PlacedSiteTensor K (V ⊕ J)) {w} (hm : w ∈ 𝒲) (f) :
    φ (mkPlacedTensor (val_lt_lem_128 f (tensorKronecker U.f w.1.f))) ≤ lift φ 𝒲 U * w.2 :=
  (div_le_iff₀ (hw.pos w hm)).1 <| le_csSup ⟨_, by
    classical
    rintro _ ⟨w, hm, f, rfl⟩
    exact (div_le_iff₀ (hw.pos w hm)).2 <| h.log_card_sum_le_lem_2
      (fun y => val_lt_lem_128 f (tensorKronecker (fun x => if x = y then U.f y else 0) w.1.f))
      (fun x => by simp only [val_lt_lem_128, tensorKronecker]; rw [sum_comm]; simp [ite_mul, mul_ite])
      fun y => hw.small h (mkPlacedTensor fun x => if x = y then U.f y else 0)
        (core_arithmetic_eq_lem_25676 U.f y (1 : PlacedSiteTensor K (V ⊕ J)).f (fun _ => ()) one_ne_zero) hm f⟩ ⟨w, hm, f, rfl⟩

private lemma matrix_linear_eq_lem_120 (hw : CoreArithmeticNs190 φ 𝒲) (h : IsMultiplicativeSpectrumPoint φ) {X : Type} [Fintype X] {S : (V ⊕ J → X) → K} (U) {w}
    (hm : w ∈ 𝒲) (hS : TensorRestricts S (tensorKronecker U.f w.1.f)) (f : J → X → K) : φ (mkPlacedTensor (val_lt_lem_128 f S)) ≤ lift φ 𝒲 U * w.2 :=
  let ⟨f', hf⟩ := schemes_curves_exists_lem_64 hS f; (h.tensor_liouville_le_lem_2 hf).trans (hw.core_arithmetic_le_lem_76 h U hm f')

theorem CoreArithmeticNs190.inj_iff_lem (hw : CoreArithmeticNs190 φ 𝒲) (U : PlacedSiteTensor K (V ⊕ J)) {b : ℝ}
    (H : ∀ w ∈ 𝒲, ∀ f, φ (mkPlacedTensor (val_lt_lem_128 f (tensorKronecker U.f w.1.f))) ≤ b * w.2) : lift φ 𝒲 U ≤ b :=
  csSup_le ⟨_, (1, 1), hw.one, 0, rfl⟩ <| by
    rintro _ ⟨w, hm, f, rfl⟩; exact (div_le_iff₀ (hw.pos w hm)).2 (H w hm f)

theorem CoreArithmeticNs190.expDef_2 (hw : CoreArithmeticNs190 φ 𝒲) (h : IsMultiplicativeSpectrumPoint φ) : IsSubadditiveTensorNorm (lift φ 𝒲) :=
  ⟨fun S T hST => hw.inj_iff_lem S fun w hm => matrix_linear_eq_lem_120 hw h T hm (hST.mul (TensorRestricts.core_arithmetic_eq_lem_114 _)),
    fun X _ F G => hw.inj_iff_lem _ fun w hm f => ((h.tensor_liouville_le_lem_2 (TensorRestricts.sub' (fun _ x => x) fun x => by
      simp [val_lt_lem_128, tensorKronecker, add_mul, mul_add, sum_add_distrib])).trans ((h.add ..).trans
      (add_le_add (hw.core_arithmetic_le_lem_76 h (mkPlacedTensor F) hm f) (hw.core_arithmetic_le_lem_76 h (mkPlacedTensor G) hm f)))).trans_eq
      (add_mul ..).symm,
    fun X _ => le_antisymm (hw.inj_iff_lem _ fun w hm f => by
      simp [show val_lt_lem_128 f (tensorKronecker 0 w.1.f) = 0 from funext fun _ => by simp [val_lt_lem_128, tensorKronecker], h.zero])
      (by simpa using (h.toIsSubadditiveTensorNorm.tensor_liouville_le_lem_6 _).trans
            (hw.core_arithmetic_le_lem_76 h (mkPlacedTensor (0 : (V ⊕ J → X) → K)) hw.one 0))⟩

theorem CoreArithmeticNs190.core_arithmetic_eq_lem_198 (hw : CoreArithmeticNs190 φ 𝒲) (h : IsMultiplicativeSpectrumPoint φ) : lift φ 𝒲 1 = 1 := by
  refine le_antisymm (hw.inj_iff_lem 1 fun w hm f => (hw.small h 1 (TensorRestricts.core_arithmetic_eq_lem_114 _) hm f).trans_eq
    (one_mul _).symm) ?_
  simpa using (h.matrix_linear_le_lem_14 _ (fun _ => ((), ())) (by
    simp [val_lt_lem_128, tensorKronecker, core_arithmetic_eq_lem_24212, show Fintype.card (1 : PlacedSiteTensor K (V ⊕ J)).X = 1 from rfl])).trans
    (hw.core_arithmetic_le_lem_76 h 1 hw.one fun _ _ => 1)

theorem CoreArithmeticNs190.core_arithmetic_le_lem_1622 (hw : CoreArithmeticNs190 φ 𝒲) (h : IsMultiplicativeSpectrumPoint φ) {w} (hm : w ∈ 𝒲) (U : PlacedSiteTensor K (V ⊕ J)) :
    lift φ 𝒲 (w.1 * U) ≤ w.2 * lift φ 𝒲 (1 * U) :=
  hw.inj_iff_lem _ fun w' hm' f => (matrix_linear_eq_lem_120 hw h (1 * U) (hw.mul w hm w' hm')
    (TensorRestricts.sub' (fun _ z => (((), z.1.2), z.1.1, z.2)) fun x => by simp only [tensorKronecker, core_arithmetic_le_lem_1004, core_arithmetic_eq_lem_24212]; ring)
    f).trans_eq (by dsimp only; ring)

theorem CoreArithmeticNs190.core_arithmetic_le_lem_3492 (hw : CoreArithmeticNs190 φ 𝒲) (h : IsMultiplicativeSpectrumPoint φ) (T : PlacedSiteTensor K V) (U : PlacedSiteTensor K (V ⊕ J)) :
    lift φ 𝒲 (mkPlacedTensor (mvpoly_poly_le_of_submodule_lem J T.f) * U) ≤ φ T * lift φ 𝒲 (1 * U) :=
  hw.inj_iff_lem _ fun w hm f => by
    obtain ⟨f', hf⟩ := schemes_curves_exists_lem_64 (S := tensorKronecker (mkPlacedTensor (mvpoly_poly_le_of_submodule_lem J T.f) * U).f w.1.f)
      (T := tensorKronecker (mvpoly_poly_le_of_submodule_lem J T.f) (tensorKronecker (1 * U).f w.1.f))
      (TensorRestricts.sub' (fun _ z => (z.1.1, ((), z.1.2), z.2)) fun x => by
        simp only [tensorKronecker, core_arithmetic_le_lem_1004, core_arithmetic_eq_lem_24212, mvpoly_poly_le_of_submodule_lem]; ring) f
    rw [sum_eq_lem_2070] at hf
    exact (h.tensor_liouville_le_lem_2 hf).trans_eq (h.mul' ..) |>.trans
      ((mul_le_mul_of_nonneg_left (hw.core_arithmetic_le_lem_76 h (1 * U) hm _)
      (h.toIsSubadditiveTensorNorm.tensor_liouville_le_lem_6 T)).trans_eq (mul_assoc ..).symm)

theorem CoreArithmeticNs190.core_arithmetic_le_lem_5264 (hw : CoreArithmeticNs190 φ 𝒲) (h : IsMultiplicativeSpectrumPoint φ) (T : PlacedSiteTensor K V) (U : PlacedSiteTensor K (V ⊕ J)) :
    φ T * lift φ 𝒲 (1 * U) ≤ lift φ 𝒲 (mkPlacedTensor (mvpoly_poly_le_of_submodule_lem J T.f) * U) := by
  classical
  rcases (h.toIsSubadditiveTensorNorm.tensor_liouville_le_lem_6 T).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; exact (hw.expDef_2 h).tensor_liouville_le_lem_6 _
  obtain ⟨t, -⟩ := Function.ne_iff.1 fun e : T.f = 0 =>
    h0.ne' (show φ (mkPlacedTensor T.f) = 0 by rw [e]; exact h.zero _)
  rw [mul_comm, ← le_div_iff₀ h0]
  refine hw.inj_iff_lem _ fun w hm f => ?_
  rw [div_mul_eq_mul_div, le_div_iff₀' h0, ← h.mul' T.f]
  let F : J → T.X × _ → K := fun j s => if s.1 = t default then f j s.2 else 0
  rw [show tensorKronecker T.f (val_lt_lem_128 f (tensorKronecker (1 * U).f w.1.f)) = val_lt_lem_128 F (tensorKronecker (mvpoly_poly_le_of_submodule_lem J T.f) (tensorKronecker (1 * U).f w.1.f)) by
    rw [sum_eq_lem_2070]; congr 2; ext j u; simp [F]]
  exact matrix_linear_eq_lem_120 hw h _ hm (TensorRestricts.sub' (fun _ z => ((z.1, z.2.1.2), z.2.2)) fun x => by
    simp only [tensorKronecker, core_arithmetic_le_lem_1004, core_arithmetic_eq_lem_24212, mvpoly_poly_le_of_submodule_lem]; ring) F

theorem CoreArithmeticNs190.core_arithmetic_eq_lem_21352 (hw : CoreArithmeticNs190 φ 𝒲) (h : IsMultiplicativeSpectrumPoint φ) : ∃ φ' : PlacedSiteTensor K (V ⊕ J) → ℝ, IsMultiplicativeSpectrumPoint φ' ∧
    (∀ w ∈ 𝒲, φ' w.1 ≤ w.2) ∧ ∀ T : PlacedSiteTensor K V, φ' (mkPlacedTensor (mvpoly_poly_le_of_submodule_lem J T.f)) = φ T := by
  obtain ⟨φ', h', hR⟩ := (hw.expDef_2 h).coreArithmeticDef_62 (hw.core_arithmetic_eq_lem_198 h)
    ((Set.range fun w : 𝒲 => (1, w.1.1, w.1.2, 1)) ∪
      Set.range (fun T => (φ T, 1, 1, mkPlacedTensor (mvpoly_poly_le_of_submodule_lem J T.f))) ∪
      Set.range fun T => (1, mkPlacedTensor (mvpoly_poly_le_of_submodule_lem J T.f), φ T, 1)) (by
      rintro _ ((⟨⟨w, hm⟩, rfl⟩ | ⟨T, rfl⟩) | ⟨T, rfl⟩) U
      · simpa using hw.core_arithmetic_le_lem_1622 h hm U
      · simpa using hw.core_arithmetic_le_lem_5264 h T U
      · simpa using hw.core_arithmetic_le_lem_3492 h T U)
  exact ⟨φ', h', fun w hm => by simpa [h'.one] using hR _ (.inl (.inl ⟨⟨w, hm⟩, rfl⟩)), fun T =>
    le_antisymm (by simpa [h'.one] using hR _ (.inr ⟨T, rfl⟩))
      (by simpa [h'.one] using hR _ (.inl (.inr ⟨T, rfl⟩)))⟩

theorem prod_eq_lem_318 {X : Type} [Fintype X] (f : J → X → K) (W : (V ⊕ J → X) → K) :
    TensorRestricts (mvpoly_poly_le_of_submodule_lem J (val_lt_lem_128 f W)) W := by
  classical
  refine ⟨fun u x y => Sum.elim (fun _ => if y = x then 1 else 0) (fun j => f j y) u, fun z => ?_⟩
  rw [← (Equiv.sumArrowEquivProdArrow V J X).symm.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_eq_single (fun v => z (.inl v))]
  · simp [Fintype.prod_sum_type, mvpoly_poly_le_of_submodule_lem, val_lt_lem_128]; rfl
  · intro a ha
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := Function.ne_iff.1 ha
    exact sum_eq_zero fun t _ => by
      rw [Fintype.prod_sum_type, prod_eq_zero (mem_univ v) (by simp [core_arithmetic_eq_lem_15176]), zero_mul, zero_mul]

end PlacedTensorLiouville.CoreArithmeticNs144
