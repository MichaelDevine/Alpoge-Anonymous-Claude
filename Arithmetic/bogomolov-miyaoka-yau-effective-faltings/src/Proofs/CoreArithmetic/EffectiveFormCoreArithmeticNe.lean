import Proofs.CoreArithmetic.CoreArithmeticNs2914CoreArithmeticEq

noncomputable section

namespace Arithmetic2.EffectiveForm

open Module CoreArithmeticNs3662 DynamicalSetting Parshin CoreArithmeticNs2914
open Parshin.LinearRecurrenceNs8 (IsIntegralExistsPred)
open scoped Classical

namespace CoreArithmeticNs1828

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {τ : Ω}

theorem core_arithmetic_ne_zero_lem_724 (hM : ArtinGaloisStruct332 L τ) (S : Finset Ω) : WittSubspaceNs266 fun b : ArtinGaloisDefsNs6 L τ => ∀ a ∈ S, a ≠ 0 → b.1 a = 1 := by
  refine Finset.induction_on S ⟨1, one_ne_zero, fun b _ a ha _ => by simp at ha⟩ fun c S _ ih => ?_
  have hc : WittSubspaceNs266 fun b : ArtinGaloisDefsNs6 L τ => c ≠ 0 → b.1 c = 1 := by
    by_cases h : c = 0
    · exact ⟨1, one_ne_zero, fun _ _ h' => absurd h h'⟩
    · exact ⟨c, h, fun _ hb _ => hb⟩
  obtain ⟨w, hw, hw'⟩ := hM.both _ _ hc ih
  exact ⟨w, hw, fun b hb => (Finset.forall_mem_insert _ _ _).2 (hw' b hb)⟩

theorem log_eq_lem_58 (hM : ArtinGaloisStruct332 L τ) {I : Type} [Finite I] (s : I → Ω) :
    ConvexMeasureNs18 fun b : ArtinGaloisDefsNs6 L τ => Real.log (⨆ i, (b.1 (s i) : ℝ)) := by
  have := Fintype.ofFinite I
  have mem : ∀ i, s i ∈ Finset.univ.image s := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain ⟨N, -, hN, -⟩ := hM.level ⟨⊥, inferInstance⟩ (Finset.univ.image s)
  refine ⟨⟨N, fun b b' h => congrArg Real.log (iSup_congr fun i => by rw [h _ (hN _ (mem i))])⟩, ?_⟩
  obtain ⟨w, hw, hw'⟩ := core_arithmetic_ne_zero_lem_724 hM (Finset.univ.image s)
  refine ⟨w, hw, fun b hb => ?_⟩
  show Real.log _ = 0
  rcases isEmpty_or_nonempty I with h | h
  · simp
  · obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => (b.1 (s i) : ℝ))
    rw [← hi]
    by_cases h0 : s i = 0
    · simp [h0]
    · simp [hw' b hb _ (mem i) h0]

theorem core_arithmetic_le_of_log_lem_8 (hM : ArtinGaloisStruct332 L τ) {I J : Type} [Finite I] [Finite J] (s : I → Ω) (t : J → Ω) {c : ℝ} (hc : 0 < c)
    (f : ArtinGaloisDefsNs6 L τ → ℝ) (e : ∀ b, c * f b = Real.log (⨆ i, (b.1 (s i) : ℝ)) - Real.log (⨆ i, (b.1 (t i) : ℝ)))
    (h : 0 ≤ integrable_integral_eq_of_tendsto_lem f) : artinGaloisDef_58 L τ t ≤ artinGaloisDef_58 L τ s := by
  have sf : ConvexMeasureNs18 f := by
    have := hM.map₂ (fun x y => c⁻¹ * (x - y)) _ _ (by simp) (log_eq_lem_58 hM s) (log_eq_lem_58 hM t)
    simpa only [← e, inv_mul_cancel_left₀ hc.ne'] using this
  have sc : ConvexMeasureNs18 (c • f) := hM.map₂ (fun x _ => c * x) f f (by simp) sf sf
  have h1 := hM.val_fld_2324.add _ _ sc (log_eq_lem_58 hM t)
  have e2 : (c • f + fun b : ArtinGaloisDefsNs6 L τ => Real.log (⨆ i, (b.1 (t i) : ℝ))) =
      fun b : ArtinGaloisDefsNs6 L τ => Real.log (⨆ i, (b.1 (s i) : ℝ)) := funext fun b => by simp [e]
  rw [e2, hM.val_fld_2324.smul _ _ sf] at h1
  unfold artinGaloisDef_58
  rw [h1]
  exact le_add_of_nonneg_left (mul_nonneg hc.le h)

theorem sum_eq_lem_20 {c : ℕ} {ε h u : ℝ} (hε : 0 < ε) (hh : 0 ≤ h) (hu : u ≤ c * (h + 1)) :
    u / ((c * ⌈ε⁻¹⌉₊ : ℕ) + 1) ≤ ε * h + c := by
  have h1 : 1 ≤ ε * ⌈ε⁻¹⌉₊ := by
    simpa [hε.ne'] using mul_le_mul_of_nonneg_left (Nat.le_ceil ε⁻¹) hε.le
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ ⌈ε⁻¹⌉₊ := Nat.cast_nonneg _
  rw [div_le_iff₀ (by positivity)]
  push_cast
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hc hh)
  have h3 := mul_nonneg hε.le hh
  have h4 := mul_nonneg hc (mul_nonneg hc hk)
  nlinarith

end CoreArithmeticNs1828

open CoreArithmeticNs1828 in
theorem polynomial_rings_eq_lem_4544 : IsCoreArithmeticEqPred906 := by
  intro combinatoricsGraphDef_90 hP h_step_hyp_6654 D SchemesCurvesNs116 A h_step_hyp_41426 hA P _ V κ _ a R val_fld_5940 derivDef_48 thin f ε ⟨I, J, S, T, n, mkPlacedTensor, hS, hT, hf⟩ h_step_hyp_25104
  have := hS.1.1
  have := hT.1.1
  have hQ : IsArtinGaloisEqPred1292 V (fun π => I π ⊕ J π) fun π τ => Sum.elim (S π τ) (T π τ) := ⟨hS.1.core_arithmetic_prop_lem_8 hT.1,
    A.elim (P := Σ π, I π ⊕ J π) (V := fun p => V p.1) (I := fun p => I p.1) (J := fun p => J p.1)
      (f := fun p τ => Sum.elim (S p.1 τ) (T p.1 τ)) (fun p => p.2)
      (fun _ _ ρ h_step_hyp_10578 i => A.pull (ρ := fun p => ⟨(ρ p).1, i p⟩) hS.2 (h_step_hyp_10578.matrixDetDef.polynomial_rings_eq_lem_5544 _))
      (fun _ _ ρ h_step_hyp_10578 i => A.pull (ρ := fun p => ⟨(ρ p).1, i p⟩) hT.2 (h_step_hyp_10578.matrixDetDef.polynomial_rings_eq_lem_5544 _))⟩
  obtain ⟨c, prod_eq_of_matrix_sum_lem, hc⟩ := hA P V κ a R val_fld_5940 derivDef_48 thin _ _ hQ
  obtain ⟨C, core_arithmetic_mem_lem_348, hC⟩ := h_step_hyp_41426 P I J _ (fun π => c π * ⌈(ε π)⁻¹⌉₊) hS.1 hT.1 (core_arithmetic_exists_lem_72 D SchemesCurvesNs116 derivDef_48 hQ) (prod_eq_of_matrix_sum_lem.mul h_step_hyp_25104.primePrimeDef_2)
  refine ⟨fun π => c π + |C π|, prod_eq_of_matrix_sum_lem.matrix_det_eq_lem_2.polynomial_rings_eq_lem_6698 core_arithmetic_mem_lem_348.exp_abs_eq_lem, fun π hε hm σ y hy E _ _ _ X hE => ?_⟩
  have hn : (0 : ℝ) < n π + 1 := by positivity
  have coreArithmeticDef_570 : ∀ {k : Type} [Field k] (x : V π → k) (v v' : AbsoluteValue k ℝ), (n π + 1) * f π ⟨k, x, v⟩ =
      Real.log (⨆ i, v (S π ⟨k, x, v'⟩ i)) - Real.log (⨆ i, v (T π ⟨k, x, v'⟩ i)) := fun x v v' =>
    (hf π _).2.2.trans (congrArg₂ _ (congrArg _ (iSup_congr fun i => congrArg v (mvpoly_poly_val_le_lem hS π x _ _ i)))
      (congrArg _ (iSup_congr fun i => congrArg v (mvpoly_poly_val_le_lem hT π x _ _ i))))
  let s : I π → ArtinGaloisStruct462 := S π ⟨ArtinGaloisStruct462, y, .trivial⟩
  let t : J π → ArtinGaloisStruct462 := T π ⟨ArtinGaloisStruct462, y, .trivial⟩
  have s0 : s ≠ 0 := (hf π ⟨ArtinGaloisStruct462, y, .trivial⟩).1
  have t0 : t ≠ 0 := (hf π ⟨ArtinGaloisStruct462, y, .trivial⟩).2.1
  have h1 := hC π (by
    rintro L τ hτ s - t - ⟨x, hx, e⟩
    obtain rfl : s = S π ⟨ℂ, x, .trivial⟩ := funext fun i => e (.inl i)
    obtain rfl : t = T π ⟨ℂ, x, .trivial⟩ := funext fun i => e (.inr i)
    exact core_arithmetic_le_of_log_lem_8 (combinatoricsGraphDef_90.mean L ℂ τ hτ) _ _ hn _ (fun b => coreArithmeticDef_570 x (IsIntegralExistsPred b.1) .trivial) (hm L τ hτ x hx))
    σ s s0 t t0 ⟨σ ∘ y, hy, fun i => (CoreArithmeticNs2914.map hQ π σ y .trivial _ i).symm⟩
  have h0 : 0 ≤ ht (y ∘ a π) := (hP.part.1 _ _ (y ∘ a π) _ fun j => .inr (.inr ⟨j, rfl⟩)).1
  have h2 := sum_eq_lem_20 (u := ht (Sum.elim s t)) hε h0 (hc π σ y .trivial hy).1
  choose y₀ hy₀ using hE
  obtain rfl : y = algebraMap E ArtinGaloisStruct462 ∘ y₀ := funext fun v => (hy₀ v).symm
  obtain ⟨fs, sum_eq_lem_1098⟩ := (hP.sum E X _ s fun i => ⟨_, (CoreArithmeticNs2914.map hS π _ y₀ .trivial _ i).symm⟩).1 s0
  obtain ⟨scheme_eq_lem_284, measurableDef_2⟩ := (hP.sum E X _ t fun i => ⟨_, (CoreArithmeticNs2914.map hT π _ y₀ .trivial _ i).symm⟩).1 t0
  obtain ⟨-, add, smul, -⟩ := h_step_hyp_6654 E X
  obtain ⟨f1, e1⟩ := smul (fun v => Real.log (⨆ i, v (t i))) (-1) scheme_eq_lem_284
  obtain ⟨f2, e2, -⟩ := add (fun v => Real.log (⨆ i, v (s i))) _ fs f1
  obtain ⟨linear_recurrence_eq_lem_228, matrix_linear_eq_lem_9940⟩ := smul _ (n π + 1 : ℝ)⁻¹ f2
  have e : (fun v => f π ⟨ArtinGaloisStruct462, algebraMap E ArtinGaloisStruct462 ∘ y₀, v⟩) = fun v => (n π + 1 : ℝ)⁻¹ *
      (Real.log (⨆ i, v (s i)) + -1 * Real.log (⨆ i, v (t i))) := funext fun v => by
    rw [eq_inv_mul_iff_mul_eq₀ hn.ne', coreArithmeticDef_570 _ v .trivial, neg_one_mul, ← sub_eq_add_neg]
  rw [e]
  refine ⟨linear_recurrence_eq_lem_228, ?_⟩
  rw [matrix_linear_eq_lem_9940, e2, e1, sum_eq_lem_1098, measurableDef_2, le_inv_mul_iff₀ hn]
  have hd : (0 : ℝ) ≤ finrank ℚ E := Nat.cast_nonneg _
  generalize ht ((algebraMap E ArtinGaloisStruct462 ∘ y₀) ∘ a π) = h at *
  have h3 : height_2 t - height_2 s ≤ ε π * h + (c π + |C π|) := by linarith [le_abs_self (C π)]
  have h4 := mul_le_mul_of_nonneg_left h3 hd
  have h5 : 0 ≤ n π * (finrank ℚ E * (ε π * h + (c π + |C π|))) := by positivity
  linarith

end Arithmetic2.EffectiveForm
