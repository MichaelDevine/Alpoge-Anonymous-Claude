import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLt
noncomputable section
namespace Arithmetic2.EffectiveForm
open scoped Classical

namespace CoreArithmeticNs1880
variable {P : Type} [PolynomialRingsNs10 P] {V : P → Type}

theorem core_arithmetic_eq_lem_14520 (hm : ArtinGaloisStruct62) {P' : Type} [PolynomialRingsNs10 P'] {ρ : P' → P} {f : ∀ π, ConvexMeasureNs42 (V π) → ℝ} (h : MatrixLinearRingNs2 V f)
    (hρ : ArtinGaloisNs2378 ρ) : MatrixLinearRingNs2 (fun π => V (ρ π)) fun π => f (ρ π) := by
  obtain ⟨n, g, t, hg, p, e⟩ := log_exists_lem_60 h
  exact core_arithmetic_prop_of_log_lem_6 (t.comp hρ) (hm.pull hg hρ) (fun π τ => p _ τ) fun π τ => e _ τ

theorem log_eq_lem_38 (hm : ArtinGaloisStruct62) {f : ∀ π, ConvexMeasureNs42 (V π) → ℝ} (hf : CombinatoricsGraphNs4 V f) :
    MatrixLinearRingNs2 V fun π τ => Real.log (f π τ) := by
  refine core_arithmetic_prop_of_log_lem_6 (n := fun _ => 0) (.const 0) (hm.mul (hm.max hf hm.one) (hm.inv (hm.max (hm.inv hf) hm.one)))
    (fun π τ => log_lt_lem_48 _) fun π τ => ?_
  rw [log_abs_lt_lem_4 _ (core_arithmetic_le_lem_5108 hf π τ)]
  simp

theorem log_eq_lem_122 (hm : ArtinGaloisStruct62) : MatrixLinearRingNs2 V fun _ _ => 0 :=
  core_arithmetic_prop_of_log_lem_6 (n := fun _ => 0) (.const 0) hm.one (fun _ _ => one_pos) fun π τ => by simp

theorem core_arithmetic_eq_lem_12752 (hm : ArtinGaloisStruct62) {f₁ f₂ : ∀ π, ConvexMeasureNs42 (V π) → ℝ} (h₁ : MatrixLinearRingNs2 V f₁) (h₂ : MatrixLinearRingNs2 V f₂) :
    MatrixLinearRingNs2 V fun π τ => f₁ π τ + f₂ π τ := by
  obtain ⟨n₁, g₁, t₁, m₁, p₁, e₁⟩ := log_exists_lem_60 h₁
  obtain ⟨n₂, g₂, t₂, m₂, p₂, e₂⟩ := log_exists_lem_60 h₂
  refine core_arithmetic_prop_of_log_lem_6 (n := fun π => n₁ π * n₂ π + n₁ π + n₂ π) (((t₁.mul t₂).add t₁).add t₂)
    (hm.mul (hm.pow m₁ (t₂.add (.const 1))) (hm.pow m₂ (t₁.add (.const 1))))
    (fun π τ => mul_pos (pow_pos (p₁ π τ) _) (pow_pos (p₂ π τ) _)) fun π τ => ?_
  rw [Real.log_mul (pow_pos (p₁ π τ) _).ne' (pow_pos (p₂ π τ) _).ne', Real.log_pow, Real.log_pow, ← e₁, ← e₂]
  push_cast
  ring

theorem core_arithmetic_eq_lem_18216 (hm : ArtinGaloisStruct62) {f : ∀ π, ConvexMeasureNs42 (V π) → ℝ} (h : MatrixLinearRingNs2 V f) : MatrixLinearRingNs2 V fun π τ => -f π τ := by
  obtain ⟨n, g, t, m, p, e⟩ := log_exists_lem_60 h
  refine core_arithmetic_prop_of_log_lem_6 t (hm.inv m) (fun π τ => inv_pos.2 (p π τ)) fun π τ => ?_
  rw [Real.log_inv, ← e, mul_neg]

theorem core_arithmetic_eq_lem_14978 (hm : ArtinGaloisStruct62) {f : ∀ π, ConvexMeasureNs42 (V π) → ℝ} {c : P → ℝ} (n : P → ℕ) (h : MatrixLinearRingNs2 V f)
    (hc : ArtinGaloisNs2378 c) (hn : ArtinGaloisNs2378 n) (hi : ∀ π, n π ≠ 0 ∧ ∃ a : ℤ, n π * c π = a) :
    MatrixLinearRingNs2 V fun π τ => c π * f π τ := by
  obtain ⟨m, g, t, hg, p, e⟩ := log_exists_lem_60 h
  have artinGaloisDef_970 : ArtinGaloisNs2378 fun π => (n π : ℝ) * c π := hn.matrix_det_eq_lem_2.polynomial_rings_eq_lem_2186 hc
  refine core_arithmetic_prop_of_log_lem_6 (n := fun π => n π * (m π + 1) - 1) (hn.mul (t.add (.const 1))).core_arithmetic_prop_lem_12
    (hm.mul (hm.pow hg artinGaloisDef_970.primePrimeDef_2) (hm.pow (hm.inv hg) artinGaloisDef_970.mvpoly_poly_eq_lem_14.primePrimeDef_2))
    (fun π τ => mul_pos (pow_pos (p π τ) _) (pow_pos (inv_pos.2 (p π τ)) _)) fun π τ => ?_
  obtain ⟨core_arithmetic_le_lem_1142, a, ha⟩ := hi π
  have hk : (⌈(n π : ℝ) * c π⌉₊ : ℝ) - (⌈-((n π : ℝ) * c π)⌉₊ : ℝ) = (n π : ℝ) * c π := by
    rw [ha, ← Int.cast_neg, Nat.ceil_intCast, Nat.ceil_intCast]
    exact_mod_cast Int.toNat_sub_toNat_neg a
  have hN : ((n π * (m π + 1) - 1 : ℕ) : ℝ) + 1 = (n π : ℝ) * ((m π : ℝ) + 1) := by
    have : 1 ≤ n π * (m π + 1) := Nat.one_le_iff_ne_zero.2 (mul_ne_zero core_arithmetic_le_lem_1142 (Nat.succ_ne_zero _))
    rw [← Nat.cast_add_one, Nat.sub_add_cancel this]
    push_cast
    ring
  rw [Real.log_mul (pow_pos (p π τ) _).ne' (pow_pos (inv_pos.2 (p π τ)) _).ne', Real.log_pow, Real.log_pow,
    Real.log_inv, ← e, hN]
  linear_combination (-((m π : ℝ) + 1) * f π τ) * hk

theorem core_arithmetic_eq_lem_23076 (hm : ArtinGaloisStruct62) {f₁ f₂ : ∀ π, ConvexMeasureNs42 (V π) → ℝ} (h₁ : MatrixLinearRingNs2 V f₁) (h₂ : MatrixLinearRingNs2 V f₂) :
    MatrixLinearRingNs2 V fun π τ => max (f₁ π τ) (f₂ π τ) := by
  obtain ⟨n₁, g₁, t₁, m₁, p₁, e₁⟩ := log_exists_lem_60 h₁
  obtain ⟨n₂, g₂, t₂, m₂, p₂, e₂⟩ := log_exists_lem_60 h₂
  refine core_arithmetic_prop_of_log_lem_6 (n := fun π => n₁ π * n₂ π + n₁ π + n₂ π) (((t₁.mul t₂).add t₁).add t₂)
    (hm.max (hm.pow m₁ (t₂.add (.const 1))) (hm.pow m₂ (t₁.add (.const 1))))
    (fun π τ => lt_max_of_lt_left (pow_pos (p₁ π τ) _)) fun π τ => ?_
  rw [log_abs_lt_lem_2 _ _ (pow_pos (p₁ π τ) _) (pow_pos (p₂ π τ) _), Real.log_pow, Real.log_pow, ← e₁, ← e₂,
    mul_max_of_nonneg _ _ (by positivity)]
  congr 1 <;> push_cast <;> ring

theorem core_arithmetic_eq_lem_5088 (ha : ArtinGaloisStruct668) (hm : ArtinGaloisStruct62) {I : P → Type} {f : ∀ π, ConvexMeasureNs42 (V π) → I π → ℝ} (hI : FewOptimal I)
    (hf : MatrixLinearRingNs2 (fun p : Σ π, I π => V p.1) fun p τ => f p.1 τ p.2) : MatrixLinearRingNs2 V fun π τ => ⨅ i, f π τ i := by
  obtain ⟨n, g, t, hg, p, e⟩ := log_exists_lem_60 hf
  obtain ⟨c, prod_eq_of_matrix_sum_lem, hc⟩ := t.ncard_eq_lem
  have core_arithmetic_eq_lem_10966 : ArtinGaloisNs2378 fun π => (c π + 1).factorial := (prod_eq_of_matrix_sum_lem.add (.const 1)).factorial_2
  have hq : ArtinGaloisNs2378 fun q : (Σ π, I π) => (c q.1 + 1).factorial / (n q + 1) := (core_arithmetic_eq_lem_10966.comp (ArtinGaloisNs2378.matrixDetDef .id')).core_arithmetic_eq_lem_300
  have hG := hm.pow hg hq
  have hH := (hm.many (f := fun π τ i => g ⟨π, i⟩ τ ^ ((c π + 1).factorial / (n ⟨π, i⟩ + 1))) hI (by
    intro P' _ ρ t' i
    exact hm.pull hG (ρ := fun π => (⟨ρ π, i π⟩ : Σ π, I π)) (t'.polynomial_rings_eq_lem_5544 i))).2.1
  have hE : CombinatoricsGraphNs4 V fun π τ => τ.v ((if IsEmpty (I π) then 1 else 0 : ℕ) : τ.k) :=
    hm.atom (ha.nat ((ArtinGaloisNs2378.const 1).core_arithmetic_le_lem_78 fun π => by split_ifs <;> simp))
  refine core_arithmetic_prop_of_log_lem_6 (n := fun π => (c π + 1).factorial - 1) core_arithmetic_eq_lem_10966.core_arithmetic_prop_lem_12 (hm.max hH hE) (fun π τ => ?_) fun π τ => ?_
  · by_cases h0 : IsEmpty (I π)
    · refine lt_max_of_lt_right ?_
      rw [if_pos h0]
      simp
    · have : Nonempty (I π) := not_isEmpty_iff.1 h0
      have := hI.1 π
      obtain ⟨i₀, e₀⟩ := exists_eq_ciInf_of_finite
        (f := fun i => g ⟨π, i⟩ τ ^ ((c π + 1).factorial / (n ⟨π, i⟩ + 1)))
      exact lt_max_of_lt_left (e₀ ▸ pow_pos (p ⟨π, i₀⟩ τ) _)
  · have hM : (((c π + 1).factorial - 1 : ℕ) : ℝ) + 1 = ((c π + 1).factorial : ℝ) := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel (Nat.factorial_pos _)]
    rw [hM]
    by_cases h0 : IsEmpty (I π)
    · rw [Real.iInf_of_isEmpty, Real.iInf_of_isEmpty, if_pos h0, mul_zero, Nat.cast_one, τ.v.map_one,
        max_eq_right zero_le_one, Real.log_one]
    · have : Nonempty (I π) := not_isEmpty_iff.1 h0
      have := hI.1 π
      have h_eq_hyp_2620 : ∀ i, 0 < g ⟨π, i⟩ τ ^ ((c π + 1).factorial / (n ⟨π, i⟩ + 1)) := fun i => pow_pos (p ⟨π, i⟩ τ) _
      have key : ∀ i, ((c π + 1).factorial : ℝ) * f π τ i =
          Real.log (g ⟨π, i⟩ τ ^ ((c π + 1).factorial / (n ⟨π, i⟩ + 1))) := fun i => by
        have matrixLinearDef_166 : ((n ⟨π, i⟩ : ℝ) + 1) * f π τ i = Real.log (g ⟨π, i⟩ τ) := e ⟨π, i⟩ τ
        have hd : n ⟨π, i⟩ + 1 ∣ (c π + 1).factorial :=
          Nat.dvd_factorial (Nat.succ_pos _) (Nat.succ_le_succ (hc π i))
        rw [Real.log_pow, ← matrixLinearDef_166, ← mul_assoc]
        congr 1
        rw [← Nat.cast_add_one, ← Nat.cast_mul, Nat.div_mul_cancel hd]
      rw [Real.mul_iInf_of_nonneg (Nat.cast_nonneg _), iInf_congr key, log_eq_lem_76 _ h_eq_hyp_2620, if_neg h0, Nat.cast_zero,
        τ.v.map_zero, max_eq_left (Real.iInf_nonneg fun i => (h_eq_hyp_2620 i).le)]

end CoreArithmeticNs1880

open CoreArithmeticNs1880 in
theorem core_arithmetic_eq_lem_21002 : IsArtinGaloisEqPred1118 := by
  intro ha hm
  refine
    { pull := fun h t => core_arithmetic_eq_lem_14520 hm h t
      log := fun hf => log_eq_lem_38 hm hf
      zero := log_eq_lem_122 hm
      add := fun h₁ h₂ => core_arithmetic_eq_lem_12752 hm h₁ h₂
      sub := fun h₁ h₂ => core_arithmetic_eq_lem_4852 (core_arithmetic_eq_lem_12752 hm h₁ (core_arithmetic_eq_lem_18216 hm h₂)) fun _ _ => sub_eq_add_neg _ _
      neg := fun h => core_arithmetic_eq_lem_18216 hm h
      smul := fun n h hc hn hi => core_arithmetic_eq_lem_14978 hm n h hc hn hi
      max := fun h₁ h₂ => core_arithmetic_eq_lem_23076 hm h₁ h₂
      min := fun h₁ h₂ => core_arithmetic_eq_lem_4852 (core_arithmetic_eq_lem_18216 hm (core_arithmetic_eq_lem_23076 hm (core_arithmetic_eq_lem_18216 hm h₁) (core_arithmetic_eq_lem_18216 hm h₂))) fun _ _ => by
        rw [max_neg_neg, neg_neg]
      inf := ?_ }
  intro P _ V I f hI hf
  exact core_arithmetic_eq_lem_5088 ha hm hI (hf (Σ π, I π) Sigma.fst (ArtinGaloisNs2378.matrixDetDef .id') Sigma.snd)

end Arithmetic2.EffectiveForm
