import Proofs.General.LogIInfISupLt
noncomputable section
namespace aux_sym_5167.aux_sym_7037
open scoped Classical

namespace AuxNs3192
variable {P : Type} [AuxNs32 P] {V : P → Type}

theorem aux_lem_18794 (hm : aux_decl_504) {P' : Type} [AuxNs32 P'] {ρ : P' → P} {f : ∀ π, AuxNs147 (V π) → ℝ} (h : AuxNs3956 V f)
    (hρ : AuxNs5212 ρ) : AuxNs3956 (fun π => V (ρ π)) fun π => f (ρ π) := by
  obtain ⟨n, g, t, hg, p, e⟩ := log_lt_lem_28 h
  exact of_log_lem_6 (t.comp hρ) (hm.pull hg hρ) (fun π τ => p _ τ) fun π τ => e _ τ

theorem log_lem_13 (hm : aux_decl_504) {f : ∀ π, AuxNs147 (V π) → ℝ} (hf : aux_sym_87 V f) :
    AuxNs3956 V fun π τ => Real.log (f π τ) := by
  refine of_log_lem_6 (n := fun _ => 0) (.const 0) (hm.mul (hm.max hf hm.one) (hm.inv (hm.max (hm.inv hf) hm.one)))
    (fun π τ => aux_lt_lem_1106 _) fun π τ => ?_
  rw [log_eq_lem_52 _ (aux_le_lem_7938 hf π τ)]
  simp

theorem aux_lem_17361 (hm : aux_decl_504) : AuxNs3956 V fun _ _ => 0 :=
  of_log_lem_6 (n := fun _ => 0) (.const 0) hm.one (fun _ _ => one_pos) fun π τ => by simp

theorem aux_lem_16547 (hm : aux_decl_504) {f₁ f₂ : ∀ π, AuxNs147 (V π) → ℝ} (h₁ : AuxNs3956 V f₁) (h₂ : AuxNs3956 V f₂) :
    AuxNs3956 V fun π τ => f₁ π τ + f₂ π τ := by
  obtain ⟨n₁, g₁, t₁, m₁, p₁, e₁⟩ := log_lt_lem_28 h₁
  obtain ⟨n₂, g₂, t₂, m₂, p₂, e₂⟩ := log_lt_lem_28 h₂
  refine of_log_lem_6 (n := fun π => n₁ π * n₂ π + n₁ π + n₂ π) (((t₁.mul t₂).add t₁).add t₂)
    (hm.mul (hm.pow m₁ (t₂.add (.const 1))) (hm.pow m₂ (t₁.add (.const 1))))
    (fun π τ => mul_pos (pow_pos (p₁ π τ) _) (pow_pos (p₂ π τ) _)) fun π τ => ?_
  rw [Real.log_mul (pow_pos (p₁ π τ) _).ne' (pow_pos (p₂ π τ) _).ne', Real.log_pow, Real.log_pow, ← e₁, ← e₂]
  push_cast
  ring

theorem aux_lem_23621 (hm : aux_decl_504) {f : ∀ π, AuxNs147 (V π) → ℝ} (h : AuxNs3956 V f) : AuxNs3956 V fun π τ => -f π τ := by
  obtain ⟨n, g, t, m, p, e⟩ := log_lt_lem_28 h
  refine of_log_lem_6 t (hm.inv m) (fun π τ => inv_pos.2 (p π τ)) fun π τ => ?_
  rw [Real.log_inv, ← e, mul_neg]

theorem aux_lem_19370 (hm : aux_decl_504) {f : ∀ π, AuxNs147 (V π) → ℝ} {c : P → ℝ} (n : P → ℕ) (h : AuxNs3956 V f)
    (hc : AuxNs5212 c) (hn : AuxNs5212 n) (hi : ∀ π, n π ≠ 0 ∧ ∃ a : ℤ, n π * c π = a) :
    AuxNs3956 V fun π τ => c π * f π τ := by
  obtain ⟨m, g, t, hg, p, e⟩ := log_lt_lem_28 h
  have aux_sym_6470 : AuxNs5212 fun π => (n π : ℝ) * c π := hn.aux_decl_221.aux_lem_9962 hc
  refine of_log_lem_6 (n := fun π => n π * (m π + 1) - 1) (hn.mul (t.add (.const 1))).aux_sym_60
    (hm.mul (hm.pow hg aux_sym_6470.aux_sym_145) (hm.pow (hm.inv hg) aux_sym_6470.aux_sym_191.aux_sym_145))
    (fun π τ => mul_pos (pow_pos (p π τ) _) (pow_pos (inv_pos.2 (p π τ)) _)) fun π τ => ?_
  obtain ⟨aux_sym_1930, a, ha⟩ := hi π
  have hk : (⌈(n π : ℝ) * c π⌉₊ : ℝ) - (⌈-((n π : ℝ) * c π)⌉₊ : ℝ) = (n π : ℝ) * c π := by
    rw [ha, ← Int.cast_neg, Nat.ceil_intCast, Nat.ceil_intCast]
    exact_mod_cast Int.toNat_sub_toNat_neg a
  have hN : ((n π * (m π + 1) - 1 : ℕ) : ℝ) + 1 = (n π : ℝ) * ((m π : ℝ) + 1) := by
    have : 1 ≤ n π * (m π + 1) := Nat.one_le_iff_ne_zero.2 (mul_ne_zero aux_sym_1930 (Nat.succ_ne_zero _))
    rw [← Nat.cast_add_one, Nat.sub_add_cancel this]
    push_cast
    ring
  rw [Real.log_mul (pow_pos (p π τ) _).ne' (pow_pos (inv_pos.2 (p π τ)) _).ne', Real.log_pow, Real.log_pow,
    Real.log_inv, ← e, hN]
  linear_combination (-((m π : ℝ) + 1) * f π τ) * hk

theorem aux_lem_29824 (hm : aux_decl_504) {f₁ f₂ : ∀ π, AuxNs147 (V π) → ℝ} (h₁ : AuxNs3956 V f₁) (h₂ : AuxNs3956 V f₂) :
    AuxNs3956 V fun π τ => max (f₁ π τ) (f₂ π τ) := by
  obtain ⟨n₁, g₁, t₁, m₁, p₁, e₁⟩ := log_lt_lem_28 h₁
  obtain ⟨n₂, g₂, t₂, m₂, p₂, e₂⟩ := log_lt_lem_28 h₂
  refine of_log_lem_6 (n := fun π => n₁ π * n₂ π + n₁ π + n₂ π) (((t₁.mul t₂).add t₁).add t₂)
    (hm.max (hm.pow m₁ (t₂.add (.const 1))) (hm.pow m₂ (t₁.add (.const 1))))
    (fun π τ => lt_max_of_lt_left (pow_pos (p₁ π τ) _)) fun π τ => ?_
  rw [log_eq_lem_27 _ _ (pow_pos (p₁ π τ) _) (pow_pos (p₂ π τ) _), Real.log_pow, Real.log_pow, ← e₁, ← e₂,
    mul_max_of_nonneg _ _ (by positivity)]
  congr 1 <;> push_cast <;> ring

theorem i_inf_lem (ha : aux_decl_1014) (hm : aux_decl_504) {I : P → Type} {f : ∀ π, AuxNs147 (V π) → I π → ℝ} (hI : AuxNs1384 I)
    (hf : AuxNs3956 (fun p : Σ π, I π => V p.1) fun p τ => f p.1 τ p.2) : AuxNs3956 V fun π τ => ⨅ i, f π τ i := by
  obtain ⟨n, g, t, hg, p, e⟩ := log_lt_lem_28 hf
  obtain ⟨c, aux_sym_6077, hc⟩ := t.aux_sym_250
  have aux_sym_4872 : AuxNs5212 fun π => (c π + 1).factorial := (aux_sym_6077.add (.const 1)).aux_decl_18
  have hq : AuxNs5212 fun q : (Σ π, I π) => (c q.1 + 1).factorial / (n q + 1) := (aux_sym_4872.comp (AuxNs5212.aux_decl_341 .id')).aux_decl_448
  have hG := hm.pow hg hq
  have hH := (hm.many (f := fun π τ i => g ⟨π, i⟩ τ ^ ((c π + 1).factorial / (n ⟨π, i⟩ + 1))) hI (by
    intro P' _ ρ t' i
    exact hm.pull hG (ρ := fun π => (⟨ρ π, i π⟩ : Σ π, I π)) (t'.aux_lem_24839 i))).2.1
  have hE : aux_sym_87 V fun π τ => τ.v ((if IsEmpty (I π) then 1 else 0 : ℕ) : τ.k) :=
    hm.atom (ha.nat ((AuxNs5212.const 1).aux_sym_224 fun π => by split_ifs <;> simp))
  refine of_log_lem_6 (n := fun π => (c π + 1).factorial - 1) aux_sym_4872.aux_sym_60 (hm.max hH hE) (fun π τ => ?_) fun π τ => ?_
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
      have h_step_15045 : ∀ i, 0 < g ⟨π, i⟩ τ ^ ((c π + 1).factorial / (n ⟨π, i⟩ + 1)) := fun i => pow_pos (p ⟨π, i⟩ τ) _
      have key : ∀ i, ((c π + 1).factorial : ℝ) * f π τ i =
          Real.log (g ⟨π, i⟩ τ ^ ((c π + 1).factorial / (n ⟨π, i⟩ + 1))) := fun i => by
        have aux_sym_1143 : ((n ⟨π, i⟩ : ℝ) + 1) * f π τ i = Real.log (g ⟨π, i⟩ τ) := e ⟨π, i⟩ τ
        have hd : n ⟨π, i⟩ + 1 ∣ (c π + 1).factorial :=
          Nat.dvd_factorial (Nat.succ_pos _) (Nat.succ_le_succ (hc π i))
        rw [Real.log_pow, ← aux_sym_1143, ← mul_assoc]
        congr 1
        rw [← Nat.cast_add_one, ← Nat.cast_mul, Nat.div_mul_cancel hd]
      rw [Real.mul_iInf_of_nonneg (Nat.cast_nonneg _), iInf_congr key, log_i_inf_eq_lem_2 _ h_step_15045, if_neg h0, Nat.cast_zero,
        τ.v.map_zero, max_eq_left (Real.iInf_nonneg fun i => (h_step_15045 i).le)]

end AuxNs3192

open AuxNs3192 in
theorem aux_sym_9027 : auxDef_7290 := by
  intro ha hm
  refine
    { pull := fun h t => aux_lem_18794 hm h t
      log := fun hf => log_lem_13 hm hf
      zero := aux_lem_17361 hm
      add := fun h₁ h₂ => aux_lem_16547 hm h₁ h₂
      sub := fun h₁ h₂ => aux_lem_6282 (aux_lem_16547 hm h₁ (aux_lem_23621 hm h₂)) fun _ _ => sub_eq_add_neg _ _
      neg := fun h => aux_lem_23621 hm h
      smul := fun n h hc hn hi => aux_lem_19370 hm n h hc hn hi
      max := fun h₁ h₂ => aux_lem_29824 hm h₁ h₂
      min := fun h₁ h₂ => aux_lem_6282 (aux_lem_23621 hm (aux_lem_29824 hm (aux_lem_23621 hm h₁) (aux_lem_23621 hm h₂))) fun _ _ => by
        rw [max_neg_neg, neg_neg]
      inf := ?_ }
  intro P _ V I f hI hf
  exact i_inf_lem ha hm hI (hf (Σ π, I π) Sigma.fst (AuxNs5212.aux_decl_341 .id') Sigma.snd)

end aux_sym_5167.aux_sym_7037
