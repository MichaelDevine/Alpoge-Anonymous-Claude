import Proofs.Finset.NnrealFinsetSumEq12
import Proofs.ZMod.ZmodExpLog
import Proofs.Finset.FinsetCardSum55

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4781.AuxNs3552

open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4781.AuxNs6801

variable {A : aux_sym_279} {σ : Type} [DecidableEq σ] {Z : σ → auxDef_3536} {α γ : σ} {y : A.M.F}
  {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}

private theorem sum_eq_lem_853 (d : AuxNs273 A) (F : AuxNs6612 Z α γ y ρ k N H π') :
    ∑ v, d.D (F.aux_sym_2742.z v) = k * d.D y := by
  have h v : d.D (F.aux_sym_2742.z v) = d.D y := by
    have e := d.aux_eq_lem_5493 (F.translation v)⁻¹ (F.aux_sym_2742.fin v)
    rw [F.fld_1619] at e ⊢
    rw [show A.toAuxStruct53.aux_sym_192 (F.translation v)⁻¹ (F.translation v • y) = y from
      inv_smul_smul (F.translation v) y] at e
    exact e.symm
  simp [h]

private theorem aux_eq_lem_10407 (F : AuxNs6612 Z α γ y ρ k N H π') :
    (F.aux_sym_2742.aux_sym_5734 : ℝ) = k * ρ := by
  change ((∑ v, F.aux_sym_2742.R v : ℕ) : ℝ) = _
  simp [F.aux_sym_3438]

private theorem exp_le_of_log_lem_8 {s : ℤ × ℤ} {T : ℝ} (hs : s.2 ≠ 0)
    (hT : ht s + Real.log (H + 1) ≤ T) :
    ((H : ℝ) + 1) * max |(s.1 : ℝ)| |(s.2 : ℝ)| ≤ Real.exp T := by
  have hpos : (0 : ℝ) < (max s.1.natAbs s.2.natAbs : ℕ) := by
    exact_mod_cast lt_max_of_lt_right (Int.natAbs_pos.2 hs)
  calc ((H : ℝ) + 1) * max |(s.1 : ℝ)| |(s.2 : ℝ)| = Real.exp (ht s + Real.log (H + 1)) := by
        rw [Real.exp_add, Real.exp_log (by positivity), ht, Real.exp_log hpos]
        push_cast [Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
        ring
    _ ≤ Real.exp T := Real.exp_le_exp.2 hT

def zmodDistLogDef : Prop :=
  ∀ {A : aux_sym_279} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → auxDef_3536} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : AuxNs6612 Z α γ y ρ k N H π') {d : AuxNs273 A} {n : ℕ}
        (S : AuxNs2854 d n) (s : ℤ × ℤ) (T : ℝ),
    F.AuxNs331 s → 2 * H < S.fld_1468 → ht s + Real.log (H + 1) ≤ T →
    S.AuxNs6862 (4 * (k * ρ) * F.logDef_41 S / S.η + 2 * (k + 1) * T) fun P =>
      ¬ ((P : ℕ) : ℤ) ∣ s.2 ∧ Function.Injective (fun v => (N v : ZMod P)) ∧
      (∀ v, ((s.1 - N v * s.2 : ℤ) : ZMod P) ≠ 0) ∧
      dist (A.auxDef_6224 P (F.aux_decl_154 s))
          (aux_decl_254 (K := AlgebraicClosure (ZMod P)) P (fun v => algHomZmodDef_7 (N v : ZMod P))
        (fun v => A.auxDef_6224 P (F.aux_sym_2742.z v)) (algHomZmodDef_7 ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η)

theorem aux_lem_8739 : zmodDistLogDef := by
  rintro A σ _ _ Z α γ y ρ k H N π' F d n S s T ⟨-, hs₂, aux_sym_10268⟩ hH hT
  obtain ⟨aux_sym_3986, aux_sym_9086, h_step_12947, aux_sym_10411⟩ := S.aux_sym_9712.goodReduction F.aux_sym_2742
  have h_step_10213 := aux_eq_lem_10407 F
  have hbound := exp_le_of_log_lem_8 hs₂ hT
  have h_step_26349 : |((s.2 : ℤ) : ℝ)| ≤ Real.exp T := by
    nlinarith [le_max_right |(s.1 : ℝ)| |(s.2 : ℝ)|, abs_nonneg (s.2 : ℝ)]
  have h_step_12489 v : |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp T := by
    have hN : |((N v : ℤ) : ℝ)| ≤ H := by exact_mod_cast F.abs_le v
    have h₁ := le_max_left |(s.1 : ℝ)| |(s.2 : ℝ)|
    have h₂ := le_max_right |(s.1 : ℝ)| |(s.2 : ℝ)|
    push_cast
    calc |(s.1 : ℝ) - N v * s.2| ≤ |(s.1 : ℝ)| + |((N v : ℤ) : ℝ)| * |(s.2 : ℝ)| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ ((H : ℝ) + 1) * max |(s.1 : ℝ)| |(s.2 : ℝ)| := by
          nlinarith [abs_nonneg ((N v : ℤ) : ℝ), abs_nonneg (s.2 : ℝ)]
      _ ≤ Real.exp T := hbound
  obtain ⟨B₁, hB₁, h₁⟩ := aux_lem_19811 S aux_sym_3986 (2 * (k * ρ) * F.logDef_41 S) S.η aux_sym_9086
    S.fld_2681 fun t => (h_step_12947 t).trans_eq <| by
      rw [h_step_10213, sum_eq_lem_853, F.aux_sym_7207, AuxNs6612.logDef_41]
  obtain ⟨B₂, hB₂, h₂⟩ := aux_lem_5664 S s.2 T hs₂ (by exact_mod_cast h_step_26349)
  obtain ⟨B₃, h_step_1611, h₃⟩ := aux_lem_1506 S Finset.univ (2 * T) _ fun v _ =>
    aux_lem_5664 S (s.1 - N v * s.2) T (sub_ne_zero.2 (aux_sym_10268 v)) (by exact_mod_cast h_step_12489 v)
  refine ⟨B₁ ∪ B₂ ∪ B₃, ?_, fun P hP hB => ?_⟩
  · rw [Finset.card_univ, Fintype.card_fin] at h_step_1611
    have hcard : ((B₁ ∪ B₂ ∪ B₃).card : ℝ) ≤ B₁.card + B₂.card + B₃.card := by
      exact_mod_cast (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    calc ((B₁ ∪ B₂ ∪ B₃).card : ℝ)
        ≤ 2 * (2 * (k * ρ) * F.logDef_41 S) / S.η + 2 * T + k * (2 * T) := by linarith
      _ = _ := by ring
  simp only [Finset.mem_union, not_or] at hB
  obtain ⟨⟨hP₁, hP₂⟩, hP₃⟩ := hB
  have h_step_36500 := h₁ P hP hP₁
  obtain ⟨hdvd, -⟩ := h₂ P hP hP₂
  have hunit : ((s.2 : ℤ) : ZMod P) ≠ 0 := fun e =>
    hdvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
  have h_step_53536 v : ((s.1 - N v * s.2 : ℤ) : ZMod P) ≠ 0 := fun e =>
    (h₃ P hP hP₃ v (Finset.mem_univ _)).1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
  have hinj : Function.Injective fun v => (N v : ZMod P) := by
    intro v w e
    have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub (N v) (N w) P).1 e
    have h_step_15087 := (S.log_fld_30 P hP).1
    obtain ⟨a₁, a₂⟩ := abs_le.1 (F.abs_le v)
    obtain ⟨b₁, b₂⟩ := abs_le.1 (F.abs_le w)
    exact F.injective (Int.eq_of_sub_eq_zero
      (Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.2 ⟨by omega, by omega⟩))).symm
  have aux_sym_3679 := AuxNs2799.zmod_dist_le_lem_17 F.aux_sym_2742 F.fld_790 P (b := 4 * (k * ρ) * S.η)
    (fun E' h_step_23599 hoff => ((aux_sym_10411 P E' h_step_23599).2 s hoff).trans <| by rw [h_step_10213]; gcongr) hinj hunit
    h_step_53536
  exact ⟨hdvd, hinj, h_step_53536, Real.le_sqrt_of_sq_le aux_sym_3679⟩

end aux_sym_4781.AuxNs3552
