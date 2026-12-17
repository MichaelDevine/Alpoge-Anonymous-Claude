module

public import Proofs.Measure.MeasureGaloisNumberField204
public import Proofs.Measure.MeasureNumberFieldZmod2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.MeasureGaloisNs111
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem zmod_log_le_lem_24 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (D : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r))
      (H : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.AuxNs421 m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      AuxNs2909 (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      AuxNs2909 (aux_sym_352 (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))
          (aux_sym_352 (fun ω (i : ι) => D i ω) (fun ω (i : ι) => H i ω))) ∧
      AuxNs2909 (aux_sym_352 (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))
          (fun ω (i : ι) => E.aux_sym_10502 (E.zmodDef_105 r (D i) (H i) E.top)
            (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ω)) ∧
      AuxNs2909 (aux_sym_352 (fun ω (i : ι) => E.zmodDef_105 r (D i) (H i) E.top ω)
          (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))) ∧
      (∀ i, aux_sym_297 (fun o => E.aux_sym_81 r (X i) o ≠ E.aux_sym_81 r (E.aux_sym_10502 (E.zmodDef_105 r (D i) (H i) E.top)
          (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i)))) o) ≤ E.sc.τ / 8) ∧
      (∀ i, aux_sym_297 (fun o => E.w.algHomDef_175 1 (E.aux_sym_10502 (E.zmodDef_105 r (D i) (H i) E.top)
          (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i)))) o ≠
          1 * E.w.algHomDef_175 1 (E.zmodDef_105 r (D i) (H i) E.top) o +
            aux_sym_1850 (E.w.aux_decl_33 1) (X i o - fun j => (((D i o j).val : ℕ) : ZMod (q i)))) ≤ E.sc.τ / 8) ∧
      Real.log (Fintype.card (∀ i : ι, aux_sym_8728 E.w.D (q i))) ≤ E.sc.T ^ 2 ∧
      Real.log (Fintype.card (ι → aux_sym_8728 E.w.D (E.P ^ r))) ≤ E.Z ^ (κ + 5) := by
  intro κ
  refine ⟨κ + 8, fun E h_step_1921 ι _ _ m r q _ X D H hι hr h_step_51285 hq hU => ?_⟩
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have hrc : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h_step_18467 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ aux_sym_1266 (by norm_num)
    exact_mod_cast le_trans (le_trans hr h_step_18467) (Nat.le_ceil _)
  have hN : E.top = E.P ^ r * E.auxDef_6353 r := by
    simp only [AuxNs3964.top, AuxNs3964.auxDef_6353, ← pow_add, Nat.add_sub_cancel' hrc]
  have h1 := MeasureNumberFieldNs5.aux_lem_15142 X D H hU
  have h3 : AuxNs2909 (aux_sym_352 (fun ω (i : ι) => E.zmodDef_105 r (D i) (H i) E.top ω)
      (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))) := by
    have key := aux_sym_1069.aux_lem_17925 h1 (MeasureNumberFieldNs5.auxDef_13613 (D := E.w.D) q hN)
    convert key using 1
    funext ω
    ext i j <;> simp [MeasureNumberFieldNs5.auxDef_13613, MeasureNumberFieldNs5.zmodDef_55,
      MeasureNumberFieldNs5.aux_sym_1611, AuxNs3964.zmodDef_105, AuxNs3964.aux_sym_81, MeasureNumberFieldNs5.aux_eq_lem_1317]
  have h2 : AuxNs2909 (aux_sym_352 (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))
      (fun ω (i : ι) => E.aux_sym_10502 (E.zmodDef_105 r (D i) (H i) E.top)
        (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ω)) := by
    have key := aux_sym_1069.aux_lem_17925 h3 (MeasureNumberFieldNs5.zmodDef_3 (D := E.w.D) q E.top)
    convert key using 1
    funext ω
    ext i j <;> simp [MeasureNumberFieldNs5.zmodDef_3, AuxNs3964.aux_sym_10502]
  obtain ⟨hcR, hZT, _⟩ := h_step_1921
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith [E.aux_sym_5516]
  have h_step_40899 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.aux_sym_10850
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by linarith
  have h_step_26212 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
  have hdP : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ E.Z := by
    have hp : ((E.P : ℕ) : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
    calc (Fintype.card E.w.D : ℝ) * Real.log E.P = Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) := by
          rw [Real.log_pow]
      _ ≤ Real.log E.Z := Real.log_le_log (pow_pos (by linarith) _) hp
      _ ≤ E.Z := by linarith [Real.log_le_sub_one_of_pos h_step_1054]
  have hT : E.Z ^ (κ + 8) ≤ E.sc.T := hZT
  have h_step_54745 : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ aux_sym_1266 (by omega)) hT
  have aux_sym_6653 : (0 : ℝ) ≤ Fintype.card E.w.D := by positivity
  have h_step_29461 : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h1l : 1 ≤ Real.log (E.P : ℝ) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    nlinarith
  have h_step_31713 : 16 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * E.Υ := by
    obtain ⟨⟨⟨_, h_step_37521⟩, hW⟩, _⟩ := E.aux_sym_7415
    obtain ⟨_, _, h_step_49283, h_step_38957, _⟩ := hW
    have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
    have h_step_46835 : E.aux_sym_2847 ≠ 0 := by omega
    have h_step_45884 : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ aux_sym_9572 h_step_46835) h_step_49283
    have h_step_10953 : (1 : ℝ) ≤ E.g.β := le_trans aux_sym_9572 h_step_45884
    have h_step_17974 : (1 : ℝ) ≤ E.g.β * E.sc.T := by nlinarith
    have hlo : E.g.β * E.sc.T ≤ E.sc.lo := le_trans (le_self_pow₀ h_step_17974 h_step_46835) h_step_38957
    have h_step_2954 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
      have := E.fld_1571
      simpa [AuxNs3964.Υ] using this
    have h_step_45916 : 0 < E.g.β := by linarith
    have hτ : E.g.β⁻¹ ≤ E.sc.τ := h_step_37521
    have aux_sym_6026 : 0 < E.g.β⁻¹ := inv_pos.2 h_step_45916
    have hsq : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
    have key : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 = E.g.β * E.sc.T ^ 2 := by field_simp
    have aux_sym_10464 : 16 * E.sc.T ≤ E.sc.T ^ 2 := by nlinarith [E.sc.aux_sym_5686]
    calc 16 * (Fintype.card E.w.D : ℝ) ≤ 16 * E.sc.T := by linarith
      _ ≤ E.sc.T ^ 2 := aux_sym_10464
      _ ≤ E.g.β * E.sc.T ^ 2 := by nlinarith
      _ = E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 := key.symm
      _ ≤ E.sc.τ * E.Υ := by
        apply mul_le_mul hτ (le_trans hsq h_step_2954) (by positivity) (le_trans aux_sym_6026.le hτ)
  refine ⟨h1, h2, h3, ?_, ?_, ?_, ?_⟩
  · intro i
    have hXD : AuxNs2909 (aux_sym_352 (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))
        (fun ω (i : ι) => D i ω)) := by
      obtain ⟨hA, hBC, hI⟩ := aux_sym_3104.1 h1
      exact aux_sym_3104.2 ⟨hA, aux_sym_1069.aux_sym_9113 hBC,
        hI.mono (aux_sym_1069.aux_lem_22342 _) (aux_sym_1069.aux_sym_10186 _ _)⟩
    have hw1 := MeasureNumberFieldNs5.zmod_card_le_lem (E.w.aux_decl_33 1) (q := fun _ => E.P ^ r) hXD i
    have aux_sym_5848 := MeasureNumberFieldNs5.zmod_card_le_lem (E.w.aux_decl_33 1) (N := fun _ => E.top) h3 i
    have aux_sym_6598 := MeasureNumberFieldNs5.aux_le_lem_7950 hw1 aux_sym_5848
    have hdvd : E.P ^ r ∣ E.top := ⟨E.auxDef_6353 r, hN⟩
    refine le_trans (MeasureNumberFieldNs5.aux_le_lem_857 ?_) (le_trans aux_sym_6598 ?_)
    · intro o aux_sym_8036
      by_contra hc
      push_neg at hc
      obtain ⟨e1, e2⟩ := hc
      apply aux_sym_8036
      funext j
      have c1 := congrArg (fun t => (E.w.aux_decl_33 1).repr t j) e1
      have c2 := congrArg (fun t => (E.w.aux_decl_33 1).repr t j) e2
      simp only [map_add, Finsupp.add_apply, aux_sym_9833.Field.aux_eq_lem_9834] at c1 c2
      simp only [Pi.sub_apply] at c1 c2
      have h_step_17152 : (((X i o j).val : ℕ) : ℤ) =
          ((X i o j - (((D i o j).val : ℕ) : ZMod (q i))).val : ℤ) + ((D i o j).val : ℤ) := by
        rw [← c1, sub_add_cancel]
      have h_step_24322 : ((((E.zmodDef_105 r (D i) (H i) E.top o j).val : ℕ) : ℤ) : ZMod (E.P ^ r)) = D i o j := by
        simp only [AuxNs3964.zmodDef_105]
        rw [MeasureNumberFieldNs5.zmod_eq_lem_77 hdvd, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
          zero_mul, add_zero, ZMod.natCast_zmod_val]
        simp only [AuxNs3964.aux_sym_81, aux_sym_9833.Field.AuxNs305.AuxNs1686.algHomDef_175]
        exact MeasureNumberFieldNs5.aux_eq_lem_1317 _ _ _
      simp only [AuxNs3964.aux_sym_81, AuxNs3964.aux_sym_10502, zmodDef_268, aux_sym_9833.Field.AuxNs305.AuxNs1686.algHomDef_175, aux_sym_9833.Field.aux_eq_lem_9834, Pi.sub_apply]
      rw [h_step_17152, c2, Int.cast_add, Int.cast_add, h_step_24322]
      push_cast [ZMod.natCast_zmod_val]
      ring
    · have h_step_42166 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
      have h_step_15745 : (0 : ℝ) < E.Υ := by linarith
      have aux_sym_2439 : (0 : ℝ) < q i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q i))
      have htop : (0 : ℝ) < E.top := by   exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have hS : ((E.P ^ r : ℕ) : ℝ) *     (E.Υ : ℝ) ^ 2 ≤ q i := by exact_mod_cast (h_step_51285 i).2.1
      have h_step_4337 : (q i : ℝ) * E.Υ ≤ E.top := by exact_mod_cast hq i
      have h_step_4657 : (0 : ℝ) ≤ ((E.P ^ r  : ℕ) : ℝ) := by positivity
      have h_step_45319 : (E.Υ : ℝ) ≤ (E.Υ : ℝ) ^ 2 := by nlinarith
      have h_step_38332 : ((E.P ^ r : ℕ) : ℝ) * E.Υ ≤ q i := le_trans (mul_le_mul_of_nonneg_left h_step_45319 h_step_4657) hS
      have e1 : (Fintype.card E.w.D :     ℝ) * ((E.P ^ r : ℕ) : ℝ) / q i ≤ Fintype.card E.w.D / E.Υ := by
        rw [div_le_div_iff₀ aux_sym_2439 h_step_15745]
        nlinarith [mul_le_mul_of_nonneg_left h_step_38332 aux_sym_6653]
      have e2 : (Fintype.card E.w.D :     ℝ) * q i / E.top ≤ Fintype.card E.w.D / E.Υ := by
        rw [div_le_div_iff₀ htop h_step_15745]
        nlinarith [mul_le_mul_of_nonneg_left h_step_4337 aux_sym_6653]
      have aux_sym_7858 : 2 * ((Fintype.card E.w.D : ℝ) / E.Υ) ≤ E.sc.τ / 8 := by
        rw [← mul_div_assoc, div_le_div_iff₀ h_step_15745 (by norm_num)]
        linarith
      push_cast at e1 e2 ⊢
      linarith
  · intro i
    have hw := MeasureNumberFieldNs5.zmod_card_le_lem (E.w.aux_decl_33 1) (N := fun _ => E.top) h3 i
    have htop : (0 : ℝ) < E.top := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have h_step_4337 : (q i : ℝ) * E.Υ ≤ E.top := by exact_mod_cast hq i
    have aux_sym_2439 : (0 : ℝ) ≤ q i := by positivity
    have aux_sym_9897 : (Fintype.card E.w.D : ℝ) * q i / E.top ≤ E.sc.τ / 8 := by
      rw [div_le_div_iff₀ htop (by norm_num)]
      have h_step_31128 : 0 ≤ E.sc.τ := E.sc.aux_sym_3445.le
      nlinarith [mul_le_mul_of_nonneg_left h_step_4337 h_step_31128, mul_le_mul_of_nonneg_left h_step_31713 aux_sym_2439]
    simp only [one_mul]
    exact le_trans hw aux_sym_9897
  ·
    have hκ : E.Z ^ κ ≤ E.Z ^ (κ + 8) := pow_le_pow_right₀ aux_sym_1266 (by omega)
    have h_step_45997 : AuxNs2909 (fun o (i : ι) => X i o) :=
      aux_sym_1069.aux_sym_9113 (E' := fun ω => ((fun i : ι => D i ω), fun i : ι => H i ω)) hU
    refine (aux_sym_9833.Field.AuxStruct11.log_card_le_lem_13 h_step_45997 (S := E.sc.T) (by linarith [E.sc.aux_sym_5686]) ?_ ?_).2
    · intro i
      have h_step_2954 : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne _)
      have hqt : q i ≤ E.top := le_trans (Nat.le_mul_of_pos_right _ h_step_2954) (hq i)
      have aux_sym_2439 : (0 : ℝ) < q i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q i))
      have aux_sym_5417 : Real.log (q i) ≤ ⌈E.Z ^ 5⌉₊ * Real.log E.P := by
        calc Real.log (q i) ≤ Real.log (E.top : ℝ) := Real.log_le_log aux_sym_2439 (by exact_mod_cast hqt)
          _ = ⌈E.Z ^ 5⌉₊ * Real.log E.P := by simp [AuxNs3964.top, Real.log_pow]
      have hc : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have h_step_1224 : E.Z ^ 5 + 1 ≤ 2 * E.Z ^ 5 := by nlinarith [one_le_pow₀ (n := 5) aux_sym_1266]
      calc (Fintype.card E.w.D : ℝ) * Real.log (q i)
          ≤ (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log E.P) := by gcongr
        _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log E.P) := by ring
        _ ≤ (2 * E.Z ^ 5) * E.Z := by gcongr; linarith
        _ ≤ E.Z ^ (κ + 8) := by
          have : 2 * E.Z ^ 5 * E.Z ≤ E.Z ^ 7 := by
            have : (2 : ℝ) ≤ E.Z := by linarith [E.aux_sym_5516]
            nlinarith [pow_pos h_step_1054 6]
          exact le_trans this (pow_le_pow_right₀ aux_sym_1266 (by omega))
        _ ≤ E.sc.T := hT
    · exact le_trans hι (le_trans hκ hT)
  ·
    have hcard : Real.log (Fintype.card (ι → aux_sym_8728 E.w.D (E.P ^ r))) =
        Fintype.card ι * (r * ((Fintype.card E.w.D : ℝ) * Real.log E.P)) := by
      simp [Fintype.card_pi, ZMod.card, Real.log_pow]
      left
      ring
    rw [hcard]
    calc (Fintype.card ι : ℝ) * (r * ((Fintype.card E.w.D : ℝ) * Real.log E.P))
        ≤ E.Z ^ κ * (E.Z ^ 3 * E.Z) := by gcongr
      _ = E.Z ^ (κ + 4) := by ring
      _ ≤ E.Z ^ (κ + 5) := pow_le_pow_right₀ aux_sym_1266 (by omega)

end aux_sym_10207.AuxNs3964.MeasureGaloisNs111

end
