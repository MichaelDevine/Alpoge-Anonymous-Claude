module
public import Proofs.Measure.MeasureGaloisNumberField26
public import Proofs.Measure.MeasureNumberFieldZmod

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.MeasureGaloisNs219
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_24376 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m r q q' : ℕ) [NeZero q] [NeZero q'], E.AuxNs421 m r q → E.AuxNs421 m r q' →
      ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (f : aux_sym_8728 E.w.D q → Θ → aux_sym_8728 E.w.D q'),
        (∀ (X : aux_sym_1797 → aux_sym_8728 E.w.D q) (W : aux_sym_1797 → Θ) {Γ : Type} [Fintype Γ] (V : aux_sym_1797 → Γ),
          AuxNs2909 (aux_sym_352 (aux_sym_352 X W) V) → AuxNs2909 (aux_sym_352 (fun o => f (X o) (W o)) V)) ∧
        ∀ (X : aux_sym_1797 → aux_sym_8728 E.w.D q) (W : aux_sym_1797 → Θ), AuxNs2909 (aux_sym_352 X W) →
          aux_sym_297 (fun o => E.aux_sym_81 r X o ≠ E.aux_sym_81 r (fun o => f (X o) (W o)) o) ≤ E.sc.τ / 8 := by
  classical
  refine ⟨1, fun E hE m r q q' _ _ hq hq' => ?_⟩
  set a : ℕ := E.P ^ r with h_step_6211
  have : NeZero a := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have h_step_20916 : 0 < E.Υ ^ 2 := pow_pos (NeZero.pos _) _
  have haq : a ≤ q := le_trans (Nat.le_mul_of_pos_right _ h_step_20916) hq.2.1
  have h_step_41958 : a ≤ q' := le_trans (Nat.le_mul_of_pos_right _ h_step_20916) hq'.2.1
  have hn : 0 < q / a := Nat.div_pos haq (NeZero.pos a)
  have hn' : 0 < q' / a := Nat.div_pos h_step_41958 (NeZero.pos a)
  refine ⟨(E.w.D → ZMod a × Fin (q / a)) × (E.w.D → Fin (q' / a)) × (E.w.D → ZMod q'), inferInstance,
    ⟨(fun _ => (0, ⟨0, hn⟩), fun _ => ⟨0, hn'⟩, fun _ => 0)⟩,
    fun x w => MeasureNumberFieldNs6.zmodDef_270 (q := q') (m := a)
      ((fun j => ((AuxNs305.MeasureGaloisNs134.zmodDef_195 (q := q) (m := a) (x j, w.1 j)).1, w.2.1 j)), w.2.2), ?_, ?_⟩
  · intro X W Γ _ V h
    have h1 : AuxNs2909 (fun o => ((X o, (W o).1), (((W o).2.1, (W o).2.2), V o))) :=
      h.comp (aux_lem_18682 (Γ := (aux_sym_8728 E.w.D q × ((E.w.D → ZMod a × Fin (q / a)) × (E.w.D → Fin (q' / a)) ×
          (E.w.D → ZMod q'))) × Γ)
        (Δ := (aux_sym_8728 E.w.D q × (E.w.D → ZMod a × Fin (q / a))) × (((E.w.D → Fin (q' / a)) × (E.w.D → ZMod q')) × Γ))
        { toFun := fun p => ((p.1.1, p.1.2.1), ((p.1.2.2.1, p.1.2.2.2), p.2))
          invFun := fun p => ((p.1.1, (p.1.2, p.2.1.1, p.2.1.2)), p.2.2)
          left_inv := fun p => rfl
          right_inv := fun p => rfl })
    have h2 : AuxNs2909 (fun o => (AuxNs305.MeasureGaloisNs134.zmodDef_154 (q := fun _ : E.w.D => q) (m := a) (X o, (W o).1),
        (((W o).2.1, (W o).2.2), V o))) :=
      h1.comp (AuxNs305.MeasureGaloisNs134.aux_lem_14049 (Y := ((E.w.D → Fin (q' / a)) × (E.w.D → ZMod q')) × Γ)
        (AuxNs305.MeasureGaloisNs134.aux_lem_16833 (σ := E.w.D) (q := fun _ => q) (m := a)))
    have h3 : AuxNs2909 (fun o => ((fun j => (AuxNs305.MeasureGaloisNs134.zmodDef_154 (q := fun _ : E.w.D => q) (m := a) (X o, (W o).1) j).2),
        ((fun j => ((AuxNs305.MeasureGaloisNs134.zmodDef_154 (q := fun _ : E.w.D => q) (m := a) (X o, (W o).1) j).1, (W o).2.1 j),
          (W o).2.2), V o))) :=
      h2.comp (aux_lem_18682 (Γ := (E.w.D → ZMod a × Fin (q / a)) × (((E.w.D → Fin (q' / a)) × (E.w.D → ZMod q')) × Γ))
        (Δ := (E.w.D → Fin (q / a)) × (((E.w.D → ZMod a × Fin (q' / a)) × (E.w.D → ZMod q')) × Γ))
        { toFun := fun p => (fun j => (p.1 j).2, ((fun j => ((p.1 j).1, p.2.1.1 j), p.2.1.2), p.2.2))
          invFun := fun p => (fun j => ((p.2.1.1 j).1, p.1 j), ((fun j => (p.2.1.1 j).2, p.2.1.2), p.2.2))
          left_inv := fun p => rfl
          right_inv := fun p => rfl })
    have h4 := aux_sym_1069.aux_sym_10511 h3
    exact h4.comp (AuxNs305.MeasureGaloisNs134.aux_lem_14049 (Y := Γ)
      (MeasureNumberFieldNs6.aux_lem_32043 (q := q') (m := a) (D := E.w.D)))
  · intro X W h_step_16836
    have hX : AuxNs2909 X := aux_sym_1069.aux_sym_9113 h_step_16836
    have hW : AuxNs2909 W := aux_sym_1069.aux_sym_10511 h_step_16836
    have hY : AuxNs2909 (fun o => (W o).2.2) :=
      aux_sym_1069.aux_sym_10511 (E := fun o => (W o).2.1)
        (aux_sym_1069.aux_sym_10511 (E := fun o => (W o).1) (E' := fun o => (W o).2) hW)
    have hres : ∀ {q₀ : ℕ} (Y : aux_sym_1797 → aux_sym_8728 E.w.D q₀) (o : aux_sym_1797),
        E.aux_sym_81 r Y o = fun j => (((Y o j).val : ℕ) : ZMod a) :=
      fun Y o => MeasureNumberFieldNs6.zmod_eq_lem_206 _ _ _
    have hsub : ∀ o, E.aux_sym_81 r X o ≠ E.aux_sym_81 r (fun o => MeasureNumberFieldNs6.zmodDef_270 (q := q') (m := a)
        ((fun j => ((AuxNs305.MeasureGaloisNs134.zmodDef_195 (q := q) (m := a) (X o j, (W o).1 j)).1, (W o).2.1 j)), (W o).2.2)) o →
        ∃ j ∈ (Finset.univ : Finset E.w.D),
          (¬ (X o j).val < q / a * a ∨ ¬ ((W o).2.2 j).val < q' / a * a) := by
      intro o aux_sym_8036
      by_contra aux_sym_3246
      push Not at aux_sym_3246
      apply aux_sym_8036
      rw [hres, hres]
      funext j
      obtain ⟨aux_sym_2961, aux_sym_7560⟩ := aux_sym_3246 j (Finset.mem_univ _)
      simp only [MeasureNumberFieldNs6.zmodDef_270, MeasureNumberFieldNs6.zmodDef_4, aux_sym_7560, ite_true, AuxNs305.MeasureGaloisNs134.zmodDef_195, aux_sym_2961,
        dite_true]
      rw [AuxNs305.MeasureGaloisNs134.aux_sym_2104, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
        ZMod.natCast_zmod_val]
    have hmono : ∀ {A A' : aux_sym_1797 → Prop}, (∀ o, A o → A' o) → aux_sym_297 A ≤ aux_sym_297 A' := by
      intro A A' h; unfold aux_sym_297; exact measureReal_mono fun o ho => h o ho
    have aux_sym_6598 : ∀ (A A' : aux_sym_1797 → Prop), aux_sym_297 (fun o => A o ∨ A' o) ≤ aux_sym_297 A + aux_sym_297 A' := by
      intro A A'; unfold aux_sym_297; exact (measureReal_mono fun o ho => ho).trans (measureReal_union_le _ _)
    have h_step_30432 : ∀ {q₀ : ℕ} [NeZero q₀] (Z : aux_sym_1797 → ZMod q₀), AuxNs2909 Z →
        aux_sym_297 (fun o => ¬ (Z o).val < q₀ / a * a) ≤ (a : ℝ) / q₀ := by
      intro q₀ _ Z aux_sym_5944
      rw [aux_sym_1069.aux_eq_lem_2616 aux_sym_5944 (fun x => ¬ x.val < q₀ / a * a), aux_sym_10343.aux_sym_297, ZMod.card]
      have hlt := Nat.lt_div_mul_add (a := q₀) (NeZero.pos a)
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      have hc := AuxNs305.MeasureGaloisNs134.zmod_finset_lt_lem (q := q₀) (m := a)
      refine Nat.cast_le.2 ?_
      calc _ = q₀ - q₀ / a * a := by convert hc
        _ ≤ a := by omega
    refine (hmono hsub).trans ((ZmodFinsetNs8.sum_le_lem_240 _ _).trans ?_)
    refine (Finset.sum_le_sum (g := fun _ => (a : ℝ) / q + a / q') fun j _ => ?_).trans ?_
    · exact (aux_sym_6598 _ _).trans (add_le_add (h_step_30432 _ (ZmodFinsetNs8.aux_lem_25377 hX j)) (h_step_30432 _ (ZmodFinsetNs8.aux_lem_25377 hY j)))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h_step_56119 : (0 : ℝ) < (E.Υ : ℝ) ^ 2 := by exact_mod_cast h_step_20916
    have aux_sym_1386 : (a : ℝ) / q ≤ 1 / (E.Υ : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by exact_mod_cast NeZero.pos q) h_step_56119, one_mul]
      exact_mod_cast hq.2.1
    have h_step_36723 : (a : ℝ) / q' ≤ 1 / (E.Υ : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by exact_mod_cast NeZero.pos q') h_step_56119, one_mul]
      exact_mod_cast hq'.2.1
    have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
      have h1 : Fintype.card E.w.D < E.P ^ Fintype.card E.w.D :=
        Nat.lt_pow_self (lt_of_lt_of_le (by norm_num) E.aux_sym_10850)
      have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) ≤ ((E.P ^ Fintype.card E.w.D : ℕ) : ℝ) := by exact_mod_cast h1.le
      push_cast at h2
      exact h2.trans E.pow_le
    have h_step_16305 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
      have := E.fld_1571
      simp only [AuxNs3964.Υ]
      push_cast
      exact this
    have h_step_37521 : E.g.β⁻¹ ≤ E.sc.τ := E.aux_sym_7415.1.1.2
    have hW' := E.aux_sym_7415.1.2
    have h_step_49283 : E.sc.T ^ E.aux_sym_2847 ≤ E.g.β := hW'.2.2.1
    have h_step_36733 : (E.g.β * E.sc.T) ^ E.aux_sym_2847 ≤ E.sc.lo := hW'.2.2.2.1
    have hT : (100 : ℝ) ≤ E.sc.T := E.sc.aux_sym_5686
    have hcR : 1 ≤ E.aux_sym_2847 := hE.1
    have hZT : E.Z ≤ E.sc.T := by simpa using hE.2.1
    have h_step_10953 : 1 ≤ E.g.β := (one_le_pow₀ (by linarith)).trans h_step_49283
    have h_step_17974 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 (by linarith)
    have hlo : E.g.β * E.sc.T ≤ E.sc.lo := (le_self_pow₀ h_step_17974 (by omega)).trans h_step_36733
    have h_step_16169 : (E.g.β * E.sc.T) ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by
      calc (E.g.β * E.sc.T) ^ 4 ≤ E.sc.lo ^ 4 := pow_le_pow_left₀ (by linarith) hlo 4
        _ = (E.sc.lo ^ 2) ^ 2 := by ring
        _ ≤ (E.Υ : ℝ) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h_step_16305 2
    have aux_sym_9278 : 16 ≤ E.sc.T ^ 3 := by
      have : (100 : ℝ) ^ 3 ≤ E.sc.T ^ 3 := pow_le_pow_left₀ (by norm_num) hT 3
      linarith
    have aux_sym_2708 : 16 * E.Z ≤ E.sc.T ^ 4 := by
      have e : E.sc.T ^ 4 = E.sc.T * E.sc.T ^ 3 := by ring
      have : E.sc.T * 16 ≤ E.sc.T * E.sc.T ^ 3 := mul_le_mul_of_nonneg_left aux_sym_9278 (by linarith)
      linarith
    have h_step_54048 : E.g.β ≤ E.g.β ^ 4 := le_self_pow₀ h_step_10953 (by norm_num)
    have key : E.g.β * (16 * E.Z) ≤ (E.Υ : ℝ) ^ 2 := by
      calc E.g.β * (16 * E.Z) ≤ E.g.β ^ 4 * E.sc.T ^ 4 :=
            mul_le_mul h_step_54048 aux_sym_2708 (by linarith) (by positivity)
        _ = (E.g.β * E.sc.T) ^ 4 := by ring
        _ ≤ _ := h_step_16169
    have h_step_45916 : E.g.β ≠ 0 := by linarith
    have h_step_1054 : (0 : ℝ) ≤ E.Z := by linarith [E.aux_sym_5516]
    calc (Fintype.card E.w.D : ℝ) * ((a : ℝ) / q + a / q')
        ≤ E.Z * (1 / (E.Υ : ℝ) ^ 2 + 1 / (E.Υ : ℝ) ^ 2) :=
          mul_le_mul hd (add_le_add aux_sym_1386 h_step_36723) (by positivity) h_step_1054
      _ = 2 * E.Z * 8 / (E.Υ : ℝ) ^ 2 / 8 := by ring
      _ ≤ E.g.β⁻¹ / 8 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          rw [div_le_iff₀ h_step_56119]
          calc 2 * E.Z * 8 = E.g.β⁻¹ * (E.g.β * (16 * E.Z)) := by rw [inv_mul_cancel_left₀ h_step_45916]; ring
            _ ≤ E.g.β⁻¹ * (E.Υ : ℝ) ^ 2 := mul_le_mul_of_nonneg_left key (by positivity)
      _ ≤ E.sc.τ / 8 := by linarith

end aux_sym_10207.AuxNs3964.MeasureGaloisNs219

end
