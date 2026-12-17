module

public import Proofs.Measure.MeasureZmodExp8
public import Proofs.Measure.MeasureMatrixDetEqZero5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs4733

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem aux_le_lem_857 {A B : aux_sym_1797 → Prop} (h : ∀ ω, A ω → B ω) : aux_sym_297 A ≤ aux_sym_297 B := by
  unfold aux_sym_297
  exact measureReal_mono (fun ω hω => h ω hω)

private theorem of_zmod_lem_118 {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ} [∀ α, NeZero (q α)]
    {Z : aux_sym_1797 → ∀ α, ZMod (q α)} (aux_sym_5944 : AuxNs2909 Z) (α : τ) : AuxNs2909 fun o => Z o α := by
  have hb : AuxNs234 (Pi.evalAddMonoidHom (fun β => ZMod (q β)) α) :=
    aux_lem_30302 _ (fun y => ⟨Function.update 0 α y, by simp⟩)
  exact aux_sym_5944.comp hb

private theorem card_le_of_zmod_finset_lem {n : ℕ} [NeZero n] {P : ZMod n → Prop} (s : Finset ℕ)
    (h : ∀ y, P y → y.val ∈ s) : aux_sym_10343.aux_sym_297 P ≤ (s.card : ℝ) / n := by
  classical
  unfold aux_sym_10343.aux_sym_297
  rw [ZMod.card]
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  apply div_le_div_of_nonneg_right _ hn.le
  exact_mod_cast Finset.card_le_card_of_injOn (fun y : ZMod n => y.val)
    (fun y hy => h y (Finset.mem_filter.mp hy).2)
    (fun y _ z _ hyz => ZMod.val_injective n hyz)

theorem aux_eq_lem_11703 (e : aux_sym_6449 Unit Empty σ) {Γ : σ → Type} [∀ α, Fintype (Γ α)] (F : ∀ α, AuxStruct302 w (Γ α))
    (Z : aux_sym_1797 → ∀ α, Γ α) :
    (AuxStruct302.aux_decl_151 F).Y Z = (F (e.up ())).Y (fun o => Z o (e.up ())) ⊞₂ (F (e.lo ())).Y (fun o => Z o (e.lo ())) := by
  have aux_sym_8036 : e.up () ≠ e.lo () := by
    intro h
    have := e.injective h
    simp at this
  have huniv : (Finset.univ : Finset σ) = {e.up (), e.lo ()} := by
    ext α
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨⟨⟩, i⟩ | x
    · fin_cases i
      · left; rfl
      · right; rfl
    · exact x.elim
  show AuxStruct302.auxDef_6884 F Z = _
  unfold AuxStruct302.auxDef_6884
  rw [huniv, aux_sym_4249.aux_sym_1256.AuxNs2796.aux_eq_lem_14272 aux_sym_8036]

theorem zmod_le_lem_39 (e : aux_sym_6449 Unit Empty σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.aux_sym_4055 a Q α)] (ha : e.AuxNs1035 a Q) (aux_sym_2090 : a ≤ 2) {wi : ℤ} (hw0 : 0 ≤ wi) {Hn T : ℝ}
    (h_step_6656 : 1 ≤ Hn) (hwH : (wi : ℝ) ≤ Hn) (hT : 1 ≤ T) (hQ : Hn * T ^ 4 * Q (e.lo ()) ≤ Q (e.up ()))
    {X' : aux_sym_1797 → Box (e.aux_sym_4055 a Q)} (hX' : AuxNs2909 X') :
    AuxNs2909 (aux_sym_352 (fun o => e.ex a wi (X' o) (e.up ())) (fun o => e.ex a wi (X' o) (e.lo ()))) ∧
      (∀ o, ((e.auxDef_2378 a (X' o) () : ℕ) : ZMod (Q (e.lo ()))) = e.ex a wi (X' o) (e.lo ())) ∧
      aux_sym_297 (fun o => ((X' o (e.up ())).val : ℤ) ≠
        (a : ℤ) * (((e.ex a wi (X' o) (e.up ())).val : ℤ) + wi * ((e.ex a wi (X' o) (e.lo ())).val : ℤ)) +
          ((e.ex a wi (X' o) (e.lo ())).val : ℤ)) ≤ 2 * (T ^ 4)⁻¹ ∧
      ∀ s : ℤ, 0 ≤ s → (s : ℝ) ≤ Hn →
        aux_sym_297 (fun o => ((e.aux_sym_4519 s (e.ex a wi (X' o)) (e.up ())).val : ℤ) ≠
          ((e.ex a wi (X' o) (e.up ())).val : ℤ) + s * ((e.ex a wi (X' o) (e.lo ())).val : ℤ)) ≤ (T ^ 4)⁻¹ := by
  classical
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hw0
  have aux_sym_8036 : e.up () ≠ e.lo () := by
    intro h
    have := e.injective h
    simp at this
  have aux_sym_10045 : e.symm (e.up ()) = Sum.inl ((), 0) := e.symm_apply_apply _
  have aux_sym_8119 : e.symm (e.lo ()) = Sum.inl ((), 1) := e.symm_apply_apply _
  have h_step_20138 : e.aux_sym_4055 a Q (e.up ()) = a * Q (e.up ()) := by simp [aux_sym_6449.aux_sym_4055, aux_sym_10045]
  have h_step_7503 : e.aux_sym_4055 a Q (e.lo ()) = Q (e.lo ()) / a := by simp [aux_sym_6449.aux_sym_4055, aux_sym_8119]
  have h_step_16044 : ∀ X : Box (e.aux_sym_4055 a Q),
      e.ex a (n : ℤ) X (e.up ()) = ((e.auxDef_11200 a n X () : ℤ) : ZMod (Q (e.up ()))) := by
    intro X; simp [aux_sym_6449.ex, aux_sym_10045]
  have h_step_36351 : ∀ X : Box (e.aux_sym_4055 a Q),
      e.ex a (n : ℤ) X (e.lo ()) = ((e.auxDef_2378 a X () : ℕ) : ZMod (Q (e.lo ()))) := by
    intro X; simp [aux_sym_6449.ex, aux_sym_8119]
  have h_step_39617 : ∀ X : Box (e.aux_sym_4055 a Q), (X (e.lo ())).val < Q (e.lo ()) / a := by
    intro X; exact lt_of_lt_of_eq (ZMod.val_lt (X (e.lo ()))) h_step_7503
  have h_step_19170 : ∀ X : Box (e.aux_sym_4055 a Q), (X (e.up ())).val < a * Q (e.up ()) := by
    intro X; exact lt_of_lt_of_eq (ZMod.val_lt (X (e.up ()))) h_step_20138
  have aux_sym_8976 : ∀ X : Box (e.aux_sym_4055 a Q), e.auxDef_2378 a X () < Q (e.lo ()) := by
    intro X
    have hr : (X (e.up ())).val % a < a := Nat.mod_lt _ ha.1
    have hd : a * (Q (e.lo ()) / a) = Q (e.lo ()) := Nat.mul_div_cancel' (ha.2 ())
    have h1 : a * ((X (e.lo ())).val + 1) ≤ a * (Q (e.lo ()) / a) := Nat.mul_le_mul_left _ (h_step_39617 X)
    rw [hd, Nat.mul_add, Nat.mul_one] at h1
    unfold aux_sym_6449.auxDef_2378
    linarith
  have h_step_55283 : ∀ X : Box (e.aux_sym_4055 a Q), (e.ex a (n : ℤ) X (e.lo ())).val = e.auxDef_2378 a X () := by
    intro X; rw [h_step_36351, ZMod.val_natCast, Nat.mod_eq_of_lt (aux_sym_8976 X)]
  have hE : AuxNs2909 fun o => e.ex a (n : ℤ) (X' o) := hX'.comp (e.aux_lem_5235 ha _)
  refine ⟨?_, fun o => (h_step_36351 (X' o)).symm, ?_, ?_⟩
  · let g : Box Q →+ ZMod (Q (e.up ())) × ZMod (Q (e.lo ())) :=
      (Pi.evalAddMonoidHom (fun β => ZMod (Q β)) (e.up ())).prod
        (Pi.evalAddMonoidHom (fun β => ZMod (Q β)) (e.lo ()))
    have hg : AuxNs234 g := aux_lem_30302 g (by
      rintro ⟨y₁, y₂⟩
      refine ⟨Function.update (Function.update 0 (e.up ()) y₁) (e.lo ()) y₂, ?_⟩
      simp [g, aux_sym_8036])
    exact hE.comp hg
  · have key : ∀ X : Box (e.aux_sym_4055 a Q), ¬ ((X (e.up ())).val / a < (1 + n) * Q (e.lo ())) →
        ((X (e.up ())).val : ℤ) = (a : ℤ) * (((e.ex a (n : ℤ) X (e.up ())).val : ℤ) +
          (n : ℤ) * ((e.ex a (n : ℤ) X (e.lo ())).val : ℤ)) + ((e.ex a (n : ℤ) X (e.lo ())).val : ℤ) := by
      intro X hX
      rw [not_lt] at hX
      have hx := h_step_39617 X
      have hxl : (X (e.lo ())).val < Q (e.lo ()) := lt_of_lt_of_le hx (Nat.div_le_self _ _)
      have aux_sym_2075 : (X (e.up ())).val / a < Q (e.up ()) := by
        rw [Nat.div_lt_iff_lt_mul ha.1, mul_comm]; exact h_step_19170 X
      have h_step_45958 := aux_sym_8976 X
      have h_step_36821 : n * e.auxDef_2378 a X () ≤ n * Q (e.lo ()) := Nat.mul_le_mul_left _ h_step_45958.le
      have hsum : (X (e.lo ())).val + n * e.auxDef_2378 a X () < (X (e.up ())).val / a := by
        rw [Nat.add_mul, Nat.one_mul] at hX; linarith
      have h_step_33655 : 0 ≤ e.auxDef_11200 a n X () := by
        unfold aux_sym_6449.auxDef_11200
        have : (((X (e.lo ())).val + n * e.auxDef_2378 a X () : ℕ) : ℤ) < (((X (e.up ())).val / a : ℕ) : ℤ) := by
          exact_mod_cast hsum
        simp only [Nat.cast_add, Nat.cast_mul] at this
        linarith
      have h_step_10406 : e.auxDef_11200 a n X () < Q (e.up ()) := by
        unfold aux_sym_6449.auxDef_11200
        have : (((X (e.up ())).val / a : ℕ) : ℤ) < (Q (e.up ()) : ℤ) := by exact_mod_cast aux_sym_2075
        have h2 : (0 : ℤ) ≤ (n : ℤ) * (e.auxDef_2378 a X () : ℤ) := by positivity
        have h3 : (0 : ℤ) ≤ ((X (e.lo ())).val : ℤ) := by positivity
        linarith
      have h_step_24606 : ((e.ex a (n : ℤ) X (e.up ())).val : ℤ) = e.auxDef_11200 a n X () := by
        rw [h_step_16044, ZMod.val_intCast, Int.emod_eq_of_lt h_step_33655 (by exact_mod_cast h_step_10406)]
      rw [h_step_24606, h_step_55283 X]
      have aux_sym_1276 := Nat.div_add_mod (X (e.up ())).val a
      have hz : (a : ℤ) * (((X (e.up ())).val / a : ℕ) : ℤ) + (((X (e.up ())).val % a : ℕ) : ℤ) =
          ((X (e.up ())).val : ℤ) := by exact_mod_cast aux_sym_1276
      unfold aux_sym_6449.auxDef_11200 aux_sym_6449.auxDef_2378
      simp only [Nat.cast_add, Nat.cast_mul]
      linear_combination -hz
    have aux_sym_2708 : (0 : ℝ) < T ^ 4 := by positivity
    have h_step_22354 : (0 : ℝ) < Q (e.up ()) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha.1
    have hn : (n : ℝ) ≤ Hn := by exact_mod_cast hwH
    have h_step_18431 : (0 : ℝ) ≤ Q (e.lo ()) := by positivity
    calc _ ≤ aux_sym_297 (fun o => (X' o (e.up ())).val / a < (1 + n) * Q (e.lo ())) :=
          aux_le_lem_857 (fun o h => by by_contra h'; exact h (key _ h'))
      _ = aux_sym_10343.aux_sym_297 (fun y : ZMod (e.aux_sym_4055 a Q (e.up ())) => y.val / a < (1 + n) * Q (e.lo ())) :=
          aux_sym_1069.aux_eq_lem_2616 (of_zmod_lem_118 hX' _) (fun y => y.val / a < (1 + n) * Q (e.lo ()))
      _ ≤ ((Finset.range ((1 + n) * Q (e.lo ()) * a)).card : ℝ) / (e.aux_sym_4055 a Q (e.up ()) : ℕ) :=
          card_le_of_zmod_finset_lem _ (fun y hy => Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul ha.1).mp hy))
      _ ≤ 2 * (T ^ 4)⁻¹ := by
          rw [Finset.card_range, h_step_20138]
          push_cast
          have h_step_7688 : (1 + n) * (Q (e.lo ()) : ℝ) * T ^ 4 ≤ 2 * Q (e.up ()) := by
            have h1 : (1 + n : ℝ) ≤ 2 * Hn := by linarith
            calc (1 + n) * (Q (e.lo ()) : ℝ) * T ^ 4 ≤ 2 * Hn * Q (e.lo ()) * T ^ 4 := by
                  gcongr
              _ = 2 * (Hn * T ^ 4 * Q (e.lo ())) := by ring
              _ ≤ 2 * Q (e.up ()) := by linarith
          rw [div_le_iff₀ (by positivity)]
          have := mul_le_mul_of_nonneg_right h_step_7688 (inv_nonneg.mpr aux_sym_2708.le)
          rw [mul_assoc, mul_inv_cancel₀ aux_sym_2708.ne', mul_one] at this
          nlinarith
  · intro s hs0 h_step_53213
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
    have h_step_21911 : AuxNs2909 fun o => e.ex a (n : ℤ) (X' o) (e.up ()) := of_zmod_lem_118 hE _
    have key : ∀ Z : Box Q, ¬ (Q (e.up ()) ≤ (Z (e.up ())).val + m * Q (e.lo ())) →
        ((e.aux_sym_4519 (m : ℤ) Z (e.up ())).val : ℤ) = ((Z (e.up ())).val : ℤ) + (m : ℤ) * ((Z (e.lo ())).val : ℤ) := by
      intro Z aux_sym_5944
      rw [not_le] at aux_sym_5944
      have hxl : (Z (e.lo ())).val < Q (e.lo ()) := ZMod.val_lt _
      have h_step_54988 : m * (Z (e.lo ())).val ≤ m * Q (e.lo ()) := Nat.mul_le_mul_left _ hxl.le
      have hlt : (Z (e.up ())).val + m * (Z (e.lo ())).val < Q (e.up ()) := by linarith
      rw [e.zmod_eq_lem_116]
      have hc : Z (e.up ()) + ((((m : ℤ) * ((Z (e.lo ())).val : ℤ) : ℤ)) : ZMod (Q (e.up ()))) =
          (((((Z (e.up ())).val + m * (Z (e.lo ())).val : ℕ) : ℤ)) : ZMod (Q (e.up ()))) := by
        push_cast; simp
      rw [hc, ZMod.val_intCast, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)]
      push_cast; ring
    have aux_sym_2708 : (0 : ℝ) < T ^ 4 := by positivity
    have h_step_22354 : (0 : ℝ) < Q (e.up ()) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hm : (m : ℝ) ≤ Hn := by exact_mod_cast h_step_53213
    calc _ ≤ aux_sym_297 (fun o => Q (e.up ()) ≤ (e.ex a (n : ℤ) (X' o) (e.up ())).val + m * Q (e.lo ())) :=
          aux_le_lem_857 (fun o h => by by_contra h'; exact h (key _ h'))
      _ = aux_sym_10343.aux_sym_297 (fun y : ZMod (Q (e.up ())) => Q (e.up ()) ≤ y.val + m * Q (e.lo ())) :=
          aux_sym_1069.aux_eq_lem_2616 h_step_21911 (fun y => Q (e.up ()) ≤ y.val + m * Q (e.lo ()))
      _ ≤ ((Finset.Ico (Q (e.up ()) - m * Q (e.lo ())) (Q (e.up ()))).card : ℝ) / (Q (e.up ()) : ℕ) :=
          card_le_of_zmod_finset_lem _ (fun y hy => Finset.mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr hy, ZMod.val_lt y⟩)
      _ ≤ (T ^ 4)⁻¹ := by
          rw [Nat.card_Ico]
          have hc : ((Q (e.up ()) - (Q (e.up ()) - m * Q (e.lo ())) : ℕ) : ℝ) ≤ m * Q (e.lo ()) := by
            exact_mod_cast tsub_tsub_le
          have h_step_7688 : (m : ℝ) * Q (e.lo ()) * T ^ 4 ≤ Q (e.up ()) := by
            calc (m : ℝ) * Q (e.lo ()) * T ^ 4 ≤ Hn * Q (e.lo ()) * T ^ 4 := by gcongr
              _ = Hn * T ^ 4 * Q (e.lo ()) := by ring
              _ ≤ Q (e.up ()) := hQ
          rw [div_le_iff₀ h_step_22354]
          have := mul_le_mul_of_nonneg_right h_step_7688 (inv_nonneg.mpr aux_sym_2708.le)
          rw [mul_assoc, mul_inv_cancel₀ aux_sym_2708.ne', mul_one] at this
          nlinarith

end aux_sym_10207.aux_sym_5838.AuxNs4733
