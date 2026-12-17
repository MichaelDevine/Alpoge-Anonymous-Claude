module
public import Proofs.Measure.MeasureGaloisNumberField347
public import Proofs.Measure.MeasureGaloisNumberField377

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section

open scoped NNReal NumberField

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs3788

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_eq_lem_9834 {D O : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) {q : ℕ}
    (x : aux_sym_8728 D q) (i : D) : b.repr (aux_sym_1850 b x) i = ((x i).val : ℤ) := by
  rw [aux_sym_1850, b.repr_sum_self]

theorem card_le_of_number_field_lem (w : AuxNs1686 L) {q : ℕ} [NeZero q] (u : 𝓞 L) {H : ℝ} (hu : NumberField.house (u : L) ≤ H)
    (x : aux_sym_8728 w.D q) (i : w.D) :
    (|((w.aux_decl_33 1).repr (u * aux_sym_1850 (w.aux_decl_33 1) x) i : ℝ)|) ≤ w.aux_sym_9065 ^ 2 * Fintype.card w.D * H * q := by
  have hHL := w.fld_2853.house
  have hc0 : 0 < w.aux_sym_9065 := by
    have h1 := (hHL 1 1).2
    have aux_sym_3753 : NumberField.house (((1 : 𝓞 L) : L)) = 1 := by
      simpa using NumberField.house_intCast (K := L) 1
    rw [aux_sym_3753] at h1
    have hS : (0 : ℝ) ≤ ∑ j, (|((w.aux_decl_33 1).repr 1 j : ℝ)|) := Finset.sum_nonneg fun j _ => abs_nonneg _
    by_contra hn
    push_neg at hn
    nlinarith
  set y : 𝓞 L := aux_sym_1850 (w.aux_decl_33 1) x with hy
  have hy1 : NumberField.house ((y : 𝓞 L) : L) ≤ w.aux_sym_9065 * (Fintype.card w.D * q) := by
    refine (hHL 1 y).2.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hc0.le
    have hle : ∀ j ∈ (Finset.univ : Finset w.D), (|((w.aux_decl_33 1).repr y j : ℝ)|) ≤ q := by
      intro j _
      rw [hy, aux_eq_lem_9834]
      have aux_sym_6589 : (x j).val ≤ q := (ZMod.val_lt (x j)).le
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast aux_sym_6589
    calc ∑ j, (|((w.aux_decl_33 1).repr y j : ℝ)|) ≤ ∑ _j : w.D, (q : ℝ) := Finset.sum_le_sum hle
      _ = Fintype.card w.D * q := by simp [Finset.sum_const, nsmul_eq_mul]
  have hmul : (((u * y : 𝓞 L)) : L) = (u : L) * (y : L) := by push_cast; rfl
  have h_step_8519 : 0 ≤ NumberField.house ((y : 𝓞 L) : L) := NumberField.house_nonneg _
  have hu0 : 0 ≤ NumberField.house (u : L) := NumberField.house_nonneg _
  calc (|((w.aux_decl_33 1).repr (u * y) i : ℝ)|) ≤ w.aux_sym_9065 * NumberField.house (((u * y : 𝓞 L)) : L) := (hHL 1 (u * y)).1 i
    _ ≤ w.aux_sym_9065 * (NumberField.house (u : L) * NumberField.house ((y : 𝓞 L) : L)) := by
        rw [hmul]; exact mul_le_mul_of_nonneg_left (NumberField.house_mul_le _ _) hc0.le
    _ ≤ w.aux_sym_9065 * (H * (w.aux_sym_9065 * (Fintype.card w.D * q))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hu hy1 h_step_8519 (hu0.trans hu)) hc0.le
    _ = w.aux_sym_9065 ^ 2 * Fintype.card w.D * H * q := by ring

theorem number_field_le_lem_15 : ∃ c₃ : ℕ, ∀ c : ℕ, c₃ ≤ c → ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503), w.AuxNs3444 c sc g →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (h_step_41925 h_step_39495 : Type) [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495]
      (N : ℕ) [NeZero N] (aux_sym_4014 : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)] (aux_sym_7877 : AuxNs4655 w sc g c σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014)
      (u : 𝓞 L), NumberField.house (u : L) ≤ sc.T ^ 62 →
      aux_sym_297 (fun o => w.algHomDef_175 1 (w.auxDef_6287 1 aux_sym_7877.X (fun o => u * w.algHomDef_175 1 (aux_sym_7877.U (.inr aux_sym_7877.j)) o)) o ≠
        w.algHomDef_175 1 aux_sym_7877.X o + u * w.algHomDef_175 1 (aux_sym_7877.U (.inr aux_sym_7877.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
  refine ⟨1000, ?_⟩
  intro c hc w sc g hR σ₀ σ₁ _ _ _ _ h_step_41925 h_step_39495 _ _ _ _ N _ aux_sym_4014 _ aux_sym_7877 u hu
  have hT := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have aux_sym_9572 : 1 ≤ sc.T := by linarith
  have aux_sym_10160 : w.aux_sym_9065 ^ 10 ≤ sc.T := hR.2.2.2
  have hD : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := Nat.one_le_cast.mpr Fintype.card_pos
    have h2 := aux_sym_7877.card
    have h0 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    nlinarith
  have h_step_4401 : w.aux_sym_9065 ^ 2 ≤ sc.T := by
    rcases le_total |w.aux_sym_9065| 1 with h | h
    · have : w.aux_sym_9065 ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h
      linarith
    · calc w.aux_sym_9065 ^ 2 = |w.aux_sym_9065| ^ 2 := (sq_abs _).symm
        _ ≤ |w.aux_sym_9065| ^ 10 := pow_le_pow_right₀ h (by norm_num)
        _ = w.aux_sym_9065 ^ 10 := by rw [pow_abs, abs_of_nonneg (by positivity)]
        _ ≤ sc.T := aux_sym_10160
  set q : ℕ := aux_sym_4014 (.inr aux_sym_7877.j) with hq
  set r : ℝ := w.aux_sym_9065 ^ 2 * Fintype.card w.D * sc.T ^ 62 * q with hr
  have hr0 : 0 ≤ r := by positivity
  have hB : ∀ o, finsetDef_86 (w.aux_decl_33 1) (u * w.algHomDef_175 1 (aux_sym_7877.U (.inr aux_sym_7877.j)) o) ≤ ⌈r⌉₊ := by
    intro o
    unfold finsetDef_86
    refine Finset.sup_le fun i _ => ?_
    have h := card_le_of_number_field_lem w u hu (aux_sym_7877.U (.inr aux_sym_7877.j) o) i
    have h' : (((w.aux_decl_33 1).repr (u * w.algHomDef_175 1 (aux_sym_7877.U (.inr aux_sym_7877.j)) o) i).natAbs : ℝ) ≤ r := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact h
    exact_mod_cast h'.trans (Nat.le_ceil r)
  have h : AuxNs2909 (aux_sym_352 aux_sym_7877.X fun o => (aux_sym_7877.T₀ o, aux_sym_7877.T₁ o)) := aux_sym_7877.aux_sym_4795
  have hi : Indep aux_sym_7877.X fun o => u * w.algHomDef_175 1 (aux_sym_7877.U (.inr aux_sym_7877.j)) o := by
    refine AuxNs325.aux_lem_22720 h.aux_lem_150 fun o o' h_step_49727 => ?_
    have h1 : aux_sym_7877.T₁ o = aux_sym_7877.T₁ o' := congrArg Prod.snd h_step_49727
    have h2 := aux_sym_7877.fld_1194 aux_sym_7877.j o o' h1
    simp only [AuxNs1686.algHomDef_175, h2]
  refine (card_le_lem_85 (w.aux_decl_33 1) h.aux_decl_90 hi hB).trans ?_
  have hN := aux_sym_7877.log_card_fld_4.1
  have h_step_7190 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have aux_sym_1386 : (1 : ℝ) ≤ q := by
    have : 0 < q := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have hceil : (⌈r⌉₊ : ℝ) ≤ r + 1 := (Nat.ceil_lt_add_one hr0).le
  have hr' : r ≤ sc.T ^ 65 * q := by
    calc r = w.aux_sym_9065 ^ 2 * Fintype.card w.D * sc.T ^ 62 * q := hr
      _ ≤ sc.T * sc.T * sc.T ^ 62 * q := by gcongr
      _ ≤ sc.T * sc.T * sc.T ^ 62 * q * sc.T := le_mul_of_one_le_right (by positivity) aux_sym_9572
      _ = sc.T ^ 65 * q := by ring
  have h_step_4553 : (1 : ℝ) ≤ sc.T ^ 65 * q := one_le_mul_of_one_le_of_one_le (one_le_pow₀ aux_sym_9572) aux_sym_1386
  have h_step_18917 : (0 : ℝ) < sc.T ^ 901 := by positivity
  have hc' : sc.T * (2 * sc.T ^ 65) * sc.T ^ 901 ≤ sc.T ^ c := by
    calc sc.T * (2 * sc.T ^ 65) * sc.T ^ 901 ≤ sc.T * (sc.T * sc.T ^ 65) * sc.T ^ 901 := by gcongr; linarith
      _ = sc.T ^ 968 := by ring
      _ ≤ sc.T ^ c := pow_le_pow_right₀ aux_sym_9572 (by omega)
  rw [div_le_iff₀ h_step_7190, inv_mul_eq_div, le_div_iff₀ h_step_18917]
  calc (Fintype.card w.D : ℝ) * (⌈r⌉₊ : ℝ) * sc.T ^ 901 ≤ sc.T * (sc.T ^ 65 * q + sc.T ^ 65 * q) * sc.T ^ 901 := by
        gcongr
        linarith
    _ = sc.T * (2 * sc.T ^ 65) * sc.T ^ 901 * q := by ring
    _ ≤ sc.T ^ c * q := by gcongr
    _ = q * sc.T ^ c := by ring
    _ ≤ N := hN

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs3788
