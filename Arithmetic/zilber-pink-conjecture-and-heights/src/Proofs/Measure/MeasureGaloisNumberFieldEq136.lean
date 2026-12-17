module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs16
public import Proofs.Measure.MeasureGaloisNumberFieldDefs17
public import Proofs.Measure.MeasureGaloisNumberField377

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs634.MeasureGaloisNs126

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2624

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_eq_lem_16610 {D O : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) {q : ℕ}
    (x : aux_sym_8728 D q) (i : D) : b.repr (aux_sym_1850 b x) i = ((x i).val : ℤ) := by
  rw [aux_sym_1850, b.repr_sum_self]

theorem card_le_of_number_field_lem_5 (w : AuxNs1686 L) {q : ℕ} [NeZero q] (u : 𝓞 L) {H : ℝ}
    (hu : NumberField.house (u : L) ≤ H) (x : aux_sym_8728 w.D q) (i : w.D) :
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
      rw [hy, aux_eq_lem_16610]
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

variable {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {aux_sym_3172 : ℝ} {Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172}
  {X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : AlgHomNnrealCardStruct K aux_sym_4014 a aux_sym_3172 Λ X x y lo hi pos α₀ lo' hi'} {h_step_44466 : L ≃ₐ[ℚ] L} (aux_sym_5701 : AuxNs634 I h_step_44466)

theorem aux_le_lem_8154 (v : aux_sym_5701.C) :
    aux_sym_297 (fun o => w.algHomDef_175 1 (aux_sym_5701.D.aux_sym_3073 v) o ≠ w.algHomDef_175 1 (X x) o + aux_sym_5701.D.ul v * w.algHomDef_175 1 (X y) o) ≤ sc.τ / 4 := by
  obtain ⟨-, -, hDX, -, -, h_step_3358, -, -⟩ := aux_sym_5701.hD
  rw [← hDX, ← h_step_3358]
  have hc := aux_sym_5701.D.fld_1772
  have hR := aux_sym_5701.D.aux_sym_7415
  have hu := aux_sym_5701.D.aux_sym_7599 v
  set u : 𝓞 L := aux_sym_5701.D.ul v with h_step_37092
  have hT := sc.aux_sym_5686
  have aux_sym_9572 : 1 ≤ sc.T := by linarith
  have aux_sym_10160 : w.aux_sym_9065 ^ 10 ≤ sc.T := hR.2.2.2
  have hD : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (aux_sym_1782 x y ⊕ Unit)) := Nat.one_le_cast.mpr Fintype.card_pos
    have h2 := aux_sym_5701.D.aux_sym_7877.card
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
  set q : ℕ := aux_sym_4014 y with hq
  set r : ℝ := w.aux_sym_9065 ^ 2 * Fintype.card w.D * sc.T ^ 62 * q with hr
  have hr0 : 0 ≤ r := by positivity
  have hB : ∀ o, finsetDef_86 (w.aux_decl_33 1) (u * w.algHomDef_175 1 (aux_sym_5701.D.aux_sym_7877.U (.inr ())) o) ≤ ⌈r⌉₊ := by
    intro o
    unfold finsetDef_86
    refine Finset.sup_le fun i _ => ?_
    have h := card_le_of_number_field_lem_5 w u hu (aux_sym_5701.D.aux_sym_7877.U (.inr ()) o) i
    have h' : (((w.aux_decl_33 1).repr (u * w.algHomDef_175 1 (aux_sym_5701.D.aux_sym_7877.U (.inr ())) o) i).natAbs : ℝ) ≤ r := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact h
    exact_mod_cast h'.trans (Nat.le_ceil r)
  have h : AuxNs2909 (aux_sym_352 aux_sym_5701.D.aux_sym_7877.X fun o => (aux_sym_5701.D.aux_sym_7877.T₀ o, aux_sym_5701.D.aux_sym_7877.T₁ o)) := aux_sym_5701.D.aux_sym_7877.aux_sym_4795
  have hi : Indep aux_sym_5701.D.aux_sym_7877.X fun o => u * w.algHomDef_175 1 (aux_sym_5701.D.aux_sym_7877.U (.inr ())) o := by
    refine AuxNs325.aux_lem_22720 h.aux_lem_150 fun o o' h_step_49727 => ?_
    have h1 : aux_sym_5701.D.aux_sym_7877.T₁ o = aux_sym_5701.D.aux_sym_7877.T₁ o' := congrArg Prod.snd h_step_49727
    have h2 := aux_sym_5701.D.aux_sym_7877.fld_1194 () o o' h1
    simp only [AuxNs1686.algHomDef_175, h2]
  have h_step_7688 := card_le_lem_85 (w.aux_decl_33 1) h.aux_decl_90 hi hB
  refine le_trans (le_of_eq ?_) (h_step_7688.trans ?_)
  · rfl
  have aux_sym_2439 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hceil : (⌈r⌉₊ : ℝ) ≤ r + 1 := (Nat.ceil_lt_add_one hr0).le
  have aux_sym_1386 : (1 : ℝ) ≤ q := by
    have : 0 < q := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have hr' : r ≤ sc.T ^ 65 * q := by
    calc r = w.aux_sym_9065 ^ 2 * Fintype.card w.D * sc.T ^ 62 * q := hr
      _ ≤ sc.T * sc.T * sc.T ^ 62 * q := by gcongr
      _ ≤ sc.T * sc.T * sc.T ^ 62 * q * sc.T := le_mul_of_one_le_right (by positivity) aux_sym_9572
      _ = sc.T ^ 65 * q := by ring
  have h_step_4553 : (1 : ℝ) ≤ sc.T ^ 65 * q := one_le_mul_of_one_le_of_one_le (one_le_pow₀ aux_sym_9572) aux_sym_1386
  have hnum : (Fintype.card w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ 2 * sc.T ^ 66 * q := by
    calc (Fintype.card w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ sc.T * (sc.T ^ 65 * q + sc.T ^ 65 * q) := by
          gcongr
          linarith
      _ = 2 * sc.T ^ 66 * q := by ring
  have h_step_45916 : 0 < g.β := g.fld_2271
  have h_step_49283 : sc.T ^ c ≤ g.β := hR.1.2.2.2.1
  have h_step_34208 : g.β⁻¹ ≤ sc.τ := hR.1.1.2
  have h_step_45884 : sc.T ^ 1000 ≤ g.β := (pow_le_pow_right₀ aux_sym_9572 hc).trans h_step_49283
  have h_step_21241 : 8 * sc.T ^ 66 ≤ g.β ^ 2 := by
    have h_step_10953 : 1 ≤ g.β := (one_le_pow₀ aux_sym_9572).trans h_step_45884
    have h_step_44301 : (8 : ℝ) ≤ sc.T ^ 934 := by
      calc (8 : ℝ) ≤ sc.T := by linarith
        _ = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ 934 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
    calc 8 * sc.T ^ 66 ≤ sc.T ^ 934 * sc.T ^ 66 := by gcongr
      _ = sc.T ^ 1000 := by ring
      _ ≤ g.β := h_step_45884
      _ = g.β * 1 := (mul_one _).symm
      _ ≤ g.β * g.β := by gcongr
      _ = g.β ^ 2 := (_root_.sq _).symm
  have hΓ : g.β ^ 3 ≤ (K.Γ : ℝ) := by
    have h_step_7433 : 1 ≤ aux_sym_5427 := by linarith [K.fld_1559]
    calc g.β ^ 3 = (g.β * 1) ^ 3 := by ring
      _ ≤ (g.β * aux_sym_5427) ^ 3 := by gcongr
      _ ≤ K.Γ := K.fld_2857
  have h_step_28292 : (q : ℝ) * K.Γ ≤ aux_sym_4014 x := I.ratio
  have hQx : (0 : ℝ) < aux_sym_4014 x := by
    have : 0 < aux_sym_4014 x := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  rw [div_le_iff₀ hQx]
  calc (Fintype.card w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ 2 * sc.T ^ 66 * q := hnum
    _ ≤ q * g.β ^ 2 / 4 := by
        have := mul_le_mul_of_nonneg_left h_step_21241 aux_sym_2439
        linarith
    _ = g.β⁻¹ / 4 * (q * g.β ^ 3) := by
        field_simp
    _ ≤ sc.τ / 4 * (q * K.Γ) := by
        have h_step_31128 : 0 ≤ sc.τ / 4 := by linarith [sc.aux_sym_3445]
        exact mul_le_mul (div_le_div_of_nonneg_right h_step_34208 (by norm_num)) (mul_le_mul_of_nonneg_left hΓ aux_sym_2439)
          (by positivity) h_step_31128
    _ ≤ sc.τ / 4 * aux_sym_4014 x := by
        have h_step_31128 : 0 ≤ sc.τ / 4 := by linarith [sc.aux_sym_3445]
        exact mul_le_mul_of_nonneg_left h_step_28292 h_step_31128

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs634.MeasureGaloisNs126
