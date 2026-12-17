module

public import Proofs.Measure.MeasureGaloisNumberFieldMem7
public import Proofs.Measure.MeasureGaloisNumberField204
public import Proofs.Measure.MeasureGaloisNumberFieldEq44

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs4780
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2624
open aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2624.MeasureGaloisNs101 aux_sym_10207.AuxNs3964

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : AuxNs3964 L)

theorem le_of_number_field_card_lem_2 {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ} [∀ z, NeZero (q z)]
    {X : ∀ z, aux_sym_1797 → aux_sym_8728 E.w.D (q z)} (hX : E.auxDef_4480 X) {x y : ι} (hxy : x ≠ y) (u : 𝓞 L)
    (hu : NumberField.house (u : L) ≤ E.sc.T ^ 62) (hd : (Fintype.card E.w.D : ℝ) ≤ E.sc.T)
    (hq : (q y : ℝ) * (8 * E.sc.T ^ 66 * E.g.β) ≤ q x) :
    aux_sym_297 (fun o => E.w.algHomDef_175 1 (E.w.auxDef_6287 1 (X x) fun o => u * E.w.algHomDef_175 1 (X y) o) o ≠
      E.w.algHomDef_175 1 (X x) o + u * E.w.algHomDef_175 1 (X y) o) ≤ E.sc.τ / 4 := by
  have hT := E.sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := by linarith
  have aux_sym_10160 : E.w.aux_sym_9065 ^ 10 ≤ E.sc.T := E.aux_sym_7415.2.2.2
  have h_step_4401 : E.w.aux_sym_9065 ^ 2 ≤ E.sc.T := by
    rcases le_total |E.w.aux_sym_9065| 1 with h | h
    · have : E.w.aux_sym_9065 ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h
      linarith
    · calc E.w.aux_sym_9065 ^ 2 = |E.w.aux_sym_9065| ^ 2 := (sq_abs _).symm
        _ ≤ |E.w.aux_sym_9065| ^ 10 := pow_le_pow_right₀ h (by norm_num)
        _ = E.w.aux_sym_9065 ^ 10 := by rw [pow_abs, abs_of_nonneg (by positivity)]
        _ ≤ E.sc.T := aux_sym_10160
  set r : ℝ := E.w.aux_sym_9065 ^ 2 * Fintype.card E.w.D * E.sc.T ^ 62 * q y with hr
  have hr0 : 0 ≤ r := by positivity
  have hB : ∀ o, finsetDef_86 (E.w.aux_decl_33 1) (u * E.w.algHomDef_175 1 (X y) o) ≤ ⌈r⌉₊ := by
    intro o
    unfold finsetDef_86
    refine Finset.sup_le fun i _ => ?_
    have h := AuxNs634.MeasureGaloisNs126.card_le_of_number_field_lem_5 E.w u hu (X y o) i
    have h' : (((E.w.aux_decl_33 1).repr (u * E.w.algHomDef_175 1 (X y) o) i).natAbs : ℝ) ≤ r := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact h
    exact_mod_cast h'.trans (Nat.le_ceil r)
  have h : AuxNs2909 (aux_sym_352 (X x) fun o => ((fun γ : aux_sym_1782 x y => X γ.1 o), X y o)) := aux_lem_9246 hX hxy
  have hi : aux_sym_4249.aux_sym_1256.Indep (X x) fun o => u * E.w.algHomDef_175 1 (X y) o := by
    refine AuxNs325.aux_lem_22720 h.aux_lem_150 fun o o' h_step_49727 => ?_
    have h1 : X y o = X y o' := congrArg Prod.snd h_step_49727
    simp only [AuxNs1686.algHomDef_175, h1]
  have h_step_7688 := card_le_lem_85 (E.w.aux_decl_33 1) h.aux_decl_90 hi hB
  refine le_trans (le_of_eq ?_) (h_step_7688.trans ?_)
  · rfl
  have aux_sym_1386 : (1 : ℝ) ≤ q y := by
    have : 0 < q y := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have aux_sym_2439 : (0 : ℝ) ≤ q y := by linarith
  have hceil : (⌈r⌉₊ : ℝ) ≤ r + 1 := (Nat.ceil_lt_add_one hr0).le
  have hr' : r ≤ E.sc.T ^ 65 * q y := by
    calc r = E.w.aux_sym_9065 ^ 2 * Fintype.card E.w.D * E.sc.T ^ 62 * q y := hr
      _ ≤ E.sc.T * E.sc.T * E.sc.T ^ 62 * q y := by gcongr
      _ ≤ E.sc.T * E.sc.T * E.sc.T ^ 62 * q y * E.sc.T := le_mul_of_one_le_right (by positivity) aux_sym_9572
      _ = E.sc.T ^ 65 * q y := by ring
  have h_step_4553 : (1 : ℝ) ≤ E.sc.T ^ 65 * q y := one_le_mul_of_one_le_of_one_le (one_le_pow₀ aux_sym_9572) aux_sym_1386
  have hnum : (Fintype.card E.w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ 2 * E.sc.T ^ 66 * q y := by
    calc (Fintype.card E.w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ E.sc.T * (E.sc.T ^ 65 * q y + E.sc.T ^ 65 * q y) := by
          gcongr
          linarith
      _ = 2 * E.sc.T ^ 66 * q y := by ring
  have h_step_45916 : 0 < E.g.β := E.g.fld_2271
  have h_step_34208 : E.g.β⁻¹ ≤ E.sc.τ := E.aux_sym_7415.1.1.2
  have hQx : (0 : ℝ) < q x := by
    have : 0 < q x := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  rw [div_le_iff₀ hQx]
  have h_step_31128 : 0 ≤ E.sc.τ / 4 := by linarith [E.sc.aux_sym_3445]
  calc (Fintype.card E.w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ 2 * E.sc.T ^ 66 * q y := hnum
    _ = E.g.β⁻¹ / 4 * (q y * (8 * E.sc.T ^ 66 * E.g.β)) := by
        field_simp
        ring
    _ ≤ E.sc.τ / 4 * (q y * (8 * E.sc.T ^ 66 * E.g.β)) := by
        gcongr
    _ ≤ E.sc.τ / 4 * q x := mul_le_mul_of_nonneg_left hq h_step_31128

end aux_sym_10207.AuxNs4780

end
