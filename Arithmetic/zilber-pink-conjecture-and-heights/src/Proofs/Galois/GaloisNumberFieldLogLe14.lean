module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs13
public import Proofs.Measure.MeasureIntegralTendsto6
public import Proofs.Measure.MeasureFilterDist32

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_10020 aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem log_sum_le_lem_27 (w : AuxNs1686 L) {k : ℕ} (hk : 1 ≤ k) (E : w.AuxNs4061 k)
    (h₀ : E.aux_sym_10349 (0, 1)) {u : w.W.M.F} {R : ℝ} {ρ : ℕ} (hρ : 1 ≤ ρ) (aux_sym_4002 : w.AuxNs1526 u) (hu : aux_sym_740 u R)
    (hlo : ∀ v a, (u.aux_sym_366 (-(ρ : ℝ))).step a ≤ (E.z v).step a)
    (hhi : ∀ v a, (E.z v).step a ≤ (u.aux_sym_366 (ρ : ℝ)).step a) :
    w.aux_decl_136 (E.aux_sym_347 (0, 1)) ≤ ∑ v, w.aux_decl_136 (E.z v) + w.aux_sym_9065 * ((k : ℝ) * ρ) ^ 2 * Real.log (2 * E.H) +
      w.aux_sym_9065 * k * (R + 4 * ρ) * Real.log (24 * k * ρ) := by
  classical
  have h_step_12408 : 0 ≤ R := by
    by_contra hneg
    push_neg at hneg
    have h1 : u.step (-R) = ⊥ := hu.2 (-R) (by linarith)
    have aux_sym_8993 : (⊤ : w.W.M.Sub Unit) = ⊥ := hu.1.symm.trans h1
    have hm1 := w.W.mass
    simp only [aux_sym_3844.aux_sym_127, aux_sym_127, aux_sym_8993, aux_sym_7861.val_bot, aux_sym_3844.aux_eq_zero_lem_1398] at hm1
    norm_num at hm1
  have h_step_36804 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have h_step_22640 : (0 : ℝ) < ρ := by linarith
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_35407 : (0 : ℝ) ≤ w.aux_sym_9065 := by linarith [w.fld_2853.hundred]
  set c : ℕ := ⌈R / ρ⌉₊ with hc
  have hcR : R ≤ (c : ℝ) * ρ := by
    have := Nat.le_ceil (R / ρ)
    rw [div_le_iff₀ h_step_22640] at this
    linarith
  have h_step_11091 : (c : ℝ) * ρ < R + ρ := by
    have := Nat.ceil_lt_add_one (div_nonneg h_step_12408 h_step_22640.le)
    have h2 : (c : ℝ) < R / ρ + 1 := this
    have h3 : (c : ℝ) * ρ < (R / ρ + 1) * ρ := mul_lt_mul_of_pos_right h2 h_step_22640
    rwa [add_mul, div_mul_cancel₀ R h_step_22640.ne', one_mul] at h3
  have hW : w.AuxStruct61 E (fun _ => ρ) (fun j : ℤ => u.step ((j : ℝ) * ρ)) :=
    { anti := fun i j hij => u.anti (by
        have : (i : ℝ) ≤ j := by exact_mod_cast hij
        exact mul_le_mul_of_nonneg_right this h_step_22640.le)
      word := fun j => aux_sym_4002.2 _
      pos := fun _ => hρ
      le := fun v j => by
        have h := hlo v ((j : ℝ) * ρ)
        simp only [aux_sym_6440.aux_sym_3903] at h
        have e : ((j + 1 : ℤ) : ℝ) * (ρ : ℝ) = (j : ℝ) * ρ - -(ρ : ℝ) := by push_cast; ring
        simpa only [e] using h
      ge := fun v j => by
        have h := hhi v ((j : ℝ) * ρ)
        simp only [aux_sym_6440.aux_sym_3903] at h
        have e : ((j - 1 : ℤ) : ℝ) * (ρ : ℝ) = (j : ℝ) * ρ - (ρ : ℝ) := by push_cast; ring
        simpa only [e] using h }
  have hm : ∀ v, aux_sym_10033.AuxNs2652 (E.z v) ((c + 1) * (fun _ : Fin k => ρ) v) := by
    intro v
    refine ⟨(E.int v).1, ?_, ?_⟩
    · apply top_unique
      have h := hlo v (-(((c + 1) * ρ : ℕ) : ℝ))
      simp only [aux_sym_6440.aux_sym_3903] at h
      refine le_trans ?_ h
      rw [← hu.1]
      apply u.anti
      push_cast
      nlinarith
    · apply le_bot_iff.mp
      have h := hhi v ((((c + 1) * ρ : ℕ) : ℝ) + 1)
      simp only [aux_sym_6440.aux_sym_3903] at h
      refine le_trans h (le_of_eq (hu.2 _ ?_))
      push_cast
      nlinarith
  have key := w.fld_2853.aux_sym_8456 E hk h₀ (fun _ => ρ) (fun j : ℤ => u.step ((j : ℝ) * ρ)) hW (c + 1) hm
  have hsum : ((∑ _v : Fin k, ρ : ℕ) : ℝ) = (k : ℝ) * ρ := by
    simp [Finset.sum_const, Finset.card_univ]
  simp only [hsum] at key
  refine key.trans ?_
  have hL : 0 ≤ Real.log (24 * k * ρ) := Real.log_nonneg (by nlinarith)
  have aux_sym_5417 : Real.log (24 * ((k : ℝ) * ρ)) = Real.log (24 * k * ρ) := by ring_nf
  rw [aux_sym_5417]
  have h_step_7688 : ((c + 1 : ℕ) + 2 : ℝ) * ((k : ℝ) * ρ) ≤ (k : ℝ) * (R + 4 * ρ) := by
    push_cast
    nlinarith
  have h3 : w.aux_sym_9065 * (((c + 1 : ℕ) : ℝ) + 2) * ((k : ℝ) * ρ) * Real.log (24 * k * ρ) ≤
      w.aux_sym_9065 * k * (R + 4 * ρ) * Real.log (24 * k * ρ) := by
    calc w.aux_sym_9065 * (((c + 1 : ℕ) : ℝ) + 2) * ((k : ℝ) * ρ) * Real.log (24 * k * ρ)
        = w.aux_sym_9065 * (((((c + 1 : ℕ) : ℝ) + 2) * ((k : ℝ) * ρ)) * Real.log (24 * k * ρ)) := by ring
      _ ≤ w.aux_sym_9065 * (((k : ℝ) * (R + 4 * ρ)) * Real.log (24 * k * ρ)) := by gcongr
      _ = w.aux_sym_9065 * k * (R + 4 * ρ) * Real.log (24 * k * ρ) := by ring
  linarith

end aux_sym_9833.Field.AuxNs305
