module

public import Proofs.Measure.MeasureExpLog5
public import Proofs.Measure.MeasureZmodDistDefs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]

namespace MeasureExpNs8

variable {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : aux_sym_6449 Pl h_step_43816 σ} {f : σ → ℤ → ℕ}
    {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}

theorem aux_lt_lem_196 (α : σ) (j : ℕ) (c : ℤ) :
    auxDef_10359 A f α j c = if j < f α c then A else 0 := by
  simp only [auxDef_10359, nnrealDef_179, aux_sym_2427.aux_decl_583]
  split_ifs <;> simp

theorem aux_lt_lem_425 (π : Pl) (j : ℕ) (c : ℤ) :
    nnrealDef_75 e h η lam A f (e.up π) j c =
      if j = f (e.lo π) c ∧ f (e.lo π) c < f (e.up π) c then A - aux_sym_6449.aux_decl_26 h η lam c
      else if j < f (e.up π) c then A else 0 := by
  simp only [nnrealDef_75, aux_sym_6449.nnrealDef_46]
  rw [show e.symm (e.up π) = Sum.inl (π, 0) from e.symm_apply_apply _]
  simp only [aux_lt_lem_196]
  split_ifs <;> simp_all

theorem aux_lt_lem_1200 (π : Pl) (j : ℕ) (c : ℤ) :
    nnrealDef_75 e h η lam A f (e.lo π) j c =
      if j = f (e.lo π) c ∧ f (e.lo π) c < f (e.up π) c then aux_sym_6449.aux_decl_26 h η lam c
      else if j < f (e.lo π) c then A else 0 := by
  simp only [nnrealDef_75, aux_sym_6449.nnrealDef_46]
  rw [show e.symm (e.lo π) = Sum.inl (π, 1) from e.symm_apply_apply _]
  simp only [aux_lt_lem_196]
  split_ifs <;> simp_all

theorem aux_lt_lem_549 (ι : h_step_43816) (j : ℕ) (c : ℤ) :
    nnrealDef_75 e h η lam A f (e (Sum.inr ι)) j c = if j < f (e (Sum.inr ι)) c then A else 0 := by
  simp only [nnrealDef_75, aux_sym_6449.nnrealDef_46, Equiv.symm_apply_apply]
  exact aux_lt_lem_196 _ _ _

theorem aux_le_lem_736 (hH : AuxNs327 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {π : Pl} {c : ℤ}
    (hc : f (e.lo π) c < f (e.up π) c) : k₀ ≤ c ∧ c < k₁ := by
  have hA : A ≠ 0 := by
    intro h0
    have := hH.aux_sym_10029
    rw [h0] at this
    norm_num at this
  refine (hH.ok (e.up π)).2.2.2 (f (e.lo π) c) c ?_
  rw [aux_lt_lem_196, if_pos hc]
  exact hA

theorem aux_lem_32949 (hH : AuxNs327 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {c : ℤ} (hc : c < k₁) :
    (aux_sym_6449.aux_decl_26 h η lam c : ℝ) ≤ 1.9 * h / lam := by
  have ht : (0 : ℝ) < t := by exact_mod_cast hH.aux_sym_2130
  have hh : 0 < h := lt_of_lt_of_le ht hH.aux_sym_3801
  have aux_sym_6910 : 0 < lam := by linarith [hH.aux_sym_6560]
  have hc1 : (c : ℝ) + 1 ≤ k₁ := by
    have := Int.add_one_le_iff.mpr hc
    exact_mod_cast this
  have aux_sym_4200 : Real.exp ((c + 1) * η) ≤ 1.9 :=
    le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc1 hH.fld_2681.le)) hH.ratio
  unfold aux_sym_6449.aux_decl_26
  rw [Real.coe_toNNReal _ (by positivity)]
  rw [div_le_div_iff_of_pos_right aux_sym_6910]
  nlinarith

theorem aux_le_lem_1509 (hH : AuxNs327 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {c : ℤ} (hc : c < k₁) :
    (aux_sym_6449.aux_decl_26 h η lam c : ℝ) ≤ 1 / 8 := by
  have ht : (0 : ℝ) < t := by exact_mod_cast hH.aux_sym_2130
  have hh : 0 < h := lt_of_lt_of_le ht hH.aux_sym_3801
  have aux_sym_6910 : 0 < lam := by linarith [hH.aux_sym_6560]
  have h1 := aux_lem_32949 hH hc
  have h2 : 1.9 * h / lam ≤ 1 / 8 := by
    rw [div_le_iff₀ aux_sym_6910]
    linarith [hH.aux_sym_6560]
  linarith

theorem aux_le_lem_7461 (hH : AuxNs327 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {c : ℤ} (hc : c < k₁) :
    aux_sym_6449.aux_decl_26 h η lam c ≤ A ∧ aux_sym_6449.aux_decl_26 h η lam c ≤ 1 := by
  have h1 := aux_le_lem_1509 hH hc
  have h2 : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hH.aux_sym_10029
  constructor
  · rw [← NNReal.coe_le_coe]
    linarith
  · rw [← NNReal.coe_le_coe]
    push_cast
    linarith

theorem le_of_nnreal_lem_71 (hH : AuxNs327 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {c : ℤ} (hc : c < k₁) {θ : ℝ≥0}
    (hθ : 2 * h / lam ≤ θ) : aux_sym_6449.aux_decl_26 h η lam c ≤ θ := by
  have ht : (0 : ℝ) < t := by exact_mod_cast hH.aux_sym_2130
  have hh : 0 < h := lt_of_lt_of_le ht hH.aux_sym_3801
  have aux_sym_6910 : 0 < lam := by linarith [hH.aux_sym_6560]
  have h1 := aux_lem_32949 hH hc
  have h2 : 1.9 * h / lam ≤ 2 * h / lam := by
    rw [div_le_div_iff_of_pos_right aux_sym_6910]
    linarith
  rw [← NNReal.coe_le_coe]
  linarith

end MeasureExpNs8

theorem of_nnreal_lem_446 {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : aux_sym_6449 Pl h_step_43816 σ} {f : σ → ℤ → ℕ}
    {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : AuxNs327 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) (α : σ) :
    (nnrealDef_75 e h η lam A f α).AuxNs149 m k₀ k₁ := by
  obtain ⟨x, rfl⟩ := e.surjective α
  have hA1 : A ≤ 1 := hH.aux_sym_4136
  have h_step_19507 : A ≠ 0 := by
    intro h0
    have := hH.aux_sym_10029
    rw [h0] at this
    norm_num at this
  rcases x with ⟨π, i⟩ | ι
  · fin_cases i
    · show (nnrealDef_75 e h η lam A f (e.up π)).AuxNs149 m k₀ k₁
      refine ⟨fun c => antitone_nat_of_succ_le fun j => ?_, fun j c => ?_, fun j c hj => ?_, fun j c aux_sym_8036 => ?_⟩
      · rw [MeasureExpNs8.aux_lt_lem_425, MeasureExpNs8.aux_lt_lem_425]
        have := hH.aux_sym_3472 π c
        split_ifs <;> first | exact le_rfl | exact (by positivity) | exact tsub_le_self | (exfalso; omega)
      · rw [MeasureExpNs8.aux_lt_lem_425]
        split_ifs
        · exact tsub_le_self.trans hA1
        · exact hA1
        · exact zero_le_one
      · rw [MeasureExpNs8.aux_lt_lem_425]
        have h1 := hH.aux_sym_1246 (e.up π) c
        split_ifs <;> first | rfl | (exfalso; omega)
      · rw [MeasureExpNs8.aux_lt_lem_425] at aux_sym_8036
        split_ifs at aux_sym_8036 with h1 h2
        · exact MeasureExpNs8.aux_le_lem_736 hH h1.2
        · exact (hH.ok (e.up π)).2.2.2 j c (by rw [MeasureExpNs8.aux_lt_lem_196, if_pos h2]; exact h_step_19507)
        · exact absurd rfl aux_sym_8036
    · show (nnrealDef_75 e h η lam A f (e.lo π)).AuxNs149 m k₀ k₁
      refine ⟨fun c => antitone_nat_of_succ_le fun j => ?_, fun j c => ?_, fun j c hj => ?_, fun j c aux_sym_8036 => ?_⟩
      · rw [MeasureExpNs8.aux_lt_lem_1200, MeasureExpNs8.aux_lt_lem_1200]
        have := hH.aux_sym_3472 π c
        have hφA : f (e.lo π) c < f (e.up π) c → aux_sym_6449.aux_decl_26 h η lam c ≤ A :=
          fun hc => (MeasureExpNs8.aux_le_lem_7461 hH (MeasureExpNs8.aux_le_lem_736 hH hc).2).1
        split_ifs <;> first | exact le_rfl | exact (by positivity) | exact hφA (by omega) | (exfalso; omega)
      · rw [MeasureExpNs8.aux_lt_lem_1200]
        split_ifs with h1
        · exact (MeasureExpNs8.aux_le_lem_7461 hH (MeasureExpNs8.aux_le_lem_736 hH h1.2).2).2
        · exact hA1
        · exact zero_le_one
      · rw [MeasureExpNs8.aux_lt_lem_1200]
        have h1 := hH.aux_sym_1246 (e.up π) c
        have h2 := (hH.aux_sym_3472 π c).1
        split_ifs <;> first | rfl | (exfalso; omega)
      · rw [MeasureExpNs8.aux_lt_lem_1200] at aux_sym_8036
        split_ifs at aux_sym_8036 with h1 h2
        · exact MeasureExpNs8.aux_le_lem_736 hH h1.2
        · exact (hH.ok (e.lo π)).2.2.2 j c (by rw [MeasureExpNs8.aux_lt_lem_196, if_pos h2]; exact h_step_19507)
        · exact absurd rfl aux_sym_8036
  · have aux_sym_8526 : nnrealDef_75 e h η lam A f (e (Sum.inr ι)) = auxDef_10359 A f (e (Sum.inr ι)) := by
      funext j c
      rw [MeasureExpNs8.aux_lt_lem_549, MeasureExpNs8.aux_lt_lem_196]
    rw [aux_sym_8526]
    exact hH.ok _

theorem eq_of_nnreal_lem_355 {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : aux_sym_6449 Pl h_step_43816 σ}
    {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : AuxNs327 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {θ : ℝ≥0} (hθ : 2 * h / lam ≤ θ) (hA : 2 * θ ≤ A) :
    nnrealDef_87 (A - 2 * θ) (nnrealDef_34 θ (nnrealDef_75 e h η lam A f)) = auxDef_10359 (A - 2 * θ) f := by
  have h_step_14488 : θ ≤ 2 * θ := le_mul_of_one_le_left (by positivity) one_le_two
  have hmid : A - 2 * θ ≤ A - θ := tsub_le_tsub_left h_step_14488 A
  funext α j c
  obtain ⟨x, rfl⟩ := e.surjective α
  simp only [nnrealDef_87, nnrealDef_34]
  rw [MeasureExpNs8.aux_lt_lem_196]
  rcases x with ⟨π, i⟩ | ι
  · fin_cases i
    · show min (nnrealDef_75 e h η lam A f (e.up π) j c - θ) (A - 2 * θ) =
        if j < f (e.up π) c then A - 2 * θ else 0
      rw [MeasureExpNs8.aux_lt_lem_425]
      by_cases hs : j = f (e.lo π) c ∧ f (e.lo π) c < f (e.up π) c
      · rw [if_pos hs, if_pos (by omega)]
        have hφ := MeasureExpNs8.le_of_nnreal_lem_71 hH (MeasureExpNs8.aux_le_lem_736 hH hs.2).2 hθ
        refine min_eq_right ?_
        rw [tsub_tsub, two_mul]
        exact tsub_le_tsub_left (by gcongr : aux_sym_6449.aux_decl_26 h η lam c + θ ≤ θ + θ) A
      · rw [if_neg hs]
        by_cases hj : j < f (e.up π) c
        · rw [if_pos hj, if_pos hj]
          exact min_eq_right hmid
        · rw [if_neg hj, if_neg hj, zero_tsub]
          exact min_eq_left (by positivity)
    · show min (nnrealDef_75 e h η lam A f (e.lo π) j c - θ) (A - 2 * θ) =
        if j < f (e.lo π) c then A - 2 * θ else 0
      rw [MeasureExpNs8.aux_lt_lem_1200]
      by_cases hs : j = f (e.lo π) c ∧ f (e.lo π) c < f (e.up π) c
      · rw [if_pos hs, if_neg (by omega)]
        have hφ := MeasureExpNs8.le_of_nnreal_lem_71 hH (MeasureExpNs8.aux_le_lem_736 hH hs.2).2 hθ
        rw [tsub_eq_zero_of_le hφ]
        exact min_eq_left (by positivity)
      · rw [if_neg hs]
        by_cases hj : j < f (e.lo π) c
        · rw [if_pos hj, if_pos hj]
          exact min_eq_right hmid
        · rw [if_neg hj, if_neg hj, zero_tsub]
          exact min_eq_left (by positivity)
  · rw [MeasureExpNs8.aux_lt_lem_549]
    by_cases hj : j < f (e (Sum.inr ι)) c
    · rw [if_pos hj, if_pos hj]
      exact min_eq_right hmid
    · rw [if_neg hj, if_neg hj, zero_tsub]
      exact min_eq_left (by positivity)

end aux_sym_10207.aux_sym_5838

