module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberFieldLe41

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs6675
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_sym_3679 : ∀ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m r : ℕ) (a s : aux_sym_4209 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → aux_sym_4209.aux_sym_7508 E.g m a → aux_sym_4209.aux_sym_7508 E.g m s →
      (r : ℝ) ≤ E.Z ^ 3 → E.AuxNs421 m r E.top →
      ∀ (D : aux_sym_1797 → aux_sym_8728 E.w.D E.top) (W : aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 E.υ)), AuxNs2909 (aux_sym_352 W D) →
        dist (E.aux_sym_74 a (E.auxDef_6353 E.υ) W ⊞₂ E.aux_sym_74 s E.top D)
            (E.S.aux_sym_27 (E.finsetDef_88 (fun _ : Unit => s) (fun _ => E.top) (fun _ => D))) ≤
          Real.sqrt (aux_sym_10827 m a a) + (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨c₀, hc₀⟩ := AuxNs1747.aux_le_lem_8655 (L := L)
  refine ⟨max (max c₀ (2 * k)) 7, ?_⟩
  intro E hE m r a s hm1 h_step_38147 hmn ha hs hr h_step_51285 D W h_step_15989
  have h_step_35869 : E.AuxNs149 c₀ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) aux_sym_5944
  have h_step_1054 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos aux_sym_1266
  have hZT : E.Z ^ (max (max c₀ (2 * k)) 7) ≤ E.sc.T := hE.2.1
  have aux_sym_4786 : (0 : ℝ) < E.sc.T := lt_of_lt_of_le (by norm_num) E.sc.aux_sym_5686
  have hW : AuxNs2909 W := aux_sym_1069.aux_sym_9113 h_step_15989
  have hsum : E.finsetDef_88 (fun _ : Unit => s) (fun _ => E.top) (fun _ => D) = E.ℛ.aux_sym_3555 s E.top D := by
    simp only [AuxNs3964.finsetDef_88, aux_sym_4518, Finset.univ_unique, Finset.toList_singleton, List.map_cons,
      List.map_nil, List.foldr_cons, List.foldr_nil, aux_sym_4274]
  rw [hsum]
  have hcR : 1 ≤ E.aux_sym_2847 := le_trans (le_trans (by norm_num) (le_max_right _ _)) hE.1
  obtain ⟨⟨-, ⟨-, -, h_step_49283, h_step_38957, -⟩⟩, -⟩ := E.aux_sym_7415
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have h_step_10953 : (1 : ℝ) ≤ E.g.β := le_trans (one_le_pow₀ aux_sym_9572) h_step_49283
  have h_step_11548 : (1 : ℝ) ≤ E.sc.lo := le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572)) h_step_38957
  have hP1 : 1 ≤ E.P := le_trans (by norm_num) E.aux_sym_10850
  have h_step_20178 : ((E.Υ : ℕ) : ℝ) = ((E.P : ℕ) : ℝ) ^ E.υ := by simp [AuxNs3964.Υ]
  have h_step_55298 : E.sc.lo ≤ ((E.Υ : ℕ) : ℝ) := by
    rw [h_step_20178]; nlinarith [E.fld_1571]
  have h_step_15745 : (0 : ℝ) < ((E.Υ : ℕ) : ℝ) := lt_of_lt_of_le one_pos (le_trans h_step_11548 h_step_55298)
  have h_step_20564 : E.top ≤ E.auxDef_6353 E.υ * E.Υ := by
    simp only [AuxNs3964.top, AuxNs3964.auxDef_6353, AuxNs3964.Υ, ← pow_add]
    exact Nat.pow_le_pow_right hP1 (by omega)
  have htop : ((E.top : ℕ) : ℝ) ≤ ((E.auxDef_6353 E.υ : ℕ) : ℝ) * ((E.Υ : ℕ) : ℝ) := by exact_mod_cast h_step_20564
  have h_step_1641 : E.auxDef_6353 E.υ ≤ E.top := by
    simp only [AuxNs3964.top, AuxNs3964.auxDef_6353]
    exact Nat.pow_le_pow_right hP1 (Nat.sub_le _ _)
  have h_step_48662 : E.sc.Y ^ m * E.sc.lo ≤ ((E.auxDef_6353 E.υ : ℕ) : ℝ) := by
    have h1 := h_step_51285.1
    have aux_sym_9449 : (0 : ℝ) ≤ ((E.auxDef_6353 E.υ : ℕ) : ℝ) := Nat.cast_nonneg _
    have h_step_241 : E.sc.Y ^ m * ((E.Υ : ℕ) : ℝ) ≤ ((E.auxDef_6353 E.υ : ℕ) : ℝ) := by
      by_contra hcon
      have := mul_lt_mul_of_pos_right (lt_of_not_ge hcon) h_step_15745
      nlinarith
    rcases le_or_gt 0 (E.sc.Y ^ m) with hy | hy
    · exact le_trans (mul_le_mul_of_nonneg_left h_step_55298 hy) h_step_241
    · nlinarith
  have h_step_9957 : (Fintype.card E.w.D : ℝ) * Real.log ((E.auxDef_6353 E.υ : ℕ) : ℝ) ≤ E.sc.T := by
    have h_step_50477 : (1 : ℝ) ≤ ((E.P : ℕ) : ℝ) := by exact_mod_cast hP1
    have h_step_660 : 0 ≤ Real.log ((E.P : ℕ) : ℝ) := Real.log_nonneg h_step_50477
    have aux_sym_6653 : (0 : ℝ) ≤ (Fintype.card E.w.D : ℝ) := Nat.cast_nonneg _
    have hlt : Real.log ((E.auxDef_6353 E.υ : ℕ) : ℝ) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.P : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < ((E.auxDef_6353 E.υ : ℕ) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (E.auxDef_6353 E.υ))
      have h := Real.log_le_log hpos (show ((E.auxDef_6353 E.υ : ℕ) : ℝ) ≤ ((E.top : ℕ) : ℝ) by exact_mod_cast h_step_1641)
      refine le_trans h (le_of_eq ?_)
      simp only [AuxNs3964.top, Nat.cast_pow, Real.log_pow]
    have hdP : (Fintype.card E.w.D : ℝ) * Real.log ((E.P : ℕ) : ℝ) ≤ Real.log E.Z := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos (lt_of_lt_of_le one_pos h_step_50477) _) E.pow_le
    have h_step_55398 : Real.log E.Z ≤ E.Z := by
      have := Real.add_one_le_exp (Real.log E.Z)
      rw [Real.exp_log h_step_1054] at this; linarith
    have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (pow_nonneg h_step_1054.le _))
    have h_step_45699 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ aux_sym_1266 (by norm_num)
    have h_step_20387 : E.Z ^ 7 ≤ E.sc.T := le_trans (pow_le_pow_right₀ aux_sym_1266 (le_max_right _ _)) hZT
    have hc0 : (0 : ℝ) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) := Nat.cast_nonneg _
    calc (Fintype.card E.w.D : ℝ) * Real.log ((E.auxDef_6353 E.υ : ℕ) : ℝ)
        ≤ (Fintype.card E.w.D : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.P : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hlt aux_sym_6653
      _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log ((E.P : ℕ) : ℝ)) := by ring
      _ ≤ (E.Z ^ 5 + 1) * E.Z := by
          apply mul_le_mul hceil (le_trans hdP h_step_55398) (mul_nonneg aux_sym_6653 h_step_660) (by positivity)
      _ ≤ E.Z ^ 7 := by nlinarith [pow_pos h_step_1054 6]
      _ ≤ E.sc.T := h_step_20387
  have h_step_34073 : E.AuxNs2627 m a (E.auxDef_6353 E.υ) := ⟨hm1, hmn, h_step_38147, ha, h_step_48662, h_step_9957⟩
  have hn := hc₀ E h_step_35869 m (E.auxDef_6353 E.υ) a W h_step_34073 hW
  have hd : dist (E.aux_sym_74 a (E.auxDef_6353 E.υ) W ⊞₂ E.aux_sym_74 s E.top D) (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 s E.top D)) ≤
      aux_sym_2804 (E.aux_sym_74 a (E.auxDef_6353 E.υ) W) := by
    have h := aux_sym_4249.aux_sym_10020.dist_lem_19 (E.aux_sym_74 a (E.auxDef_6353 E.υ) W) (E.aux_sym_74 s E.top D) 0 (E.aux_sym_74 s E.top D)
    rw [aux_sym_4249.aux_sym_10020.aux_sym_3680, dist_self, add_zero] at h
    exact h
  refine le_trans hd ?_
  have hε0 : (0 : ℝ) < (E.Z ^ k)⁻¹ := inv_pos.mpr (pow_pos h_step_1054 _)
  have h_step_9894 : E.sc.T⁻¹ ≤ ((E.Z ^ k)⁻¹) ^ 2 := by
    rw [inv_pow, ← pow_mul]
    apply inv_anti₀ (pow_pos h_step_1054 _)
    refine le_trans (pow_le_pow_right₀ aux_sym_1266 ?_) hZT
    exact le_trans (by omega) (le_trans (le_max_right c₀ (2 * k)) (le_max_left _ _))
  have aux_sym_6804 := aux_sym_4249.aux_sym_10020.aux_sym_6881 (E.aux_sym_74 a (E.auxDef_6353 E.υ) W)
  have hS0 : 0 ≤ Real.sqrt (aux_sym_10827 m a a) := Real.sqrt_nonneg _
  have hG : aux_sym_10827 m a a ≤ Real.sqrt (aux_sym_10827 m a a) ^ 2 := by
    rcases le_or_gt 0 (aux_sym_10827 m a a) with h | h
    · rw [Real.sq_sqrt h]
    · nlinarith
  nlinarith
