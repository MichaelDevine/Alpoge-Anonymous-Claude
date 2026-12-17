module

public import Proofs.Measure.MeasureGaloisNumberField89
public import Proofs.Measure.MeasureGaloisNumberField62
public import Proofs.Measure.MeasurableMeasureGalois7
public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Finset.NnrealFinsetCard19

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2213.AuxNs1851.AuxNs4137
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_4979 {E : AuxNs3964 L} (F : E.AuxNs1635) : ∀ k ≤ F.S.r, F.S.N k ≤ F.S.N 0 := by
  have hP0 : 0 < F.S.P := Nat.pos_of_ne_zero (NeZero.ne _)
  intro k
  induction k with
  | zero => intro _; exact le_rfl
  | succ k ih =>
    intro hk
    refine le_trans ?_ (ih (by omega))
    rw [aux_sym_141.AuxNs5544.AuxNs6424.aux_sym_8414 F.S k (by omega)]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hP0 (Nat.pow_pos hP0))

theorem log_le_lem_513 (E : AuxNs3964 L) (F : E.AuxNs1635) (k : ℕ) (hk : k ≤ F.S.r) :
    Real.log (Fintype.card (aux_sym_8728 E.w.D (F.S.N k))) ≤ E.Z ^ 8 := by
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have hP2 : (2 : ℝ) ≤ E.P := by exact_mod_cast E.p.1.P.prop.two_le
  have h_step_28935 : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
  have h_step_2954 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have h_step_20634 : F.S.N k ≤ E.top :=
    (aux_le_lem_4979 F k hk).trans ((Nat.le_mul_of_pos_right _ h_step_2954).trans F.top_le)
  have aux_sym_6804 : (0 : ℝ) < F.S.N k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (F.S.N k))
  have hcard : (Fintype.card (aux_sym_8728 E.w.D (F.S.N k)) : ℝ) = (F.S.N k : ℝ) ^ Fintype.card E.w.D := by
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    ring
  rw [hcard, Real.log_pow]
  have h_step_33088 : Real.log (F.S.N k) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log E.P := by
    rw [← Real.log_pow]
    apply Real.log_le_log aux_sym_6804
    calc (F.S.N k : ℝ) ≤ (E.top : ℝ) := by exact_mod_cast h_step_20634
      _ = (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by simp [AuxNs3964.top]
  have h_step_9173 : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ E.Z := by
    rw [← Real.log_pow]
    exact (Real.log_le_log (by positivity) h_step_28935).trans
      ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h_step_32110 : 0 ≤ Real.log E.P := Real.log_nonneg (by linarith)
  have h_step_45699 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ aux_sym_1266 (by norm_num)
  have h_step_33594 : 2 * E.Z ^ 6 ≤ E.Z ^ 8 := by
    have h2 : (2 : ℝ) ≤ E.Z ^ 2 := by nlinarith [E.aux_sym_5516]
    have aux_sym_10106 : 0 ≤ E.Z ^ 6 := by positivity
    have : E.Z ^ 8 = E.Z ^ 6 * E.Z ^ 2 := by ring
    rw [this]
    nlinarith
  calc (Fintype.card E.w.D : ℝ) * Real.log (F.S.N k)
      ≤ (Fintype.card E.w.D : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * Real.log E.P) := by gcongr
    _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log E.P) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := by gcongr
    _ = E.Z ^ 6 + E.Z := by ring
    _ ≤ E.Z ^ 8 := by linarith

theorem aux_lt_lem_37 (hH : AuxNs305.expNnrealDef_4 L) : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs1635,
    ∀ j < F.S.r, aux_sym_270 E.w.toExt E.sc.T (wt F j) := by
  obtain ⟨c₁, h₁⟩ := AuxNs1851.flat (L := L) hH
  obtain ⟨c₂, h₂⟩ := AuxNs3964.log_nnreal_le_lem_2 (L := L) 8
  refine ⟨max c₁ c₂, fun E hE F j hj => ?_⟩
  obtain ⟨𝒦, h_step_11735, hR, -⟩ := h₁ E (hE.mono (le_max_left _ _)) F
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_25315 : (F.S.r : ℝ) ≤ E.Z ^ 8 := by
    have : (F.S.r : ℝ) ≤ E.Z := by
      rw [F.r_eq]
      exact le_trans (by exact_mod_cast F.r_le) F.fld_2145
    exact this.trans (le_self_pow₀ aux_sym_1266 (by norm_num))
  have hu := F.X.aux_lem_18355 F.S.r le_rfl
  have h_step_43078 : AuxNs2909 fun ω (i : Fin F.S.r) => F.X.X' i ω := aux_sym_1069.aux_sym_9113 hu
  have hUV := aux_sym_1069.aux_sym_10511 hu
  have hU : AuxNs2909 fun ω => F.X.U ω := aux_sym_1069.aux_sym_10511 hUV
  have hidx : ∀ i : Fin (F.S.r - (j + 1)), (i : ℕ) + (j + 1) < F.S.r := fun i => by
    have := i.isLt
    omega
  have aux_sym_799 : ∀ k : Fin F.S.r, (E.A)⁻¹ * (F.σ k).toNNReal ≤ 1 := by
    intro k
    have hσ : (F.σ k).toNNReal ≤ E.A := Real.toNNReal_le_toNNReal (F.fld_1136 k)
    rcases eq_or_ne E.A 0 with h0 | h0
    · simp [h0]
    · calc (E.A)⁻¹ * (F.σ k).toNNReal ≤ (E.A)⁻¹ * E.A := by gcongr
        _ = 1 := inv_mul_cancel₀ h0
  have ht := h₂ E (hE.mono (le_max_right _ _)) (ν := Fin (F.S.r - (j + 1))) (μ := Fin F.S.r) F.m'
    (fun i => F.e ((i : ℕ) + (j + 1))) (fun _ => F.S.aux_sym_3030)
    (fun i ω => F.X.U ω ⟨(i : ℕ) + (j + 1), hidx i⟩)
    (fun k => aux_sym_8728 E.w.D (F.S.N k)) (fun k ω => F.X.X' k ω)
    (fun _ => 1) (fun k => (E.A)⁻¹ * (F.σ k).toNNReal)
    (by rw [Fintype.card_fin]; exact le_trans (by exact_mod_cast Nat.sub_le _ _) h_step_25315)
    (by rw [Fintype.card_fin]; exact h_step_25315)
    (fun i => ⟨le_trans F.fld_1701 F.aux_sym_2600, F.fld_2649, F.fld_2145, AuxNs2764.AuxNs1879.aux_lem_20776 F _, F.fld_755⟩)
    (fun i => ((aux_iff_lem_1763 (E := fun (i : Fin F.S.r) ω => F.X.U ω i)).1 hU).1 ⟨_, hidx i⟩)
    (fun k => ((aux_iff_lem_1763 (E := fun (i : Fin F.S.r) ω => F.X.X' i ω)).1 h_step_43078).1 k)
    (fun k => log_le_lem_513 E F k k.isLt.le) (fun _ => le_rfl) aux_sym_799
  have heq : wt F j = (aux_sym_4518 Finset.univ fun i : Fin (F.S.r - (j + 1)) =>
        (1 : ℝ≥0) • E.ℛ.aux_sym_3555 (F.e ((i : ℕ) + (j + 1))) F.S.aux_sym_3030 (fun ω => F.X.U ω ⟨(i : ℕ) + (j + 1), hidx i⟩)) ⊞₂
      aux_sym_4518 Finset.univ fun k : Fin F.S.r => ((E.A)⁻¹ * (F.σ k).toNNReal) • aux_sym_9505 E.w.W (F.X.X' k) := by
    unfold wt aux_sym_4070
    congr 1
    · rw [aux_sym_4366.finset_eq_lem_106 h_step_11735 (fun i hi => hR _ (by omega))]
      refine aux_sym_4366.aux_eq_lem_11186 (fun i _ => ?_)
      rw [one_smul, auxDef_8770, dif_pos (hidx i)]
    · rw [AuxNs1635.finsetDef_305, aux_sym_4366.aux_sym_670]
      refine aux_sym_4366.aux_eq_lem_11186 (fun k _ => ?_)
      rw [smul_smul]
  rw [heq]
  exact ht.1

end aux_sym_10207.AuxNs3964.AuxNs2213.AuxNs1851.AuxNs4137

end
