module
public import Proofs.Measure.MeasureLogNnreal17
public import Proofs.Measure.MeasureLogSqrtLe6
public import Proofs.Measure.MeasureZmodDist5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs5455.MeasureLogNs12
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

theorem log_eq_lem_40 (x : ℕ) : Real.log ((2 ^ x : ℕ) : ℝ) = x * Real.log 2 := by
  push_cast
  exact Real.log_pow _ _

theorem exists_of_nnreal_lem_2 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → aux_sym_2427}
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {D R o ε : ℝ} (hq : q = q')
    (s : AuxStruct23 w sc h η P q D R o ε) (p : σ → ℕ → ℝ → ℝ≥0) :
    ∃ s' : AuxStruct23 w sc h η P q' D R o ε, ∀ lo U δ : ℝ, aux_sym_7357.AuxNs6750 sc p s.y lo U δ → aux_sym_7357.AuxNs6750 sc p s'.y lo U δ := by
  subst hq
  exact ⟨s, fun _ _ _ hA => hA⟩

theorem aux_le_lem_7761 (P : aux_sym_2427) {η : ℝ} (hη : 0 < η) (m : ℕ) (k₀ k₁ : ℤ) : 0 ≤ P.wt η m k₀ k₁ := by
  unfold aux_sym_2427.wt
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (NNReal.coe_nonneg _) ?_
  rw [sub_nonneg, Real.exp_le_exp]
  nlinarith

theorem of_nnreal_lem_13 {η : ℝ} (hη : 0 < η) {m : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ} {A : ℝ≥0} (hA : A ≤ 1)
    (h_step_3053 : AuxNs6111 η f) (hf : ∀ ℓ k, f ℓ k ≤ m) (α : Λ × Fin (m + 1)) :
    (nnrealDef_179 A (auxDef_4878 m f) α).AuxNs149 m 0 (logDef_54 η) := by
  have hs : (α.2 : ℕ) ≤ m := Nat.lt_succ_iff.mp α.2.isLt
  unfold aux_sym_2427.AuxNs149 nnrealDef_179 auxDef_4878 auxDef_13315 aux_sym_2427.aux_decl_583
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' h_step_34372
    dsimp only
    by_cases h1 : j' < f α.1 k + (α.2 : ℕ) - m
    · have h2 : j < f α.1 k + (α.2 : ℕ) - m := lt_of_le_of_lt h_step_34372 h1
      simp [h1, h2]
    · simp [h1]
  · intro j k
    dsimp only
    split_ifs
    · simpa using hA
    · simp
  · intro j k hj
    dsimp only
    have h_step_40333 := hf α.1 k
    have hn : ¬ j < f α.1 k + (α.2 : ℕ) - m := by omega
    simp [hn]
  · intro j k aux_sym_8036
    dsimp only at aux_sym_8036
    have hj : j < f α.1 k + (α.2 : ℕ) - m := by
      by_contra hc
      simp [hc] at aux_sym_8036
    have aux_sym_706 : f α.1 k ≠ 0 := by omega
    obtain ⟨aux_sym_6142, aux_sym_4200⟩ := h_step_3053 α.1 k aux_sym_706
    refine ⟨aux_sym_6142, ?_⟩
    have hl := Real.log_le_log (Real.exp_pos _) aux_sym_4200
    rw [Real.log_exp] at hl
    have hk : ((k : ℝ) + 1) ≤ Real.log 1.8 / η := by rw [le_div_iff₀ hη]; exact hl
    unfold logDef_54
    exact Int.lt_ceil.mpr (by linarith)

theorem of_nnreal_lem_345 {m : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ} (hf : ∀ ℓ k, f ℓ k ≤ m) (A : ℝ≥0)
    (α : Λ × Fin (m + 1)) (h0 : (α.2 : ℕ) = 0) : AuxNs434 (nnrealDef_179 A (auxDef_4878 m f)) α := by
  intro j k
  have h_step_40333 := hf α.1 k
  have hn : ¬ j < f α.1 k + (α.2 : ℕ) - m := by omega
  simp [nnrealDef_179, auxDef_4878, auxDef_13315, aux_sym_2427.aux_decl_583, hn]

end aux_sym_10207.AuxNs5455.MeasureLogNs12
