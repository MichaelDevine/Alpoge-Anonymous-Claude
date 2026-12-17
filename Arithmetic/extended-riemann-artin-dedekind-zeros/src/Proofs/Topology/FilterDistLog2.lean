module

public import Proofs.Measure.MeasureFilterNnreal11
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureFilterNnrealMem2
public import Proofs.ZMod.ZmodLogSqrtLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base.FilterDistNs2

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

section Classes

variable {Γ β : Type} [Fintype Γ]

def finsetDef_308 (f : Γ → β) (x : Γ) : Finset Γ :=
  @Finset.filter Γ (fun y => f y = f x) (fun _ => Classical.propDecidable _) Finset.univ

theorem aux_iff_lem_426 (f : Γ → β) (a b : Γ) : finsetDef_308 f a = finsetDef_308 f b ↔ f a = f b := by
  constructor
  · intro h
    have ha : a ∈ finsetDef_308 f a := by simp [finsetDef_308]
    rw [h] at ha
    simpa [finsetDef_308] using ha
  · intro h
    ext y
    simp [finsetDef_308, h]

end Classes

variable {w : aux_sym_9833.AuxNs1686}

theorem aux_eq_lem_11646 {Γ β : Type} [Fintype Γ] (f : Γ → β) (X : aux_sym_1797 → Γ) :
    aux_sym_9505 w.A.toAuxStruct53 (fun o => finsetDef_308 f (X o)) = aux_sym_9505 w.A.toAuxStruct53 (fun o => f (X o)) := by
  have hk : Setoid.ker (fun o => finsetDef_308 f (X o)) = Setoid.ker (fun o => f (X o)) :=
    Setoid.ext fun a b => aux_iff_lem_426 f (X a) (X b)
  unfold aux_sym_9505
  rw [hk]

theorem le_of_finset_lem_146 {Y : Type} [MetricSpace Y] [aux_sym_10020 Y] [AuxNs355 Y] {κ : Type} (s : Finset κ)
    (u : κ → Y) : aux_sym_2804 (aux_sym_4518 s u) ≤ ∑ i ∈ s, aux_sym_2804 (u i) := by
  unfold aux_sym_4518
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (aux_sym_9833.AuxNs1673.aux_le_lem_1798 _ _).trans (add_le_add le_rfl ih)

theorem aux_le_lem_4432 {Θ : Type} {Z : aux_sym_1797 → Θ} (aux_sym_5944 : Loc Z) {σ : ℝ} (hσ : 0 ≤ σ) (hH : H Z ≤ σ ^ 2) :
    aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 Z) ≤ σ := by
  have h2 := aux_eq_lem_12804 (W := w.A.toAuxStruct53) aux_sym_5944
  have h0 : 0 ≤ aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 Z) := by
    show 0 ≤ dist _ _
    exact dist_nonneg
  nlinarith

section AuxNs4757

variable {Γ Φ : Type} [Fintype Γ] {m : ℕ}

def finsetDef_168 (v : AuxNs269) (T : Γ → Φ × Fin (m + 1) → ℤ) (i : ℕ) : Γ → Finset Γ :=
  finsetDef_308 fun x => auxDef_10052 v i (T x)

theorem aux_eq_lem_16397 (v : AuxNs269) {i j : ℕ} (hij : i ≤ j) {x y : Φ × Fin (m + 1) → ℤ}
    (h : auxDef_10052 v j x = auxDef_10052 v j y) : auxDef_10052 v i x = auxDef_10052 v i y := by
  funext p
  exact congrFun h (p.1, ⟨p.2.1, le_trans p.2.2 hij⟩)

theorem aux_lem_7732 (v : AuxNs269) (T : Γ → Φ × Fin (m + 1) → ℤ) (i : ℕ) {X : aux_sym_1797 → Γ} (hX : Loc X) :
    Loc fun o => finsetDef_168 v T i (X o) := by
  obtain ⟨I, hI⟩ := hX
  refine ⟨I, fun x y hxy => ?_⟩
  show finsetDef_168 v T i (X x) = finsetDef_168 v T i (X y)
  rw [hI hxy]

theorem le_of_log_card_lem_2 (v : AuxNs269) (T : Γ → Φ × Fin (m + 1) → ℤ) (i : ℕ) {σ : ℝ}
    (hH : Real.log (Fintype.card Γ) ≤ σ ^ 2) (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) :
    H (fun o => finsetDef_168 v T i (X o)) ≤ σ ^ 2 := by
  have h1 : H (fun o => finsetDef_168 v T i (X o)) ≤ H X :=
    aux_le_lem_9674 hX.1 fun ω ω' h => by simp only [h]
  rw [AuxNs2909.H hX] at h1
  exact h1.trans hH

def aux_decl_117 (v : AuxNs269) (T : Γ → Φ × Fin (m + 1) → ℤ) : ℕ → AuxStruct302 w Γ
  | 0 => AuxNs207.aux_sym_256
  | k + 1 => nnreal_aux 1 (finsetDef_168 v T k) (aux_decl_117 v T k)

theorem finset_lem_80 (v : AuxNs269) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) (k : ℕ) :
    (aux_decl_117 (w := w) v T k).Y X =
      aux_sym_4518 (Finset.range k) fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => finsetDef_168 v T i (X o) := by
  obtain ⟨𝒦, h_step_11735, hmem⟩ := aux_sym_10207.aux_sym_86.AuxNs5632.aux_mem_lem_78 (w := w) X hX (finsetDef_168 v T) (by
    intro i j hij a b hab
    simp only [finsetDef_168, aux_iff_lem_426] at hab ⊢
    exact aux_eq_lem_16397 v hij hab)
  induction k with
  | zero =>
    show (0 : w.A.M.F) = _
    rw [Finset.range_zero, aux_sym_4366.aux_sym_8059]
  | succ k ih =>
    rw [aux_sym_4366.finset_eq_lem_73 h_step_11735 (fun i _ => hmem i), ← ih]
    show (aux_decl_117 (w := w) v T k).Y X ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun o => finsetDef_168 v T k (X o)) = _
    rw [one_smul]

theorem finset_lem_47 (v : AuxNs269) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : aux_sym_1797 → Γ) :
    (auxDef_66 (w := w) m v T).Y X =
      aux_sym_4518 (Finset.range m) fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => finsetDef_168 v T i (X o) := by
  show finsetDef_102 (w := w) v T X = _
  unfold finsetDef_102
  congr 1
  funext i
  exact (aux_eq_lem_11646 (w := w) (fun x => auxDef_10052 v i (T x)) X).symm

theorem of_log_card_lem_4 {S S₁ δ σ : ℝ} (hr : AuxStruct74 S S₁ δ) (v : AuxNs269) (T : Γ → Φ × Fin (m + 1) → ℤ)
    (hσ : 1 ≤ σ) (h_step_13932 : σ ≤ S₁) (hH : Real.log (Fintype.card Γ) ≤ σ ^ 2) {a b : ℝ}
    (ha : a = 20 * σ * (1 + Real.log (σ / δ)) + 1) (hb : b = S₁ ^ 6 * Real.log S) (ha0 : 0 ≤ a)
    (aux_sym_989 : 0 ≤ b) (k : ℕ) (hk : k * a ≤ S₁) (aux_sym_8713 : k * b ≤ S / 10 ^ 9) :
    AuxNs243 (aux_decl_117 (w := w) v T k) (k * a) (k * b) (k * (3 * δ)) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    intro X _
    exact ⟨0, IsRat.aux_sym_256 w.aux_sym_8186, by simp [aux_decl_117, AuxNs207.aux_sym_256]⟩
  | succ k ih =>
    have hk' : (k : ℝ) * a ≤ S₁ := le_trans (by push_cast at hk ⊢; nlinarith) hk
    have h_step_7325 : (k : ℝ) * b ≤ S / 10 ^ 9 := le_trans (by push_cast at aux_sym_8713 ⊢; nlinarith) aux_sym_8713
    have h1 : ((1 : ℝ≥0) : ℝ) ≤ S₁ := by
      have := hr.fld_2679
      simp only [NNReal.coe_one]
      linarith
    have step := log_of_nnreal_lem_4 hr 1 h1 (finsetDef_168 v T k) hσ h_step_13932 (le_of_log_card_lem_2 v T k hH) hk' h_step_7325 (ih hk' h_step_7325)
    refine aux_lem_32701 step (le_of_eq ?_) (le_of_eq ?_) (le_of_eq ?_)
    · rw [ha]; push_cast; ring
    · rw [hb]; push_cast; ring
    · push_cast; ring

theorem log_card_le_lem_85 : ∃ C : ℝ, 1 ≤ C ∧ ∀ (w : aux_sym_9833.AuxNs1686) {Γ Φ : Type} [Fintype Γ] {m : ℕ} {S S₁ δ : ℝ},
    AuxStruct74 S S₁ δ → ∀ (v : AuxNs269) (T : Γ → Φ × Fin (m + 1) → ℤ) (σ : ℝ), 1 ≤ σ → σ ≤ S₁ →
    Real.log (Fintype.card Γ) ≤ σ ^ 2 →
    C * (m + 1) * σ * (1 + Real.log (σ / δ)) ≤ S₁ →
    C * (m + 1) * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9 →
    AuxNs243 (auxDef_66 (w := w) m v T) (C * (m + 1) * σ * (1 + Real.log (σ / δ)))
            (C * (m + 1) * S₁ ^ 6 * Real.log S) (C * (m + 1) * δ) ∧
      aux_sym_1607 (auxDef_66 (w := w) m v T) ≤ m * σ := by
  refine ⟨21, by norm_num, ?_⟩
  intro w Γ Φ _ m S S₁ δ hr v T σ hσ h_step_13932 hH hR hD
  have hS₁ := hr.fld_2679
  have aux_sym_6035 : 0 < δ := lt_of_lt_of_le (one_div_pos.mpr (by linarith)) hr.fld_1423
  have hL : 0 ≤ Real.log (σ / δ) :=
    Real.log_nonneg ((one_le_div aux_sym_6035).mpr (le_trans hr.fld_2776 hσ))
  have h_step_39578 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.fld_1307])
  have aux_sym_989 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) h_step_39578
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hA : 20 * σ * (1 + Real.log (σ / δ)) + 1 ≤ 21 * σ * (1 + Real.log (σ / δ)) := by nlinarith
  have ha0 : 0 ≤ 20 * σ * (1 + Real.log (σ / δ)) + 1 := by positivity
  have aux_sym_10627 : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ)) + 1) ≤ 21 * (m + 1) * σ * (1 + Real.log (σ / δ)) := by
    have h_step_37854 : 0 ≤ 21 * σ * (1 + Real.log (σ / δ)) := by positivity
    nlinarith
  have hmb : (m : ℝ) * (S₁ ^ 6 * Real.log S) ≤ 21 * (m + 1) * S₁ ^ 6 * Real.log S := by nlinarith
  have hacc := of_log_card_lem_4 (w := w) hr v T hσ h_step_13932 hH rfl rfl ha0 aux_sym_989 m (aux_sym_10627.trans hR) (hmb.trans hD)
  refine ⟨?_, ?_⟩
  · intro X hX
    rw [finset_lem_47, ← finset_lem_80 (w := w) v T X hX m]
    refine aux_lem_32701 hacc aux_sym_10627 hmb ?_ X hX
    nlinarith
  · by_cases hex : ∃ X : aux_sym_1797 → Γ, AuxNs2909 X
    · obtain ⟨X, hX⟩ := hex
      rw [aux_eq_lem_14495 _ X hX, finset_lem_47]
      calc aux_sym_2804 (aux_sym_4518 (Finset.range m) fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => finsetDef_168 v T i (X o))
          ≤ ∑ i ∈ Finset.range m, aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 fun o => finsetDef_168 v T i (X o)) :=
            le_of_finset_lem_146 _ _
        _ ≤ ∑ _i ∈ Finset.range m, σ := Finset.sum_le_sum fun i _ =>
            aux_le_lem_4432 (aux_lem_7732 v T i hX.1) (by linarith) (le_of_log_card_lem_2 v T i hH X hX)
        _ = m * σ := by simp
    · unfold aux_sym_1607
      rw [dif_neg hex]
      exact mul_nonneg hm0 (by linarith)

end AuxNs4757

end aux_sym_10207.Base.FilterDistNs2
