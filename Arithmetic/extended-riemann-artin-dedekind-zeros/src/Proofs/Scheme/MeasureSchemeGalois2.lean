module

public import Proofs.Measure.MeasureGaloisNumberField218

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2764.AuxNs1879
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : AuxNs3964 L}

abbrev Spec (k r : ℕ) : Type := Fin k ⊕ Fin (r - k - 1)

def aux_sym_233 (k r : ℕ) : Option (Spec k r ⊕ Unit) → ℕ
  | none => k
  | some (.inr _) => k + 1
  | some (.inl (.inl i)) => i
  | some (.inl (.inr i)) => k + (i + 2)

def aux_sym_5721 (F : E.AuxNs1635) (k j : ℕ) : aux_sym_1797 → aux_sym_8728 E.w.D (F.S.N j) :=
  if j < k then F.X.X' j else F.X.X j

abbrev aux_sym_8659 (F : E.AuxNs1635) (k : ℕ) : Type :=
  ((i : Fin k) → aux_sym_8728 E.w.D (F.S.N i)) × ((i : Fin (F.S.r - k - 1)) → aux_sym_8728 E.w.D (F.S.N (k + (i + 2))))

def T₀ (F : E.AuxNs1635) (k : ℕ) : aux_sym_1797 → aux_sym_8659 F k :=
  fun ω => ((fun i => F.X.X' i ω), fun i => F.X.X (k + (i + 2)) ω)

def aux_sym_4014 (F : E.AuxNs1635) (k : ℕ) (γ : Spec k F.S.r ⊕ Unit) : ℕ := F.S.N (aux_sym_233 k F.S.r (some γ))

instance h_step_8813 (F : E.AuxNs1635) (k : ℕ) (γ : Spec k F.S.r ⊕ Unit) : NeZero (aux_sym_4014 F k γ) := by
  unfold aux_sym_4014; infer_instance

def aux_sym_5124 (F : E.AuxNs1635) (k : ℕ) (γ : Spec k F.S.r ⊕ Unit) : aux_sym_1797 → aux_sym_8728 E.w.D (aux_sym_4014 F k γ) :=
  aux_sym_5721 F k (aux_sym_233 k F.S.r (some γ))

def aux_sym_212 (F : E.AuxNs1635) (k : ℕ) : Option (Spec k F.S.r ⊕ Unit) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun p => F.e (aux_sym_233 k F.S.r p.1) p.2

def expDef_34 (E : AuxNs3964 L) (i : ℕ) : ℝ := E.g.β * Real.exp ((((i + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η)

theorem aux_le_lem_6615 (F : E.AuxNs1635) {k : ℕ} (hk : k < F.r) (α : Option (Spec k F.S.r ⊕ Unit)) :
    aux_sym_233 k F.S.r α ≤ F.r := by
  have hr := F.r_eq
  rcases α with _ | ((i | i) | u)
  · exact hk.le
  · have := i.isLt; simp only [aux_sym_233]; omega
  · have := i.isLt; simp only [aux_sym_233]; omega
  · simp only [aux_sym_233]; omega

theorem aux_lem_25322 (F : E.AuxNs1635) (k : ℕ) : aux_sym_5721 F k k = F.X.X k := by
  simp [aux_sym_5721]

theorem aux_eq_lem_3474 (F : E.AuxNs1635) (k : ℕ) : aux_sym_5721 F (k + 1) k = F.X.X' k := by
  simp [aux_sym_5721]

theorem eq_of_scheme_lem_450 (F : E.AuxNs1635) (k : ℕ) (γ : Spec k F.S.r ⊕ Unit) :
    aux_sym_5721 F (k + 1) (aux_sym_233 k F.S.r (some γ)) = aux_sym_5721 F k (aux_sym_233 k F.S.r (some γ)) := by
  rcases γ with (i | i) | u
  · have h1 : (i : ℕ) < k := i.isLt
    have h2 : (i : ℕ) < k + 1 := by omega
    simp only [aux_sym_233, aux_sym_5721, h1, h2, if_true]
  · have h1 : ¬ k + ((i : ℕ) + 2) < k := by omega
    have h2 : ¬ k + ((i : ℕ) + 2) < k + 1 := by omega
    simp only [aux_sym_233, aux_sym_5721, h1, h2, if_false]
  · have h1 : ¬ k + 1 < k := by omega
    have h2 : ¬ k + 1 < k + 1 := by omega
    simp only [aux_sym_233, aux_sym_5721, h1, h2, if_false]

theorem aux_eq_lem_3636 (F : E.AuxNs1635) (k : ℕ) : aux_sym_5124 F k (.inr ()) = F.X.X (k + 1) := by
  have h1 : ¬ k + 1 < k := by omega
  simp only [aux_sym_5124, aux_sym_233, aux_sym_5721, h1, if_false] <;> rfl

theorem aux_eq_lem_13603 (F : E.AuxNs1635) (k : ℕ) (i : Fin k) : aux_sym_5124 F k (.inl (.inl i)) = F.X.X' i := by
  have h1 : (i : ℕ) < k := i.isLt
  simp only [aux_sym_5124, aux_sym_233, aux_sym_5721, h1, if_true] <;> rfl

theorem aux_eq_lem_8209 (F : E.AuxNs1635) (k : ℕ) (i : Fin (F.S.r - k - 1)) :
    aux_sym_5124 F k (.inl (.inr i)) = F.X.X (k + ((i : ℕ) + 2)) := by
  have h1 : ¬ k + ((i : ℕ) + 2) < k := by omega
  simp only [aux_sym_5124, aux_sym_233, aux_sym_5721, h1, if_false] <;> rfl

end aux_sym_10207.AuxNs3964.AuxNs2764.AuxNs1879

end
