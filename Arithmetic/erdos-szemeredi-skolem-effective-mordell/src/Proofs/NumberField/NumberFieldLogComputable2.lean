module
public import Proofs.NumberField.NumberFieldPlaceFinrank42

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

def numberFieldDef_181 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (a x : Fin (n + 1) → K), (∀ i, a i ≠ 0) →
    0 ≤ aux_decl_372 a ∧ aux_decl_372 x ≤ aux_decl_372 (fun i => a i * x i) + n * aux_decl_372 a

def auxDef_460 (A : ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ := A n d t + n

theorem aux_lem_4562 {A : ℕ → ℕ → ℕ → ℕ} (hN : auxDef_7604 A) (hC : numberFieldDef_181) (hB : numberFieldDef_204) :
    auxDef_14126 (auxDef_460 A) := by
  intro n d t hn K _ _ hd a x ha hsum h_step_48919
  obtain ⟨ha0, hx⟩ := hC K n a x ha
  have key := hN n d t hn K hd (fun i => a i * x i) hsum h_step_48919
  obtain ⟨_, hAD⟩ := hB.1 K 0 (fun _ => 0)
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [logDef_125] at hAD; linarith
  have hcast : (auxDef_460 A n d t : ℝ) = (A n d t : ℝ) + n := by simp only [auxDef_460]; push_cast; ring
  rw [hcast]
  have h_step_37854 : (0 : ℝ) ≤ A n d t := Nat.cast_nonneg _
  have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (A n d t : ℝ) * (1 + Real.log |(discr K : ℝ)|) ≤
      (A n d t : ℝ) * (1 + Real.log |(discr K : ℝ)| + aux_decl_372 a) := mul_le_mul_of_nonneg_left (by linarith) h_step_37854
  have h2 : (n : ℝ) * aux_decl_372 a ≤ (n : ℝ) * (1 + Real.log |(discr K : ℝ)| + aux_decl_372 a) :=
    mul_le_mul_of_nonneg_left (by linarith) aux_sym_1930
  have e1 : ((A n d t : ℝ) + n) * (1 + Real.log |(discr K : ℝ)| + aux_decl_372 a) =
      (A n d t : ℝ) * (1 + Real.log |(discr K : ℝ)| + aux_decl_372 a) + (n : ℝ) * (1 + Real.log |(discr K : ℝ)| + aux_decl_372 a) := by
    ring
  rw [e1]
  linarith

theorem aux_lem_21175 (h : computableDef_71) (hC : numberFieldDef_181) (hB : numberFieldDef_204) : computableDef_90 := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨fun p => A p + p.1, Primrec.nat_add.to_comp.comp hA Computable.fst,
    aux_lem_4562 hW hC hB⟩

end aux_sym_5167.AuxNs191.AuxNs380
