module
public import Proofs.WittSubspace.Subspace2WittSubspace726

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

def CoreArithmeticStruct420 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (a x : Fin (n + 1) → K), (∀ i, a i ≠ 0) →
    0 ≤ affineHeight a ∧ affineHeight x ≤ affineHeight (fun i => a i * x i) + n * affineHeight a

def coreArithmeticDef_148 (A : ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ := A n d t + n

theorem core_arithmetic_prop_lem_558 {A : ℕ → ℕ → ℕ → ℕ} (hN : IsWittSubspaceLePred118 A) (hC : CoreArithmeticStruct420) (hB : AbsStruct104) :
    IsWittSubspaceLePred214 (coreArithmeticDef_148 A) := by
  intro n d t hn K _ _ hd a x ha hsum h_eq_hyp_8556
  obtain ⟨ha0, hx⟩ := hC K n a x ha
  have key := hN n d t hn K hd (fun i => a i * x i) hsum h_eq_hyp_8556
  obtain ⟨_, hAD⟩ := hB.1 K 0 (fun _ => 0)
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [discrLogAbsDef_12] at hAD; linarith
  have hcast : (coreArithmeticDef_148 A n d t : ℝ) = (A n d t : ℝ) + n := by simp only [coreArithmeticDef_148]; push_cast; ring
  rw [hcast]
  have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ A n d t := Nat.cast_nonneg _
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (A n d t : ℝ) * (1 + Real.log |(discr K : ℝ)|) ≤
      (A n d t : ℝ) * (1 + Real.log |(discr K : ℝ)| + affineHeight a) := mul_le_mul_of_nonneg_left (by linarith) h_ne_zero_hyp_1368
  have h2 : (n : ℝ) * affineHeight a ≤ (n : ℝ) * (1 + Real.log |(discr K : ℝ)| + affineHeight a) :=
    mul_le_mul_of_nonneg_left (by linarith) core_arithmetic_le_lem_1142
  have e1 : ((A n d t : ℝ) + n) * (1 + Real.log |(discr K : ℝ)| + affineHeight a) =
      (A n d t : ℝ) * (1 + Real.log |(discr K : ℝ)| + affineHeight a) + (n : ℝ) * (1 + Real.log |(discr K : ℝ)| + affineHeight a) := by
    ring
  rw [e1]
  linarith

theorem core_arithmetic_eq_lem_16348 (h : IsComputableExistsPred88) (hC : CoreArithmeticStruct420) (hB : AbsStruct104) : IsComputableExistsPred104 := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨fun p => A p + p.1, Primrec.nat_add.to_comp.comp hA Computable.fst,
    core_arithmetic_prop_lem_558 hW hC hB⟩

end Arithmetic2.Roth.Subspace2
