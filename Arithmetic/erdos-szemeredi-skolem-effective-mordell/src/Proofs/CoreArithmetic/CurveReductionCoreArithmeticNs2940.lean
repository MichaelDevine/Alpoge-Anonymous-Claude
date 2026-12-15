module
public import Proofs.CoreArithmetic.CurveReductionPointCoreArithmeticLt

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction
open Arithmetic2.V.EffectiveForm NumberField

def CoreArithmeticNs2940 (F : Type) [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] (J : ℝ) {α : Type}
    [Fintype α] (e : α → K) (m n : ℕ) (w : K) : Prop :=
  ∃ c : (Fin m → α) → F, (∀ τ, (coreArithmeticDef_1356 F J).size (c τ) ≤ n) ∧ w = ∑ τ, c τ • ∏ l, e (τ l)

namespace CoreArithmeticNs2940

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {α : Type} [Fintype α]
  {e : α → K} {m m' n n' : ℕ} {w w' : K}

theorem mono (h : CoreArithmeticNs2940 F J e m n w) (hn : n ≤ n') : CoreArithmeticNs2940 F J e m n' w := by
  obtain ⟨c, hc, hw⟩ := h
  exact ⟨c, fun τ => (hc τ).trans hn, hw⟩

theorem convexMeasureDef_638 (a : α) : CoreArithmeticNs2940 F J e 1 n (e a) := by
  classical
  refine ⟨fun τ => if τ 0 = a then 1 else 0, fun τ => ?_, ?_⟩
  · dsimp only
    split_ifs <;> simp
  · rw [← (Equiv.funUnique (Fin 1) α).symm.sum_comp]
    simp

theorem polynomialRingsDef_18 {l : α → ℕ} (hl : ∀ a, l a ≤ n) : CoreArithmeticNs2940 F J e 1 n (∑ a, (l a : K) * e a) := by
  refine ⟨fun τ => (l (τ 0) : F), fun τ => ((coreArithmeticDef_1356 F J).abs_le_lem_444 _).trans (hl _), ?_⟩
  rw [← (Equiv.funUnique (Fin 1) α).symm.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

theorem mul (h : CoreArithmeticNs2940 F J e m n w) (h' : CoreArithmeticNs2940 F J e m' n' w') :
    CoreArithmeticNs2940 F J e (m + m') (n + n') (w * w') := by
  obtain ⟨c₁, hc₁, rfl⟩ := h
  obtain ⟨c₂, hc₂, rfl⟩ := h'
  refine ⟨fun τ => c₁ (fun i => τ (Fin.castAdd m' i)) * c₂ (fun i => τ (Fin.natAdd m i)), fun τ =>
    ((coreArithmeticDef_1356 F J).polynomial_rings_eq_lem_6312 _ _).trans (add_le_add (hc₁ _) (hc₂ _)), ?_⟩
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Fin.appendEquiv m m') _ _ fun p => ?_
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.append_left, Fin.append_right, Fin.prod_univ_add]
  rw [smul_mul_smul_comm]

theorem pow (h : CoreArithmeticNs2940 F J e 1 n w) (k : ℕ) : CoreArithmeticNs2940 F J e k (k * n) (w ^ k) := by
  induction k with
  | zero => exact ⟨fun _ => 1, fun _ => by simp, by simp⟩
  | succ k ih =>
    have := ih.mul h
    rw [← pow_succ, ← Nat.succ_mul] at this
    exact this

theorem smul {c : F} (h : CoreArithmeticNs2940 F J e m n w) (hc : (coreArithmeticDef_1356 F J).size c ≤ n') :
    CoreArithmeticNs2940 F J e m (n' + n) (c • w) := by
  obtain ⟨c₀, hc₀, rfl⟩ := h
  refine ⟨fun τ => c * c₀ τ, fun τ => ((coreArithmeticDef_1356 F J).polynomial_rings_eq_lem_6312 _ _).trans (add_le_add hc (hc₀ τ)), ?_⟩
  simp only [Finset.smul_sum, mul_smul]

theorem core_arithmetic_prop_lem_8 {β : Type*} {s : Finset β} {u : β → K} (hu : ∀ a ∈ s, CoreArithmeticNs2940 F J e m n (u a)) :
    CoreArithmeticNs2940 F J e m (s.card * (n + 1)) (∑ a ∈ s, u a) := by
  have key : ∀ a, ∃ c : (Fin m → α) → F, a ∈ s →
      (∀ τ, (coreArithmeticDef_1356 F J).size (c τ) ≤ n) ∧ u a = ∑ τ, c τ • ∏ l, e (τ l) := by
    intro a
    by_cases ha : a ∈ s
    · obtain ⟨c, hc, hw⟩ := hu a ha
      exact ⟨c, fun _ => ⟨hc, hw⟩⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose c hc using key
  refine ⟨fun τ => ∑ a ∈ s, c a τ, fun τ => (coreArithmeticDef_1356 F J).sum_le_lem_816 fun a ha => (hc a ha).1 τ, ?_⟩
  rw [Finset.sum_congr rfl fun a ha => (hc a ha).2, Finset.sum_comm]
  simp only [Finset.sum_smul]

end CoreArithmeticNs2940

end Arithmetic2.CurveReduction
