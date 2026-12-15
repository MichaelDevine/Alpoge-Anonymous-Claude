import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart30

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20)

namespace CombinatoricsGraphNs226

variable {𝒜 𝒜' : Type} [Fintype 𝒜']

private def shift (F : 𝒜' → 𝒜 → ℤ) (v : 𝒜 ⊕ 𝒜' → ℤ) : 𝒜 ⊕ 𝒜' → ℤ :=
  Sum.elim (fun l => ∑ b, v (.inr b) * F b l) 0

private theorem combinatorics_graph_eq_lem_6 (F : 𝒜' → 𝒜 → ℤ) (v v' : 𝒜 ⊕ 𝒜' → ℤ) :
    shift F (v + v') = shift F v + shift F v' := by
  funext l
  cases l with
  | inl l => simp [shift, add_mul, Finset.sum_add_distrib]
  | inr b => simp [shift]

private theorem abs_eq_zero_lem_152 (F : 𝒜' → 𝒜 → ℤ) (v : 𝒜 ⊕ 𝒜' → ℤ) : shift F (shift F v) = 0 := by
  funext l
  cases l with
  | inl l => simp [shift]
  | inr b => simp [shift]

private theorem combinatorics_graph_eq_lem_462 (F : 𝒜' → 𝒜 → ℤ) : CoreArithmeticEvalNs fun v : 𝒜 ⊕ 𝒜' → ℤ => v + shift F v := by
  refine ⟨fun v v' => ?_, fun u => ⟨u - shift F u, ?_⟩⟩
  · simp only [combinatorics_graph_eq_lem_6]
    abel
  · have h : shift F (u - shift F u) = shift F u := by
      have := combinatorics_graph_eq_lem_6 F (u - shift F u) (shift F u)
      rw [sub_add_cancel, abs_eq_zero_lem_152, add_zero] at this
      exact this.symm
    simp only [h, sub_add_cancel]

private theorem combinatorics_graph_eq_lem_204 (F : 𝒜' → 𝒜 → ℤ) (α : 𝒜 ⊕ 𝒜') :
    DependsOn (fun v => shift F v α) (Set.range Sum.inl)ᶜ := by
  intro v v' core_arithmetic_eq_lem_15176
  cases α with
  | inl l =>
    simp only [shift, Sum.elim_inl]
    exact Finset.sum_congr rfl fun b _ => by rw [core_arithmetic_eq_lem_15176 (.inr b) (by simp)]
  | inr b => rfl

private theorem combinatorics_graph_eq_zero_lem_190 (F : 𝒜' → 𝒜 → ℤ) (v : 𝒜 ⊕ 𝒜' → ℤ) :
    ∀ α ∉ Set.range (Sum.inl : 𝒜 → 𝒜 ⊕ 𝒜'), shift F v α = 0 := by
  intro α hα
  cases α with
  | inl l => exact absurd ⟨l, rfl⟩ hα
  | inr b => rfl

private theorem exp_abs_le_of_card_lem {z : 𝒜 → ℝ} {z' : 𝒜' → ℝ} {x : ℝ} (F : 𝒜' → 𝒜 → ℤ)
    (hF : ∀ b l, |(F b l : ℝ)| * Real.exp (z' b + 2 * x) ≤ Real.exp (z l))
    (hc : (Fintype.card 𝒜' : ℝ) ≤ Real.exp x) (v : 𝒜 ⊕ 𝒜' → ℤ)
    (core_arithmetic_eq_lem_15176 : ∀ β, |(v β : ℝ)| ≤ Real.exp (Sum.elim z z' β)) (α : 𝒜 ⊕ 𝒜') :
    |(shift F v α : ℝ)| ≤ Real.exp (Sum.elim z z' α - x) := by
  cases α with
  | inr b => simpa [shift] using (Real.exp_pos _).le
  | inl l =>
    have h_abs_hyp_36 : ∀ b, |((v (.inr b) * F b l : ℤ) : ℝ)| ≤ Real.exp (z l - 2 * x) := by
      intro b
      have h1 : |(v (.inr b) : ℝ)| ≤ Real.exp (z' b) := by simpa using core_arithmetic_eq_lem_15176 (.inr b)
      rw [Int.cast_mul, abs_mul]
      calc |(v (.inr b) : ℝ)| * |(F b l : ℝ)| ≤ Real.exp (z' b) * |(F b l : ℝ)| := by gcongr
        _ = |(F b l : ℝ)| * Real.exp (z' b + 2 * x) * Real.exp (-(2 * x)) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel_right, mul_comm]
        _ ≤ Real.exp (z l) * Real.exp (-(2 * x)) := by gcongr; exact hF b l
        _ = Real.exp (z l - 2 * x) := by rw [← Real.exp_add, sub_eq_add_neg]
    calc |(shift F v (.inl l) : ℝ)| = |∑ b, ((v (.inr b) * F b l : ℤ) : ℝ)| := by
          simp [shift]
      _ ≤ ∑ b, |((v (.inr b) * F b l : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : 𝒜', Real.exp (z l - 2 * x) := Finset.sum_le_sum fun b _ => h_abs_hyp_36 b
      _ = Fintype.card 𝒜' * Real.exp (z l - 2 * x) := by simp [Finset.card_univ]
      _ ≤ Real.exp x * Real.exp (z l - 2 * x) := by gcongr
      _ = Real.exp (Sum.elim z z' (.inl l) - x) := by
          rw [← Real.exp_add, Sum.elim_inl]
          congr 1
          ring

private theorem combinatorics_graph_eq_of_sum_lem_38 [Fintype 𝒜] {R σ σ' B : Type} [CommRing R] [DecidableEq σ] [DecidableEq σ']
    [Fintype B] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) (top : B → σ) (bot : B → σ') (N : R)
    (F : 𝒜' → 𝒜 → ℤ)
    (hF : ∀ b α, sum_eq_lem_32 w α (F b) = ∑ β, if top β = α then N * w' (bot β) b else 0) :
    IsCoreArithmeticPropPred62 (fun v => v + shift F v) (absDef_190 w w')
      (coreArithmeticDef_198 (Sum.inl ∘ top) (Sum.inr ∘ bot) (fun _ => N) (absDef_190 w w')) := by
  refine ⟨combinatorics_graph_eq_lem_462 F, fun α v => ?_⟩
  cases α with
  | inl a =>
    simp only [sum_eq_lem_32, coreArithmeticDef_198, Fintype.sum_sum_type, absDef_190, Function.comp_apply, Sum.inl.injEq,
      mul_zero, ite_self, Finset.sum_const_zero, add_zero, zero_add, Pi.add_apply, shift,
      Sum.elim_inl, Sum.elim_inr, Int.cast_add, mul_add, Finset.sum_add_distrib]
    simp only [zero_mul, Finset.sum_const_zero, add_zero, add_right_inj]
    simp_rw [← hF]
    simp only [sum_eq_lem_32, Finset.sum_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  | inr a =>
    simp [sum_eq_lem_32, coreArithmeticDef_198, Fintype.sum_sum_type, absDef_190, shift]

private theorem exp_le_lem_32 {A : ConvexMeasureReductionNs} {n : ℕ} {L : CoreArithmeticGeneratorsNs A n} (hL : L.WittSubspaceNs36) :
    (L.N : ℝ) ≤ Real.exp L.x ∧ 2 * L.N * Real.exp (-L.x) ≤ L.π := by
  obtain ⟨-, h_step_hyp_15080, h_eq_hyp_2926, h_le_hyp_7330, -, -⟩ := hL.normDef_24
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.combinatorics_graph_le_lem_2790.1
  have h_le_hyp_15190 : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 :=
    calc (2 : ℝ) ≤ L.U := by linarith
      _ ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
  have hex : Real.exp (-L.x) ≤ Real.exp (n * L.S.artinGaloisDef_1300 - L.x) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) h_le_hyp_7330])
  have h2 : 2 * L.N * Real.exp (-L.x) ≤ L.π :=
    calc 2 * L.N * Real.exp (-L.x) ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.artinGaloisDef_1300 - L.x) := by
          gcongr
      _ ≤ L.π := h_eq_hyp_2926
  refine ⟨?_, h2⟩
  have h1 : (L.N : ℝ) * Real.exp (-L.x) ≤ 1 := by linarith
  calc (L.N : ℝ) = L.N * Real.exp (-L.x) * Real.exp L.x := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp L.x := by gcongr
    _ = Real.exp L.x := one_mul _

end CombinatoricsGraphNs226

open CombinatoricsGraphNs226 in
theorem combinatorics_graph_eq_lem_5252 : IsCoreArithmeticEqPred766 := by
  intro hB A n L hL 𝒜 σ _ _ _ _ 𝒜' σ' B _ _ _ _ _ z z' w w' top bot Y hcard hF Z IsConvexMeasureExistsPred82
  obtain ⟨h_abs_le_hyp_118, h_step_hyp_15558⟩ := exp_le_lem_32 hL
  have hc : (Fintype.card 𝒜' : ℝ) ≤ Real.exp L.x :=
    (Nat.cast_le.2 ((Nat.le_add_left _ _).trans hcard)).trans h_abs_le_hyp_118
  have hoff : 2 * (Fintype.card (𝒜 ⊕ 𝒜') : ℝ) * Real.exp (-L.x) ≤ L.π := by
    refine le_trans ?_ h_step_hyp_15558
    rw [Fintype.card_sum]
    gcongr
  have key : ∀ N : ℤ, ∃ g : SchemesCurvesNs400, |(N : ℝ)| ≤ Real.exp Y → ∃ φ, MatrixLinearNs2764 (convexMeasureDef_90 g Z) (matrix_linear_exists_lem_20 φ Z) L.π ∧
      IsCoreArithmeticPropPred62 φ (absDef_190 w w')
        (coreArithmeticDef_198 (Sum.inl ∘ top) (Sum.inr ∘ bot) (fun _ => (N : A.CoreArithmeticNs16)) (absDef_190 w w')) := by
    intro N
    by_cases hN : |(N : ℝ)| ≤ Real.exp Y
    · choose F h_finite_hyp_214 h_step_hyp_10708 using hF N hN
      obtain ⟨g, hg⟩ := (hB Z (Sum.elim z z') L.x IsConvexMeasureExistsPred82).2 (Set.range Sum.inl) (shift F)
        (combinatorics_graph_eq_lem_204 F) (combinatorics_graph_eq_zero_lem_190 F) (exp_abs_le_of_card_lem F h_finite_hyp_214 hc)
      exact ⟨g, fun _ => ⟨_, le_trans hg hoff, combinatorics_graph_eq_of_sum_lem_38 w w' top bot _ F h_step_hyp_10708⟩⟩
    · exact ⟨1, fun h => absurd h hN⟩
  choose g hg using key
  exact ⟨g, hg⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
