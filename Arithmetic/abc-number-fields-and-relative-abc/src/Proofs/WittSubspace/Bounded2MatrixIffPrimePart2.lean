import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart36
import Proofs.MatrixLinear.Bounded2WittMatrixMatrixNePart2
import Proofs.CoreArithmetic.PolynomialRingsNs34CoreArithmeticEqPart7
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEq

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights
open Arithmetic2.E (convexMeasureDef_52 IsZmodZmodExistsPred4)

private theorem matrix_iff_of_prime_lem {p : ℕ} [Fact p.Prime] [NeZero p] {B σ : Type}
    (w : Matrix σ B (WittSubspaceNs46 p)) (c : σ → WittSubspaceNs46 p) (hc : ∀ α, IsUnit (c α)) :
    IsFrame (Matrix.of fun α l => c α * w α l) ↔ IsFrame w := by
  let v : σ → (MatrixLinearNs370.AlgClosureLoc6 p)ˣ := fun α => ((hc α).map WittVector.constantCoeff).unit
  constructor
  · intro h
    have h' := h.units_smul fun α => (v α)⁻¹
    unfold IsFrame
    convert h' using 1
    funext α l
    have h0 : (c α).coeff 0 ≠ 0 := ((hc α).map WittVector.constantCoeff).ne_zero
    simp [v, WittVector.mul_coeff_zero, Units.smul_def, inv_mul_cancel_left₀ h0]
  · intro h
    have h' := h.units_smul v
    unfold IsFrame
    convert h' using 1
    funext α l
    simp [v, WittVector.mul_coeff_zero, Units.smul_def]

variable {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n) (P : A.CoreArithmeticInjNs2) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ]

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] in
private theorem witt_subspace_iff_lem_100 (w : σ → 𝒜 → A.CoreArithmeticNs16) (u : σ → A.CoreArithmeticNs16)
    (hu : ∀ α, IsUnit (P.2 (u α))) : ConvexMeasureNs2250 P (coreArithmeticDef_556 u w) ↔ ConvexMeasureNs2250 P w := by
  have h := matrix_iff_of_prime_lem (Matrix.of fun α l => P.2 (w α l)) (fun α => P.2 (u α)) hu
  simpa [ConvexMeasureNs2250, coreArithmeticDef_556, map_mul] using h

omit [DecidableEq σ] in
private theorem witt_subspace_iff_lem_40 (hP : P ∈ S.W) (Z : 𝒜 → convexMeasureDef_52) (w : σ → 𝒜 → A.CoreArithmeticNs16) (u : σ → A.CoreArithmeticNs16)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (hu : ∀ α, IsUnit (P.2 (u α))) :
    S.AbelianHeightsLogDerivNs P Z (coreArithmeticDef_556 u w) a y e p ↔ S.AbelianHeightsLogDerivNs P Z w a y e p := by
  have matrix_linear_exists_lem_288 : ConvexMeasureNs2250 P w → ∀ E : ConvexMeasureNs1482 A n P 𝒜, IsZmodZmodExistsPred4 ((P.1 : ℕ) ^ n) Z E p →
      S.IsConvexMeasureExistsPred2 (coreArithmeticDef_556 u w) a P E = S.IsConvexMeasureExistsPred2 w a P E := by
    intro hw E hE
    have h := (S.cont P hP).IsAbsExistsPred204.unit E (Matrix.of fun α l => P.2 (w α l)) a (fun α => P.2 (u α))
      hE.1 hw hu
    simpa [CoreArithmeticNs106.IsConvexMeasureExistsPred2, coreArithmeticDef_556, map_mul] using h
  rw [CoreArithmeticNs106.AbelianHeightsLogDerivNs, CoreArithmeticNs106.AbelianHeightsLogDerivNs, witt_subspace_iff_lem_100 P w u hu]
  refine ⟨fun ⟨hw, h⟩ => ⟨hw, fun E hE => ?_⟩, fun ⟨hw, h⟩ => ⟨hw, fun E hE => ?_⟩⟩
  · rw [← matrix_linear_exists_lem_288 hw E hE]
    exact h E hE
  · rw [matrix_linear_exists_lem_288 hw E hE]
    exact h E hE

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] in
private theorem coeff_eq_lem_824 (w : σ → 𝒜 → A.CoreArithmeticNs16) (c : A.CoreArithmeticNs16) (α γ β : σ) (l : 𝒜) :
    (P.2 (coreArithmeticDef_198 (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w β l)).coeff 0 =
      (P.2 (w β l)).coeff 0 + if α = β then (P.2 c).coeff 0 * (P.2 (w γ l)).coeff 0 else 0 := by
  simp only [coreArithmeticDef_198, Finset.univ_unique, Finset.sum_singleton]
  split_ifs <;> simp [WittVector.add_coeff_zero, WittVector.mul_coeff_zero]

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] in
private theorem witt_subspace_prop_lem_896 [Finite σ] (w : σ → 𝒜 → A.CoreArithmeticNs16) (c : A.CoreArithmeticNs16) {α γ : σ} (hαγ : α ≠ γ)
    (hw : ConvexMeasureNs2250 P w) : ConvexMeasureNs2250 P (coreArithmeticDef_198 (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w) := by
  have := Fintype.ofFinite σ
  rw [ConvexMeasureNs2250, IsFrame, Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  set t := g α * (P.2 c).coeff 0
  have h0 := hw (g + Pi.single γ t) (by
    funext l
    have := congrFun hg l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, coeff_eq_lem_824,
      Pi.zero_apply] at this ⊢
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at ⊢
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] at this
    linear_combination this)
  have hα : g α = 0 := by simpa [Pi.single_apply, hαγ] using h0 α
  have hγ : g γ = 0 := by simpa [t, hα] using h0 γ
  intro β
  by_cases hβ : β = γ
  · rw [hβ, hγ]
  · simpa [Pi.single_apply, hβ] using h0 β

private theorem witt_subspace_eq_lem_992 (hPK : WittSubspaceNs398) (hP : P ∈ S.W) (Z : 𝒜 → convexMeasureDef_52) (w : σ → 𝒜 → A.CoreArithmeticNs16)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (α γ : σ) (h : S.AbelianHeightsLogDerivNs P Z w a y e p) :
    S.AbelianHeightsLogDerivNs P Z (fun β => w (Equiv.swap α γ β)) (fun q => a (Equiv.swap α γ q.1, q.2)) y e p := by
  obtain ⟨hw, h⟩ := h
  refine ⟨hw.comp _ (Equiv.swap α γ).injective, fun E hE => ?_⟩
  have hs := ((hPK S P w E hP hw hE.1).sub (Equiv.swap α γ) a (fun q => a (Equiv.swap α γ q.1, q.2))
    (Equiv.swap α γ).injective (fun _ _ => rfl)
    (fun x hx => (hx ((Equiv.swap α γ).surjective x.1)).elim)).2
  have h' := h E hE
  rwa [hs] at h'

private theorem witt_subspace_eq_lem_1274 (hPK : WittSubspaceNs398) (hP : P ∈ S.W) (Z : 𝒜 → convexMeasureDef_52) (w : σ → 𝒜 → A.CoreArithmeticNs16)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (c : A.CoreArithmeticNs16) {α γ : σ} (hαγ : α ≠ γ)
    (h_step_hyp_24042 : ∀ l, core_arithmetic_eq_of_matrix_lem_476 (fun j => a (α, j)) l ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => a (γ, j)) l)
    (h : S.AbelianHeightsLogDerivNs P Z w a y e p) :
    S.AbelianHeightsLogDerivNs P Z (coreArithmeticDef_198 (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w) a y e p := by
  obtain ⟨hw, h⟩ := h
  refine ⟨witt_subspace_prop_lem_896 P w c hαγ hw, fun E hE => ?_⟩
  rw [((hPK S P w E hP hw hE.1).wittSubspaceDef_454 _ _ (fun _ => c) ⟨fun _ _ _ => rfl, fun _ _ => hαγ⟩).2 a
    fun _ => Or.inr h_step_hyp_24042]
  exact h E hE

theorem witt_subspace_eq_lem_1416 : IsCoreArithmeticEqPred686 := by
  intro hPK h_mem_hyp_940 A n S P 𝒜 σ _ _ _ _ Z w o y e p hP ho
  refine ⟨fun u hu => witt_subspace_iff_lem_40 S P hP Z w u _ y e p hu, ?_⟩
  intro α γ N v M hαγ h_ne_hyp_318 hM h_det_hyp_42 h
  have h_step_hyp_38658 : IsUnit ((N : WittSubspaceNs46 P.1) * v) := by
    rw [← Int.cast_mul, hM]
    exact h_det_hyp_42
  have hN : IsUnit (P.2 (-(N : A.CoreArithmeticNs16))) := by
    rw [map_neg, map_intCast]
    exact (isUnit_of_mul_isUnit_left h_step_hyp_38658).neg
  have core_arithmetic_eq_lem_15176 : IsUnit (P.2 (v : A.CoreArithmeticNs16)) := by
    rw [map_intCast]
    exact isUnit_of_mul_isUnit_right h_step_hyp_38658
  have h_step_hyp_24042 : ∀ l, core_arithmetic_eq_of_matrix_lem_476 (fun j => coreArithmeticDef_992 (n := n) (o ∘ Equiv.swap α γ) (α, j)) l ≤
      core_arithmetic_eq_of_matrix_lem_476 (fun j => coreArithmeticDef_992 (n := n) (o ∘ Equiv.swap α γ) (γ, j)) l := by
    intro l
    have h3 := (h_mem_hyp_940 S (o ∘ Equiv.swap α γ) fun β => ho _).2.2.1
    rw [h3, h3]
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 h_ne_hyp_318) h2
    · exact zero_le
    · exact le_rfl
  have h2 := witt_subspace_eq_lem_992 S P hPK hP Z _ _ y e p α γ h
  have h3 := (witt_subspace_iff_lem_40 S P hP Z _ (Function.update 1 α (-(N : A.CoreArithmeticNs16)))
    (coreArithmeticDef_992 (o ∘ Equiv.swap α γ)) y e p fun β => by
      by_cases hβ : β = α
      · simpa [hβ] using hN
      · simp [hβ]).2 h2
  have h4 := witt_subspace_eq_lem_1274 S P hPK hP Z _ _ y e p 1 hαγ h_step_hyp_24042 h3
  have h5 := (witt_subspace_iff_lem_40 S P hP Z _ (Function.update 1 γ (v : A.CoreArithmeticNs16))
    (coreArithmeticDef_992 (o ∘ Equiv.swap α γ)) y e p fun β => by
      by_cases hβ : β = γ
      · simpa [hβ] using core_arithmetic_eq_lem_15176
      · simp [hβ]).2 h4
  convert h5 using 2
  have h_mem_hyp_2116 : ((M : ℤ) : A.CoreArithmeticNs16) = N * v := by
    rw [← hM, Int.cast_mul]
  funext β l
  simp only [coreArithmeticDef_198, coreArithmeticDef_556, Finset.univ_unique, Finset.sum_singleton]
  by_cases hβα : β = α
  · subst hβα
    simp [hαγ, hαγ.symm, Equiv.swap_apply_left, Equiv.swap_apply_right]
  · by_cases h_ne_hyp_96 : β = γ
    · subst h_ne_hyp_96
      simp [hαγ, hβα, Equiv.swap_apply_right, h_mem_hyp_2116]
      ring
    · simp [hβα, h_ne_hyp_96, Ne.symm hβα, Ne.symm h_ne_hyp_96, Equiv.swap_apply_of_ne_of_ne hβα h_ne_hyp_96]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

section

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

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 CoreArithmeticNs176

namespace CoreArithmeticNs2100
variable {A : ConvexMeasureReductionNs} {n : ℕ} {L : CoreArithmeticGeneratorsNs A n}
theorem matrix_linear_le_lem_2140 (h : L.WittSubspaceNs36) : L.U ^ 13 * L.ρ ≤ L.S.CombinatoricsGraphNs470 ∧ (L.U : ℝ) ^ 45 * L.top ≤ L.S.AbelianHeightsNs490 ∧
    16 * L.J ≤ L.μ₁ ∧
    (((L.U ^ 13 : ℕ) : ℝ) + 1) * logDef_2 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) +
        (((L.U ^ 13 : ℕ) : ℝ) * L.ρ) ^ 2 * finrankLogDef_6 A.F ≤
      (L.U ^ 13 : ℕ) * L.h ∧
    ∃ a : ℝ, ((L.U ^ 13).factorial : ℝ) ≤ Real.exp a ∧ a + L.x ≤ (L.U : ℝ) ^ 15 * L.x ∧
        L.S.κ * (a + L.x) ≤ L.IsLogPrimeEqPred / 2 := by
  have un := CombinatoricsGraphNs724.matrix_linear_le_lem_2140 h
  obtain ⟨h0, -, hT, -⟩ := un.height
  obtain ⟨-, -, ex, x1, h_le_hyp_14828⟩ := un.range
  obtain ⟨⟨u, -, -⟩, ⟨lam, -, k₂⟩, ⟨low, -⟩, coreArithmeticDef_2634, ⟨-, -, l₃, -⟩, -, ⟨sz, -, H1, -⟩,
      ⟨-, dl, AbelianHeightsNs490, -⟩, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have PolynomialRingsNs994 : (1 : ℝ) ≤ L.U := by linarith
  have w : ∀ {i j : ℕ} {t : ℝ}, 0 ≤ t → i < j → 100 * ((L.U : ℝ) ^ i * t) ≤ (L.U : ℝ) ^ j * t :=
      fun t0 hij =>
    (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right U (by positivity)).trans
      ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ PolynomialRingsNs994 hij))) t0)
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ PolynomialRingsNs994
  have ConvexMeasureNs1344 : 1 ≤ L.J := x1.trans h_le_hyp_14828
  have sum_eq_lem_1224 : (1 : ℝ) ≤ L.S.lam := (one 30).trans lam
  have polynomial_rings_eq_lem_3886 : L.U ^ 13 * L.ρ ≤ L.S.CombinatoricsGraphNs470 :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by norm_num))).trans low
  refine ⟨polynomial_rings_eq_lem_3886, le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ PolynomialRingsNs994 (by norm_num))
      (h0.trans hT)) AbelianHeightsNs490, ?_, ?_,
    (L.U : ℝ) ^ 13 * L.x, ?_, ?_, ?_⟩
  · linarith [w (zero_le_one.trans ConvexMeasureNs1344) (show 0 < 15 by norm_num),
      mul_le_mul_of_nonneg_left (le_self_pow₀ ConvexMeasureNs1344 two_ne_zero) (zero_le_one.trans (one 15))]
  · have h_le_hyp_4760 : (L.U : ℝ) ^ 13 * L.ρ ≤ L.S.CombinatoricsGraphNs470 := by exact_mod_cast polynomial_rings_eq_lem_3886
    have matrix_linear_mem_of_mvpoly_poly_lem_134 : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam :=      one_le_mul_of_one_le_of_one_le (one 9) sum_eq_lem_1224
    have h_step_hyp_18308 : (1 : ℝ) ≤ L.ρ := matrix_linear_mem_of_mvpoly_poly_lem_134.trans (Nat.le_ceil _)
    have matrix_linear_eq_zero_lem_828 : (L.ρ : ℝ) ≤ 2 * ((L.U : ℝ) ^ 9 * L.S.lam) :=
        (Nat.ceil_lt_add_one (by linarith)).le.trans         (by linarith)
    have ArtinGaloisNs1956 : (1 : ℝ) ≤ L.S.CombinatoricsGraphNs470 := by exact_mod_cast L.S.one_le
    have c0 := L.S.witt_subspace_eq_of_mvpoly_poly_lem_350.nonneg
    have term : ∀ {a : ℝ}, a ≤ 2 * ((L.U : ℝ) ^ 26 * L.S.CombinatoricsGraphNs470) →
        L.S.c₀ * ((L.U : ℝ) ^ 13 * L.ρ) ^ 2 * a ≤
        2 * ((L.U : ℝ) ^ 26 * (L.S.c₀ * (L.S.CombinatoricsGraphNs470 : ℝ) ^ 3)) := fun ha =>
      ((mul_le_mul_of_nonneg_left ha (by positivity)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) h_le_hyp_4760 2) c0) (by positivity))).trans_eq (by ring)
    have t₁ := term (a := (L.U : ℝ) ^ 13 * Real.log (2 * (L.U : ℝ) ^ 13))
        ((mul_le_mul_of_nonneg_left
      (Real.log_le_self (by positivity)) (by positivity)).trans (by
        linarith [le_mul_of_one_le_right (show 0 ≤ (L.U : ℝ) ^ 26 by positivity) ArtinGaloisNs1956]))
    have t₂ := term (a := Real.log (2 * (L.U : ℝ) ^ 13 * L.ρ))
        ((Real.log_le_self (by positivity)).trans (by
      linarith [le_mul_of_one_le_left (zero_le_one.trans ArtinGaloisNs1956) (one 26)]))
    have t₃ := w (show 0 ≤ L.S.c₀ * (L.S.CombinatoricsGraphNs470 : ℝ) ^ 3 by positivity) (show 26 < 60 by norm_num)
    have matrix_eq_zero_lem_168 : L.J ≤ L.h := by
      rw [CoreArithmeticGeneratorsNs.h, le_div_iff₀ (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right (((pow_le_pow_right₀ PolynomialRingsNs994 (show 3 ≤ 30 by norm_num)).trans
          lam).trans
        (le_self_pow₀ sum_eq_lem_1224 two_ne_zero)) (by linarith)
    have err : logDef_2 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤ L.h / 4 := by
      rw [logDef_2]
      push_cast
      linarith
    have b₂ : L.H ≤ L.J / (8 * (L.U : ℝ) ^ 34) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [w (zero_le_one.trans H1) (show 34 < 36 by norm_num),
          mul_nonneg (zero_le_one.trans (one 36))
        (zero_le_one.trans x1), mul_nonneg (zero_le_one.trans (one 34)) (zero_le_one.trans H1)]
    have t₄ : ((L.U : ℝ) ^ 13 * L.ρ) ^ 2 * finrankLogDef_6 A.F ≤ (L.U : ℝ) ^ 13 * L.h / 2 := by
      refine ((mul_le_mul_of_nonneg_left (dl.trans b₂) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left matrix_linear_eq_zero_lem_828 (by positivity)) 2)
            (by positivity))).trans_eq ?_
      rw [CoreArithmeticGeneratorsNs.h]
      field_simp
      ring
    push_cast
    linarith [mul_le_mul_of_nonneg_left err (show 0 ≤ (L.U : ℝ) ^ 13 + 1 by positivity),
        le_mul_of_one_le_left h0 (one 13)]
  · rw [← Nat.cast_pow, Real.exp_nat_mul]
    exact le_trans (by exact_mod_cast Nat.factorial_le_pow _)
        (pow_le_pow_left₀ (by positivity) ex _)
  · linarith [w (zero_le_one.trans x1) (show 13 < 15 by norm_num),
        le_mul_of_one_le_left (zero_le_one.trans x1) (one 13)]
  · have a : (L.U : ℝ) ^ 13 * L.x + L.x ≤ L.J / L.U := by
      rw [le_div_iff₀ (by positivity)]
      have b := w (zero_le_one.trans x1) (show 1 < 36 by norm_num)
      rw [pow_one] at b
      linarith [w (zero_le_one.trans x1) (show 14 < 36 by norm_num),
        mul_nonneg (zero_le_one.trans (one 36)) (zero_le_one.trans H1)]
    exact (mul_le_mul (show _ ≤ (L.S.lam : ℝ) ^ 2 / 2 by linarith [sq_nonneg (L.S.lam : ℝ)]) a
        (by positivity)
      (by positivity)).trans_eq (by rw [CoreArithmeticGeneratorsNs.IsLogPrimeEqPred]; ring)
end CoreArithmeticNs2100

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 CoreArithmeticNs176

theorem combinatorics_graph_eq_lem_2052 : IsCoreArithmeticEqPred2344 := by
  intro A q ι _ y y' h u g c m G r δ a b law hr hu sum_ne_zero_of_abs_lem close prop_fld_1612
  have hm : PlacedTensorLiouville.mass_2 (A.M.Sub Unit) = 1 := A.mass_2
  have abelianHeightsDef_526 : 0 ≤ r := hr ▸ convex_measure_eq_zero_lem_728 _
  have smul : ∀ (t : ℝ≥0) (x : A.M.F) n, (A.mvpoly_poly_coeff_ne_zero_lem q).b (t • x) n = t * (A.mvpoly_poly_coeff_ne_zero_lem q).b x n :=
      fun t x n => by
    rw [← (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_1024 t 0, FilteredRingGrading.convex_measure_eq_lem_2798]
  have IsSumZmodLePred8 : ∀ (x x' : A.M.F) (e : ℝ), dist x x' ≤ e →
      |(A.mvpoly_poly_coeff_ne_zero_lem q).b x ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • y)) - (A.mvpoly_poly_coeff_ne_zero_lem q).b x' ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • y))| ≤
          e * (m * r) := fun x x' e he => by
    have := ((A.mvpoly_poly_coeff_ne_zero_lem q).abs_eq_zero_lem_218 x x').2.2.2.2 _ Chain2.o
        ((A.mvpoly_poly_coeff_ne_zero_lem q).abs_eq_zero_lem_218 ((m : ℝ≥0) • y) x).2.1 (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_zero_lem_570
    rw [(A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_zero_lem_268, (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_zero_lem_268, sub_zero, sub_zero, (A.mvpoly_poly_coeff_ne_zero_lem q).abs_eq_zero_lem_38, FilteredRingGrading.abs_eq_lem_792, convex_measure_eq_lem_6884,
        hr] at this
    exact this.trans (mul_le_mul_of_nonneg_right ((FilteredRingGrading.abs_le_lem_1176 hm _ _).trans he)
        (by positivity))
  have label : ∀ i, c i * (m * (r ^ 2 - δ * r)) - a * (m * r) ≤
      (A.mvpoly_poly_coeff_ne_zero_lem q).b (u i) ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • y)) := fun i => by
    have norm : norm_integral_eq_of_measurable_lem (g i • y).matrix_linear_eq_lem_3254 = r := by
      rw [← hr, ← (A.mvpoly_poly_coeff_ne_zero_lem q).abs_eq_zero_lem_38, ← (A.mvpoly_poly_coeff_ne_zero_lem q).abs_eq_zero_lem_38, show (A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 (g i • y) =
          g i • (A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 y from
        (A.convex_measure_eq_lem_3856 q (g i) y y Chain2.o).1, ← _root_.dist_smul (g i) ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 y),
            (A.witt_subspace_eq_lem_2598 q (g i) Chain2.o).2]
    have own := ((A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_zero_lem_526 (g i • y) ((m : ℝ≥0) • g i • y)).1
    have IsSumEqZeroPred6 := (abs_le.1 (E.PolynomialRingsNs34.abs_le_lem_1416 (A.mvpoly_poly_coeff_ne_zero_lem q) (g i • y) ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • y))
      ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • g i • y)))).1
    rw [FilteredRingGrading.abs_eq_lem_792, convex_measure_eq_lem_5064, convex_measure_eq_zero_lem_266, norm, NNReal.coe_natCast] at own
    rw [norm] at IsSumEqZeroPred6
    have low : m * (r ^ 2 - δ * r) ≤ (A.mvpoly_poly_coeff_ne_zero_lem q).b (g i • y) ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • y)) := by
      linarith [mul_le_mul_of_nonneg_left (sum_ne_zero_of_abs_lem i) abelianHeightsDef_526]
    have := (abs_le.1 (IsSumZmodLePred8 _ _ _ (hu i))).1
    rw [smul] at this
    linarith [mul_le_mul_of_nonneg_left low (c i).coe_nonneg]
  have IsConvexMeasureExistsPred58 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => label i
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← NNReal.coe_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at IsConvexMeasureExistsPred58
  have fibre := (abs_le.1 (IsSumZmodLePred8 _ _ _ close)).2
  rw [smul] at fibre
  have diff : (A.mvpoly_poly_coeff_ne_zero_lem q).b h ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • y)) - ∑ i,
      (A.mvpoly_poly_coeff_ne_zero_lem q).b (u i) ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • y)) ≤
      m * ((∑ i, c i : ℝ≥0) * (b - r ^ 2 + 2 * δ * r) + Fintype.card ι * a * r) := by
    linarith [mul_le_mul_of_nonneg_left prop_fld_1612 (∑ i, c i).coe_nonneg]
  simp only [ConvexMeasureReductionNs.logPrimeDef_12, Finset.sum_sub_distrib, ← Finset.mul_sum] at law
  linarith [mul_le_mul_of_nonneg_left diff (Real.log_natCast_nonneg q)]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end
