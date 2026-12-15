import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart30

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
