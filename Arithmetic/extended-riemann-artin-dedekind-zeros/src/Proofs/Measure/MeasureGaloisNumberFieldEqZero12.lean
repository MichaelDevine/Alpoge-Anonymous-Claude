module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberFieldEq117
public import Proofs.Measure.MeasureGaloisNumberFieldLe19
public import Proofs.Measure.MeasureGaloisNumberFieldLe162

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_196 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → aux_sym_4209 L) (s : aux_sym_4209 L) (G : Matrix ι ι ℤ)
      (q q' q'' : ι → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] [∀ i, NeZero (q'' i)]
      (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (W : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q' i)) (W' : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q'' i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.AuxNs2627 m (a i) (q i)) → (∀ i, E.AuxNs2627 m s (q i)) → (∀ i, E.AuxNs2627 m (c i) (q' i)) →
      (∀ i, E.AuxNs2627 m (c i) (q'' i)) → (∀ i τ j μ, a i τ j μ ≤ s τ j μ) →
      (∀ i, E.AuxNs2658 m r (E.Z ^ k')⁻¹ (a i)) → E.AuxNs2658 m r (E.Z ^ k')⁻¹ s → (∀ i, E.AuxNs2658 m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.AuxNs421 m r (q i)) → (∀ i, E.AuxNs421 m r (q' i)) → (∀ i, E.AuxNs421 m r (q'' i)) →
      E.auxDef_4480 X → E.auxDef_4480 W → E.auxDef_4480 W' →
      (∀ i, aux_sym_297 (fun ω => E.aux_sym_81 r (W i) ω ≠ E.matrixSumDef_18 G r X i ω) ≤ E.sc.τ / 16) →
      (∀ i, aux_sym_297 (fun ω => E.aux_sym_81 r (W' i) ω ≠ E.matrixSumDef_18 G r X i ω) ≤ E.sc.τ / 16) →
      aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 a q X)) (E.S.aux_sym_27 (E.finsetDef_88 c q' W)) ≤
        aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) q X)) (E.S.aux_sym_27 (E.finsetDef_88 c q'' W')) + (E.Z ^ k)⁻¹ :=
  AuxNs865.matrix_det_eq_zero_lem_15

theorem aux_le_lem_7278 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m r : ℕ) (s : aux_sym_4209 L) (G : Matrix (Option μ) (Option μ) ℤ)
      (q q' : Option μ → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i))
      (W : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q' i)), G = 1 ∨ G = matrixOptionDef_8 μ →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.AuxNs2627 m s (q i)) → (∀ i, E.AuxNs2627 m s (q' i)) → E.AuxNs2658 m r (E.Z ^ k')⁻¹ s →
      (∀ i, E.AuxNs421 m r (q i)) → (∀ i, E.AuxNs421 m r (q' i)) → E.auxDef_4480 X → E.auxDef_4480 W →
      (∀ i, aux_sym_297 (fun ω => E.aux_sym_81 r (W i) ω ≠ E.matrixSumDef_18 G r X i ω) ≤ E.sc.τ / 16) →
      dist (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) q' W)) (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) q X)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, h₁⟩ := dist_card_le_lem_8 (L := L) κ k
  obtain ⟨k₂, c₂, h₂⟩ := AuxNs865.matrix_dist_le_lem (L := L) κ k
  refine ⟨max k₁ k₂, max c₁ c₂, fun E hE μ _ _ m r s G q q' _ _ X W hG hcard hr hfX h_step_44254 h_step_31698 h_step_18188 h_step_12165 h_step_34167 h_step_24634
    hres => ?_⟩
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := by linarith [E.aux_sym_5516]
  have h_step_38527 : ∀ k₀ ≤ max k₁ k₂, E.AuxNs2658 m r (E.Z ^ k₀)⁻¹ s := fun k₀ hk =>
    AuxNs2658.mono le_rfl le_rfl (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_1266 hk)) h_step_31698
  rcases hG with rfl | rfl
  · refine h₁ E (hE.mono (le_max_left _ _)) m r (fun _ => s) q' q W X hcard (fun i => h_step_44254 i) (fun i => hfX i)
      (fun _ => h_step_38527 k₁ (le_max_left _ _)) h_step_12165 h_step_18188 h_step_24634 h_step_34167 fun i => ?_
    have h1 : E.matrixSumDef_18 1 r X i = E.aux_sym_81 r (X i) := by
      funext ω
      simp [matrixSumDef_18, Matrix.one_apply]
    have hτ := E.sc.aux_sym_3445
    have hi := hres i
    rw [h1] at hi
    linarith
  · exact h₂ E (hE.mono (le_max_right _ _)) m r s _ q q' X W rfl hcard hr hfX h_step_44254 (h_step_38527 k₂ (le_max_right _ _))
      h_step_18188 h_step_12165 h_step_34167 h_step_24634 hres

theorem card_sum_le_lem_48 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → aux_sym_4209 L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.AuxNs2627 m (b i) (q i)) → (∀ i, E.AuxNs2627 m (c i) (q i)) → (∀ i, E.AuxNs2658 m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.AuxNs421 m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) → E.auxDef_4480 X →
      aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 b q X)) (E.S.aux_sym_27 (E.finsetDef_88 c q X)) ≤ ∑ i, sumDef_210 m (c i) + (E.Z ^ k)⁻¹ :=
  AuxNs865.card_sum_le_lem_17

end aux_sym_10207.AuxNs3964

end
