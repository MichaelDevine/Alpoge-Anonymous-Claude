module
public import Proofs.Measure.MeasureGaloisNumberField143
public import Proofs.Measure.MeasureGaloisNumberFieldLt2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs4475

theorem transfer : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (c : ι → aux_sym_4209 L) (s : aux_sym_4209 L) (G : Matrix ι ι ℤ)
      (q q' h_step_55642 : ι → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] [∀ i, NeZero (h_step_55642 i)]
      (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (W : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q' i)) (D : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (h_step_55642 i))
      (H : ι → aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.AuxNs2627 m s (q i)) → (∀ i, E.AuxNs2627 m s (h_step_55642 i)) → (∀ i, E.AuxNs2627 m (c i) (q' i)) →
      (∀ i, E.AuxNs2627 m (c i) E.top) → E.AuxNs2658 m r (E.Z ^ k')⁻¹ s → (∀ i, E.AuxNs2658 m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.AuxNs421 m r (q i)) → (∀ i, E.AuxNs421 m r (q' i)) → (∀ i, E.AuxNs421 m r (h_step_55642 i)) → (∀ i, E.P ^ r ∣ h_step_55642 i) →
      E.auxDef_4480 X → E.auxDef_4480 W → AuxNs2909 (fun ω => ((fun i => D i ω), (fun i => H i ω))) →
      (∀ i, aux_sym_297 (fun ω => E.aux_sym_81 r (W i) ω ≠ E.matrixSumDef_18 G r X i ω) ≤ E.sc.τ / 16) →
      aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) h_step_55642 D)) (E.S.aux_sym_27 (E.finsetDef_88 c (fun _ => E.top) (aux_sym_1173 E G r D H))) ≤
        aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) q X)) (E.S.aux_sym_27 (E.finsetDef_88 c q' W)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, h_step_14193⟩ := dist_card_le_lem_8 (L := L) κ (k + κ + 2)
  obtain ⟨c₂, h_step_5197⟩ := MeasureGaloisNs191.aux_lem_24384 (L := L) κ
  obtain ⟨c₃, hN⟩ := MeasureGaloisNs191.card_le_lem_270 (L := L) κ
  obtain ⟨c₄, h_step_43374⟩ := MeasureGaloisNs191.matrix_det_le_lem_3 (L := L)
  refine ⟨k', max c₁ (max c₂ (max c₃ c₄)), ?_⟩
  intro E hE ι _ _ m r c s G q q' h_step_55642 _ _ _ X W D H hcard hr h_step_20221 aux_sym_6395 hFs h_step_17867 hFc h_step_32659 hRs h_step_44942 h_step_36126 h_step_51257 h_step_11080
    aux_sym_2075 hX hW h_step_44809 hres
  have h_step_20940 : E.AuxNs149 c₁ := hE.mono (le_max_left _ _)
  have h_step_26162 : E.AuxNs149 c₂ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have h_step_29921 : E.AuxNs149 c₃ := hE.mono (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
  have h_step_27359 : E.AuxNs149 c₄ := hE.mono (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith
  have h_step_32667 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h3 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact_mod_cast (le_trans hr h3).trans (Nat.le_ceil _)
  obtain ⟨AuxStruct54, aux_sym_4554, h_step_30124, h_step_43093⟩ := h_step_5197 E h_step_26162 r q h_step_55642 X D H hcard hr (fun i => (h_step_36126 i).2.1) aux_sym_2075 hX h_step_44809
  rw [h_step_43374 E h_step_27359 m r G s c h_step_55642 D AuxStruct54 H aux_sym_4554 h_step_17867 h_step_32659 aux_sym_6395 h_step_32667 aux_sym_2075 h_step_44809 h_step_30124]
  have h_step_53023 : E.auxDef_4480 AuxStruct54 := aux_sym_4249.aux_sym_1256.AuxNs2909.aux_decl_90 h_step_30124
  have h_step_25441 : E.auxDef_4480 (aux_sym_1173 E G r AuxStruct54 aux_sym_4554) := MeasureGaloisNs191.of_matrix_det_lem_15 E G r AuxStruct54 aux_sym_4554 h_step_32667 aux_sym_2075 aux_sym_6395 h_step_30124
  have h_step_9480 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
  have h1 : dist (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) q X)) (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) h_step_55642 AuxStruct54)) ≤
      (E.Z ^ (k + κ + 2))⁻¹ := by
    refine h_step_14193 E h_step_20940 m r (fun _ => s) q h_step_55642 X AuxStruct54 hcard hFs h_step_17867 (fun _ => hRs) h_step_36126 h_step_11080 hX h_step_53023 ?_
    intro i
    have hp := h_step_43093 i
    have hτ : 0 ≤ E.sc.τ := by
      by_contra h_step_25078
      have hneg := lt_of_not_ge h_step_25078
      have : E.sc.τ / (32 * E.Z ^ κ) < 0 := div_neg_of_neg_of_pos hneg (by positivity)
      linarith [aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_9130 (fun ω => E.aux_sym_81 r (AuxStruct54 i) ω ≠ E.aux_sym_81 r (X i) ω)]
    calc aux_sym_297 (fun o => E.aux_sym_81 r (X i) o ≠ E.aux_sym_81 r (AuxStruct54 i) o)
        = aux_sym_297 (fun ω => E.aux_sym_81 r (AuxStruct54 i) ω ≠ E.aux_sym_81 r (X i) ω) := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_eq_lem_4678 (fun ω => ne_comm)
      _ ≤ E.sc.τ / (32 * E.Z ^ κ) := hp
      _ ≤ E.sc.τ / 8 := div_le_div_of_nonneg_left hτ (by norm_num) (by nlinarith)
  have h2 : dist (E.S.aux_sym_27 (E.finsetDef_88 c q' W)) (E.S.aux_sym_27 (E.finsetDef_88 c (fun _ => E.top) (aux_sym_1173 E G r AuxStruct54 aux_sym_4554))) ≤
      (E.Z ^ (k + κ + 2))⁻¹ := by
    refine h_step_14193 E h_step_20940 m r c q' (fun _ => E.top) W (aux_sym_1173 E G r AuxStruct54 aux_sym_4554) hcard hFc h_step_32659 h_step_44942 h_step_51257
      (fun i => MeasureGaloisNs191.aux_lem_20539 E (h_step_11080 i)) hW h_step_25441 ?_
    intro i
    rw [MeasureGaloisNs191.eq_of_matrix_lem_205 E G r AuxStruct54 aux_sym_4554 h_step_32667 aux_sym_2075 i]
    exact MeasureGaloisNs191.le_of_matrix_card_lem_6 E κ G r X W AuxStruct54 hcard hres h_step_43093 i
  have hn1 : aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) q X)) ≤ E.Z ^ (κ + 1) := hN E h_step_29921 m (fun _ => s) q X hcard hFs hX
  have hn2 : aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 c (fun _ => E.top) (aux_sym_1173 E G r AuxStruct54 aux_sym_4554))) ≤ E.Z ^ (κ + 1) :=
    hN E h_step_29921 m c (fun _ => E.top) (aux_sym_1173 E G r AuxStruct54 aux_sym_4554) hcard h_step_32659 h_step_25441
  have h_step_27897 := MeasureGaloisNs191.dist_le_lem_88 (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) h_step_55642 AuxStruct54))
    (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) q X)) (E.S.aux_sym_27 (E.finsetDef_88 c (fun _ => E.top) (aux_sym_1173 E G r AuxStruct54 aux_sym_4554)))
    (E.S.aux_sym_27 (E.finsetDef_88 c q' W))
  rw [dist_comm] at h1
  rw [dist_comm] at h2
  have aux_sym_1538 := dist_nonneg (x := E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) h_step_55642 AuxStruct54)) (y := E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) q X))
  have aux_sym_5488 := dist_nonneg (x := E.S.aux_sym_27 (E.finsetDef_88 c (fun _ => E.top) (aux_sym_1173 E G r AuxStruct54 aux_sym_4554)))
    (y := E.S.aux_sym_27 (E.finsetDef_88 c q' W))
  have h_step_7428 : 0 ≤ aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) q X)) := dist_nonneg
  have h_step_19919 : 0 ≤ aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 c (fun _ => E.top) (aux_sym_1173 E G r AuxStruct54 aux_sym_4554))) := dist_nonneg
  have h_step_2030 : (E.Z ^ (k + κ + 2))⁻¹ * E.Z ^ (κ + 1) * 2 ≤ (E.Z ^ k)⁻¹ := by
    have aux_sym_5406 : E.Z ^ (k + κ + 2) = E.Z ^ k * E.Z ^ (κ + 1) * E.Z := by ring
    rw [aux_sym_5406]
    have aux_sym_6142 : 0 < E.Z ^ k := pow_pos h_step_1054 _
    have h_step_18868 : 0 < E.Z ^ (κ + 1) := pow_pos h_step_1054 _
    field_simp
    nlinarith
  have e1 := mul_le_mul h1 hn2 h_step_19919 (by positivity)
  have e2 := mul_le_mul hn1 h2 aux_sym_5488 (by positivity)
  nlinarith [h_step_27897, e1, e2, h_step_2030]

end AuxNs4475

end aux_sym_10207.AuxNs3964

end
