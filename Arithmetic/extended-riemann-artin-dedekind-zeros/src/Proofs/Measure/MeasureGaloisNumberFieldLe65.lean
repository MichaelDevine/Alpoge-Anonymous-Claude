module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Measure.MeasureGaloisNumberFieldEq29
public import Proofs.Measure.MeasureGaloisNumberFieldLe247
public import Proofs.Measure.MeasureGaloisNumberFieldLe85
public import Proofs.Measure.MeasureGaloisNumberFieldEq20

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_sym_8686 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (f f' : AuxNs2220 L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.algHomDef_125 f f' →
      ((E.aux_sym_134 f + E.aux_sym_134 f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ i, aux_sym_7570 E.w E.sc m (q i)) →
      (∀ i, E.AuxNs421 m (E.aux_sym_134 f + E.aux_sym_134 f') (q i)) → E.auxDef_4480 X →
      aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => E.aux_sym_205 f) q X)) (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => E.aux_sym_205 f') q X)) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨aux_sym_6792, hP⟩ := AuxNs6805.card_le_lem_243 hH (κ + 4) (k + κ + 11)
  obtain ⟨aux_sym_10316, hD⟩ := AuxNs6805.aux_decl_914 hH κ (k + κ + 11)
  obtain ⟨aux_sym_5078, hQ⟩ := AuxNs6805.aux_le_lem_5276 (L := L)
  obtain ⟨aux_sym_10311, aux_sym_1012⟩ := AuxNs6805.aux_lem_21933 (L := L)
  refine ⟨max (max aux_sym_6792 aux_sym_10316) (max aux_sym_5078 aux_sym_10311), fun E hE => ?_⟩
  have h_step_11403 : E.AuxNs149 aux_sym_6792 := AuxNs149.mono (le_trans (le_max_left aux_sym_6792 aux_sym_10316) (le_max_left _ _)) hE
  have h_step_10826 : E.AuxNs149 aux_sym_10316 := AuxNs149.mono (le_trans (le_max_right aux_sym_6792 aux_sym_10316) (le_max_left _ _)) hE
  have h_step_4984 : E.AuxNs149 aux_sym_5078 := AuxNs149.mono (le_trans (le_max_left aux_sym_5078 aux_sym_10311) (le_max_right _ _)) hE
  have h_step_7257 : E.AuxNs149 aux_sym_10311 := AuxNs149.mono (le_trans (le_max_right aux_sym_5078 aux_sym_10311) (le_max_right _ _)) hE
  intro ι _ _ m f f' q _ X hcard hm1 h_step_38147 hmn hf hf' h_step_8167 h_step_19514 h_step_12497 h_step_52402 hX
  obtain ⟨F, hF, h_step_46593⟩ := AuxNs6805.aux_lem_292 E m f hf
  obtain ⟨F', hF', h_step_33097⟩ := AuxNs6805.aux_lem_292 E m f' hf'
  have h_step_55044 : AuxNs6805.AuxNs1802 E m (E.aux_sym_134 f) (E.aux_sym_134 f') F F' :=
    ⟨hm1, h_step_38147, hmn, h_step_19514, hF, hF', AuxNs6805.aux_lem_18629 E (fun τ j hj => (h_step_46593 τ j hj).symm)
      (fun τ j hj => (h_step_33097 τ j hj).symm) h_step_8167⟩
  obtain ⟨e, hs1, aux_sym_4074, h_step_6837⟩ := hQ E h_step_4984 m (E.aux_sym_134 f + E.aux_sym_134 f') hm1 h_step_38147 hmn (by exact_mod_cast h_step_19514)
  haveI : NeZero (E.P ^ e) := ⟨pow_ne_zero _ (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by norm_num) E.aux_sym_10850))⟩
  have hA1 := aux_sym_1012 E h_step_7257 m _ _ hm1 h_step_38147 hmn (by exact_mod_cast h_step_19514) hs1
  have hA2 := aux_sym_1012 E h_step_7257 m _ _ hm1 h_step_38147 hmn (by exact_mod_cast h_step_19514) aux_sym_4074
  have hp : E.auxDef_846 F F' (fun _ => (E.aux_sym_134 f, E.aux_sym_134 f')) q X =
      aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => E.aux_sym_205 f) q X)) (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => E.aux_sym_205 f') q X)) := by
    show aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => E.aux_sym_205 (F (E.aux_sym_134 f))) q X))
      (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => E.aux_sym_205 (F' (E.aux_sym_134 f'))) q X)) = _
    rw [AuxNs6805.aux_eq_lem_16480 E h_step_46593, AuxNs6805.aux_eq_lem_16480 E h_step_33097]
  rw [← hp]
  have h_step_8840 : AuxNs6805.AuxNs2209 E m (E.aux_sym_134 f) (E.aux_sym_134 f') (fun _ : ι => (E.aux_sym_134 f, E.aux_sym_134 f')) q :=
    ⟨fun _ => ⟨le_rfl, le_rfl⟩, h_step_52402, h_step_12497⟩
  have hPQ : AuxNs6805.AuxNs2209 E m (E.aux_sym_134 f) (E.aux_sym_134 f') (fun _ : ι => (E.aux_sym_134 f, E.aux_sym_134 f'))
      (fun _ => E.P ^ e) := ⟨fun _ => ⟨le_rfl, le_rfl⟩, fun _ => hs1, fun _ => hA1⟩
  obtain ⟨X', hX', h1⟩ := hD E h_step_10826 m _ _ F F' _ q (fun _ => E.P ^ e) X hcard h_step_55044 h_step_8840 hPQ hX
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have hu : 1 ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
  have hw : 1 ≤ E.Z ^ 3 := one_le_pow₀ (by linarith)
  have h_step_1713 : (E.aux_sym_134 f : ℝ) + E.aux_sym_134 f' ≤ E.Z ^ 3 := by exact_mod_cast h_step_19514
  have aux_sym_989 : (0 : ℝ) ≤ E.aux_sym_134 f := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ E.aux_sym_134 f' := Nat.cast_nonneg _
  have hK : ((Fintype.card ι + E.aux_sym_134 f' + 1 : ℕ) : ℝ) ≤ E.Z ^ (κ + 4) := by
    have huw : E.Z ^ κ * E.Z ^ 3 * 100 ≤ E.Z ^ (κ + 4) := by
      rw [pow_add, show E.Z ^ 4 = E.Z ^ 3 * E.Z by ring]
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ E.Z ^ κ) (by linarith : (0:ℝ) ≤ E.Z ^ 3))
        (sub_nonneg.mpr aux_sym_5944)]
    have h_step_48525 : E.Z ^ κ ≤ E.Z ^ κ * E.Z ^ 3 := le_mul_of_one_le_right (by linarith) hw
    have h2' : E.Z ^ 3 ≤ E.Z ^ κ * E.Z ^ 3 := le_mul_of_one_le_left (by linarith) hu
    have h_step_54981 : 1 ≤ E.Z ^ κ * E.Z ^ 3 := one_le_mul_of_one_le_of_one_le hu hw
    push_cast
    linarith
  have h2 := hP E h_step_11403 m _ _ F F' (Fintype.card ι) (E.P ^ e) h_step_55044 ⟨e, rfl⟩ hs1 aux_sym_4074 h_step_6837 hA1 hA2 hK X' rfl hX'
  have aux_sym_6035 : 0 ≤ (E.Z ^ (k + κ + 11))⁻¹ := inv_nonneg.mpr (pow_nonneg (by linarith) _)
  have t1 : ((E.aux_sym_134 f : ℝ) + 1) * ((E.aux_sym_134 f' : ℝ) + 1) ^ 2 ≤ (2 * E.Z ^ 3) * (2 * E.Z ^ 3) ^ 2 := by
    gcongr <;> linarith
  have t2 : (Fintype.card ι : ℝ) * (((E.aux_sym_134 f : ℝ) + 1) * ((E.aux_sym_134 f' : ℝ) + 1) ^ 2) ≤
      E.Z ^ κ * ((2 * E.Z ^ 3) * (2 * E.Z ^ 3) ^ 2) := mul_le_mul hcard t1 (by positivity) (by positivity)
  have aux_sym_9222 : 12 * ((Fintype.card ι : ℝ) * (((E.aux_sym_134 f : ℝ) + 1) * ((E.aux_sym_134 f' : ℝ) + 1) ^ 2)) + 1 ≤
      E.Z ^ (κ + 11) := by
    have aux_sym_1340 : E.Z ^ κ * ((2 * E.Z ^ 3) * (2 * E.Z ^ 3) ^ 2) = 8 * E.Z ^ (κ + 9) := by ring
    have h_step_19138 : E.Z ^ (κ + 11) = E.Z ^ (κ + 9) * E.Z ^ 2 := by ring
    have h_step_256 : 1 ≤ E.Z ^ (κ + 9) := one_le_pow₀ (by linarith)
    have hZ2 : (10000 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    rw [h_step_19138]
    nlinarith
  have hfin : E.Z ^ (κ + 11) * (E.Z ^ (k + κ + 11))⁻¹ = (E.Z ^ k)⁻¹ := by
    have h_step_1054 : E.Z ≠ 0 := by linarith
    rw [show k + κ + 11 = (κ + 11) + k by ring, pow_add E.Z (κ + 11) k, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ h_step_1054), one_mul]
  calc E.auxDef_846 F F' (fun _ => (E.aux_sym_134 f, E.aux_sym_134 f')) q X
      ≤ E.auxDef_846 F F' (fun _ => (E.aux_sym_134 f, E.aux_sym_134 f')) (fun _ => E.P ^ e) X' + (E.Z ^ (k + κ + 11))⁻¹ := h1
    _ ≤ 4 * (Fintype.card ι : ℝ) * ((E.aux_sym_134 f : ℝ) + 1) * ((E.aux_sym_134 f' : ℝ) + 1) ^ 2 *
          (3 * (E.Z ^ (k + κ + 11))⁻¹) + (E.Z ^ (k + κ + 11))⁻¹ := by linarith [h2]
    _ = (12 * ((Fintype.card ι : ℝ) * (((E.aux_sym_134 f : ℝ) + 1) * ((E.aux_sym_134 f' : ℝ) + 1) ^ 2)) + 1) *
          (E.Z ^ (k + κ + 11))⁻¹ := by ring
    _ ≤ E.Z ^ (κ + 11) * (E.Z ^ (k + κ + 11))⁻¹ := mul_le_mul_of_nonneg_right aux_sym_9222 aux_sym_6035
    _ = (E.Z ^ k)⁻¹ := hfin

theorem matrix_card_le_lem_12 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m : ℕ) (f f' : AuxNs2220 L) (a c : Option μ → aux_sym_4209 L)
      (G : Matrix (Option μ) (Option μ) ℤ) (q q' : Option μ → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)]
      (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (W : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q' i)), G = 1 ∨ G = matrixOptionDef_8 μ →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.algHomDef_125 f f' →
      ((E.aux_sym_134 f + E.aux_sym_134 f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ i, E.AuxNs2627 m (a i) (q i)) → (∀ i, E.AuxNs2627 m (c i) (q' i)) →
      (∀ i τ j μ', a i τ j μ' ≤ E.aux_sym_205 f τ j μ') → (∀ i τ j μ', c i τ j μ' ≤ E.aux_sym_205 f' τ j μ') →
      (∀ i, E.AuxNs421 m (E.aux_sym_134 f + E.aux_sym_134 f') (q i)) → (∀ i, E.AuxNs421 m (E.aux_sym_134 f + E.aux_sym_134 f') (q' i)) →
      E.auxDef_4480 X → E.auxDef_4480 W →
      (∀ i, aux_sym_297 (fun ω => E.aux_sym_81 (E.aux_sym_134 f + E.aux_sym_134 f') (W i) ω ≠
        E.matrixSumDef_18 G (E.aux_sym_134 f + E.aux_sym_134 f') X i ω) ≤ E.sc.τ / 16) →
      aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 a q X)) (E.S.aux_sym_27 (E.finsetDef_88 c q' W)) ≤ (E.Z ^ k)⁻¹ :=
  AuxNs6805.matrix_card_le_lem_8 hH (aux_sym_8686 hH)

end aux_sym_10207.AuxNs3964

end
