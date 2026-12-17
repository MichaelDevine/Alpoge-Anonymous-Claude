module
public import Proofs.Measure.MeasureGaloisNumberFieldEq115
public import Proofs.Measure.MeasureGaloisNumberFieldLe92

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.AuxNs6105.AuxNs3251
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs205

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L} {sc : AuxStruct286} {c : ℕ} {B : ℝ}
  (R : AuxNs205 w sc c B)

theorem dist_le_lem_74 {X : Type*} [MetricSpace X] [aux_sym_10020 X] {y y' z z' : X} {e N N' : ℝ}
    (h1 : dist y z ≤ e) (h2 : dist y' z' ≤ e) (hip : 0 ≤ aux_sym_6129 z z') (hN : aux_sym_2804 y ≤ N) (hN' : aux_sym_2804 y' ≤ N') :
    dist y y' ≤ 2 * e + √((N + e) ^ 2 + (N' + e) ^ 2) := by
  have hz : aux_sym_2804 z ≤ N + e := by
    have := dist_triangle z y 0
    have h_step_18726 : aux_sym_2804 z = dist z 0 := rfl
    have hy0 : aux_sym_2804 y = dist y 0 := rfl
    rw [dist_comm] at h1
    linarith
  have hz' : aux_sym_2804 z' ≤ N' + e := by
    have := dist_triangle z' y' 0
    have h_step_18726 : aux_sym_2804 z' = dist z' 0 := rfl
    have hy0 : aux_sym_2804 y' = dist y' 0 := rfl
    rw [dist_comm] at h2
    linarith
  have h_step_45611 : dist z z' ≤ √((N + e) ^ 2 + (N' + e) ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    rw [dist_lem]
    have a1 := pow_le_pow_left₀ (aux_sym_6881 z) hz 2
    have a2 := pow_le_pow_left₀ (aux_sym_6881 z') hz' 2
    linarith
  have ht := dist_triangle4 y z z' y'
  rw [dist_comm z' y'] at ht
  linarith

theorem dist_le_lem_60 {m m' q q' : ℕ} [NeZero q] [NeZero q'] {a a' : aux_sym_4209 L} (hc : 1 ≤ c)
    (ha : AuxNs5212 w sc c B m a) (ha' : AuxNs5212 w sc c B m' a') (hq : aux_sym_7570 w sc m q) (hq' : aux_sym_7570 w sc m' q')
    {X : aux_sym_1797 → aux_sym_8728 w.D q} {X' : aux_sym_1797 → aux_sym_8728 w.D q'} (hX : AuxNs2909 X) (hX' : AuxNs2909 X') :
    sc.ω.AuxNs6603 (1 / 5) fun P => dist (w.aux_sym_27 P (R.aux_sym_3555 a q X)) (w.aux_sym_27 P (R.aux_sym_3555 a' q' X')) ≤
      2 * sc.e + √((aux_sym_2804 (R.aux_sym_3555 a q X) + sc.e) ^ 2 + (aux_sym_2804 (R.aux_sym_3555 a' q' X') + sc.e) ^ 2) := by
  obtain ⟨-, hIn, hn⟩ := MeasureGaloisNs173.aux_lem_53 ha
  obtain ⟨-, -, hn'⟩ := MeasureGaloisNs173.aux_lem_53 ha'
  obtain ⟨-, -, g, -, -, h_step_23016⟩ := id ha
  obtain ⟨-, -, g', -, -, h_step_54922⟩ := id ha'
  obtain ⟨-, -, hM1⟩ := MeasureGaloisNs173.alg_hom_lem_168 R ha hq hX
  obtain ⟨-, -, hM2⟩ := MeasureGaloisNs173.alg_hom_lem_168 R ha' hq' hX'
  rw [hn] at hM1
  rw [hn'] at hM2
  change sc.ω.AuxNs6603 (1 / 10) _ at hM1 hM2
  have hτ : sc.τ / 4 ≤ sc.τ := by
    have := sc.aux_sym_3445
    linarith
  refine AuxNs26.AuxNs6603.mono _ (AuxNs26.AuxNs6603.aux_decl_400 _ hM1 hM2) (by norm_num) ?_
  rintro P hP ⟨h_step_8187, h_step_21208⟩
  obtain ⟨E, hE⟩ := MeasureGaloisNs173.zmod_lem_126 hc ha hq hX P hP
  obtain ⟨E', h_step_42058⟩ := MeasureGaloisNs173.zmod_lem_126 hc ha' hq' hX' P hP
  have hc1 := h_step_8187 E ⟨hE.1, fun α τ' => (hE.2 α τ').trans hτ⟩
  have aux_sym_514 := h_step_21208 E' ⟨h_step_42058.1, fun α τ' => (h_step_42058.2 α τ').trans hτ⟩
  have hip := MeasureGaloisNs139.finset_le_of_alg_hom_zmod_lem w P (A := fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2)
    (A' := fun p : Unit × (L ≃ₐ[ℚ] L) => a' p.2) (fun i => (h_step_23016 i.2).1) (fun i => (h_step_54922 i.2).1) hE h_step_42058
  have hSp : P ∈ w.aux_sym_5458 := hIn hP
  exact dist_le_lem_74 hc1 aux_sym_514 hip (le_of_eq (w.aux_eq_lem_16468 hSp _).2) (le_of_eq (w.aux_eq_lem_16468 hSp _).2)

end aux_sym_10207.AuxNs205.AuxNs6105.AuxNs3251
