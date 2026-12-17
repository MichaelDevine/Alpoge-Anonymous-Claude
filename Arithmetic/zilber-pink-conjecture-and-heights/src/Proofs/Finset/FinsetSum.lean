module
public import Proofs.MvPolynomial.MvpolyMatrixComplexLe4
public import Proofs.MvPolynomial.MvpolyMatrixComplexEq17

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs110

variable {g M : ℕ}

theorem aux_lem_26701 {level : ℕ → ℕ} {slope : ℕ → ℕ → ℕ} (h : auxDef_6465 level slope)
    (hM : 0 < M) (hdvd : auxDef_1856 level g ∣ M) : matrixComplexDef_8 g M (auxDef_6511 slope g M) := by
  obtain ⟨hpos, h4, h_step_17180⟩ := h g
  obtain ⟨h_step_47541, -, h_step_50782⟩ := h (g + 1)
  have h_step_53173 : level g ∣ M := (Dvd.intro _ rfl).trans hdvd
  have h_step_8004 : level (g + 1) ∣ M := (Dvd.intro_left _ rfl).trans hdvd
  have aux_sym_6589 : AuxNs5418 g M (max 1 (slope g M)) := (h_step_17180 M hM h_step_53173).mono (le_max_right _ _)
  have hv' : AuxNs5418 (g + 1) M (max 1 (slope (g + 1) M)) :=
    (h_step_50782 M hM h_step_8004).mono (le_max_right _ _)
  have h1 : 1 ≤ max 1 (slope g M) := le_max_left _ _
  have h_step_48525 : 1 ≤ max 1 (slope (g + 1) M) := le_max_left _ _
  have h_step_24703 : 4 ∣ M := h4.trans h_step_53173
  unfold auxDef_6511
  refine ⟨fun a => ?_, fun f => ?_, fun E => ?_, fun f c => ?_⟩
  · exact (aux_lem_25390 hM aux_sym_6589 h1 a).mono (by omega)
  · have aux_sym_5952 := aux_lem_1951 hM aux_sym_6589 h1 f
    exact aux_sym_5952.mono (by omega)
  · exact (aux_lem_10043 hM aux_sym_6589 h1 E).mono (by omega)
  · exact (matrix_complex_lem_27 hM h_step_24703 (fun a => aux_lem_25390 hM hv' h_step_48525 a) f c).mono (by omega)

theorem aux_lem_3512 {level : ℕ → ℕ} {slope : ℕ → ℕ → ℕ} (h : auxDef_6465 level slope) :
    auxDef_6994 (auxDef_1856 level) (finsetSumDef_90 slope) := by
  intro g
  refine ⟨Nat.mul_pos (h g).1 (h (g + 1)).1, fun M hM hdvd => ?_⟩
  have hle : auxDef_6511 slope g M ≤ finsetSumDef_90 slope (g + M) := by
    unfold finsetSumDef_90
    calc auxDef_6511 slope g M ≤ ∑ M' ∈ Finset.range (g + M + 1), auxDef_6511 slope g M' :=
          Finset.single_le_sum (f := fun M' => auxDef_6511 slope g M') (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.2 (by omega))
      _ ≤ ∑ g' ∈ Finset.range (g + M + 2), ∑ M' ∈ Finset.range (g + M + 1), auxDef_6511 slope g' M' :=
          Finset.single_le_sum (f := fun g' => ∑ M' ∈ Finset.range (g + M + 1), auxDef_6511 slope g' M')
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  obtain ⟨c1, c2, aux_sym_10146, aux_sym_10046⟩ := aux_lem_26701 h hM hdvd
  exact ⟨fun a => (c1 a).mono hle, fun f => (c2 f).mono hle, fun E => (aux_sym_10146 E).mono hle,
    fun f c => (aux_sym_10046 f c).mono hle⟩

end aux_sym_5167.aux_sym_6953.AuxNs110
