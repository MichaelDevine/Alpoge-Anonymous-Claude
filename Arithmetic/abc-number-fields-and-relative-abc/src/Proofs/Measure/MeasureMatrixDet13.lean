import Proofs.General.AuxLemmas1378

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs430.aux_sym_8188.aux_sym_2482
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs430

theorem aux_sym_5180 : auxDef_11220 := by
  intro A σ _ _ Z α γ y ρ k H N π' F s hs
  obtain ⟨-, h2, hN⟩ := hs
  refine ⟨fun e => h2 (by simpa [aux_sym_154] using congrArg Prod.snd e), fun v => ?_⟩
  have hg : F.E.g v = aux_sym_9362 ℚ (AuxNs2799.aux_sym_118 (N v)) := by rw [F.E.cast v, F.aux_sym_9587 v]
  have hl := AuxNs2799.aux_eq_lem_16584 F.E.toAuxStruct29 hg s.1 s.2
  change F.E.toAuxStruct29.aux_sym_378 v ((s.1 : ℚ), (s.2 : ℚ)) ≠ 0
  rw [hl]
  exact Int.cast_ne_zero.2 (sub_ne_zero.2 (hN v))

theorem aux_lem_28831 : auxDef_9375 := fun _ _ _ => aux_sym_5180

theorem aux_eq_lem_4014 {σ : Type} [DecidableEq σ] (Z : σ → auxDef_263) (α γ : σ) : aux_sym_6009 Z α γ 1 0 = Z := by
  funext β ω
  by_cases h : β = α
  · subst h; simp [aux_sym_6009]
  · simp [aux_sym_6009, Function.update_of_ne h]

theorem aux_sym_7715 (hV : auxDef_14202) : expDef_33 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_30786,
      h_step_1034, h_step_9502⟩ := hV
  intro A σ _ _ Z z α γ y ρ k H N π hC hαγ hinj hle hH hfin hint
  classical
  have key : ∀ v, ∃ g : aux_sym_4202, aux_sym_10349 (auxDef_1178 g Z) (aux_sym_6009 Z α γ 1 (N v))
      (2 * π + 2 * H * Real.exp (z γ - z α)) := by
    intro v
    have h1 := h_step_1034 Z z π hC α γ hαγ (N v)
    have h_step_34140 : |((N v : ℤ) : ℝ)| ≤ (H : ℝ) := by
      have := hle v
      exact_mod_cast this
    have aux_sym_4200 := Real.exp_pos (z γ - z α)
    have h2 := h_step_30786 _ z _ (π + 2 * H * Real.exp (z γ - z α)) h1
      (by nlinarith [mul_le_mul_of_nonneg_right h_step_34140 aux_sym_4200.le])
    obtain ⟨g, hg⟩ := h_step_9502 Z _ z π _ hC h2
    refine ⟨g, ?_⟩
    convert hg using 1
    ring
  choose aux_sym_6713 hg0 using key
  let g : Fin k → aux_sym_4202 := fun v => if N v = 0 then 1 else aux_sym_6713 v
  have hb : ∀ v, (N v).natAbs ≤ H := fun v => by
    have := hle v
    rw [← Int.natCast_natAbs] at this
    exact_mod_cast this
  let E : aux_sym_279.AuxNs3693 A k :=
    { g := fun v => aux_sym_9362 ℚ (AuxNs2799.aux_sym_118 (N v))
      det := fun v => by simp [aux_sym_9362, Matrix.det_fin_two]
      aux_sym_6434 := fun v w hvw e => hvw (hinj (by
        simp [aux_sym_9362] at e
        first | exact_mod_cast e.symm | exact_mod_cast e))
      z := fun v => g v • y
      R := fun _ => ρ
      int := fun v => AuxNs2793.aux_lem_1490 (A := A.toAuxStruct53) hint (g v)
      aux_sym_9587 := fun v => AuxNs2799.aux_sym_118 (N v)
      cast := fun _ => rfl
      one := fun v => by simp [Matrix.det_fin_two]
      fin := fun v => hfin.aux_sym_192 (g v)
      H := H
      bound := fun v => by
        unfold aux_sym_109
        refine Finset.sup_le fun p _ => ?_
        have h1 := hb v
        rcases p with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [AuxNs2799.aux_sym_118, Int.natAbs_neg] <;> omega }
  refine ⟨⟨g, fun v h => if_pos h, fun v => ?_, E, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl,
      hinj, hle⟩⟩
  by_cases h : N v = 0
  · have e : g v = 1 := if_pos h
    have h0 : 0 ≤ 2 * π + 2 * H * Real.exp (z γ - z α) :=
      le_trans (by simp only [aux_sym_297]; exact MeasureTheory.measureReal_nonneg) (hg0 v)
    rw [e, h, aux_eq_lem_4014]
    change aux_sym_297 (fun ω => ∃ β, Z β ω ≠ Z β ω) ≤ _
    simpa [aux_sym_297] using h0
  · have e : g v = aux_sym_6713 v := if_neg h
    rw [e]
    exact hg0 v

theorem aux_lem_1669 : auxDef_2670 := fun hV _ _ => aux_sym_7715 hV

end aux_sym_5167.E.AuxNs430.aux_sym_8188.aux_sym_2482
