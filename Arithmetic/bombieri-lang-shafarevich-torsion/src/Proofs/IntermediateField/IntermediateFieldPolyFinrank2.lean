import Mathlib
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly52
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly73
import Proofs.Polynomial.PolyPowerSeriesMatrixEq3
import Proofs.Matrix.MatrixDetSubmodule5

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.C.IntermediateFieldPolyNs2

open Polynomial

noncomputable section

theorem complex_lem_280 : {x : ℂ | complexDef_637 x}.Countable := by
  have hsub : {x : ℂ | complexDef_637 x} ⊆ ⋃ v : ℤ × ℤ × ℤ,
      aux_sym_8934 '' {τ : UpperHalfPlane | v.1 ≠ 0 ∧
        (v.1 : ℂ) * (τ : ℂ) ^ 2 + (v.2.1 : ℂ) * (τ : ℂ) + (v.2.2 : ℂ) = 0} := by
    rintro x ⟨τ, a, b, c, ha, hq, rfl⟩
    exact Set.mem_iUnion.2 ⟨(a, b, c), τ, ⟨ha, hq⟩, rfl⟩
  refine Set.Countable.mono hsub (Set.countable_iUnion fun v => ?_)
  refine Set.Countable.image ?_ _
  by_cases ha : v.1 = 0
  · have : {τ : UpperHalfPlane | v.1 ≠ 0 ∧
        (v.1 : ℂ) * (τ : ℂ) ^ 2 + (v.2.1 : ℂ) * (τ : ℂ) + (v.2.2 : ℂ) = 0} = ∅ := by
      ext τ; simp [ha]
    rw [this]; exact Set.countable_empty
  · set P : Polynomial ℂ := C (v.1 : ℂ) * X ^ 2 + C (v.2.1 : ℂ) * X + C (v.2.2 : ℂ) with hP
    have aux_sym_8921 : P.natDegree = 2 := by
      rw [hP]; compute_degree!
    have hP0 : P ≠ 0 := by
      intro h; rw [h] at aux_sym_8921; simp at aux_sym_8921
    have hfin : {z : ℂ | P.IsRoot z}.Finite := Polynomial.finite_setOfPred_isRoot hP0
    refine Set.Countable.mono (s₂ := (fun τ : UpperHalfPlane => (τ : ℂ)) ⁻¹' {z : ℂ | P.IsRoot z}) ?_ ?_
    · rintro τ ⟨-, hq⟩
      show P.IsRoot (τ : ℂ)
      simp [hP, Polynomial.IsRoot, hq]
    · exact (hfin.preimage UpperHalfPlane.coe_injective.injOn).countable

theorem eval_eq_of_poly_complex_lem_5 (Φ : Polynomial (Polynomial ℂ)) (x : ℂ) :
    (Φ.eval X).eval x = evalEval x x Φ := by
  have h1 : (Φ.eval X).eval x = eval₂ (evalRingHom x) x Φ := by
    rw [← coe_evalRingHom, ← eval₂_hom, coe_evalRingHom, eval_X]
  have h2 : evalEval x x Φ = eval₂ (evalRingHom x) x Φ := by
    rw [Polynomial.evalEval, ← coe_evalRingHom, ← eval₂_hom, coe_evalRingHom, eval_C]
  rw [h1, h2]

theorem aux_lem_30706 (aux_sym_10873 : aux_sym_1422.J.polyComplexDef_5) (h_step_39318 : aux_sym_1422.J.complexDef_616) : complexDef_432 := by
  intro N hN
  obtain ⟨Φ, -, hΦ⟩ := aux_sym_10873 N (by omega)
  set ψ : Polynomial ℂ := Φ.eval X
  have hψ : ∀ x, ψ.eval x = 0 ↔ complexDef_349 N x x := fun x => by
    rw [eval_eq_of_poly_complex_lem_5]; exact hΦ x x
  have h_step_43690 : ψ ≠ 0 := by
    intro h0
    have huniv : (Set.univ : Set ℂ) ⊆ {x : ℂ | complexDef_637 x} := fun x _ =>
      (h_step_39318 x).2 ⟨N, hN, (hψ x).1 (by rw [h0]; simp)⟩
    have hc : (Set.univ : Set ℂ).Countable := Set.Countable.mono huniv complex_lem_280
    exact not_countable_complex hc
  refine (Polynomial.finite_setOfPred_isRoot h_step_43690).subset fun x hx => ?_
  exact (hψ x).2 hx

theorem aux_lem_27076 (hfin : complexDef_432) (aux_sym_9197 : AuxNs335) (hst : ringHomComplexDef_35) : auxDef_13301 := by
  intro N hN x hx
  by_contra hq
  have aux_sym_6778 : Transcendental ℚ x := fun h => hq (mem_algebraicClosure_iff.2 h)
  have hmem : ∀ m : ℤ, x + (m : ℂ) ∈ {z : ℂ | complexDef_349 N z z} := by
    intro m
    obtain ⟨σ, hσ⟩ := aux_sym_9197 ℚ x aux_sym_6778 m
    have := hst N σ.toRingHom x hx
    simpa [hσ] using this
  have hinj : Function.Injective (fun m : ℤ => x + (m : ℂ)) := by
    intro a b h
    simpa using h
  exact Set.infinite_of_injective_forall_mem hinj hmem (hfin N hN)

theorem aux_lem_16659 (hfin : complexDef_432) (h_step_46242 : aux_sym_2277) : aux_sym_1872 := by
  intro A B hA hU m
  obtain ⟨κ, hκ, h_step_12352⟩ := h_step_46242 B
  obtain ⟨c, hc, hF⟩ := h_step_12352 A hA hU
  refine (Set.Finite.biUnion (Set.finite_Icc 2 ⌊c * (m : ℝ) ^ κ⌋₊)
    fun N hN => hfin N hN.1).subset ?_
  rintro x ⟨aux_sym_7610, hq, aux_sym_8921⟩
  have hint : IsIntegral ℚ x := (mem_algebraicClosure_iff.1 hq).isIntegral
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {x}) :=
    IntermediateField.adjoin.finiteDimensional hint
  obtain ⟨N, hN2, h_step_41110, hrel⟩ := (hF (IntermediateField.adjoin ℚ {x}) inferInstance).2 x
    (IntermediateField.mem_adjoin_simple_self ℚ x) aux_sym_7610
  rw [IntermediateField.adjoin.finrank hint] at h_step_41110
  have hle : (N : ℝ) ≤ c * (m : ℝ) ^ κ := h_step_41110.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast aux_sym_8921)
      (by linarith)) (by linarith))
  exact Set.mem_biUnion ⟨hN2, Nat.le_floor hle⟩ hrel

end

end aux_sym_1422.C.IntermediateFieldPolyNs2

namespace aux_sym_1422.C

theorem aux_lem_17292 : complexDef_432 := IntermediateFieldPolyNs2.aux_lem_30706 aux_sym_1422.J.aux_lem_23684 aux_sym_1422.J.aux_lem_4817

theorem aux_lem_19728 (h : ringHomComplexDef_35) : auxDef_13301 := IntermediateFieldPolyNs2.aux_lem_27076 aux_lem_17292 aux_lem_16067 h

theorem aux_lem_29795 (h : aux_sym_1422.G.auxDef_12186) : auxDef_13301 := aux_lem_19728 (aux_lem_16893 h)

theorem aux_lem_2016 : auxDef_7658 := fun aux_sym_10873 h_step_39318 aux_sym_4939 aux_sym_9197 =>
  ⟨IntermediateFieldPolyNs2.aux_lem_30706 aux_sym_10873 h_step_39318,
    IntermediateFieldPolyNs2.aux_lem_27076 (IntermediateFieldPolyNs2.aux_lem_30706 aux_sym_10873 h_step_39318) aux_sym_9197 (aux_lem_16893 aux_sym_4939)⟩

theorem aux_lem_10704 (h : aux_sym_2277) : aux_sym_1872 := IntermediateFieldPolyNs2.aux_lem_16659 aux_lem_17292 h

theorem aux_lem_19865 : auxDef_12859 := fun hfin h_step_46242 => IntermediateFieldPolyNs2.aux_lem_16659 hfin h_step_46242

end aux_sym_1422.C
