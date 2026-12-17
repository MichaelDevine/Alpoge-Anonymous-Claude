module
public import Proofs.NumberField.NumberFieldMatrixDet47
public import Proofs.PowerSeries.PowerSeriesSubringZmod
public import Proofs.MvPolynomial.MvpolyPolySubmodule36
public import Proofs.Matrix.MatrixZmodCard
public import Proofs.Topology.ComplexFilterEq2
public import Proofs.Topology.ComplexFilter2
public import Proofs.General.AuxLemmas1021

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {p : ℕ} [Fact p.Prime] {τ : ℍ}

omit [Fact p.Prime] in
private lemma eq_of_zmod_lem_78 (hj : aux_sym_10519 τ ≠ 0) (hj' : aux_sym_10519 τ ≠ 1728)
    {u v : Fin 2 → ZMod p} (h : zmodComplexDef_17 0 p u τ = zmodComplexDef_17 0 p v τ) :
    weierstrassZmodComplexDef p u τ = weierstrassZmodComplexDef p v τ := by
  have hL := aux_lem_17339 τ
  have hD0 : complexDef_55 τ ≠ 0 := by
    intro h0
    apply hj
    rw [← hL, aux_sym_4549, h0, div_zero]
  have h_step_45539 : complexDef_157 τ ≠ 0 := by
    intro h0
    apply hj
    rw [← hL, aux_sym_4549, h0]
    simp
  have h_step_54338 : complexDef_214 τ ≠ 0 := by
    intro h0
    apply hj'
    have e : complexDef_55 τ = complexDef_157 τ ^ 3 / 1728 := by
      rw [complexDef_55, h0]
      ring
    rw [← hL, aux_sym_4549, e, div_div_eq_mul_div, mul_div_cancel_left₀ _ (pow_ne_zero 3 h_step_45539)]
  simp only [zmodComplexDef_17] at h
  have hc : complexDef_157 τ * complexDef_214 τ / complexDef_55 τ ≠ 0 :=
    div_ne_zero (mul_ne_zero h_step_45539 h_step_54338) hD0
  refine mul_left_cancel₀ hc ?_
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact h

theorem aux_sym_7496 (hj : aux_sym_10519 τ ≠ 0) (hj' : aux_sym_10519 τ ≠ 1728) {u v : Fin 2 → ZMod p}
    (hu : u ≠ 0) (aux_sym_6589 : v ≠ 0) (h : zmodComplexDef_17 0 p u τ = zmodComplexDef_17 0 p v τ) : u = v ∨ u = -v := by
  have hX := eq_of_zmod_lem_78 hj hj' h
  by_contra aux_sym_8036
  rw [not_or] at aux_sym_8036
  exact ((aux_lem_30211 (aux_lem_20579 aux_lem_1193)
    aux_lem_7194) p u v hu aux_sym_6589 aux_sym_8036.1 aux_sym_8036.2).1 τ hX

theorem zmod_eq_of_matrix_det_lem_3 (hp : 7 ≤ p) (hj : aux_sym_10519 τ ≠ 0) (hj' : aux_sym_10519 τ ≠ 1728)
    {M M' : Matrix (Fin 2) (Fin 2) (ZMod p)} (hM : M.det ≠ 0) (hM' : M'.det ≠ 0)
    (h : ∀ v, v ≠ 0 → zmodComplexDef_17 0 p (M *ᵥ v) τ = zmodComplexDef_17 0 p (M' *ᵥ v) τ) :
    ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ M = ε • M' := by
  have hcard : ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))).card ≤ 6 :=
    (Finset.card_le_two).trans (by norm_num)
  have aux_sym_2202 : ∀ a, ∃ U ∈ ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))),
      M *ᵥ a = U *ᵥ (M' *ᵥ a) := by
    intro a
    by_cases ha : a = 0
    · exact ⟨1, by simp, by simp [ha]⟩
    have h_step_29088 : M *ᵥ a ≠ 0 := fun h0 => hM (Matrix.exists_mulVec_eq_zero_iff.1 ⟨a, ha, h0⟩)
    have h_step_46812 : M' *ᵥ a ≠ 0 := fun h0 => hM' (Matrix.exists_mulVec_eq_zero_iff.1 ⟨a, ha, h0⟩)
    rcases aux_sym_7496 hj hj' h_step_29088 h_step_46812 (h a ha) with e | e
    · exact ⟨1, by simp, by rw [e, one_mulVec]⟩
    · exact ⟨-1, by simp, by rw [e, neg_mulVec, one_mulVec]⟩
  obtain ⟨U, hU, hMU⟩ := aux_lem_8941 p _ M M' hp hcard aux_sym_2202
  rcases Finset.mem_insert.1 hU with rfl | hU
  · exact ⟨1, Or.inl rfl, by rw [hMU, one_mul, one_smul]⟩
  · rw [Finset.mem_singleton] at hU
    subst hU
    exact ⟨-1, Or.inr rfl, by rw [hMU, neg_one_mul, neg_one_smul]⟩

end AuxNs3019.AuxNs273
