import Mathlib
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly23
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyIff11
import Proofs.MvPolynomial.MvpolyPolyMatrixEq27
import Proofs.Derivation.DerivationMvpolyPolyEq8
import Proofs.Matrix.MatrixDetSubmodule5

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs3786.B

open Filter Topology MvPolynomial
open aux_sym_2662.Z (aux_sym_10665 auxDef_1609)

noncomputable section

def aux_sym_6470 (f : aux_sym_10665) (s : auxDef_1609) : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (f : auxDef_1609 → ℂ) s / 12

def aux_sym_7915 {n : ℕ} (z : Fin n → aux_sym_10665) (o : Option (Fin n)) (s : auxDef_1609) : ℂ :=
  o.elim ((s : ℝ) : ℂ) fun b => aux_sym_6470 (z b) s

theorem aux_sym_3930 {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : 0 < M.det) {w : ℂ} (hw : 0 < w.im) :
    (M 1 0 : ℂ) * w + M 1 1 ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  simp at h1
  rcases h1 with h1 | h1
  · rw [h1] at h
    simp at h
    rw [Matrix.det_fin_two, h, h1] at hM
    simp at hM
  · exact hw.ne' h1

theorem matrix_exists_of_complex_lem {N : ℕ} {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im)
    (h : aux_sym_1422.complexDef_349 N (aux_sym_2662.aux_sym_5590 a) (aux_sym_2662.aux_sym_5590 b)) : ∃ M : Matrix (Fin 2) (Fin 2) ℤ, aux_sym_1422.matrixDetComplexDef_46 M b a := by
  have hN := aux_sym_1422.J.MatrixDetNs27.lt_of_complex_lem_23 h
  obtain ⟨τ, τ', hτ', h1, h2⟩ := h
  obtain ⟨α, hα⟩ := aux_sym_1422.J.aux_lem_28575 τ ⟨a, ha⟩ (h1.symm.trans (dif_pos ha))
  obtain ⟨β, hβ⟩ := aux_sym_1422.J.aux_lem_28575 τ' ⟨b, hb⟩ (h2.symm.trans (dif_pos hb))
  have m1 : aux_sym_1422.matrixDetComplexDef_46 ((β⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) b τ' := by
    have := aux_sym_1422.J.MatrixDetNs27.complex_lem_191 β τ'
    rwa [← hβ] at this
  have aux_sym_1112 : aux_sym_1422.matrixDetComplexDef_46 (aux_sym_2662.Z.MvpolyPolyNs92.auxDef_12936 (aux_sym_1422.J.aux_sym_92 N)) τ' τ :=
    aux_sym_2662.Z.MvpolyPolyNs92.of_complex_lem_113 (by rw [hτ']; exact aux_sym_1422.J.MatrixDetNs27.complex_lem_163 N hN τ)
  have aux_sym_9946 : aux_sym_1422.matrixDetComplexDef_46 (α : Matrix (Fin 2) (Fin 2) ℤ) τ a := by
    have := aux_sym_1422.J.MatrixDetNs27.complex_lem_66 α τ
    rwa [← hα] at this
  exact ⟨_, aux_sym_1422.J.MatrixDetNs27.of_complex_lem_318 (aux_sym_1422.J.MatrixDetNs27.of_complex_lem_318 m1 aux_sym_1112) aux_sym_9946⟩

theorem matrix_complex_exists_lem_4 {N : ℕ} (z w : aux_sym_10665) (hz : ∀ s, 0 < ((z : auxDef_1609 → ℂ) s).im) (hw : ∀ s, 0 < ((w : auxDef_1609 → ℂ) s).im)
    (h : ∀ s, aux_sym_1422.complexDef_349 N (aux_sym_2662.aux_sym_5590 ((z : auxDef_1609 → ℂ) s)) (aux_sym_2662.aux_sym_5590 ((w : auxDef_1609 → ℂ) s))) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ, ∀ s, aux_sym_1422.matrixDetComplexDef_46 M ((w : auxDef_1609 → ℂ) s) ((z : auxDef_1609 → ℂ) s) := by
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  obtain ⟨M, -, hM⟩ := aux_sym_2662.Z.MvpolyPolyNs92.aux_sym_10126 aux_sym_2662.Z.MvpolyPolyNs92.aux_lem_12637
    (Set.countable_univ (α := Matrix (Fin 2) (Fin 2) ℤ))
    (fun M => {s | aux_sym_1422.matrixDetComplexDef_46 M ((w : auxDef_1609 → ℂ) s) ((z : auxDef_1609 → ℂ) s)}) (fun s _ => by
      obtain ⟨M, hM⟩ := matrix_exists_of_complex_lem (hz s) (hw s) (h s)
      exact Set.mem_biUnion (Set.mem_univ M) hM)
  exact ⟨M, aux_sym_2662.Z.MvpolyPolyNs92.of_complex_lem_923 aux_sym_2662.Z.DerivationMvpolyNs40.aux_lem_10989 w.2 z.2 M _ hM fun s hs => hs⟩

theorem mvpoly_complex_iff_of_intermediate_field_lem_2 (hΦ : auxDef_5472) {n : ℕ} (k : IntermediateField ℚ ℂ) (i a : Fin n) (N : ℕ) (hN : 0 < N) :
    ∃ G : MvPolynomial (Fin n) k, ∀ y : Fin n → ℂ, aeval y G = 0 ↔ aux_sym_1422.complexDef_349 N (y i) (y a) := by
  obtain ⟨Φ, -, h_step_43071⟩ := hΦ N hN
  refine ⟨rename ![i, a] (Φ.map (algebraMap ℚ k)), fun y => ?_⟩
  have e : y ∘ ![i, a] = ![y i, y a] := by funext j; fin_cases j <;> rfl
  rw [aeval_rename, MvPolynomial.aeval_map_algebraMap, e, h_step_43071]

theorem mvpoly_complex_iff_of_intermediate_field_lem (hΦ : auxDef_5472) {n : ℕ} (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n))
    (hP : AuxNs11 k x J T1 I) :
    ∃ z : Fin n → aux_sym_10665, (∀ i s, 0 < ((z i : auxDef_1609 → ℂ) s).im) ∧
      (∀ i, (fun s => aux_sym_2662.aux_sym_5590 ((z i : auxDef_1609 → ℂ) s)) ∈ aux_sym_10665) ∧
      (∀ G : MvPolynomial (Fin n) k,
        (∀ s, aeval (fun i => aux_sym_2662.aux_sym_5590 ((z i : auxDef_1609 → ℂ) s)) G = 0) ↔ aeval x G = 0) ∧
      (∀ i, (∃ c, ∀ s, (z i : auxDef_1609 → ℂ) s = c) ↔ i ∈ J) ∧
      ∀ i, i ∉ J → ∃ (o : Option (Fin n)) (c0 c1 c2 aux_sym_10146 : ℂ), (∀ b, o = some b → b ∈ T1 \ I) ∧
        ∀ s, c2 * aux_sym_7915 z o s + aux_sym_10146 ≠ 0 ∧ aux_sym_6470 (z i) s * (c2 * aux_sym_7915 z o s + aux_sym_10146) = c0 * aux_sym_7915 z o s + c1 := by
  obtain ⟨z, aux_sym_6739, hj, hrel, h_step_40528, hcst⟩ := mvpoly_complex_iff_of_intermediate_field_lem_3 k x J T1 I hP
  refine ⟨z, aux_sym_6739, hj, hrel, hcst, fun i hi => ?_⟩
  obtain ⟨a, h_step_22780, N, hN⟩ := hP.aux_sym_6453 i hi
  obtain ⟨G, hG⟩ := mvpoly_complex_iff_of_intermediate_field_lem_2 hΦ k i a N (aux_sym_1422.J.MatrixDetNs27.lt_of_complex_lem_23 hN)
  obtain ⟨M, hM⟩ := matrix_complex_exists_lem_4 (z i) (z a) (aux_sym_6739 i) (aux_sym_6739 a) fun s => (hG _).1 ((hrel G).2 ((hG x).2 hN) s)
  have hd : ∀ s, (M 1 0 : ℂ) * (z a : auxDef_1609 → ℂ) s + M 1 1 ≠ 0 := fun s => aux_sym_3930 (hM s).1 (aux_sym_6739 a s)
  by_cases haI : a ∈ I
  · obtain ⟨u, v, huv⟩ := h_step_40528 a haI
    refine ⟨none, 2 * Real.pi * Complex.I / 12 * M 0 0 * v, 2 * Real.pi * Complex.I / 12 * (M 0 0 * u + M 0 1),
      M 1 0 * v, M 1 0 * u + M 1 1, fun b hb => absurd hb (by simp), fun s => ?_⟩
    have e : (M 1 0 : ℂ) * v * aux_sym_7915 z none s + (M 1 0 * u + M 1 1) = M 1 0 * (z a : auxDef_1609 → ℂ) s + M 1 1 := by
      rw [huv]; simp only [aux_sym_7915, Option.elim_none]; ring
    refine ⟨by rw [e]; exact hd s, ?_⟩
    rw [e]
    have h2 := (hM s).2
    simp only [aux_sym_7915, Option.elim_none, aux_sym_6470]
    rw [huv] at h2 ⊢
    linear_combination (-(2 * (Real.pi : ℂ) * Complex.I / 12)) * h2
  · have hκ : (2 * (Real.pi : ℂ) * Complex.I / 12) ≠ 0 := by simp [Real.pi_ne_zero]
    refine ⟨some a, M 0 0, 2 * Real.pi * Complex.I / 12 * M 0 1, M 1 0 / (2 * Real.pi * Complex.I / 12), M 1 1,
      fun b hb => by cases hb; exact Finset.mem_sdiff.2 ⟨h_step_22780, haI⟩, fun s => ?_⟩
    have e : (M 1 0 : ℂ) / (2 * Real.pi * Complex.I / 12) * aux_sym_7915 z (some a) s + M 1 1 =
        M 1 0 * (z a : auxDef_1609 → ℂ) s + M 1 1 := by
      simp only [aux_sym_7915, Option.elim_some, aux_sym_6470]
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (z a : auxDef_1609 → ℂ) s / 12 =
        2 * Real.pi * Complex.I / 12 * (z a : auxDef_1609 → ℂ) s by ring, ← mul_assoc, div_mul_cancel₀ _ hκ]
    refine ⟨by rw [e]; exact hd s, ?_⟩
    rw [e]
    have h2 := (hM s).2
    simp only [aux_sym_7915, Option.elim_some, aux_sym_6470]
    linear_combination (-(2 * (Real.pi : ℂ) * Complex.I / 12)) * h2

end

end AuxNs3786.B
