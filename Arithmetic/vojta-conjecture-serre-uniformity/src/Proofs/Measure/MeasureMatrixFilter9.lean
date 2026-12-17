module

public import Proofs.Measure.MeasureMatrixFilterLe3
import Proofs.Matrix.MatrixLogEnnreal5

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_279
open aux_sym_10005
variable (A : aux_sym_279) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def AuxNs3364 (S : A.M.Sub ι) (B : ℝ) : Prop :=
  ∃ (n : ℕ) (U : Fin n → A.M.Sub Unit) (a₀ : Fin n → ℝ), (∀ j, U j ∈ A.aux_decl_72) ∧
    ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ) (X : ℝ≥0∞) (y : ℝ),
      A.AuxNs2679 (ι ⊕ μ) (aux_decl_764 S S') (Sum.elim 0 a') 0 X y →
      ∃ X' y', X ≤ X' ∧ y - B + A.sumDef_134 U a₀ ≤ y' ∧
        A.AuxNs2679 (Fin n ⊕ μ) (aux_decl_764 (aux_sym_10033.aux_sym_3244 U) S') (Sum.elim a₀ a') 0 X' y'

def AuxNs4499 (S : A.M.Sub ι) (α s : ℝ) : Prop :=
  ∃ (n : ℕ) (U : Fin n → A.M.Sub Unit) (a : Fin n → ℝ) (X : ℝ≥0∞) (y : ℝ), (∀ j, U j ∈ A.aux_decl_72) ∧
    A.AuxNs2679 (ι ⊕ Fin n) (aux_decl_764 S (aux_sym_10033.aux_sym_3244 U)) (Sum.elim (fun _ => α) a) 0 X y ∧
    (X = ∞ ∨ s ≤ X.toReal + y - A.sumDef_134 U a)

variable {A}
private theorem aux_iff_lem_941 {S : A.M.Sub ι} {B : ℝ} : A.AuxNs3364 S B ↔ A.AuxNs3358 S B := by
  constructor
  · rintro ⟨n, U, a, hU, h⟩
    refine ⟨Fin n, inferInstance, U, a, hU, fun S' a' X y hc => ?_⟩
    obtain ⟨X', y', hX, hy, hc'⟩ := h S' a' X y hc
    exact ⟨X', y', hX, by linarith, hc'⟩
  · rintro ⟨ν, _, U, a, hU, h⟩
    let e := Fintype.equivFin ν
    refine ⟨_, U ∘ e.symm, a ∘ e.symm, fun j => hU _, fun S' a' X y hc => ?_⟩
    obtain ⟨X', y', hX, hy, hc'⟩ :=
      (h S' a').trans (aux_sym_57.left (b := a ∘ e.symm) e (aux_eq_lem_13813 e U) fun i => by simp) X y hc
    exact ⟨X', y', hX, by rw [aux_eq_lem_13822]; linarith, hc'⟩

private theorem aux_lem_13789 {S : A.M.Sub ι} {α s : ℝ} {U : μ → A.M.Sub Unit} {a : μ → ℝ} {X y}
    (hU : ∀ j, U j ∈ A.aux_decl_72) (hc : A.AuxNs2679 (ι ⊕ μ) (aux_decl_764 S (aux_sym_10033.aux_sym_3244 U)) (Sum.elim (fun _ => α) a) 0 X y)
    (hs : X ≠ ∞ → s ≤ X.toReal + y - A.sumDef_134 U a) : A.AuxNs4499 S α s := by
  let e := Fintype.equivFin μ
  obtain ⟨X', y', hX, hy, hc'⟩ := aux_sym_57.right (b := a ∘ e.symm) e (aux_eq_lem_13813 e U) (fun i => by simp) X y hc
  refine ⟨_, U ∘ e.symm, a ∘ e.symm, X', y', fun j => hU _, hc', or_iff_not_imp_left.2 fun hX' => ?_⟩
  have := hs (ne_top_of_le_ne_top hX' hX)
  have := ENNReal.toReal_mono hX' hX
  rw [aux_eq_lem_13822]
  linarith

theorem aux_exists_lem_583 {S : A.M.Sub ι} (h : A.AuxNs457 S) : ∃ B, A.AuxNs3364 S B :=
  (aux_exists_lem_13 h).imp fun _ => aux_iff_lem_941.2
theorem AuxNs3364.le {S : A.M.Sub ι} {B : ℝ} (h : A.AuxNs3364 S B) (n : ℕ) {s : ℝ}
    (hs : A.AuxNs4499 (aux_sym_5050 n S) 0 s) : s ≤ n * B := by
  obtain ⟨m, V, c, X, y, hV, hc, hs⟩ := hs
  obtain ⟨hX, hle⟩ := ((aux_iff_lem_941.1 h).aux_sym_5050 n).bound hV hc
  exact (hs.resolve_left hX).trans hle
theorem ne_of_matrix_lem_4 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.AuxNs457 S) : A.auxDef_10820 t S ≠ ∞ := by
  classical
  obtain ⟨B, hB⟩ := aux_exists_lem_13 (of_matrix_lem_316 (aux_sym_9362 ℚ (Matrix.fromRows t (1 : Matrix ι ι ℤ))) h)
  exact ne_top_of_le_ne_top hB.aux_ne_lem_17 (matrix_le_lem_2 t S)

variable {α s s' : ℝ}
theorem AuxNs4499.mono {S : A.M.Sub ι} (h : A.AuxNs4499 S α s) (hs : s' ≤ s) : A.AuxNs4499 S α s' := by
  obtain ⟨n, U, a, X, y, hU, hc, hX⟩ := h
  exact ⟨n, U, a, X, y, hU, hc, hX.imp id fun h => hs.trans h⟩
theorem AuxNs4499.aux_decl_290 {S : A.M.Sub ι} (h : A.AuxNs4499 S α s) (e : ι ≃ κ) : A.AuxNs4499 (aux_decl_290 e S) α s := by
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  refine ⟨n, U, a, X, y, hU, hc.aux_sym_89 (e.sumCongr (Equiv.refl _)) ?_ (by rintro (i | i) <;> rfl), hs⟩
  rw [aux_eq_lem_14011, aux_eq_lem_1975]
theorem AuxNs4499.aux_lem_33068 (S : A.M.Sub ι) (α : ℝ) : A.AuxNs4499 S α (α * aux_sym_3844.aux_sym_6360 S) := by
  obtain ⟨X, hc⟩ := AuxNs2679.aux_lem_33068 S α
  refine aux_lem_13789 (μ := Empty) (U := isEmptyElim) (a := 0) isEmptyElim (hc.aux_sym_89 (Equiv.sumEmpty ι Empty).symm
    (aux_eq_lem_13609 aux_eq_lem_12032) fun _ => rfl) fun _ => ?_
  rw [aux_eq_zero_lem_686, sub_zero]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg
theorem AuxNs4499.aux_lem_140 {S : A.M.Sub (ι ⊕ κ)} (h' : A.AuxNs4499 (flat S) α s') (h : A.AuxNs4499 (aux_sym_8652 S) α s) :
    A.AuxNs4499 S α (s + s' + (A.auxDef_10820 (aux_sym_2340 ι κ) S).toReal) := by
  obtain ⟨n', U', a', X', y', hU', hc', hs'⟩ := h'
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  obtain ⟨X'', hX, aux_sym_1661⟩ := hc'.aux_le_lem_7448 hc
  have hα : Sum.elim (fun _ : ι => α) (fun _ : κ => α) = fun _ => α := Sum.elim_const_const α
  rw [← aux_eq_lem_9513, hα] at aux_sym_1661
  refine aux_lem_13789 (Sum.forall.2 ⟨hU, hU'⟩) aux_sym_1661 fun hfin => ?_
  obtain ⟨h₁, h_step_35875⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top hfin hX)
  obtain ⟨h_step_34654, hτ⟩ := ENNReal.add_ne_top.1 h₁
  have hle := ENNReal.toReal_mono hfin hX
  rw [ENNReal.toReal_add h₁ h_step_35875, ENNReal.toReal_add h_step_34654 hτ] at hle
  have := hs.resolve_left h_step_35875
  have := hs'.resolve_left h_step_34654
  rw [aux_eq_lem_888]
  linarith
theorem AuxNs4499.aux_decl_172 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} {β : ℝ}
    (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ α - β) (h : A.AuxNs4499 (aux_sym_4418 g S) β s) :
    A.AuxNs4499 S α (s + (A.auxDef_10820 g S).toReal - matrixLogFinsetDef g) := by
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  obtain ⟨X', y', hX, hy, hc'⟩ := hc.aux_decl_172 (a := fun _ => α) hg hab
  have aux_sym_1661 := hc'.aux_sym_89 (b := Sum.elim (fun _ => α) (Sum.elim (fun _ => β) a)) _ aux_eq_lem_11392
    (by rintro ((i | i) | i) <;> rfl)
  rw [← aux_eq_lem_12432, ← aux_eq_lem_9513] at aux_sym_1661
  refine aux_lem_13789 (Sum.forall.2 ⟨fun _ => A.aux_mem_lem_1256, hU⟩) aux_sym_1661 fun hfin => ?_
  obtain ⟨h_step_35875, hτ⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top hfin hX)
  have hle := ENNReal.toReal_mono hfin hX
  rw [ENNReal.toReal_add h_step_35875 hτ] at hle
  have := hs.resolve_left h_step_35875
  rw [aux_eq_lem_888, aux_eq_zero_lem_53]
  linarith
theorem AuxNs4499.aux_sym_2695 {S : A.M.Sub ι} {U : μ → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.aux_decl_72)
    (h : A.AuxNs4499 (aux_decl_764 S (aux_sym_10033.aux_sym_3244 U)) α s) : A.AuxNs4499 S α (s - A.sumDef_134 U fun _ => α) := by
  obtain ⟨n, V, a, X, y, hV, hc, hs⟩ := h
  have hc' := hc.aux_sym_89 (b := Sum.elim (fun _ => α) (Sum.elim (fun _ => α) a)) _ aux_eq_lem_11392
    (by rintro ((i | i) | i) <;> rfl)
  rw [← aux_eq_lem_9513] at hc'
  refine aux_lem_13789 (Sum.forall.2 ⟨hU, hV⟩) hc' fun hfin => ?_
  have := hs.resolve_left hfin
  rw [aux_eq_lem_888]
  linarith

end aux_sym_279
end aux_sym_4249
