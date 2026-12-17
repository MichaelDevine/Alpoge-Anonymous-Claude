module

public import Proofs.Measure.MeasureMatrixFilterLe8
import Proofs.Matrix.MatrixLogEnnreal11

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
  ∃ (n : ℕ) (U : Fin n → A.M.Sub Unit) (a : Fin n → ℝ) (X : ℝ≥0∞) (y : ℝ),
    (∀ j, U j ∈ A.aux_decl_72) ∧
    A.AuxNs2679 (ι ⊕ Fin n) (aux_decl_764 S (aux_sym_10033.aux_sym_3244 U)) (Sum.elim (fun _ => α) a) 0 X y ∧
    (X = ∞ ∨ s ≤ X.toReal + y - A.sumDef_134 U a)

variable {A}
private theorem aux_iff_lem_941 {S : A.M.Sub ι} {B : ℝ} : A.AuxNs3364 S B ↔ A.AuxNs3358 S B := by
  constructor
  · rintro ⟨n, U, a₀, hU, h⟩
    refine ⟨Fin n, inferInstance, U, a₀, hU, fun S' a' X y hc => ?_⟩
    obtain ⟨X', y', hX, hy, hc⟩ := h S' a' X y hc
    exact ⟨X', y', hX, by linarith, hc⟩
  · rintro ⟨ν, _, U, a₀, hU, h⟩
    let e := Fintype.equivFin ν
    refine ⟨_, U ∘ e.symm, a₀ ∘ e.symm, fun _ => hU _, fun S' a' X y hc => ?_⟩
    obtain ⟨X', y', hX, hy, hc⟩ := ((h S' a').trans (aux_sym_57.left (b := a₀ ∘ e.symm) e
      (aux_sym_10005.aux_eq_lem_13813 e U) fun i => congrArg a₀ (e.symm_apply_apply i))) X y hc
    have := aux_eq_lem_13822 (A := A) e.symm U a₀
    exact ⟨X', y', hX, by linarith, hc⟩

private theorem aux_lem_13789 {S : A.M.Sub ι} {α s : ℝ} {U : μ → A.M.Sub Unit} {a : μ → ℝ} {X y}
    (hU : ∀ j, U j ∈ A.aux_decl_72)
    (hc : A.AuxNs2679 (ι ⊕ μ) (aux_decl_764 S (aux_sym_10033.aux_sym_3244 U)) (Sum.elim (fun _ => α) a) 0 X y)
    (hs : X ≠ ∞ → s ≤ X.toReal + y - A.sumDef_134 U a) : A.AuxNs4499 S α s := by
  let e := Fintype.equivFin μ
  refine ⟨_, U ∘ e.symm, a ∘ e.symm, X, y, fun _ => hU _, hc.aux_sym_89 ((Equiv.refl ι).sumCongr e)
    (by rw [aux_sym_10005.aux_eq_lem_14011, aux_sym_10005.aux_eq_lem_1975, aux_sym_10005.aux_eq_lem_13813]) (by simp), ?_⟩
  rw [aux_eq_lem_13822]
  exact (em (X = ∞)).imp_right hs

theorem aux_exists_lem_583 {S : A.M.Sub ι} (h : A.AuxNs457 S) : ∃ B, A.AuxNs3364 S B :=
  (aux_exists_lem_13 h).imp fun _ => aux_iff_lem_941.2

theorem AuxNs3364.le {S : A.M.Sub ι} {B : ℝ} (h : A.AuxNs3364 S B) (n : ℕ) {s : ℝ}
    (hs : A.AuxNs4499 (aux_sym_5050 n S) 0 s) : s ≤ n * B := by
  obtain ⟨m, U, a, X, y, hU, hc, hs⟩ := hs
  obtain ⟨hX, hb⟩ := ((aux_iff_lem_941.1 h).aux_sym_5050 n).bound hU hc
  exact hs.elim (absurd · hX) fun hs => by linarith

theorem ne_of_matrix_lem_4 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.AuxNs457 S) : A.auxDef_10820 t S ≠ ∞ := by
  classical
  obtain ⟨B, hB⟩ := aux_exists_lem_13 h
  obtain ⟨B', hB'⟩ := hB.aux_sym_4418 (g := Matrix.fromRows t 1) fun v w hvw => by
    have := congrArg (· ∘ Sum.inr) hvw
    simp only [Matrix.fromRows_mulVec, Sum.elim_comp_inr] at this
    convert this using 1 <;> exact (Matrix.one_mulVec _).symm
  exact ne_top_of_le_ne_top hB'.aux_ne_lem_17 (matrix_le_lem_2 t S)

variable {α s s' : ℝ}
theorem AuxNs4499.mono {S : A.M.Sub ι} (h : A.AuxNs4499 S α s) (hs : s' ≤ s) :
    A.AuxNs4499 S α s' := by
  obtain ⟨n, U, a, X, y, hU, hc, h⟩ := h
  exact ⟨n, U, a, X, y, hU, hc, h.imp_right hs.trans⟩

theorem AuxNs4499.aux_decl_290 {S : A.M.Sub ι} (h : A.AuxNs4499 S α s) (e : ι ≃ κ) :
    A.AuxNs4499 (aux_decl_290 e S) α s := by
  obtain ⟨n, U, a, X, y, hU, hc, h⟩ := h
  exact ⟨n, U, a, X, y, hU, hc.aux_sym_89 (e.sumCongr (Equiv.refl _))
    (by rw [aux_sym_10005.aux_eq_lem_14011, aux_sym_10005.aux_eq_lem_1975]) (by simp), h⟩

theorem AuxNs4499.aux_lem_33068 (S : A.M.Sub ι) (α : ℝ) : A.AuxNs4499 S α (α * aux_sym_3844.aux_sym_6360 S) := by
  obtain ⟨X, hc⟩ := AuxNs2679.aux_lem_33068 S α
  refine ⟨0, Fin.elim0, Fin.elim0, X, _, fun j => j.elim0, hc.aux_sym_89
    (Equiv.sumEmpty ι (Fin 0)).symm (aux_sym_10005.aux_eq_lem_13609 aux_sym_10005.aux_eq_lem_12032) fun _ => rfl, .inr ?_⟩
  rw [aux_eq_zero_lem_686]
  linarith [ENNReal.toReal_nonneg (a := X)]

theorem AuxNs4499.aux_lem_140 {S : A.M.Sub (ι ⊕ κ)} (h' : A.AuxNs4499 (flat S) α s')
    (h : A.AuxNs4499 (aux_sym_8652 S) α s) :
    A.AuxNs4499 S α (s + s' + (A.auxDef_10820 (aux_sym_2340 ι κ) S).toReal) := by
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  obtain ⟨n', U', a', X', y', hU', hc', hs'⟩ := h'
  obtain ⟨X'', hX, aux_sym_1661⟩ := AuxNs2679.aux_le_lem_7448 hc' hc
  rw [← aux_sym_10005.aux_eq_lem_9513, Sum.elim_lam_const_lam_const] at aux_sym_1661
  refine aux_lem_13789 (U := Sum.elim U U') (a := Sum.elim a a') (Sum.forall.2 ⟨hU, hU'⟩) aux_sym_1661
    fun hfin => ?_
  obtain ⟨h12, h0⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top hfin hX)
  obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.1 h12
  have := ENNReal.toReal_mono hfin hX
  rw [ENNReal.toReal_add h12 h0, ENNReal.toReal_add h1 h2] at this
  rw [aux_eq_lem_888]
  linarith [hs.resolve_left h0, hs'.resolve_left h1]

theorem AuxNs4499.aux_decl_172 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι}
    {β : ℝ} (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ α - β)
    (h : A.AuxNs4499 (aux_sym_4418 g S) β s) :
    A.AuxNs4499 S α (s + (A.auxDef_10820 g S).toReal - matrixLogFinsetDef g) := by
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  obtain ⟨X', y', hX, hy, hc'⟩ := AuxNs2679.aux_decl_172 (a := fun _ => α) (b := fun _ => β) hg hab hc
  refine aux_lem_13789 (U := Sum.elim (fun _ : κ => ⊥) U) (a := Sum.elim (fun _ => β) a)
    (Sum.forall.2 ⟨fun _ => A.aux_mem_lem_1256, hU⟩) (hc'.aux_sym_89 (Equiv.sumAssoc ι κ (Fin n))
      (by rw [aux_sym_10005.aux_eq_lem_11392, aux_sym_10005.aux_eq_lem_9513, aux_sym_10005.aux_eq_lem_12432]) (by simp))
    fun hfin => ?_
  obtain ⟨h0, h1⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top hfin hX)
  have := ENNReal.toReal_mono hfin hX
  rw [ENNReal.toReal_add h0 h1] at this
  rw [aux_eq_lem_888, aux_eq_zero_lem_53]
  linarith [hs.resolve_left h0]

theorem AuxNs4499.aux_sym_2695 {S : A.M.Sub ι} {U : μ → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.aux_decl_72)
    (h : A.AuxNs4499 (aux_decl_764 S (aux_sym_10033.aux_sym_3244 U)) α s) :
    A.AuxNs4499 S α (s - A.sumDef_134 U fun _ => α) := by
  obtain ⟨n, V, a, X, y, hV, hc, hs⟩ := h
  refine aux_lem_13789 (U := Sum.elim U V) (a := Sum.elim (fun _ => α) a) (Sum.forall.2 ⟨hU, hV⟩)
    (hc.aux_sym_89 (Equiv.sumAssoc ι μ (Fin n)) (by rw [aux_sym_10005.aux_eq_lem_11392, aux_sym_10005.aux_eq_lem_9513])
      (by simp)) fun hfin => ?_
  rw [aux_eq_lem_888]
  linarith [hs.resolve_left hfin]

end aux_sym_279
end aux_sym_4249
