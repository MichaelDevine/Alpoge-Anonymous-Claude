module

public import Proofs.Measure.MeasureZmodPrimeEq65
import Proofs.Measure.MeasureLinIndepZmod

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1594
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M}
  {a₂ : AuxStruct247 (AuxNs6406 p) N}
open AuxNs112 AuxNs5822

theorem eq_zero_of_zmod_lem_21 {n : ℕ} (hn : n ≠ 1) (s : OnePoint (ZMod p)) :
    finsuppDef_53 p 2 ((aux_sym_1669 p auxDef_5722 (primeDef_163 p 0 n)).1 (zmodDef_275 s)) = 0 := by
  have h₁ : (aux_sym_1669 p auxDef_5722 (primeDef_163 p 0 n)).1 (e p 1) = e p (n + 1) := by
    simpa using aux_eq_lem_6271 auxDef_5722 (primeDef_163 p 0 n) (e p 0)
  induction s using OnePoint.rec <;>
    simp [zmodDef_275, h₁, aux_eq_lem_13919 auxDef_5722 _ aux_lem_27049, show (2 : ℕ) ≠ n + 1 by omega]

theorem aux_ne_zero_lem_969 {v : auxDef_270 p} (aux_sym_6589 : v ≠ 0) (h : finsuppDef_53 p 2 v = 0) :
    ∃ j, finsuppDef_53 p 2 (e p j) = 0 ∧ zmodFinsuppDef_2 v (e p j) ≠ 0 := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 aux_sym_6589
  refine ⟨j, ?_, by rwa [aux_eq_lem_4185, aux_eq_lem_14017]⟩
  rw [aux_sym_928, ite_eq_right_iff]
  rintro rfl
  exact absurd h hj

theorem aux_eq_zero_lem_113 (X : AuxNs112 a) {A : M.Sub Unit}
    (hA : ∀ v ψ, finsuppDef_53 p 2 v = 0 → AuxNs5229 p ψ → ψ v ≠ 0 → aux_sym_6440.AuxNs6352 (X.F v) (X.H ψ) A)
    {v : auxDef_270 p} (aux_sym_6589 : v ≠ 0) (h : finsuppDef_53 p 2 v = 0) :
    aux_sym_6129 (aux_sym_6440.aux_sym_294 A) (X.F v) = 0 ∧ aux_sym_6129 (aux_sym_6440.aux_sym_294 A) (X.H (zmodFinsuppDef_2 v)) = 0 := by
  obtain ⟨j, hj2, hj⟩ := aux_ne_zero_lem_969 aux_sym_6589 h
  have h_step_9721 : finsuppDef_53 p j v ≠ 0 := by rwa [aux_eq_lem_4185, aux_eq_lem_14017] at hj
  exact ⟨(X.aux_eq_zero_lem_1982 (.inr (aux_lem_23404 2)) hA h (aux_lem_23404 j) h_step_9721).1,
    (X.aux_eq_zero_lem_1982 (.inr (aux_lem_23404 2)) hA hj2 (aux_lem_29642 aux_sym_6589) hj).2⟩
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : AuxNs112 a₂}
  (Φ : AuxNs473 X 0)
variable {i : AuxNs651 a a₂} (hΦ : Φ.aux_sym_8606 i) {z : M.F} (h₀ : aux_sym_6129 (i.aux_sym_4638 z) (X.h 0) = 0)
  (hz : ∀ v ≠ 0, finsuppDef_53 p 2 v = 0 → aux_sym_6129 (i.aux_sym_4638 z) (X.F v) = 0)
include hΦ h₀ hz
theorem aux_le_lem_4654 {n : ℕ} (hn : n ≠ 1) : 0 ≤ aux_sym_6129 (i.aux_sym_4638 z) (Φ.H (e p n)) := by
  set g := aux_sym_1669 p auxDef_5722 (primeDef_163 p 0 n)
  have back : a₂.aux_sym_4638 g (i.aux_sym_4638 (a.aux_sym_4638 g⁻¹ z)) = i.aux_sym_4638 z := by
    rw [i.aux_eq_lem_14431, ← AuxStruct247.aux_eq_lem_7609, mul_inv_cancel, AuxStruct247.aux_eq_lem_5438]
  have h_step_45341 : ∀ v ≠ 0, aux_sym_6129 (i.aux_sym_4638 (a.aux_sym_4638 g⁻¹ z)) (X.F v) = aux_sym_6129 (i.aux_sym_4638 z) (X.F (g.1 v)) :=
    fun v aux_sym_6589 => by rw [← back, ← X.fld_196 _ _ aux_sym_6589, aux_eq_lem_15209]
  have hf := h_step_45341 _ (aux_ne_zero_lem_5 0)
  rw [aux_eq_lem_13919 auxDef_5722 _ aux_lem_27049, hz _ (aux_ne_zero_lem_5 0) (by simp)] at hf
  have hh : aux_sym_6129 (i.aux_sym_4638 (a.aux_sym_4638 g⁻¹ z)) (X.h 0) = 0 := by rw [← aux_eq_lem_15209 a₂ g, back, aux_eq_lem_15031, h₀]
  have pos := hΦ.1 _ ((aux_lem_22008 X 0).aux_lem_31647 (by rw [hf, hh, add_zero]))
  rw [Finset.sum_eq_zero fun s _ => by
    rw [aux_sym_876, h_step_45341 _ (ne_zero_of_zmod_lem_21 s)]
    exact hz _ ((LinearEquiv.map_ne_zero_iff _).2 (ne_zero_of_zmod_lem_21 s)) (eq_zero_of_zmod_lem_21 hn s)] at pos
  rw [← Equiv.swap_apply_left 0 n, ← aux_eq_lem_15887, ← Φ.fld_2958 _ _ (aux_ne_zero_lem_5 0), ← back, aux_eq_lem_15209, aux_sym_876]
  simpa using pos
theorem aux_le_lem_2453 : 0 ≤ aux_sym_6129 (i.aux_sym_4638 z) Φ.aux_sym_3452 := by
  have hb : 0 ≤ aux_sym_6129 Φ.b (i.aux_sym_4638 z) := Φ.aux_sym_8974.le_of_eventually_filter_lem_16 ((eventually_gt_atTop 1).mono fun n hn =>
    aux_sym_876 (i.aux_sym_4638 z) _ ▸ aux_le_lem_4654 Φ hΦ h₀ hz hn.ne')
  have := aux_lem_27896 (i.aux_sym_4638 z) Φ.b ((((p : ℝ≥0) + 1) / 2) • X.h 0)
  rw [eq_of_nnreal_lem_359, h₀, mul_zero, aux_sym_876 (i.aux_sym_4638 z)] at this
  rw [AuxNs473.aux_sym_3452]
  linarith

end aux_sym_4249.aux_sym_1256.AuxNs1594
