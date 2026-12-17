module

public import Proofs.Measure.MeasurePolyZmodLe
public import Proofs.Measure.MeasurePolyZmod2
public import Proofs.Measure.MeasurePolyFilterEq
public import Proofs.Measure.MeasurePolyPrime2
import Proofs.Matrix.MatrixDetZmodEq5
import Proofs.Topology.ZmodPrimeTendstoEq

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 aux_sym_10033
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem AuxNs1909.sum_eq_lem_730 (P : AuxNs1909 p M) : P.aux_sym_318.aux_sym_181 = P.c.z.aux_sym_181 + ∑ j, ∑ a, (P.z j a).aux_sym_181 :=
  AuxNs968.sum_eq_lem_730 P P.of_zmod_lem_148
theorem AuxNs1909.sum_lem_93 (P : AuxNs1909 p M) : ∑ j, (P.aux_sym_477 j).aux_sym_181 + ∑ a, ∑ b, (P.aux_sym_5603 a b).aux_sym_181 =
    (p + 1) * (P.c.z.aux_sym_181 + ∑ j, ∑ a, (P.z j a).aux_sym_181) := AuxNs968.sum_lem_93 P
theorem AuxNs1909.aux_decl_297 (P : AuxNs1909 p M) : ∑ j, aux_sym_2804 (P.aux_sym_477 j) ^ 2 + ∑ a, ∑ b, aux_sym_2804 (P.aux_sym_5603 a b) ^ 2 -
    p * (aux_sym_2804 P.c.z ^ 2 + ∑ j, ∑ a, aux_sym_2804 (P.z j a) ^ 2) ≤ aux_sym_2804 P.aux_sym_318 ^ 2 := by
  obtain ⟨n, h₁, h₂⟩ := (P.aux_decl_171.and P.aux_decl_293).exists
  have h := h₁.trans h₂
  have hc : (Fintype.card (OnePoint (ZMod p)) : ℝ) = p + 1 := by
    have : Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
    rw [this, Fintype.card_option, ZMod.card]; push_cast; ring
  have hT := P.sum_eq_lem_730
  have hP := P.sum_lem_93
  simp only [aux_decl_680, aux_decl_620, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hc, hT] at h
  have e : ∑ a, ∑ b, (P.aux_sym_5603 a b).aux_sym_181 =
      (p + 1) * (P.c.z.aux_sym_181 + ∑ j, ∑ a, (P.z j a).aux_sym_181) - ∑ j, (P.aux_sym_477 j).aux_sym_181 := by linarith
  rw [e] at h
  nlinarith [h]
variable [CharP K p] [PerfectRing K p]
theorem aux_sym_3472 (f : ℕ) (c : AuxNs66 M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) :
    let z₀ : M.F := ((AuxNs1460.aux_decl_111 K p).Q f)⁻¹ • c.z
    let h_step_21333 : M.F := ((AuxNs1460.aux_decl_111 K p).Q f)⁻¹ • c.z'
    ∑ j, aux_sym_2804 (aux_sym_48 p (zmodFinsetDef_31 p K) (zmodDef_238 z₀ z j)) ^ 2 + ∑ a, ∑ b, aux_sym_2804 (aux_sym_48 p (zmodFinsetDef_31 p K) (zmodDef_60 z a b)) ^ 2 -
        p * (aux_sym_2804 z₀ ^ 2 + ∑ j, ∑ a, aux_sym_2804 (z j a) ^ 2) ≤
      aux_sym_2804 (aux_sym_10283 p (zmodFinsetDef_31 p K) (zmodDef_95 p fun j => (aux_sym_48 p (zmodFinsetDef_31 p K) (zmodDef_238 z₀ z j)).auxDef_6872 f OnePoint.infty c) s ⊞₂
        (p : ℝ≥0) • h_step_21333) ^ 2 := AuxNs968.le_of_zmod_sum_lem AuxNs1909.aux_decl_297 AuxNs1909.of_zmod_lem_148 f c z s
end aux_sym_4249.aux_sym_1256
