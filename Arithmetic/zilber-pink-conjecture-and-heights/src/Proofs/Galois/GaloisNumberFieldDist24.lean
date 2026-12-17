module
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Galois.GaloisNumberFieldMatrix39

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

namespace AuxStruct6
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem small (p : aux_sym_360 L) (y : h.W.M.F) (n : (h.A.res p.1.P).M.F) (hn : AuxNs3846 n) :
    aux_sym_2804 (aux_sym_10645 y) ≤ dist (h.auxDef_6224 p y) n := by
  have hK := aux_lem_2902 (X := h.W.M.F)
  have hK' := aux_lem_2902 (X := (h.A.res p.1.P).M.F)
  have hpc := dist_le_lem_121 hK.1 hK.2 y
  have hθ : aux_sym_6945 (aux_sym_10645 y) := hpc.1
  have hinv : aux_sym_6945 (h.auxDef_6224 p (aux_sym_10645 y)) := fun g => by
    rw [AuxStruct53.aux_eq_lem_22, ← h.aux_lem_31005, ← AuxStruct53.aux_eq_lem_22, hθ g]
  have hny := (h.aux_eq_lem_3563 p y).2
  have h_step_23168 := (h.aux_eq_lem_3563 p (aux_sym_10645 y)).2
  have hd := h.aux_lem_20003 p y (aux_sym_10645 y)
  have h2 : aux_sym_6129 y (aux_sym_10645 y) ≤ aux_sym_6129 (h.auxDef_6224 p y) (h.auxDef_6224 p (aux_sym_10645 y)) := by
    unfold aux_sym_6129
    rw [hny, h_step_23168]
    have := pow_le_pow_left₀ dist_nonneg hd 2
    linarith
  have h1 : aux_sym_6129 y (aux_sym_10645 y) = aux_sym_2804 (aux_sym_10645 y) ^ 2 := hpc.2.1
  have h_step_10880 := dist_le_lem_121 hK'.1 hK'.2 (h.auxDef_6224 p y)
  have h3 : aux_sym_6129 (h.auxDef_6224 p y) (h.auxDef_6224 p (aux_sym_10645 y)) ≤ aux_sym_6129 (aux_sym_10645 (h.auxDef_6224 p y)) (h.auxDef_6224 p (aux_sym_10645 y)) :=
    h_step_10880.2.2.1 _ hinv
  have h4 : ∀ a b : (h.A.res p.1.P).M.F, aux_sym_6129 a b ≤ aux_sym_2804 a * aux_sym_2804 b := fun a b => by
    have hab : |aux_sym_2804 a - aux_sym_2804 b| ≤ dist a b := abs_dist_sub_le a b 0
    have hsq : (aux_sym_2804 a - aux_sym_2804 b) ^ 2 ≤ dist a b ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hab 2
    unfold aux_sym_6129
    nlinarith
  have h5 : aux_sym_2804 (aux_sym_10645 (h.auxDef_6224 p y)) ≤ dist (h.auxDef_6224 p y) n := by
    have aux_sym_1930 : aux_sym_10645 n = 0 := (aux_iff_lem_2107 n).1 hn
    have hl := (AuxNs355.aux_lem_19695 (hK'.1.aux_sym_571 hK'.2)).dist_le_mul (h.auxDef_6224 p y) n
    simp only [NNReal.coe_one, one_mul] at hl
    calc aux_sym_2804 (aux_sym_10645 (h.auxDef_6224 p y)) = dist (aux_sym_10645 (h.auxDef_6224 p y)) (aux_sym_10645 n) := by rw [aux_sym_1930]; rfl
      _ ≤ dist (h.auxDef_6224 p y) n := hl
  have ha : 0 ≤ aux_sym_2804 (aux_sym_10645 y) := dist_nonneg
  have hb : 0 ≤ aux_sym_2804 (aux_sym_10645 (h.auxDef_6224 p y)) := dist_nonneg
  have h_step_7688 : aux_sym_2804 (aux_sym_10645 y) ^ 2 ≤ aux_sym_2804 (aux_sym_10645 (h.auxDef_6224 p y)) * aux_sym_2804 (aux_sym_10645 y) := by
    have := h4 (aux_sym_10645 (h.auxDef_6224 p y)) (h.auxDef_6224 p (aux_sym_10645 y))
    rw [h_step_23168] at this
    linarith
  have hle : aux_sym_2804 (aux_sym_10645 y) ≤ aux_sym_2804 (aux_sym_10645 (h.auxDef_6224 p y)) := by
    by_contra hc
    push_neg at hc
    nlinarith
  exact hle.trans h5

end AuxStruct6

end aux_sym_9833.Field
