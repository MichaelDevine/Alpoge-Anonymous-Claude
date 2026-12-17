module

public import Proofs.Measure.MeasurePolyMatrixDefs3
public import Proofs.Measure.MeasurePolyMatrix8
import Proofs.Finset.FinsetSumDefs

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 aux_sym_10033 Matrix
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K}

omit [Infinite K] in
theorem aux_eq_lem_12430 (G : AuxStruct56 M) (P : ℤ → M.Sub Unit) (anti : Antitone P) (c₁ : ∀ i, IsCompl (P i) (G.aux_sym_117 i))
    (c₂ : ∀ i, IsCompl (P i) (G.aux_decl_218 (-i)))
    (k₁ : ∀ (n : ℕ) j, (P j).linearMapDef_4 (G.aux_sym_262 (auxDef_8940 K (-1) 0 n)) ≤ P (j - n))
    (k₂ : ∀ (n : ℕ) j, (P j).linearMapDef_4 (G.aux_sym_262 (auxDef_8940 K 1 1 n)) ≤ P (j - n)) :
    ∃ S : AuxStruct330 M, S.toAuxStruct56 = G ∧ (∀ i, (G.aux_decl_218 i).linearMapDef_4 (S.u 1) = P i) ∧
      ∀ T, (∀ i, Stab (G.π i) T) → (∀ i, AuxNs55 (P i) (G.aux_sym_117 i) T) → (∀ i, AuxNs55 (P i) (G.aux_decl_218 (-i)) T) →
        S.AuxNs99 T := by
  obtain ⟨U, u, hu⟩ := AuxNs2227.aux_lem_7597 G anti c₁ k₁
  obtain ⟨V, v, aux_sym_6589⟩ := AuxNs2227.aux_lem_7597 G.aux_decl_442 anti (fun i => AuxNs2227.aux_eq_lem_5480 G i ▸ c₂ i) fun n j => by
    have : (fun i => auxDef_8940 K (-1) 0 n (-i - 1)) = auxDef_8940 K 1 1 n := funext fun i => by
      simp only [auxDef_8940]
      congr 2
      ring
    rw [AuxNs2227.aux_eq_lem_8481, this]
    exact k₂ n j
  have top : ∀ i (l : ℕ), G.aux_decl_442.π (-(i + l) - 1 + l) = G.π i := fun i l => congrArg G.π (by ring)
  refine ⟨⟨G, U, V, u, v, hu.zero, aux_sym_6589.zero, hu.deg, fun i l => ?_, hu.low, hu.up, fun β i l => ?_, fun β i j hij => ?_,
    hu.add, aux_sym_6589.add, fun i => ?_⟩, rfl, hu.flag, fun T hT h₁ h₂ => ⟨hT, fun l => ⟨hu.aux_sym_472 T hT h₁ l, ?_⟩⟩⟩
  · simpa only [top, AuxNs2227.aux_eq_lem_11107] using aux_sym_6589.deg (-(i + l) - 1) l
  · simpa only [top, AuxNs2227.aux_eq_lem_11107] using aux_sym_6589.low β (-(i + l) - 1) l
  · simpa only [AuxNs2227.aux_eq_lem_11107] using aux_sym_6589.up β (-i - 1) (-j - 1) (by omega)
  · rw [hu.flag, ← G.aux_eq_lem_6329, aux_sym_6589.flag]
  · exact aux_sym_6589.aux_sym_472 T (fun i => hT _) (fun i => AuxNs2227.aux_eq_lem_5480 G i ▸ h₂ i) l
end aux_sym_4249.aux_sym_1256
