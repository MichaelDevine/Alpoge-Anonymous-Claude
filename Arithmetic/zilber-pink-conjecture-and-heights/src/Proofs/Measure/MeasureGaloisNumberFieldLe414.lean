module
public import Proofs.Measure.MeasureGaloisNumberFieldExists21
public import Proofs.Measure.MeasureGaloisNumberFieldExists22
public import Proofs.Measure.MeasureGaloisNumberFieldLt12
public import Proofs.Measure.MeasureGaloisNumberFieldEq150
public import Proofs.Measure.MeasureGaloisNumberFieldExists23
public import Proofs.Measure.MeasureGaloisNumberFieldExists19
public import Proofs.Galois.GaloisNumberFieldFinrankEq11
public import Proofs.Galois.GaloisNumberFieldDistEq13
public import Proofs.Galois.GaloisNumberFieldDistExists2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256

namespace AuxStruct6
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem aux_le_lem_7970 (c₀ : ℝ) : ∃ (aux_sym_9065 : ℝ) (m0 : ℕ), c₀ ≤ aux_sym_9065 ∧ AuxNs263 h aux_sym_9065 m0 := by
  obtain ⟨c1, h1⟩ := h.aux_exists_lem_123
  obtain ⟨c2, h2⟩ := h.aux_decl_805
  obtain ⟨aux_sym_10146, h3⟩ := h.aux_exists_lem_367
  obtain ⟨aux_sym_10046, h4⟩ := h.aux_exists_lem_114
  obtain ⟨aux_sym_4544, h5⟩ := h.aux_exists_lem_357
  obtain ⟨aux_sym_6327, aux_sym_10106⟩ := h.aux_exists_lem_172
  obtain ⟨aux_sym_6317, h7⟩ := h.aux_exists_lem_409
  obtain ⟨aux_sym_4986, h_step_21241⟩ := h.aux_exists_lem_368
  obtain ⟨aux_sym_9575, h_step_256⟩ := h.aux_exists_lem_201
  obtain ⟨aux_sym_6475, h_step_42554⟩ := h.aux_exists_lem_134
  obtain ⟨aux_sym_7589, h_step_11541⟩ := h.aux_exists_lem_415
  obtain ⟨m0, h_step_50904, hm0, h12⟩ := h.aux_lt_lem_691
  have hD : (0 : ℝ) ≤ Fintype.card h.D := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ m0 := Nat.cast_nonneg _
  have a0 := abs_nonneg c₀
  have ha := And.intro (And.intro (abs_nonneg c1) (abs_nonneg c2)) (And.intro (abs_nonneg aux_sym_10146) (abs_nonneg aux_sym_10046))
  have hb := And.intro (And.intro (abs_nonneg aux_sym_4544) (abs_nonneg aux_sym_6327)) (And.intro (abs_nonneg aux_sym_6317) (abs_nonneg aux_sym_4986))
  have hc := And.intro (And.intro (abs_nonneg aux_sym_9575) (abs_nonneg aux_sym_6475)) (And.intro (abs_nonneg aux_sym_7589) (abs_nonneg h_step_50904))
  obtain ⟨⟨a1, a2⟩, a3, aux_sym_6438⟩ := ha
  obtain ⟨⟨aux_sym_6135, aux_sym_1912⟩, a7, aux_sym_10581⟩ := hb
  obtain ⟨⟨aux_sym_6807, h_step_28555⟩, h_step_54587, h_step_1329⟩ := hc
  set aux_sym_9065 : ℝ := 100 + Fintype.card h.D + m0 + |c₀| + (|c1| + |c2| + |aux_sym_10146| + |aux_sym_10046| + |aux_sym_4544| + |aux_sym_6327| + |aux_sym_6317| + |aux_sym_4986| + |aux_sym_9575| +
    |aux_sym_6475| + |aux_sym_7589| + |h_step_50904|) with aux_sym_10160
  refine ⟨aux_sym_9065, m0, by linarith [le_abs_self c₀], ?_⟩
  exact
    { hundred := by linarith
      aux_sym_2988 := by linarith
      fld_2322 := hm0
      fld_754 := by linarith
      aux_sym_8746 := h1 aux_sym_9065 (by linarith [le_abs_self c1])
      box := h2 aux_sym_9065 (by linarith [le_abs_self c2])
      aux_sym_6848 := h3 aux_sym_9065 (by linarith [le_abs_self aux_sym_10146])
      aux_sym_8456 := h4 aux_sym_9065 (by linarith [le_abs_self aux_sym_10046])
      fld_784 := h5  aux_sym_9065 (by linarith [le_abs_self aux_sym_4544])
      node := aux_sym_10106 aux_sym_9065 (by linarith [le_abs_self aux_sym_6327])
      fld_834 := h7 aux_sym_9065 (by linarith [le_abs_self aux_sym_6317])
      fld_1012 := h_step_21241 aux_sym_9065 (by linarith [le_abs_self aux_sym_4986])
      goodReduction := h_step_256 aux_sym_9065 (by linarith [le_abs_self aux_sym_9575])
      cover := h_step_42554 aux_sym_9065 (by linarith [le_abs_self aux_sym_6475])
      house := h_step_11541 aux_sym_9065 (by linarith [le_abs_self aux_sym_7589])
      short := h12 aux_sym_9065 (by linarith [le_abs_self h_step_50904]) }

end AuxStruct6

end aux_sym_9833.Field
