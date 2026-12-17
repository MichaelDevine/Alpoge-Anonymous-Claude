module

public import Proofs.Finset.FinsetOption4
import Proofs.Topology.TendstoNhdsFilterLe22
import Proofs.Convex.ConvexFinsetOptionLe2
import Proofs.Finset.LogFinsetCardLe17

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4664
variable {V X : Type} [Fintype V] [DecidableEq V] [Fintype X]

private theorem continuous_of_option_lem (F : Flat) {Y : Type} [Fintype Y] (S : (Option V → Y) → ℚ) (y : V → AuxNs119) :
    Continuous fun q => F.val (aux_sym_2072 S (optionDef_142 q y)) :=
  continuousOn_univ.1 ((convex_of_option_lem F S y).continuousOn isOpen_univ)

private theorem aux_mem_lem_6 (o b : AuxNs119) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 < t) :
    AffineMap.lineMap o b s ∈ segment ℝ o (AffineMap.lineMap o b t) := by
  rw [segment_eq_image_lineMap]
  refine ⟨s / t, ⟨by positivity, (div_le_one ht).2 hst⟩, ?_⟩
  rw [AffineMap.lineMap_lineMap_right]
  congr 1
  field_simp

theorem log_card_le_lem_31 (F : Flat) {G I : Type} [Group G] [Fintype I] [DecidableEq I] [Nonempty I] [MulAction G I]
    [MulAction.IsPretransitive G I] {T : (V → X) → ℚ} (h0 : T ≠ 0) {u : V} {c : X → I} (hG : AuxNs3684 G T u c)
    (y : V → AuxNs119) (b : AuxNs119) :
    F.val (aux_sym_2072 T y) + (F.g (optionDef_142 b y) - F.g y) * Real.log (Fintype.card I) ≤
      F.val (aux_sym_2072 (optionDef_22 T u c) (optionDef_142 b y)) := by
  let pt : ℝ → AuxNs119 := AffineMap.lineMap (y u) b
  have aux_sym_2202 : Continuous pt := AffineMap.lineMap_continuous
  have total := aux_lem_14873 (𝔲 := fun t => F.val (aux_sym_2072 (optionDef_22 T u c) (optionDef_142 (pt t) y)))
    (h := fun t => F.g (optionDef_142 (pt t) y) * Real.log (Fintype.card I)) ((continuous_of_option_lem F _ y).comp aux_sym_2202)
    ((((continuous_of_option_lem F _ y).comp aux_sym_2202).div_const _).mul_const _) fun η r hη hr h1 => by
      rw [← sub_mul]
      refine aux_sym_302 F hG h0 (aux_mem_lem_6 _ _ (by linarith) (by linarith) (by linarith))
        (aux_mem_lem_6 _ _ (by linarith) (by linarith) (by linarith)) ?_
      simp only [pt, AffineMap.lineMap_apply_module]
      module
  have start : F.g (optionDef_142 (y u) y) = F.g y := F.aux_eq_lem_2826 <| by
    ext q
    simpa [Option.exists] using fun h => ⟨u, h⟩
  have aux_sym_9018 := aux_le_lem_1524 T u c F.toAuxStruct18 y
  simp only [pt, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, start] at total
  rw [sub_mul]
  linarith

end aux_sym_4249.AuxNs65.AuxNs4664
