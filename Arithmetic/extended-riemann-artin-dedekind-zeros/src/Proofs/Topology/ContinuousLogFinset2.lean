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

private theorem continuous_of_option_lem (F : Flat) {Y : Type} [Fintype Y] (S : (Option V → Y) → ℚ)
    (y : V → AuxNs119) :
    Continuous fun q => F.val (aux_sym_2072 S (optionDef_142 q y)) :=
  continuousOn_univ.1 ((convex_of_option_lem F S y).continuousOn isOpen_univ)

private theorem aux_mem_lem_6 (o b : AuxNs119) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : 0 < t) :
    AffineMap.lineMap o b s ∈ segment ℝ o (AffineMap.lineMap o b t) := by
  rw [segment_eq_image_lineMap]
  exact ⟨s / t, ⟨div_nonneg hs ht.le, div_le_one_of_le₀ hst ht.le⟩, by
    rw [AffineMap.lineMap_lineMap_right, div_mul_cancel₀ _ ht.ne']⟩

theorem log_card_le_lem_31 (F : Flat) {G I : Type} [Group G] [Fintype I] [DecidableEq I] [Nonempty I]
    [MulAction G I] [MulAction.IsPretransitive G I] {T : (V → X) → ℚ} (h0 : T ≠ 0) {u : V}
    {c : X → I} (hG : AuxNs3684 G T u c) (y : V → AuxNs119) (b : AuxNs119) :
    F.val (aux_sym_2072 T y) + (F.g (optionDef_142 b y) - F.g y) * Real.log (Fintype.card I) ≤
      F.val (aux_sym_2072 (optionDef_22 T u c) (optionDef_142 b y)) := by
  have key := aux_lem_14873
    (𝔲 := fun r => F.val (aux_sym_2072 (optionDef_22 T u c) (optionDef_142 (AffineMap.lineMap (y u) b r) y)))
    (h := fun r => F.g (optionDef_142 (AffineMap.lineMap (y u) b r) y) * Real.log (Fintype.card I))
    ((continuous_of_option_lem F _ y).comp AffineMap.lineMap_continuous)
    ((((continuous_of_option_lem F _ y).div_const _).comp AffineMap.lineMap_continuous).mul
      continuous_const) fun η r hη hr hr1 => by
      have := aux_sym_302 F hG h0
        (aux_mem_lem_6 (y u) b (sub_nonneg.2 hr) (by linarith) (hη.trans_le hr))
        (aux_mem_lem_6 (y u) b (by linarith) (le_add_of_nonneg_right hη.le)
          (by linarith))
        (by simp [AffineMap.lineMap_apply_module]; module)
      linarith
  have hr : Set.range (optionDef_142 (y u) y) = Set.range y := by
    ext; constructor
    · rintro ⟨_ | v, rfl⟩ <;> exact ⟨_, rfl⟩
    · exact fun ⟨v, h⟩ => ⟨some v, h⟩
  simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, F.aux_eq_lem_2826 hr] at key
  linarith [aux_le_lem_1524 T u c F.toAuxStruct18 y]

end aux_sym_4249.AuxNs65.AuxNs4664
