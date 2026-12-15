import Proofs.ArtinGalois.Data2SumProdStruct
import Proofs.ArtinGalois.Data2ArtinGaloisNe

noncomputable section

namespace Arithmetic2.Parshin.Data2

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

theorem artin_galois_eq_lem_9398 : IsSchemesCurvesEqPred132 := by
  intro sp I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hl X₀ X σ hX hσ g n₀ n₁ N L z s b e hf
  obtain ⟨j, l, l', h1, h2, h3⟩ := hf.x
  have hb (w : ℕ) (hw : w ∈ convex_measure_le_of_zmod_lem n₀ n₁) : ∀ᶠ i in U, LinearRecurrenceNs4 (X i) w (fun j => Φ i (e w j)) ∧
      ∃ J : Fin (dim g w) → ℕ × ℕ × ℕ, (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : k) ∉ Set.range fun j => φ i (b j)) ∧
        ∀ a j, core_arithmetic_iff_lem_726 (X i) (fun j => Φ i (z j)) (J j) (Φ i (e w a)) = if a = j then 1 else 0 := by
    obtain ⟨h4, J, h5, core_arithmetic_eq_lem_23628⟩ := hf.basis w hw
    filter_upwards [(sp.forms I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ w).2 (hf.genus ▸ hf.low.1)
      (by have := artin_galois_le_lem_296 hf.low.2.1 hf.low.2.2 hw; omega) _ _ h4,
      eventually_all.mpr fun j => artin_galois_iff_lem_702 hl.const b (J j).1, artin_galois_eventually_lem_106 hl.const, eventually_all.mpr fun a =>
      eventually_all.mpr fun j => (sp.card_prod_le_lem_2 I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ).2.1 z (J j) (e w a)] with i a1 a2 a3 polynomial_rings_le_lem_1128
    exact ⟨a1, J, fun j => ⟨(h5 j).1, (a2 j).mpr (h5 j).2⟩, fun a j => by rw [polynomial_rings_le_lem_1128, core_arithmetic_eq_lem_23628, a3]⟩
  filter_upwards [(eventually_all_finset _).mpr hb, (sp.canon I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ).2.2, hX,
    artin_galois_le_lem_1072 hl (z j) l l', (sp.val_fld_442 I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ s b).1,
    eventually_all.mpr fun j => hl.const.matrix_linear_ne_zero_lem_18 (hf.ne j), artin_galois_eventually_lem_26 sp hl hX] with i a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 a7
  refine ⟨hf.low, a2.trans hf.genus, ⟨j, l, l', h1, h2, by rw [a3, h3, polynomial_rings_le_lem_1128]⟩, polynomial_rings_le_lem_1056.mpr hf.branch, polynomial_rings_exists_lem_148, ⟨?_, hf.coreArithmeticDef_826.2⟩, a1⟩
  have := hf.coreArithmeticDef_826.1
  rwa [ConvexMeasureNs1206, ← a7] at this

end Arithmetic2.Parshin.Data2
