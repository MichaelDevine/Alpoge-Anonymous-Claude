import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation29
import Proofs.IntermediateField.IntermediateFieldDerivationFinrankNe

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxStruct29

open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val
open scoped Classical NNReal

theorem aux_lem_10553 : auxDef_12262 := by
  intro sp I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hl X₀ X σ hX hσ S D h_step_19176 hD
  subst h_step_19176
  have hg : 2 ≤ aux_sym_2928 k₀ F₀ := hD.aux_sym_2928 ▸ hD.low.1
  have aux_sym_6762 := sp.aux_sym_4531 I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ
  have hc (ν : Fin S.g) : ∀ᶠ i in U, (D.push (X i) (φ i) (Φ i) (σ i)).aux_decl_164 ν = (D.aux_decl_164 ν).map (φ i) := by
    filter_upwards [aux_eq_lem_617 hσ D.Q (D.G ν 2), aux_eq_lem_617 hσ D.Q (D.G ν S.n₀), aux_eq_lem_617 hσ D.Q fun j => D.X.D (D.G ν S.n₀ j),
      aux_eq_lem_617 hσ D.Q (D.G ν S.n₁), aux_eq_lem_617 hσ D.Q (D.G ν (2 * S.n₀ + S.n₁ - 1)),
      aux_eq_lem_617 hσ D.Q (D.G ν (2 * S.n₀ + S.n₁ + 1)), hX,
      eventually_all.mpr fun j => sp.deriv I U k₀ F₀ k F φ Φ hl D.X (fun i => (X i).D) (D.G ν S.n₀ j),
      eventually_all.mpr fun a => eventually_all.mpr fun j => sp.aux_sym_1882 I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ S.s D.b
        (D.u a) hD.branch _ (AuxNs146.aux_sym_208 ((hD.cell ν).2.2 2 (aux_lem_21222 _ _).1) j)] with i h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256
    simp only [← h7, (X i).hD, mul_one] at h_step_21241
    simp only [aux_sym_2482.aux_decl_164, aux_sym_2482.push, AuxNs204.map, h1, h2, h4, h5, aux_sym_10106, h_step_21241, h3, h_step_256]
    rfl
  filter_upwards [eventually_all.mpr hc, aux_eq_lem_617 hσ D.Q' D.f, aux_eq_lem_617 hσ D.Q₁ D.f₁, eventually_eq_lem_34 hσ hX D.Q, eventually_eq_lem_34 hσ hX D.Q',
    eventually_eq_lem_34 hσ hX D.Q₁, (sp.canon I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ).2.2,
    (sp.aux_sym_1088 I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ S.s D.b).1, eventually_eq_lem_30 sp hl hσ hX hD.aux_sym_7090.1,
    eventually_eq_lem_30 sp hl hσ hX hD.aux_sym_7090.2.1, eventually_eq_lem_30 sp hl hσ hX hD.aux_sym_7090.2.2, aux_lem_3395 sp hl hX,
    eventually_all.mpr fun ν => hl.const.aux_sym_356 (hD.cell ν).1,
    eventually_all.mpr fun ν => (hl.const.aux_sym_356 (hD.cell ν).2.1).and
      (hl.const.det ((D.aux_decl_164 ν).E.submatrix id S.σ)),
    eventually_all.mpr fun ν => (eventually_all_finset _).mpr fun w hw => (aux_sym_6762 w).2 hg
      (by have := aux_le_lem_923 hD.low.2.1 hD.low.2.2.1 hw; omega) _ _ ((hD.cell ν).2.2 w hw),
    (aux_sym_6762 S.m).2 hg (by have := hD.low; omega) _ _ hD.basis.1, (aux_sym_6762 1).2 hg one_pos _ _ hD.basis.2, hl.const.one,
    hl.const.aux_sym_256] with i h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 h_step_11541 h12 h13 h_step_24143 h_step_8262 h_step_17156 h_step_16774 h_step_36220 h_step_9170
  have hn : (D.push (X i) (φ i) (Φ i) (σ i)).aux_sym_373 = D.aux_sym_373.map (φ i) := by
    simp only [aux_sym_2482.aux_sym_373, aux_sym_25.map, funext h1]
    simp only [aux_sym_2482.push, h2, h3, h4, h5, aux_sym_10106]
  refine ⟨⟨hD.low, h7.trans hD.aux_sym_2928, h_step_21241.mpr hD.branch, ⟨h_step_256, h_step_42554, h_step_11541⟩, ?_, fun ν => ⟨h13 ν, ?_, h_step_8262 ν⟩, ⟨h_step_17156, h_step_16774⟩,
    ?_⟩, hn⟩
  · have := hD.aux_sym_3124
    simp only [AuxNs3805, ← h12] at this
    exact this
  · rw [h1 ν]
    exact fun h => (h_step_24143 ν).1 ((h_step_24143 ν).2.trans h)
  · rw [hn]
    exact ⟨(congrArg (·.map (φ i)) hD.unit.1).trans (Matrix.map_one _ h_step_9170 h_step_36220),
      (congrArg (·.map (φ i)) hD.unit.2).trans (Matrix.map_one _ h_step_9170 h_step_36220)⟩

end aux_sym_5167.AuxNs6225.AuxStruct29
