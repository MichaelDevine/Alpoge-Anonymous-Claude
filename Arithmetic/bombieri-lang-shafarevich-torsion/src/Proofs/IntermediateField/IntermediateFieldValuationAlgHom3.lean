import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs2
import Proofs.IntermediateField.IntermediateFieldValuationDerivation13
set_option autoImplicit false

noncomputable section
namespace aux_sym_9017.AuxNs1453
open IntermediateField aux_sym_10583 AuxNs5267.aux_sym_2504.J Set

theorem aux_sym_6495 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (aux_sym_9242 : aux_sym_9017.auxDef_14280) (eta : aux_sym_9017.auxDef_8522) (aux_sym_1508 : aux_sym_9017.auxDef_13631) (aux_sym_7269 : aux_sym_9017.auxDef_10264) (aux_sym_2804 : aux_sym_9017.AuxNs6120) : aux_sym_9017.auxDef_2625 := by
  intro k K L _ _ _ _ _ _ _ _ σ ι κ _ _ _ _ z D x M w g aux_sym_4243 aux_sym_3354 al M0 aux_sym_6713 hw hg
  have aux_sym_3549 : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have aux_sym_4889 : AuxNs15 k K := intermediate_field_lem_66 x aux_sym_4243.fg
  obtain ⟨z₀, b₀⟩ := aux_decl_33 K aux_sym_4243.tb
  obtain ⟨D₀, f₀, -⟩ := (aux_sym_7649 k K aux_sym_4889 σ z₀ b₀).1
  have c0 : aux_sym_7980 D (algebraMap K L ∘ z₀) ≠ 0 := ((aux_sym_7649 k L aux_sym_4243.fg σ _ (up b₀)).2 z D aux_sym_4243).1
  obtain ⟨e, e0, N, aux_sym_3759, hN⟩ := aux_sym_2804 K L al _ (div_ne_zero aux_sym_6713 (pow_ne_zero M c0))
  refine (aux_sym_7269 k K aux_sym_4889 σ z₀ D₀ f₀ κ x).2 aux_sym_3354 (M * e) (mul_pos M0 e0) N aux_sym_3759 fun h_step_47882 aux_sym_8177 => ?_
  obtain ⟨h, h0, h1, h2⟩ := top L h_step_47882 x
  rcases aux_sym_9242 k K aux_sym_4889 σ z₀ D₀ f₀ h_step_47882 aux_sym_8177 with a | ⟨u, i, aux_sym_3308, un⟩
  · obtain ⟨b, hb⟩ := h_step_47882.valuation_surjective (max 1 (h_step_47882.valuation N * ht x h_step_47882))
    obtain ⟨u, u1, aux_sym_8753⟩ := a b
    exact ⟨u, u1, aux_sym_62 (mul_pos M0 e0) (le_max_left _ _) (hb.ge.trans aux_sym_8753)⟩
  have key : ∀ O : ValuationSubring L, O.comap (algebraMap K L) = h_step_47882 →
      O.valuation (g / aux_sym_7980 D (algebraMap K L ∘ z₀) ^ M) ≤ O.valuation (algebraMap K L (aux_sym_7980 D₀ u ^ M / h)) := fun O o => by
    have aux_sym_5214 : aux_sym_2744 k O (algebraMap K L ∘ u) i := ⟨up aux_sym_3308.1, aux_sym_9905 o aux_sym_3308.2.1, fun P p0 p1 => aux_sym_2347 o (aux_sym_3308.2.2 P p0 p1)⟩
    obtain ⟨h_step_6772, -, -, -, aux_sym_6384, -⟩ := aux_sym_1466 k L aux_sym_4243.fg σ O _ i aux_sym_5214
    obtain ⟨y, aux_sym_3184, hy⟩ := hg O h_step_6772
    obtain ⟨⟨D₂, f₂, -⟩, ch⟩ := aux_sym_7649 k L aux_sym_4243.fg σ _ aux_sym_5214.1
    obtain ⟨D₁, f₁, -⟩ := (aux_sym_7649 k K aux_sym_4889 σ u aux_sym_3308.1).1
    rw [(ch z D aux_sym_4243).2 D₂ f₂ y, alg_hom_eq_lem_117 b₀ f₀.dual D u, map_mul, map_mul] at hy
    rw [map_div₀, map_div₀, map_div₀, map_pow, map_pow, map_pow]
    refine aux_sym_162 hy (fun l => ?_) (h2 O) ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 h0)) ((Valuation.ne_zero_iff _).2 c0)
    by_cases c : ∀ i, algebraMap K L (w l i) ∈ O
    · obtain ⟨θ, χ, t, aux_sym_4369⟩ := hw l
      refine (aux_sym_6832 y fun τ => Finset.prod_le_one' fun b _ => (O.valuation_le_one_iff _).2 ?_).trans (le_max_left _ _)
      obtain ⟨δ₂, r₂⟩ := aux_sym_8374 (D₂ (τ b))
      obtain ⟨δ₁, r₁⟩ := aux_sym_8374 (D₁ (τ b))
      have k₁ := aux_sym_1508 k K aux_sym_4889 σ h_step_47882 u i δ₁ aux_sym_3308 un fun a m _ => by
        rw [r₁]
        exact aux_decl_445 f₁.dual h_step_47882 _ a m
      rw [← r₂]
      refine eta K L O θ χ δ₂ (aux_sym_4369 O h_step_6772.2 c) ?_ (y b) (t.ge trivial) (aux_sym_3184 b)
      rintro _ ⟨a, rfl⟩ m
      rw [r₂, aux_sym_81 aux_sym_3308.1 f₁.dual D₂ f₂.dual, ← r₁]
      exact (aux_sym_208 o).2 (k₁ a trivial ((aux_sym_208 o).1 m))
    · exact aux_sym_308 o un.2.2 c ((aux_sym_6384 D₂ f₂ y).2 aux_sym_3184)
  have fin := hN h_step_47882 _ key
  rw [map_div₀, map_pow, h1] at fin
  exact ⟨u, (aux_sym_1466 k K aux_sym_4889 σ h_step_47882 u i aux_sym_3308).2.1, aux_sym_105 e0 (le_max_left _ _) fin⟩

end aux_sym_9017.AuxNs1453
