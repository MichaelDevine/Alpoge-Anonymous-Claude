import Proofs.WittSubspace.CoreArithmeticNs524WittSubspaceLe

noncomputable section
namespace Arithmetic2.AbelianHeightsStateNs.CoreArithmeticNs524
open Finset V V.PolynomialRingsNs106 CombinatoricsGraphNs144 MatrixLinearNs1348

namespace MatrixLinearNs2596

variable (S : System)

open Classical in
theorem prod_mem_lem_40 {F : Type} [Field F] (abv : AbsoluteValue F ℝ) (Λ : Set (S.σ ⊕ S.ν)) (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F) (I J : S.σ → S.σ ⊕ S.ν) :
    abv (abelianHeightsDef_496 Λ x v I J) =
      abv (mvpolyPolyMvpolyDef S v I) * ∏ t, if I t ∈ Λ then abv (x (J t)) / abv (x (I t)) else 1 := by
  rw [abelianHeightsDef_496, mvpolyPolyMvpolyDef, map_mul, map_prod]
  congr 1
  refine prod_congr rfl fun t _ => ?_
  split_ifs <;> simp [map_div₀]

end MatrixLinearNs2596

open MatrixLinearNs2596 in
theorem matrix_linear_exists_lem_660 : MatrixLinearNs2596 := by
  intro hW S Λ lead hl F _ x v h hN hΛ abv κ h_le_hyp_2576 hκ
  classical
  have hbl : ∀ B, ∃ b : S.σ ⊕ S.ν, (∃ s, S.β (.inl s) = B) →
      S.β b = B ∧ ∀ l, S.β l = B → abv (x l) ≤ abv (x b) := by
    intro B
    by_cases hB : ∃ s, S.β (.inl s) = B
    · obtain ⟨s, hs⟩ := hB
      obtain ⟨b, hb, hmax⟩ := exists_max_image (univ.filter fun l => S.β l = B) (fun l => abv (x l))
        ⟨.inl s, by simp [hs]⟩
      exact ⟨b, fun _ => ⟨(mem_filter.mp hb).2, fun l hl' => hmax l (by simp [hl'])⟩⟩
    · exact ⟨.inl (lead B), fun h' => absurd h' hB⟩
  choose matrixLinearDef_486 hbl using hbl
  have hb : ∀ s, S.β (matrixLinearDef_486 (S.β (.inl s))) = S.β (.inl s) := fun s => (hbl _ ⟨s, rfl⟩).1
  have hmax : ∀ s l, S.β l = S.β (.inl s) → abv (x l) ≤ abv (x (matrixLinearDef_486 (S.β (.inl s)))) :=
    fun s => (hbl _ ⟨s, rfl⟩).2
  have hxb : ∀ s, x (matrixLinearDef_486 (S.β (.inl s))) ≠ 0 := fun s h0 => by
    have h1 := hmax s (.inl (lead (S.β (.inl s)))) (hl s)
    rw [hN.2 s, map_one, h0, map_zero] at h1
    linarith
  obtain ⟨I, hI, hlead, h_step_hyp_41578⟩ := hW S Λ F x v h hΛ lead abv κ h_le_hyp_2576 hκ matrixLinearDef_486 hb hmax hxb
  have h_lt_hyp_888 : ∀ t l, S.β l = S.β (.inl t) → 0 < mvpolyPolyIdealDef S Λ abv x matrixLinearDef_486 l := by
    intro t l hlt
    unfold mvpolyPolyIdealDef
    split_ifs with h_step_hyp_22598
    · exact abv.pos (hΛ l h_step_hyp_22598)
    · rw [hlt]
      exact abv.pos (hxb t)
  have h_eq_hyp_5340 : ∀ K : S.σ → S.σ ⊕ S.ν, (∀ t, S.β (K t) = S.β (.inl t)) →
      0 < ∏ t, mvpolyPolyIdealDef S Λ abv x matrixLinearDef_486 (K t) := fun K hK => prod_pos fun t _ => h_lt_hyp_888 t (K t) (hK t)
  have coreArithmeticDef_2274 : mvpolyPolyMvpolyDef S v Sum.inl = 1 := by
    rw [mvpolyPolyMvpolyDef]
    convert Matrix.det_one (n := S.σ) (R := F)
    ext s t
    simp [h.2.2.1, Matrix.one_apply]
  have hI0 : mvpolyPolyMvpolyDef S v I ≠ 0 := by
    intro h0
    have h1 := h_step_hyp_41578 Sum.inl fun _ => rfl
    rw [coreArithmeticDef_2274, h0, map_one, map_zero, one_mul, mul_zero, zero_mul] at h1
    exact absurd h1 (not_le.mpr (h_eq_hyp_5340 I hI))
  refine ⟨matrixLinearDef_486, I, hI, hb, fun t => hmax t (I t) (hI t), hxb, fun s => ?_, fun c hc0 hu => ?_⟩
  · apply le_antisymm
    · exact le_ciSup (f := fun l : {l // S.β l = S.β (.inl s)} => abv (x l)) (Finite.bddAbove_range _)
        ⟨matrixLinearDef_486 (S.β (.inl s)), hb s⟩
    · exact Real.iSup_le (fun l => hmax s l.1 l.2) (abv.nonneg _)
  have hfac : mvpolyPolyMvpolyDef S v I = (∏ s, x (matrixLinearDef_486 (S.β (.inl s)))) * (∏ t, S.wittSubspaceDef_840 lead x (matrixLinearDef_486, I, c) t) *
      S.wittSubspaceDef_178 lead x v (matrixLinearDef_486, I, c) := matrix_linear_prop_of_prod_lem_4 S h hl hN (matrixLinearDef_486, I, c) hI hlead hxb hu
  refine ⟨fun h_lt_hyp_1466 => hI0 (by rw [hfac, h_lt_hyp_1466, mul_zero]), fun I' J' hI' hJ' => ?_⟩
  have h_step_hyp_13286 : ∀ t, S.β (I' t) = S.β (.inl t) := fun t => congrFun hI' t
  have h_step_hyp_61856 : ∀ t, S.β (J' t) = S.β (.inl t) := fun t => congrFun hJ' t
  have hP0 : 0 ≤ ∏ s, abv (x (matrixLinearDef_486 (S.β (.inl s)))) := prod_nonneg fun s _ => abv.nonneg _
  have hB : (∏ t, if I' t ∈ Λ then abv (x (J' t)) / abv (x (I' t)) else 1) ≤
      ∏ t, abv (x (matrixLinearDef_486 (S.β (.inl t)))) / mvpolyPolyIdealDef S Λ abv x matrixLinearDef_486 (I' t) := by
    refine prod_le_prod₀ (fun t _ => ?_) (fun t _ => ?_)
    · split_ifs <;> positivity
    · unfold mvpolyPolyIdealDef
      split_ifs with h1
      · gcongr
        exact hmax t (J' t) (h_step_hyp_61856 t)
      · rw [h_step_hyp_13286 t, div_self (abv.pos (hxb t)).ne']
  have h_eq_hyp_322 : (∏ t : S.WittSubspaceNs64 lead, abv (S.wittSubspaceDef_840 lead x (matrixLinearDef_486, I, c) t)) *
      ∏ t, abv (x (matrixLinearDef_486 (S.β (.inl t)))) / mvpolyPolyIdealDef S Λ abv x matrixLinearDef_486 (I t) =
      ∏ t : S.WittSubspaceNs64 lead, if I t.1 ∈ Λ then 1 else abv (S.wittSubspaceDef_840 lead x (matrixLinearDef_486, I, c) t) := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun t => lead (S.β (.inl t)) ≠ t),
      prod_eq_one (s := univ) (f := fun t : {t // ¬lead (S.β (.inl t)) ≠ t} => _) fun t _ => ?_, mul_one,
      ← prod_mul_distrib]
    · refine prod_congr rfl fun t _ => ?_
      unfold mvpolyPolyIdealDef
      by_cases h_le_hyp_15188 : I t.1 ∈ Λ
      · have hct : c t.1 = 0 := hc0 t h_le_hyp_15188
        have hxI : x (I t.1) ≠ 0 := hΛ _ h_le_hyp_15188
        simp only [h_le_hyp_15188, ite_true, System.wittSubspaceDef_840, hct, Fin.val_zero, Nat.cast_zero, add_zero, map_div₀]
        field_simp [(abv.pos hxI).ne', (abv.pos (hxb t.1)).ne']
      · simp only [h_le_hyp_15188, ite_false, hI t.1, div_self (abv.pos (hxb t.1)).ne', mul_one]
    · have ht : lead (S.β (.inl t.1)) = t.1 := not_not.mp t.2
      unfold mvpolyPolyIdealDef
      rw [hlead t.1 ht, hb t.1]
      split_ifs <;> exact div_self (abv.pos (hxb t.1)).ne'
  have hC := h_step_hyp_41578 I' h_step_hyp_13286
  calc abv (abelianHeightsDef_496 Λ x v I' J')
      = abv (mvpolyPolyMvpolyDef S v I') * ∏ t, if I' t ∈ Λ then abv (x (J' t)) / abv (x (I' t)) else 1 :=
        prod_mem_lem_40 S abv Λ x v I' J'
    _ ≤ abv (mvpolyPolyMvpolyDef S v I') * ∏ t, abv (x (matrixLinearDef_486 (S.β (.inl t)))) / mvpolyPolyIdealDef S Λ abv x matrixLinearDef_486 (I' t) :=
        mul_le_mul_of_nonneg_left hB (abv.nonneg _)
    _ = abv (mvpolyPolyMvpolyDef S v I') * (∏ t, abv (x (matrixLinearDef_486 (S.β (.inl t))))) / ∏ t, mvpolyPolyIdealDef S Λ abv x matrixLinearDef_486 (I' t) := by
        rw [prod_div_distrib, mul_div_assoc]
    _ ≤ κ ^ Fintype.card S.σ * abv (mvpolyPolyMvpolyDef S v I) * (∏ t, abv (x (matrixLinearDef_486 (S.β (.inl t))))) /
          ∏ t, mvpolyPolyIdealDef S Λ abv x matrixLinearDef_486 (I t) := by
        rw [div_le_div_iff₀ (h_eq_hyp_5340 I' h_step_hyp_13286) (h_eq_hyp_5340 I hI)]
        calc abv (mvpolyPolyMvpolyDef S v I') * (∏ t, abv (x (matrixLinearDef_486 (S.β (.inl t))))) * ∏ t, mvpolyPolyIdealDef S Λ abv x matrixLinearDef_486 (I t)
            = (abv (mvpolyPolyMvpolyDef S v I') * ∏ t, mvpolyPolyIdealDef S Λ abv x matrixLinearDef_486 (I t)) * ∏ t, abv (x (matrixLinearDef_486 (S.β (.inl t)))) := by
              ring
          _ ≤ (κ ^ Fintype.card S.σ * abv (mvpolyPolyMvpolyDef S v I) * ∏ t, mvpolyPolyIdealDef S Λ abv x matrixLinearDef_486 (I' t)) *
                ∏ t, abv (x (matrixLinearDef_486 (S.β (.inl t)))) := mul_le_mul_of_nonneg_right hC hP0
          _ = _ := by ring
    _ = κ ^ Fintype.card S.σ * ((∏ s, abv (x (matrixLinearDef_486 (S.β (.inl s))))) *
          ((∏ t : S.WittSubspaceNs64 lead, abv (S.wittSubspaceDef_840 lead x (matrixLinearDef_486, I, c) t)) *
            ∏ t, abv (x (matrixLinearDef_486 (S.β (.inl t)))) / mvpolyPolyIdealDef S Λ abv x matrixLinearDef_486 (I t)) *
          abv (S.wittSubspaceDef_178 lead x v (matrixLinearDef_486, I, c))) := by
        rw [hfac, map_mul, map_mul, map_prod, map_prod, prod_div_distrib]
        ring
    _ = _ := by rw [h_eq_hyp_322]

end Arithmetic2.AbelianHeightsStateNs.CoreArithmeticNs524
