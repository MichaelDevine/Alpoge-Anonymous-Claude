import Proofs.NumberField.NumberFieldPlaceMvpoly109

noncomputable section
namespace aux_sym_5167.AuxNs409.AuxNs1001
open Finset V V.AuxNs417 MvpolyMatrixNs3 MatrixDetNs26

namespace AuxNs6118

variable (S : System)

open Classical in
theorem prod_mem_lem_4 {F : Type} [Field F] (abv : AbsoluteValue F ℝ) (Λ : Set (S.σ ⊕ S.ν)) (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F) (I J : S.σ → S.σ ⊕ S.ν) :
    abv (matrixDef_211 Λ x v I J) =
      abv (aux_sym_14 S v I) * ∏ t, if I t ∈ Λ then abv (x (J t)) / abv (x (I t)) else 1 := by
  rw [matrixDef_211, aux_sym_14, map_mul, map_prod]
  congr 1
  refine prod_congr rfl fun t _ => ?_
  split_ifs <;> simp [map_div₀]

end AuxNs6118

open AuxNs6118 in
theorem aux_lem_14683 : AuxNs6118 := by
  intro hW S Λ lead hl F _ x v h hN hΛ abv κ h_step_9480 hκ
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
  choose aux_sym_3452 hbl using hbl
  have hb : ∀ s, S.β (aux_sym_3452 (S.β (.inl s))) = S.β (.inl s) := fun s => (hbl _ ⟨s, rfl⟩).1
  have hmax : ∀ s l, S.β l = S.β (.inl s) → abv (x l) ≤ abv (x (aux_sym_3452 (S.β (.inl s)))) :=
    fun s => (hbl _ ⟨s, rfl⟩).2
  have hxb : ∀ s, x (aux_sym_3452 (S.β (.inl s))) ≠ 0 := fun s h0 => by
    have h1 := hmax s (.inl (lead (S.β (.inl s)))) (hl s)
    rw [hN.2 s, map_one, h0, map_zero] at h1
    linarith
  obtain ⟨I, hI, hlead, h_step_36687⟩ := hW S Λ F x v h hΛ lead abv κ h_step_9480 hκ aux_sym_3452 hb hmax hxb
  have h_step_22472 : ∀ t l, S.β l = S.β (.inl t) → 0 < aux_sym_257 S Λ abv x aux_sym_3452 l := by
    intro t l hlt
    unfold aux_sym_257
    split_ifs with h_step_19986
    · exact abv.pos (hΛ l h_step_19986)
    · rw [hlt]
      exact abv.pos (hxb t)
  have h_step_30767 : ∀ K : S.σ → S.σ ⊕ S.ν, (∀ t, S.β (K t) = S.β (.inl t)) →
      0 < ∏ t, aux_sym_257 S Λ abv x aux_sym_3452 (K t) := fun K hK => prod_pos fun t _ => h_step_22472 t (K t) (hK t)
  have aux_sym_8526 : aux_sym_14 S v Sum.inl = 1 := by
    rw [aux_sym_14]
    convert Matrix.det_one (n := S.σ) (R := F)
    ext s t
    simp [h.2.2.1, Matrix.one_apply]
  have hI0 : aux_sym_14 S v I ≠ 0 := by
    intro h0
    have h1 := h_step_36687 Sum.inl fun _ => rfl
    rw [aux_sym_8526, h0, map_one, map_zero, one_mul, mul_zero, zero_mul] at h1
    exact absurd h1 (not_le.mpr (h_step_30767 I hI))
  refine ⟨aux_sym_3452, I, hI, hb, fun t => hmax t (I t) (hI t), hxb, fun s => ?_, fun c hc0 hu => ?_⟩
  · apply le_antisymm
    · exact le_ciSup (f := fun l : {l // S.β l = S.β (.inl s)} => abv (x l)) (Finite.bddAbove_range _)
        ⟨aux_sym_3452 (S.β (.inl s)), hb s⟩
    · exact Real.iSup_le (fun l => hmax s l.1 l.2) (abv.nonneg _)
  have hfac : aux_sym_14 S v I = (∏ s, x (aux_sym_3452 (S.β (.inl s)))) * (∏ t, S.aux_sym_8902 lead x (aux_sym_3452, I, c) t) *
      S.matrixDetDef_8 lead x v (aux_sym_3452, I, c) := prod_lem_27 S h hl hN (aux_sym_3452, I, c) hI hlead hxb hu
  refine ⟨fun h_step_35628 => hI0 (by rw [hfac, h_step_35628, mul_zero]), fun I' J' hI' hJ' => ?_⟩
  have h_step_11722 : ∀ t, S.β (I' t) = S.β (.inl t) := fun t => congrFun hI' t
  have h_step_54756 : ∀ t, S.β (J' t) = S.β (.inl t) := fun t => congrFun hJ' t
  have hP0 : 0 ≤ ∏ s, abv (x (aux_sym_3452 (S.β (.inl s)))) := prod_nonneg fun s _ => abv.nonneg _
  have hB : (∏ t, if I' t ∈ Λ then abv (x (J' t)) / abv (x (I' t)) else 1) ≤
      ∏ t, abv (x (aux_sym_3452 (S.β (.inl t)))) / aux_sym_257 S Λ abv x aux_sym_3452 (I' t) := by
    refine prod_le_prod₀ (fun t _ => ?_) (fun t _ => ?_)
    · split_ifs <;> positivity
    · unfold aux_sym_257
      split_ifs with h1
      · gcongr
        exact hmax t (J' t) (h_step_54756 t)
      · rw [h_step_11722 t, div_self (abv.pos (hxb t)).ne']
  have h_step_2030 : (∏ t : S.aux_sym_311 lead, abv (S.aux_sym_8902 lead x (aux_sym_3452, I, c) t)) *
      ∏ t, abv (x (aux_sym_3452 (S.β (.inl t)))) / aux_sym_257 S Λ abv x aux_sym_3452 (I t) =
      ∏ t : S.aux_sym_311 lead, if I t.1 ∈ Λ then 1 else abv (S.aux_sym_8902 lead x (aux_sym_3452, I, c) t) := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun t => lead (S.β (.inl t)) ≠ t),
      prod_eq_one (s := univ) (f := fun t : {t // ¬lead (S.β (.inl t)) ≠ t} => _) fun t _ => ?_, mul_one,
      ← prod_mul_distrib]
    · refine prod_congr rfl fun t _ => ?_
      unfold aux_sym_257
      by_cases h_step_55217 : I t.1 ∈ Λ
      · have hct : c t.1 = 0 := hc0 t h_step_55217
        have hxI : x (I t.1) ≠ 0 := hΛ _ h_step_55217
        simp only [h_step_55217, ite_true, System.aux_sym_8902, hct, Fin.val_zero, Nat.cast_zero, add_zero, map_div₀]
        field_simp [(abv.pos hxI).ne', (abv.pos (hxb t.1)).ne']
      · simp only [h_step_55217, ite_false, hI t.1, div_self (abv.pos (hxb t.1)).ne', mul_one]
    · have ht : lead (S.β (.inl t.1)) = t.1 := not_not.mp t.2
      unfold aux_sym_257
      rw [hlead t.1 ht, hb t.1]
      split_ifs <;> exact div_self (abv.pos (hxb t.1)).ne'
  have hC := h_step_36687 I' h_step_11722
  calc abv (matrixDef_211 Λ x v I' J')
      = abv (aux_sym_14 S v I') * ∏ t, if I' t ∈ Λ then abv (x (J' t)) / abv (x (I' t)) else 1 :=
        prod_mem_lem_4 S abv Λ x v I' J'
    _ ≤ abv (aux_sym_14 S v I') * ∏ t, abv (x (aux_sym_3452 (S.β (.inl t)))) / aux_sym_257 S Λ abv x aux_sym_3452 (I' t) :=
        mul_le_mul_of_nonneg_left hB (abv.nonneg _)
    _ = abv (aux_sym_14 S v I') * (∏ t, abv (x (aux_sym_3452 (S.β (.inl t))))) / ∏ t, aux_sym_257 S Λ abv x aux_sym_3452 (I' t) := by
        rw [prod_div_distrib, mul_div_assoc]
    _ ≤ κ ^ Fintype.card S.σ * abv (aux_sym_14 S v I) * (∏ t, abv (x (aux_sym_3452 (S.β (.inl t))))) /
          ∏ t, aux_sym_257 S Λ abv x aux_sym_3452 (I t) := by
        rw [div_le_div_iff₀ (h_step_30767 I' h_step_11722) (h_step_30767 I hI)]
        calc abv (aux_sym_14 S v I') * (∏ t, abv (x (aux_sym_3452 (S.β (.inl t))))) * ∏ t, aux_sym_257 S Λ abv x aux_sym_3452 (I t)
            = (abv (aux_sym_14 S v I') * ∏ t, aux_sym_257 S Λ abv x aux_sym_3452 (I t)) * ∏ t, abv (x (aux_sym_3452 (S.β (.inl t)))) := by
              ring
          _ ≤ (κ ^ Fintype.card S.σ * abv (aux_sym_14 S v I) * ∏ t, aux_sym_257 S Λ abv x aux_sym_3452 (I' t)) *
                ∏ t, abv (x (aux_sym_3452 (S.β (.inl t)))) := mul_le_mul_of_nonneg_right hC hP0
          _ = _ := by ring
    _ = κ ^ Fintype.card S.σ * ((∏ s, abv (x (aux_sym_3452 (S.β (.inl s))))) *
          ((∏ t : S.aux_sym_311 lead, abv (S.aux_sym_8902 lead x (aux_sym_3452, I, c) t)) *
            ∏ t, abv (x (aux_sym_3452 (S.β (.inl t)))) / aux_sym_257 S Λ abv x aux_sym_3452 (I t)) *
          abv (S.matrixDetDef_8 lead x v (aux_sym_3452, I, c))) := by
        rw [hfac, map_mul, map_mul, map_prod, map_prod, prod_div_distrib]
        ring
    _ = _ := by rw [h_step_2030]

end aux_sym_5167.AuxNs409.AuxNs1001
